import os
import re
import time
import uuid
import imaplib
import email
import email.utils
import telebot
from decimal import Decimal
from email.header import decode_header, make_header
from telebot.types import InlineKeyboardMarkup, InlineKeyboardButton
from telebot.apihelper import ApiTelegramException
from pymongo import MongoClient
from datetime import datetime, timedelta
from apscheduler.schedulers.background import BackgroundScheduler
from concurrent.futures import ThreadPoolExecutor, as_completed
from flask import Flask
from threading import Thread, Lock

# --- RENDER KEEP-ALIVE SERVER ---
app = Flask('')
@app.route('/')
def home(): return "Bot is running and healthy!"

def run_web():
    port = int(os.environ.get("PORT", 5000))
    app.run(host='0.0.0.0', port=port)

def keep_alive():
    Thread(target=run_web).start()

# --- CONFIGURATION ---
BOT_TOKEN = os.getenv('BOT_TOKEN')
MONGO_URI = os.getenv('MONGO_URI')
ADMIN_ID = int(os.getenv('ADMIN_ID'))
UPI_ID = os.getenv('UPI_ID')
CONTACT_USERNAME = os.getenv('CONTACT_USERNAME')
GMAIL_ADDRESS = os.getenv('GMAIL_ADDRESS')
GMAIL_APP_PASSWORD = os.getenv('GMAIL_APP_PASSWORD')

COINS_PER_REFERRAL = 1
DEFAULT_MINUTES_PER_COIN = 2

# Broadcast speed settings
BROADCAST_WORKERS = 20
BROADCAST_MAX_PER_SECOND = 25

# Photo/video broadcasts: Telegram allows 1024 characters in a caption (a short header is added)
BROADCAST_CAPTION_LIMIT = 950

# Unsend settings (Telegram only lets bots delete messages for about 48 hours)
UNSEND_WINDOW_HOURS = 47

# Unique-amount settings: the buyer pays price + 0.01 ... price + 0.99
AMOUNT_SLOTS = 99
UNPAID_HOLD_MINUTES = 360
PROOF_HOLD_MINUTES = 1440

# Renewal / reminder settings
BONUS_WINDOW_HOURS = 24
DEFAULT_BONUS_PERCENT = 10
EXPIRY_REMINDER_MINUTES = 60
ABANDON_REMINDER_MINUTES = 30

# Used-email records are cleared automatically after this many days
EMAIL_RECORD_DAYS = 90

bot = telebot.TeleBot(BOT_TOKEN)
client = MongoClient(MONGO_URI)
db = client['sub_management']
channels_col = db['channels']
users_col = db['users']
coins_col = db['coins']
all_users_col = db['all_users']
payments_col = db['payments']
bot_state_col = db['bot_state']
processed_emails_col = db['processed_emails']
broadcasts_col = db['broadcasts']
broadcast_msgs_col = db['broadcast_msgs']
expired_col = db['expired_subs']
coupons_col = db['coupons']
items_col = db['items']

try:
    broadcasts_col.create_index("created_at", expireAfterSeconds=60 * 60 * 72)
    broadcast_msgs_col.create_index("created_at", expireAfterSeconds=60 * 60 * 72)
    broadcast_msgs_col.create_index("bid")
    expired_col.create_index("expired_at", expireAfterSeconds=60 * 60 * 72)
    coupons_col.create_index("code", unique=True)
    processed_emails_col.create_index("processed_at", expireAfterSeconds=60 * 60 * 24 * EMAIL_RECORD_DAYS)
except Exception as e:
    print(f"[Startup] Could not create indexes: {e}")

# Key = amount in PAISE (e.g. ₹100.01 -> 10001)
pending_payments = {}
_reserve_lock = Lock()
_last_offset = {}
user_coupons = {}   # user_id -> coupon code the user has applied

def is_admin(m):
    return m.from_user.id == ADMIN_ID

def _text_or_none(message):
    t = getattr(message, 'text', None)
    return t.strip() if t else None

# --- DISPLAY HELPERS ---

def duration_label(mins):
    """1440 -> '1 Day', 10080 -> '7 Days', 90 -> '1 Hour 30 Minutes'."""
    mins = int(mins)
    days, rem = divmod(mins, 1440)
    hours, minutes = divmod(rem, 60)
    parts = []
    if days:
        parts.append(f"{days} Day" + ("s" if days != 1 else ""))
    if hours:
        parts.append(f"{hours} Hour" + ("s" if hours != 1 else ""))
    if minutes:
        parts.append(f"{minutes} Minute" + ("s" if minutes != 1 else ""))
    return " ".join(parts) if parts else f"{mins} Minutes"

def fmt_amount(paise):
    """10001 -> '100.01'. Small numbers are old whole-rupee amounts from before the paise update."""
    paise = int(paise)
    if paise < 100:
        return str(paise)
    return f"{paise // 100}.{paise % 100:02d}"

def to_paise(amount):
    return int((Decimal(amount) * 100).to_integral_value())

def ist_str(dt):
    """Server time is UTC; show users Indian time."""
    return (dt + timedelta(hours=5, minutes=30)).strftime("%d %b %Y, %I:%M %p") + " IST"

def fmt_bytes(n):
    n = float(n or 0)
    for unit in ("B", "KB", "MB", "GB"):
        if n < 1024 or unit == "GB":
            return f"{n:.0f} {unit}" if unit == "B" else f"{n:.1f} {unit}"
        n /= 1024

def parse_duration(text):
    """'1d' -> 1440, '12h' -> 720, '90' -> 90 (minutes). Returns None if not understood."""
    t = (text or "").strip().lower().replace(" ", "")
    m = re.match(r'^(\d+)(m|min|mins|minute|minutes|h|hr|hrs|hour|hours|d|day|days)?$', t)
    if not m:
        return None
    n = int(m.group(1))
    unit = m.group(2) or "m"
    if unit.startswith("d"):
        n *= 1440
    elif unit.startswith("h"):
        n *= 60
    return n if n >= 1 else None

def parse_expiry_input(text):
    """'0' -> (True, None) no expiry; '12h' / '3d' -> (True, datetime); anything else -> (False, None)."""
    t = (text or "").strip()
    if t == "0":
        return True, None
    mins = parse_duration(t)
    if mins and any(ch.isalpha() for ch in t):
        return True, datetime.now() + timedelta(minutes=mins)
    return False, None

def price_from_amount(amount_key, fallback=0):
    """₹29.01 (2901 paise) -> 29. Old whole-rupee keys fall back to the given price."""
    try:
        if amount_key and int(amount_key) >= 100:
            return int(amount_key) // 100
    except Exception:
        pass
    try:
        return int(fallback)
    except Exception:
        return 0

def channel_name(ch_id):
    ch = channels_col.find_one({"channel_id": ch_id})
    return ch['name'] if ch else "the channel"

# --- ITEM DELIVERY HELPERS (LINK OR FILE) ---

def parse_delivery(message):
    """Reads what the admin sent as an item's delivery: a link, or an uploaded file.
    Returns a dict of fields to save, or None if it isn't understood."""
    text = _text_or_none(message)
    if text and re.match(r'^https?://\S+$', text):
        return {"dtype": "link", "link": text, "file_kind": None, "file_id": None,
                "file_name": None, "file_size": None}
    obj, kind = None, None
    if message.document:
        obj, kind = message.document, 'document'
    elif message.video:
        obj, kind = message.video, 'video'
    elif message.audio:
        obj, kind = message.audio, 'audio'
    if obj is not None:
        default_name = "video" if kind == 'video' else ("audio" if kind == 'audio' else "file")
        return {"dtype": "file", "link": None, "file_kind": kind, "file_id": obj.file_id,
                "file_name": getattr(obj, 'file_name', None) or default_name,
                "file_size": getattr(obj, 'file_size', None) or 0}
    return None

def delivery_text(item):
    if item.get('dtype') == 'file':
        return f"📎 File: {item.get('file_name') or 'file'} ({fmt_bytes(item.get('file_size') or 0)})"
    return f"🔗 Link: {item.get('link')}"

def item_protect(item):
    """Protect content (no forwarding/saving). Links default ON, files default OFF
    (protection can make a zip hard to open outside Telegram)."""
    p = item.get('protect')
    if p is not None:
        return bool(p)
    return item.get('dtype') != 'file'

def send_link_message(chat_id, text, protect=True):
    """Sends the delivery message, optionally with Telegram's content protection."""
    try:
        return bot.send_message(chat_id, text, protect_content=protect)
    except TypeError:
        return bot.send_message(chat_id, text)

def send_item_file(chat_id, item, caption):
    """Sends an item's file (zip / document / video / audio) straight from Telegram's servers."""
    kind = item.get('file_kind') or 'document'
    fid = item['file_id']
    if kind == 'video':
        fn = bot.send_video
    elif kind == 'audio':
        fn = bot.send_audio
    else:
        fn = bot.send_document
    try:
        return fn(chat_id, fid, caption=caption, protect_content=item_protect(item))
    except TypeError:
        return fn(chat_id, fid, caption=caption)

# --- PROCESSED EMAIL HELPERS (PERSISTENT IN MONGODB) ---

def is_email_processed(key):
    return processed_emails_col.find_one({"_id": key}) is not None

def mark_email_processed(key):
    processed_emails_col.update_one(
        {"_id": key},
        {"$set": {"processed_at": datetime.now()}},
        upsert=True
    )

def email_key(msg, uid_str):
    """Permanent ID for an email: its Message-ID header (falls back to the Gmail UID)."""
    mid = (msg.get('Message-ID') or '').strip()
    return mid if mid else f"uid-{uid_str}"

def fetch_message_key(mail, uid_str):
    """Reads only the Message-ID header of an email (cheap), to look up whether it was already used."""
    try:
        typ, data = mail.uid('fetch', uid_str, '(BODY.PEEK[HEADER.FIELDS (MESSAGE-ID)])')
        if typ == 'OK' and data and isinstance(data[0], tuple):
            hdr = email.message_from_bytes(data[0][1])
            mid = (hdr.get('Message-ID') or '').strip()
            if mid:
                return mid
    except Exception:
        pass
    return f"uid-{uid_str}"

def get_email_datetime(msg):
    """Parse the email's Date header into a naive local datetime. Returns None if unavailable."""
    date_str = msg.get('Date')
    if not date_str:
        return None
    try:
        dt = email.utils.parsedate_to_datetime(date_str)
        if dt.tzinfo is not None:
            dt = dt.astimezone().replace(tzinfo=None)
        return dt
    except Exception:
        return None

def decode_subject(msg):
    raw = msg.get('subject', '') or ''
    try:
        return str(make_header(decode_header(raw)))
    except Exception:
        return raw

# --- BOT STATE HELPERS ---

def get_minutes_per_coin():
    state = bot_state_col.find_one({"_id": "coin_value"})
    if state:
        return state.get("minutes_per_coin", DEFAULT_MINUTES_PER_COIN)
    return DEFAULT_MINUTES_PER_COIN

def set_minutes_per_coin(value):
    bot_state_col.update_one(
        {"_id": "coin_value"},
        {"$set": {"minutes_per_coin": value}},
        upsert=True
    )

def is_bot_paused():
    state = bot_state_col.find_one({"_id": "state"})
    return state and state.get("paused", False)

def get_pause_message():
    state = bot_state_col.find_one({"_id": "state"})
    return state.get("pause_message", "The bot is currently under maintenance. Please try again later.") if state else ""

def set_bot_paused(paused, message=""):
    bot_state_col.update_one(
        {"_id": "state"},
        {"$set": {"paused": paused, "pause_message": message}},
        upsert=True
    )

def get_bonus_percent():
    s = bot_state_col.find_one({"_id": "bonus"})
    if s and "percent" in s:
        return int(s["percent"])
    return DEFAULT_BONUS_PERCENT

# --- USER HELPERS ---

def track_user(user):
    today = datetime.now().strftime("%Y-%m-%d")
    all_users_col.update_one(
        {"user_id": user.id},
        {"$set": {
            "user_id": user.id,
            "name": user.first_name,
            "username": user.username or "",
        },
        "$setOnInsert": {"joined_date": today}},
        upsert=True
    )

def get_coin_data(user_id):
    data = coins_col.find_one({"user_id": user_id})
    if not data:
        coins_col.insert_one({"user_id": user_id, "coins": 0, "referred_users": []})
        data = coins_col.find_one({"user_id": user_id})
    return data

# --- COUPON HELPERS ---

def coupon_discount_text(c):
    return f"{c['value']}% off" if c['type'] == 'percent' else f"₹{c['value']} off"

def coupon_expiry_text(c):
    return ist_str(c['expires_at']) if c.get('expires_at') else "No expiry"

def coupon_problem(c, user_id):
    """Returns None if the coupon can be used by this user, otherwise the reason."""
    if not c:
        return "That coupon code doesn't exist."
    if c.get('expires_at') and datetime.now() > c['expires_at']:
        return "This coupon has expired."
    mu = c.get('max_uses', 0)
    if mu and c.get('used', 0) >= mu:
        return "This coupon has reached its usage limit."
    if user_id in c.get('used_by', []):
        return "You have already used this coupon."
    return None

def get_user_coupon(user_id):
    code = user_coupons.get(user_id)
    if not code:
        return None
    c = coupons_col.find_one({"code": code})
    if coupon_problem(c, user_id):
        user_coupons.pop(user_id, None)
        return None
    return c

def apply_coupon(price, c):
    price = int(price)
    if c['type'] == 'percent':
        new = int(price * (100 - c['value']) / 100 + 0.5)
    else:
        new = price - int(c['value'])
    return max(1, min(price, new))

# --- UNIQUE AMOUNT HANDLING (PAISE) ---

def owns_pending(amount_key, user_id):
    """True only if this amount is currently reserved by this same user."""
    entry = pending_payments.get(amount_key)
    return bool(entry and entry.get('user_id') == user_id)

def reserve_amount(price, user_id, user_name, ch_id, mins, coupon=None, orig_price=None, item_id=None):
    """Reserves price + 0.01 ... price + 0.99 for this buyer and returns it in paise.
    For shop items, pass item_id (ch_id=0, mins="0")."""
    base_price = int(price)
    base_paise = base_price * 100
    now = datetime.now()
    with _reserve_lock:
        for amt, d in list(pending_payments.items()):
            if (d.get('user_id') == user_id and d.get('ch_id') == int(ch_id)
                    and str(d.get('mins')) == str(mins) and int(d.get('price', -1)) == base_price
                    and d.get('item_id') == item_id):
                d['last_touch'] = now
                return amt

        chosen = None
        start = _last_offset.get(base_paise, 0)
        for i in range(1, AMOUNT_SLOTS + 1):
            n = ((start + i - 1) % AMOUNT_SLOTS) + 1
            key = base_paise + n
            if key not in pending_payments:
                chosen = key
                _last_offset[base_paise] = n
                break

        if chosen is None:
            unpaid = [(d.get('last_touch', d['created_at']), amt)
                      for amt, d in list(pending_payments.items())
                      if base_paise < amt <= base_paise + AMOUNT_SLOTS and not d.get('photo_file_id')]
            if unpaid:
                chosen = min(unpaid)[1]
                pending_payments.pop(chosen, None)

        if chosen is None:
            return None

        pending_payments[chosen] = {
            "kind": "item" if item_id else "plan",
            "item_id": item_id,
            "user_id": user_id,
            "user_name": user_name,
            "ch_id": int(ch_id),
            "mins": mins,
            "price": base_price,
            "orig_price": int(orig_price) if orig_price is not None else base_price,
            "coupon": coupon,
            "reminded": False,
            "created_at": now,
            "last_touch": now,
            "timestamp": now,
            "photo_file_id": None,
            "admin_msg_id": None
        }
        return chosen

def cleanup_expired_payments():
    """Frees amounts that were reserved long ago and never completed."""
    now = datetime.now()
    for amount_key, data in list(pending_payments.items()):
        try:
            if data.get('photo_file_id'):
                age = (now - data['timestamp']).total_seconds()
                limit = PROOF_HOLD_MINUTES * 60
            else:
                age = (now - data.get('last_touch', data['created_at'])).total_seconds()
                limit = UNPAID_HOLD_MINUTES * 60
            if age > limit:
                pending_payments.pop(amount_key, None)
                print(f"[Cleanup] Released unused amount ₹{fmt_amount(amount_key)}")
        except Exception as e:
            print(f"[Cleanup] Error: {e}")

# --- FAST BROADCAST ENGINE ---

_rate_lock = Lock()
_last_send_time = [0.0]

def _throttle():
    """Spaces out sends so we never exceed BROADCAST_MAX_PER_SECOND."""
    interval = 1.0 / BROADCAST_MAX_PER_SECOND
    with _rate_lock:
        now = time.time()
        next_allowed = _last_send_time[0] + interval
        if next_allowed > now:
            time.sleep(next_allowed - now)
            now = next_allowed
        _last_send_time[0] = now

def _send_one(user_id, text, markup):
    """Sends one text message. Returns (status, message_id).
    status is 'ok', 'dead' (blocked/deleted) or 'failed' (temporary)."""
    for attempt in range(3):
        try:
            _throttle()
            sent = bot.send_message(user_id, text, reply_markup=markup, parse_mode="Markdown")
            return "ok", sent.message_id
        except ApiTelegramException as e:
            code = e.error_code
            desc = str(e.description).lower()
            if code == 429:
                wait = 5
                try:
                    wait = int(e.result_json.get('parameters', {}).get('retry_after', 5))
                except Exception:
                    pass
                time.sleep(wait + 1)
                continue
            if code == 403:
                return "dead", None
            if code == 400 and "chat not found" in desc:
                return "dead", None
            if code == 400 and "parse" in desc:
                try:
                    _throttle()
                    sent = bot.send_message(user_id, text, reply_markup=markup)
                    return "ok", sent.message_id
                except ApiTelegramException as e2:
                    if e2.error_code == 403:
                        return "dead", None
                    return "failed", None
                except Exception:
                    return "failed", None
            return "failed", None
        except Exception:
            time.sleep(1)
            continue
    return "failed", None

def _send_item_one(user_id, item, caption, markup):
    """Sends one item preview (photo or video) with its caption and Buy button."""
    for attempt in range(3):
        try:
            _throttle()
            if item.get('ptype') == 'video':
                sent = bot.send_video(user_id, item['preview_id'], caption=caption, reply_markup=markup)
            else:
                sent = bot.send_photo(user_id, item['preview_id'], caption=caption, reply_markup=markup)
            return "ok", sent.message_id
        except ApiTelegramException as e:
            code = e.error_code
            desc = str(e.description).lower()
            if code == 429:
                wait = 5
                try:
                    wait = int(e.result_json.get('parameters', {}).get('retry_after', 5))
                except Exception:
                    pass
                time.sleep(wait + 1)
                continue
            if code == 403:
                return "dead", None
            if code == 400 and "chat not found" in desc:
                return "dead", None
            return "failed", None
        except Exception:
            time.sleep(1)
            continue
    return "failed", None

def _send_media_one(user_id, kind, file_id, caption, markup):
    """Sends one photo/video broadcast with its caption. Returns (status, message_id)."""
    for attempt in range(3):
        try:
            _throttle()
            fn = bot.send_video if kind == 'video' else bot.send_photo
            try:
                sent = fn(user_id, file_id, caption=caption or None, reply_markup=markup, parse_mode="Markdown")
            except ApiTelegramException as e:
                if e.error_code == 400 and "parse" in str(e.description).lower():
                    # Formatting problem in the caption: send it as plain text instead
                    sent = fn(user_id, file_id, caption=caption or None, reply_markup=markup)
                else:
                    raise
            return "ok", sent.message_id
        except ApiTelegramException as e:
            code = e.error_code
            desc = str(e.description).lower()
            if code == 429:
                wait = 5
                try:
                    wait = int(e.result_json.get('parameters', {}).get('retry_after', 5))
                except Exception:
                    pass
                time.sleep(wait + 1)
                continue
            if code == 403:
                return "dead", None
            if code == 400 and "chat not found" in desc:
                return "dead", None
            return "failed", None
        except Exception:
            time.sleep(1)
            continue
    return "failed", None

def broadcast_to_all(message_text, extra_markup=None, status_msg_id=None, bid=None, sender=None, exclude_ids=None):
    """Sends to all users in parallel. Removes blocked/deleted users from the list.
    If bid is given, remembers every sent message so it can be unsent later.
    sender: optional custom send function (user_id, text, markup) -> (status, message_id).
    exclude_ids: user IDs to skip.
    Returns (delivered, failed, removed)."""
    user_ids = [u['user_id'] for u in all_users_col.find({}, {"user_id": 1})]
    if exclude_ids:
        skip = set(exclude_ids)
        user_ids = [u for u in user_ids if u not in skip]
    total = len(user_ids)
    delivered = 0
    failed = 0
    dead_ids = []
    sent_docs = []
    done = 0
    last_update = time.time()
    now = datetime.now()
    send_fn = sender or _send_one

    if total == 0:
        return 0, 0, 0

    with ThreadPoolExecutor(max_workers=BROADCAST_WORKERS) as executor:
        futures = {executor.submit(send_fn, uid, message_text, extra_markup): uid for uid in user_ids}
        for future in as_completed(futures):
            uid = futures[future]
            try:
                result, mid = future.result()
            except Exception:
                result, mid = "failed", None
            if result == "ok":
                delivered += 1
                if bid and mid:
                    sent_docs.append({"bid": bid, "chat_id": uid, "message_id": mid, "created_at": now})
            elif result == "dead":
                dead_ids.append(uid)
            else:
                failed += 1
            done += 1
            if status_msg_id and (time.time() - last_update) >= 4:
                last_update = time.time()
                try:
                    bot.edit_message_text(f"⏳ Sending... {done}/{total}", ADMIN_ID, status_msg_id)
                except Exception:
                    pass

    if sent_docs:
        try:
            for i in range(0, len(sent_docs), 1000):
                broadcast_msgs_col.insert_many(sent_docs[i:i + 1000])
        except Exception as e:
            print(f"[Broadcast] Could not save sent messages: {e}")

    removed = 0
    if dead_ids:
        try:
            result = all_users_col.delete_many({"user_id": {"$in": dead_ids}})
            removed = result.deleted_count
        except Exception as e:
            print(f"[Broadcast] Could not remove dead users: {e}")
    return delivered, failed, removed

def run_broadcast_job(text, markup, status_msg_id, title, footer="", label="Broadcast", preview=None,
                      sender=None, exclude_ids=None):
    """Runs a broadcast in the background so the bot stays responsive."""
    def job():
        try:
            bid = str(int(time.time() * 1000))
            shown = (preview if preview is not None else text).replace("\n", " ").strip()
            broadcasts_col.insert_one({
                "_id": bid,
                "label": label,
                "preview": shown[:60],
                "created_at": datetime.now(),
                "delivered": 0,
                "deleted": False
            })
            delivered, failed, removed = broadcast_to_all(text, markup, status_msg_id, bid, sender, exclude_ids)
            broadcasts_col.update_one({"_id": bid}, {"$set": {"delivered": delivered}})
            report = (f"{title}\n\n"
                      f"📨 Delivered: *{delivered}*\n"
                      f"🗑 Removed (blocked/deleted): *{removed}*\n"
                      f"⚠️ Failed (temporary): *{failed}*")
            if footer:
                report += f"\n\n{footer}"
            if delivered:
                report += f"\n\n↩️ Sent by mistake? Use /unsend within {UNSEND_WINDOW_HOURS} hours."
            bot.send_message(ADMIN_ID, report, parse_mode="Markdown")
        except Exception as e:
            print(f"[Broadcast] Job error: {e}")
            try:
                bot.send_message(ADMIN_ID, f"❌ Broadcast error: {e}")
            except Exception:
                pass
    Thread(target=job, daemon=True).start()

# --- UNSEND BROADCAST ---

def _delete_one(chat_id, message_id):
    """Deletes one message. Returns 'deleted', 'gone' (already deleted / user left) or 'failed'."""
    for attempt in range(3):
        try:
            _throttle()
            bot.delete_message(chat_id, message_id)
            return "deleted"
        except ApiTelegramException as e:
            code = e.error_code
            desc = str(e.description).lower()
            if code == 429:
                wait = 5
                try:
                    wait = int(e.result_json.get('parameters', {}).get('retry_after', 5))
                except Exception:
                    pass
                time.sleep(wait + 1)
                continue
            if code == 403:
                return "gone"
            if code == 400 and ("not found" in desc or "can't be deleted" in desc or "message to delete" in desc):
                return "gone"
            return "failed"
        except Exception:
            time.sleep(1)
            continue
    return "failed"

def run_unsend_job(bid, status_msg_id):
    def job():
        try:
            docs = list(broadcast_msgs_col.find({"bid": bid}, {"chat_id": 1, "message_id": 1}))
            total = len(docs)
            deleted = 0
            gone = 0
            failed = 0
            done = 0
            last_update = time.time()
            if total == 0:
                bot.send_message(ADMIN_ID, "⚠️ No saved messages were found for that broadcast.")
                return
            with ThreadPoolExecutor(max_workers=BROADCAST_WORKERS) as executor:
                futures = [executor.submit(_delete_one, d['chat_id'], d['message_id']) for d in docs]
                for future in as_completed(futures):
                    try:
                        result = future.result()
                    except Exception:
                        result = "failed"
                    if result == "deleted":
                        deleted += 1
                    elif result == "gone":
                        gone += 1
                    else:
                        failed += 1
                    done += 1
                    if status_msg_id and (time.time() - last_update) >= 4:
                        last_update = time.time()
                        try:
                            bot.edit_message_text(f"⏳ Deleting... {done}/{total}", ADMIN_ID, status_msg_id)
                        except Exception:
                            pass
            broadcasts_col.update_one({"_id": bid}, {"$set": {"deleted": True}})
            broadcast_msgs_col.delete_many({"bid": bid})
            bot.send_message(ADMIN_ID,
                f"✅ *Unsend Complete!*\n\n"
                f"🗑 Deleted: *{deleted}*\n"
                f"👻 Already gone / user left: *{gone}*\n"
                f"⚠️ Failed: *{failed}*",
                parse_mode="Markdown")
        except Exception as e:
            print(f"[Unsend] Job error: {e}")
            try:
                bot.send_message(ADMIN_ID, f"❌ Unsend error: {e}")
            except Exception:
                pass
    Thread(target=job, daemon=True).start()

@bot.message_handler(commands=['unsend'], func=is_admin)
def unsend_start(message):
    cutoff = datetime.now() - timedelta(hours=UNSEND_WINDOW_HOURS)
    items = list(broadcasts_col.find(
        {"created_at": {"$gte": cutoff}, "deleted": {"$ne": True}, "delivered": {"$gt": 0}}
    ).sort("created_at", -1).limit(8))
    if not items:
        bot.send_message(ADMIN_ID,
            f"❌ No broadcasts found from the last {UNSEND_WINDOW_HOURS} hours that can be unsent.\n\n"
            f"_Broadcasts sent before this feature was added can't be unsent._",
            parse_mode="Markdown")
        return
    markup = InlineKeyboardMarkup()
    for b in items:
        label = f"{ist_str(b['created_at'])[:-4]} • {b.get('label', 'Broadcast')} • {b['preview'][:22]}"
        markup.add(InlineKeyboardButton(label[:60], callback_data=f"unsend_{b['_id']}"))
    bot.send_message(ADMIN_ID,
        "↩️ *Unsend a Broadcast*\n\nWhich message do you want to delete from users' chats?\n"
        f"_(Only the last {UNSEND_WINDOW_HOURS} hours can be unsent.)_",
        reply_markup=markup, parse_mode="Markdown")

@bot.callback_query_handler(func=lambda call: call.data.startswith('unsend_'))
def unsend_confirm(call):
    bid = call.data.split('_', 1)[1]
    bot.answer_callback_query(call.id)
    b = broadcasts_col.find_one({"_id": bid})
    if not b or b.get("deleted"):
        bot.send_message(ADMIN_ID, "❌ That broadcast is no longer available.")
        return
    markup = InlineKeyboardMarkup()
    markup.add(InlineKeyboardButton("✅ Yes, Delete It", callback_data=f"unsendyes_{bid}"))
    markup.add(InlineKeyboardButton("❌ Cancel", callback_data="unsendno"))
    bot.send_message(ADMIN_ID,
        f"⚠️ Delete this message from all users' chats?\n\n"
        f"📝 {b['preview']}\n"
        f"📨 Delivered to: {b.get('delivered', 0)} users\n\n"
        f"This cannot be undone.",
        reply_markup=markup)

@bot.callback_query_handler(func=lambda call: call.data.startswith('unsendyes_'))
def unsend_final(call):
    bid = call.data.split('_', 1)[1]
    bot.answer_callback_query(call.id)
    b = broadcasts_col.find_one({"_id": bid})
    if not b or b.get("deleted"):
        bot.send_message(ADMIN_ID, "❌ That broadcast is no longer available.")
        return
    try:
        bot.edit_message_text("⏳ Deleting the broadcast from all chats...",
                              call.message.chat.id, call.message.message_id)
    except Exception:
        pass
    run_unsend_job(bid, call.message.message_id)

@bot.callback_query_handler(func=lambda call: call.data == "unsendno")
def unsend_cancel(call):
    bot.answer_callback_query(call.id)
    try:
        bot.edit_message_text("❌ Cancelled. Nothing was deleted.",
                              call.message.chat.id, call.message.message_id)
    except Exception:
        pass

# --- CHANNEL LIST ---

def show_channel_list(chat_id):
    cursor = channels_col.find({"admin_id": ADMIN_ID})
    channels = list(cursor)
    if not channels:
        bot.send_message(chat_id, "❌ No channels are available right now. Please contact the admin.")
        return
    markup = InlineKeyboardMarkup()
    for ch in channels:
        markup.add(InlineKeyboardButton(f"📢 {ch['name']}", callback_data=f"viewchannel_{ch['channel_id']}"))
    markup.add(InlineKeyboardButton("📋 My Subscriptions", callback_data="mysubs"))
    bot.send_message(chat_id,
        "👋 *Welcome!*\n\nPlease select a channel below to view its plans:",
        reply_markup=markup, parse_mode="Markdown")

@bot.callback_query_handler(func=lambda call: call.data.startswith('viewchannel_'))
def view_channel(call):
    ch_id = int(call.data.split('_')[1])
    ch_data = channels_col.find_one({"channel_id": ch_id})
    bot.answer_callback_query(call.id)
    if not ch_data:
        bot.send_message(call.message.chat.id, "❌ Channel not found.")
        return
    show_plan_menu(call.message.chat.id, ch_id, ch_data)

@bot.callback_query_handler(func=lambda call: call.data == "channellist_back")
def channel_list_back(call):
    bot.answer_callback_query(call.id)
    show_channel_list(call.message.chat.id)

def show_plan_menu(chat_id, ch_id, ch_data):
    coupon = get_user_coupon(chat_id)
    markup = InlineKeyboardMarkup()
    for p_time, p_price in ch_data['plans'].items():
        label = duration_label(p_time)
        if coupon:
            btn = f"💳 {label} - ₹{p_price} ➜ ₹{apply_coupon(p_price, coupon)}"
        else:
            btn = f"💳 {label} - ₹{p_price}"
        markup.add(InlineKeyboardButton(btn, callback_data=f"select_{ch_id}_{p_time}"))
    if coupon:
        markup.add(InlineKeyboardButton(f"❌ Remove coupon {coupon['code']}", callback_data=f"couponremove_{ch_id}"))
    else:
        markup.add(InlineKeyboardButton("🎟 Have a Coupon Code?", callback_data=f"coupon_{ch_id}"))
    markup.add(InlineKeyboardButton("🎁 FREE SUBSCRIPTION", callback_data=f"referral_{ch_id}"))
    markup.add(InlineKeyboardButton("💰 Show My Coin Balance", callback_data=f"coinbalance_{ch_id}"))
    markup.add(InlineKeyboardButton("🎟 Redeem My Coins", callback_data=f"redeem_{ch_id}"))
    markup.add(InlineKeyboardButton("🔙 All Channels", callback_data="channellist_back"))
    markup.add(InlineKeyboardButton("📞 Contact Admin", url=f"https://t.me/{CONTACT_USERNAME}"))
    desc = ch_data.get("description", "")
    welcome_text = f"Welcome!\n\nYou are joining: *{ch_data['name']}*"
    if desc:
        welcome_text += f"\n\n📋 *About this channel:*\n{desc}"
    if coupon:
        welcome_text += f"\n\n🎟 Coupon applied: {coupon['code']} ({coupon_discount_text(coupon)})"
    welcome_text += "\n\nPlease select a subscription plan below:"
    bot.send_message(chat_id, welcome_text, reply_markup=markup, parse_mode="Markdown")

# --- MY SUBSCRIPTIONS ---

def show_my_subs(chat_id, user_id):
    now = datetime.now()
    subs = list(users_col.find({"user_id": user_id, "expiry": {"$gt": now.timestamp()}}))
    if not subs:
        bot.send_message(chat_id,
            "📋 You don't have any active subscriptions right now.\n\nUse /start to see the channels.")
        return
    lines = []
    markup = InlineKeyboardMarkup()
    for s in subs:
        exp = datetime.fromtimestamp(s['expiry'])
        left = max(1, int((exp - now).total_seconds() // 60))
        name = channel_name(s['channel_id'])
        lines.append(f"• {name}\n   ⏳ {duration_label(left)} left (until {ist_str(exp)})")
        markup.add(InlineKeyboardButton(f"🔄 Renew {name}"[:60], callback_data=f"viewchannel_{s['channel_id']}"))
    bot.send_message(chat_id,
        "📋 Your Subscriptions\n\n" + "\n\n".join(lines) +
        "\n\nRenewing adds time on top of what you have left.",
        reply_markup=markup)

@bot.message_handler(commands=['mysubs'])
def mysubs_cmd(message):
    show_my_subs(message.chat.id, message.from_user.id)

@bot.callback_query_handler(func=lambda call: call.data == "mysubs")
def mysubs_cb(call):
    bot.answer_callback_query(call.id)
    show_my_subs(call.message.chat.id, call.from_user.id)

# --- GMAIL IMAP ---

def extract_amount_from_text(text):
    """Returns the amount found in the text as a Decimal (keeps the paise), or None."""
    patterns = [
        r'(?:rs\.?|inr|₹)\s*(\d[\d,]*(?:\.\d{1,2})?)',
        r'(\d[\d,]*(?:\.\d{1,2})?)\s*(?:rs\.?|inr|₹)',
        r'amount.*?(\d[\d,]*(?:\.\d{1,2})?)',
        r'paid.*?(\d[\d,]*(?:\.\d{1,2})?)',
        r'debited.*?(\d[\d,]*(?:\.\d{1,2})?)',
        r'received.*?(\d[\d,]*(?:\.\d{1,2})?)',
        r'credited.*?(\d[\d,]*(?:\.\d{1,2})?)',
    ]
    text_lower = text.lower()
    for pattern in patterns:
        match = re.search(pattern, text_lower)
        if match:
            try:
                return Decimal(match.group(1).replace(',', ''))
            except Exception:
                continue
    return None

def check_gmail_payments():
    if not pending_payments:
        return
    print(f"[Gmail Check] Started. Pending payments: {[fmt_amount(k) for k in pending_payments.keys()]}")
    mail = None
    try:
        mail = imaplib.IMAP4_SSL('imap.gmail.com')
        mail.login(GMAIL_ADDRESS, GMAIL_APP_PASSWORD)
        mail.select('inbox')
        # Gmail UIDs are permanent: deleting emails never changes them
        uids = set()
        for term in ['payment', 'debited', 'credited', 'UPI', 'received', 'paid']:
            typ, data = mail.uid('search', None, f'(UNSEEN SUBJECT "{term}")')
            if typ == 'OK' and data and data[0]:
                uids.update(data[0].split())
        print(f"[Gmail Check] Found {len(uids)} unseen matching emails")
        for uid in uids:
            uid_str = uid.decode() if isinstance(uid, bytes) else str(uid)
            typ, msg_data = mail.uid('fetch', uid_str, '(BODY.PEEK[])')
            if typ != 'OK' or not msg_data or not isinstance(msg_data[0], tuple):
                continue
            msg = email.message_from_bytes(msg_data[0][1])
            key = email_key(msg, uid_str)
            if is_email_processed(key):
                print("[Gmail Check] Email already used for an earlier payment, skipping")
                try:
                    mail.uid('store', uid_str, '+FLAGS', '\\Seen')
                except Exception:
                    pass
                continue
            subject = decode_subject(msg)
            body = ""
            if msg.is_multipart():
                for part in msg.walk():
                    if part.get_content_type() == 'text/plain':
                        try:
                            body = part.get_payload(decode=True).decode('utf-8', errors='ignore')
                            break
                        except Exception:
                            pass
            else:
                try:
                    body = msg.get_payload(decode=True).decode('utf-8', errors='ignore')
                except Exception:
                    pass
            amount = extract_amount_from_text(subject + " " + body)
            print(f"[Gmail Check] Email subject: '{subject}' -> extracted amount: {amount}")
            if amount is None:
                print("[Gmail Check] Could not extract amount, skipping this email")
                continue
            amount_key = to_paise(amount)
            entry_peek = pending_payments.get(amount_key)
            if entry_peek:
                # SECURITY CHECK: the email must have arrived AFTER the user picked the plan.
                email_dt = get_email_datetime(msg)
                pending_created = entry_peek.get('created_at', entry_peek['timestamp'])
                if email_dt is not None and email_dt < (pending_created - timedelta(minutes=5)):
                    print(f"[Gmail Check] Email for ₹{fmt_amount(amount_key)} is OLDER than the pending payment "
                          f"(email: {email_dt}, pending created: {pending_created}). Skipping.")
                    continue
                entry = pending_payments.pop(amount_key, None)
                if entry is None:
                    continue
                print(f"[Gmail Check] MATCH FOUND for ₹{fmt_amount(amount_key)}, auto-approving")
                mark_email_processed(key)
                try:
                    mail.uid('store', uid_str, '+FLAGS', '\\Seen')
                except Exception as e:
                    print(f"[Gmail Check] Could not mark as seen: {e}")
                if entry.get('kind') == 'item':
                    auto_approve_item(entry, amount_key)
                else:
                    auto_approve(
                        entry['user_id'], entry['ch_id'], int(entry['mins']),
                        entry.get('photo_file_id'), entry.get('user_name', 'Unknown'), entry['price'],
                        entry.get('admin_msg_id'), amount_key, entry.get('coupon')
                    )
            else:
                print(f"[Gmail Check] Amount ₹{fmt_amount(amount_key)} extracted but no matching pending payment")
        print("[Gmail Check] Finished successfully")
    except Exception as e:
        print(f"Gmail IMAP error: {e}")
    finally:
        if mail is not None:
            try:
                mail.logout()
            except Exception:
                pass

# --- GIVING ACCESS (RENEWALS ADD TIME, EARLY-RETURN BONUS) ---

def record_payment(u_id, user_name, ch_id, mins, price, amount_paise=None, coupon=None):
    today = datetime.now().strftime("%Y-%m-%d")
    doc = {
        "user_id": u_id,
        "user_name": user_name,
        "channel_id": ch_id,
        "mins": mins,
        "price": int(price),
        "date": today,
        "timestamp": datetime.now()
    }
    if amount_paise is not None:
        doc["amount_paise"] = int(amount_paise)
    if coupon:
        doc["coupon"] = coupon
    payments_col.insert_one(doc)

def grant_access(u_id, ch_id, mins, allow_bonus=True):
    """Gives or extends access.
    - Active subscription: the new time is ADDED to what is left.
    - Expired within BONUS_WINDOW_HOURS: bonus time is added (if allowed).
    Raises if the invite link can't be created (nothing is changed in that case)."""
    mins = int(mins)
    now = datetime.now()
    existing = users_col.find_one({"user_id": u_id, "channel_id": ch_id})
    start = now
    extended = False
    bonus_mins = 0
    if existing and existing.get('expiry', 0) > now.timestamp():
        start = datetime.fromtimestamp(existing['expiry'])
        extended = True
    elif allow_bonus:
        pct = get_bonus_percent()
        if pct > 0:
            rec = expired_col.find_one({"user_id": u_id, "channel_id": ch_id})
            if rec and (now - rec['expired_at']) <= timedelta(hours=BONUS_WINDOW_HOURS):
                bonus_mins = max(1, int(mins * pct / 100))
    total = mins + bonus_mins
    new_expiry = start + timedelta(minutes=total)
    link = bot.create_chat_invite_link(ch_id, member_limit=1, expire_date=int(new_expiry.timestamp()))
    remaining_min = (new_expiry - now).total_seconds() / 60
    users_col.update_one(
        {"user_id": u_id, "channel_id": ch_id},
        {"$set": {
            "expiry": new_expiry.timestamp(),
            "reminded": remaining_min <= EXPIRY_REMINDER_MINUTES,
            "kick_attempts": 0
        }},
        upsert=True
    )
    expired_col.delete_many({"user_id": u_id, "channel_id": ch_id})
    return {
        "link": link.invite_link,
        "new_expiry": new_expiry,
        "bonus_mins": bonus_mins,
        "extended": extended,
        "total_mins": total
    }

def access_message(title, mins, res, prefix=""):
    until = ist_str(res['new_expiry'])
    if res['extended']:
        return (f"🔄 Subscription Extended!\n\n"
                f"{prefix}"
                f"Added: {duration_label(mins)}\n"
                f"New expiry: {until}\n\n"
                f"You're already in the channel. If you ever left, use this link to re-join:\n{res['link']}")
    bonus_line = f"🎁 Bonus: +{duration_label(res['bonus_mins'])} free for coming back early!\n" if res['bonus_mins'] else ""
    return (f"{title}\n\n"
            f"{prefix}"
            f"Subscription: {duration_label(mins)}\n"
            f"{bonus_line}"
            f"Valid until: {until}\n\n"
            f"Join Link: {res['link']}\n\n"
            f"⚠️ This link stops working when your subscription ends.")

def purchase_notes(res, coupon):
    notes = ""
    if coupon:
        notes += f"Coupon: {coupon}\n"
    if res['extended']:
        notes += "🔄 Extended an active subscription\n"
    if res['bonus_mins']:
        notes += f"🎁 Early-return bonus: +{duration_label(res['bonus_mins'])}\n"
    return notes

def complete_purchase(u_id, ch_id, mins, user_name, price, amount_paise, coupon, title):
    """Shared by auto and manual approval: gives access, records the sale, counts the coupon, messages the buyer."""
    res = grant_access(u_id, ch_id, mins, allow_bonus=True)
    record_payment(u_id, user_name, ch_id, mins, price, amount_paise, coupon)
    if coupon:
        try:
            coupons_col.update_one({"code": coupon}, {"$inc": {"used": 1}, "$addToSet": {"used_by": u_id}})
        except Exception as e:
            print(f"[Coupon] Could not count usage: {e}")
        if user_coupons.get(u_id) == coupon:
            user_coupons.pop(u_id, None)
    bot.send_message(u_id, access_message(title, mins, res))
    return res

def auto_approve(u_id, ch_id, mins, photo_file_id, user_name, price, admin_msg_id=None, amount_paise=None, coupon=None):
    try:
        res = complete_purchase(u_id, ch_id, int(mins), user_name, price, amount_paise, coupon,
                                "🥳 Payment Verified & Approved!")
        paid_text = f"₹{price}" if amount_paise is None else f"₹{price} (paid ₹{fmt_amount(amount_paise)})"
        caption = (f"✅ Auto Verified by Bot\n\n"
                   f"User: {user_name} ({u_id})\n"
                   f"Plan: {duration_label(mins)}\n"
                   f"Amount: {paid_text}\n"
                   f"{purchase_notes(res, coupon)}\n"
                   f"No action needed — invite link already sent.")
        updated = False
        if admin_msg_id:
            try:
                bot.edit_message_caption(caption, chat_id=ADMIN_ID, message_id=admin_msg_id)
                updated = True
            except Exception as e:
                print(f"[Auto Approve] Could not edit admin message: {e}")
        if not updated:
            if photo_file_id:
                bot.send_photo(ADMIN_ID, photo_file_id, caption=caption)
            else:
                bot.send_message(ADMIN_ID, caption)
    except Exception as e:
        bot.send_message(ADMIN_ID, f"❌ Auto approval error for user {u_id}: {e}\n\nUse the Approve button on their proof to approve manually.")

# --- EMAIL STATS (READ ONLY) ---

@bot.message_handler(commands=['emailstats'], func=is_admin)
def email_stats(message):
    bot.send_message(ADMIN_ID, "🔍 Checking inbox... please wait.")
    mail = None
    try:
        mail = imaplib.IMAP4_SSL('imap.gmail.com')
        mail.login(GMAIL_ADDRESS, GMAIL_APP_PASSWORD)
        mail.select('inbox')

        typ, total_data = mail.uid('search', None, 'ALL')
        total_count = len(total_data[0].split()) if typ == 'OK' and total_data and total_data[0] else 0

        typ, unseen_data = mail.uid('search', None, 'UNSEEN')
        unseen_count = len(unseen_data[0].split()) if typ == 'OK' and unseen_data and unseen_data[0] else 0

        term_counts = {}
        matching_uids = set()
        for term in ['payment', 'debited', 'credited', 'UPI', 'received', 'paid']:
            typ, data = mail.uid('search', None, f'(UNSEEN SUBJECT "{term}")')
            ids = data[0].split() if typ == 'OK' and data and data[0] else []
            term_counts[term] = len(ids)
            matching_uids.update(ids)

        matched_unread_count = len(matching_uids)

        pending_processed_count = 0
        for uid in matching_uids:
            uid_str = uid.decode() if isinstance(uid, bytes) else str(uid)
            if not is_email_processed(fetch_message_key(mail, uid_str)):
                pending_processed_count += 1

        total_processed_ever = processed_emails_col.count_documents({})

        term_lines = "\n".join([f"→ '{term}': {count}" for term, count in term_counts.items()])

        bot.send_message(ADMIN_ID,
            f"📧 *Email Inbox Stats*\n\n"
            f"━━━━━━━━━━━━━━━\n"
            f"📥 *Inbox Overview*\n"
            f"→ Total Emails: *{total_count}*\n"
            f"→ Unread Emails: *{unseen_count}*\n\n"
            f"━━━━━━━━━━━━━━━\n"
            f"🔎 *Unread Matching Payment Keywords*\n"
            f"{term_lines}\n"
            f"→ Unique Total: *{matched_unread_count}*\n\n"
            f"━━━━━━━━━━━━━━━\n"
            f"⏳ *Not Yet Used by Bot*\n"
            f"→ Awaiting a match: *{pending_processed_count}*\n\n"
            f"━━━━━━━━━━━━━━━\n"
            f"✅ *Bot History*\n"
            f"→ Emails Used to Approve (last {EMAIL_RECORD_DAYS} days): *{total_processed_ever}*\n\n"
            f"_This command is read-only — nothing was changed or marked as read._",
            parse_mode="Markdown")
    except Exception as e:
        bot.send_message(ADMIN_ID, f"❌ Error checking email stats: {e}")
    finally:
        if mail is not None:
            try:
                mail.logout()
            except Exception:
                pass

# --- DATABASE STORAGE (READ ONLY) ---

@bot.message_handler(commands=['storage'], func=is_admin)
def storage_cmd(message):
    try:
        stats = db.command("dbstats")
        total = stats.get('storageSize', 0) + stats.get('indexSize', 0)
        rows = []
        for name in db.list_collection_names():
            try:
                cs = db.command("collstats", name)
                size = cs.get('storageSize', 0) + cs.get('totalIndexSize', 0)
                count = cs.get('count', 0)
            except Exception:
                size, count = 0, db[name].estimated_document_count()
            rows.append((size, name, count))
        rows.sort(reverse=True)
        lines = [f"• {name}: {fmt_bytes(size)} ({count} records)" for size, name, count in rows]
        bot.send_message(ADMIN_ID,
            f"🗄 Database Storage\n\n"
            f"Total used: {fmt_bytes(total)}\n\n"
            + "\n".join(lines) +
            "\n\nℹ️ Item previews and files are NOT stored here — only tiny reference IDs. "
            "The photos, videos and files live on Telegram's servers.")
    except Exception as e:
        bot.send_message(ADMIN_ID, f"❌ Could not read storage info: {e}")

# =====================================================================
# --- SHOP ITEMS (PREVIEW + LINK OR FILE DELIVERED AFTER PAYMENT) ---
# =====================================================================

def item_is_live(item):
    if not item or item.get('deleted'):
        return False
    exp = item.get('expires_at')
    return not exp or datetime.now() < exp

def time_left_text(exp):
    mins = max(1, int((exp - datetime.now()).total_seconds() // 60))
    return duration_label(mins)

def item_share_link(item_id):
    return f"https://t.me/{bot.get_me().username}?start=item_{item_id}"

def show_item(chat_id, item_id):
    """The buyer's page for one item: preview + price + Buy button."""
    item = items_col.find_one({"_id": item_id})
    if not item or item.get('deleted'):
        bot.send_message(chat_id, "❌ This item is not available any more.",
                         reply_markup=InlineKeyboardMarkup().add(
                             InlineKeyboardButton("📢 See Channels", callback_data="channellist_back")))
        return
    if item.get('expires_at') and datetime.now() >= item['expires_at']:
        bot.send_message(chat_id,
            "⌛ This offer has ended.\n\nContact the admin if you'd like to ask about it.",
            reply_markup=InlineKeyboardMarkup().add(
                InlineKeyboardButton("📞 Contact Admin", url=f"https://t.me/{CONTACT_USERNAME}")))
        return
    owned = payments_col.find_one({"user_id": chat_id, "item_id": item_id})
    markup = InlineKeyboardMarkup()
    if owned:
        again = "📎 Get My File Again" if item.get('dtype') == 'file' else "🔗 Get My Link Again"
        markup.add(InlineKeyboardButton(again, callback_data=f"iget_{item_id}"))
    else:
        markup.add(InlineKeyboardButton(f"💳 Buy Now - ₹{item['price']}", callback_data=f"iselect_{item_id}"))
    markup.add(InlineKeyboardButton("📢 See Channels", callback_data="channellist_back"))
    markup.add(InlineKeyboardButton("📞 Contact Admin", url=f"https://t.me/{CONTACT_USERNAME}"))
    caption = f"🛍 {item['title'][:700]}\n\n💰 Price: ₹{item['price']}"
    if item.get('expires_at'):
        caption += f"\n⏳ Offer ends: {ist_str(item['expires_at'])} ({time_left_text(item['expires_at'])} left)"
    if owned:
        caption += "\n\n✅ You already own this item."
    try:
        if item.get('ptype') == 'video':
            bot.send_video(chat_id, item['preview_id'], caption=caption, reply_markup=markup)
        else:
            bot.send_photo(chat_id, item['preview_id'], caption=caption, reply_markup=markup)
    except Exception as e:
        print(f"[Item] Could not send preview for {item_id}: {e}")
        bot.send_message(chat_id, caption, reply_markup=markup)

def deliver_item(u_id, item, user_name, price, amount_paise):
    """Sends the link or file first; only records the sale if it really went through."""
    title = item['title'][:300]
    if item.get('dtype') == 'file':
        caption = (f"🥳 Payment Verified & Approved!\n\n"
                   f"🛍 {title}\n\n"
                   f"🔒 This file is for you only — please don't share it.\n"
                   f"You can get it again any time from the item page.")
        send_item_file(u_id, item, caption)
    else:
        text = (f"🥳 Payment Verified & Approved!\n\n"
                f"🛍 {title}\n\n"
                f"Here is your link:\n{item['link']}\n\n"
                f"🔒 This link is for you only — please don't share it.\n"
                f"You can get it again any time from the item page.")
        send_link_message(u_id, text, protect=item_protect(item))
    payments_col.insert_one({
        "user_id": u_id,
        "user_name": user_name,
        "channel_id": 0,
        "mins": 0,
        "kind": "item",
        "item_id": item['_id'],
        "price": int(price),
        "amount_paise": int(amount_paise) if amount_paise is not None else None,
        "date": datetime.now().strftime("%Y-%m-%d"),
        "timestamp": datetime.now()
    })
    items_col.update_one({"_id": item['_id']}, {"$inc": {"sold": 1}})

def auto_approve_item(entry, amount_key):
    u_id = entry['user_id']
    try:
        item = items_col.find_one({"_id": entry['item_id']})
        if not item:
            raise Exception("item not found")
        deliver_item(u_id, item, entry.get('user_name', 'Unknown'), entry['price'], amount_key)
        caption = (f"✅ Auto Verified by Bot (Item)\n\n"
                   f"User: {entry.get('user_name', 'Unknown')} ({u_id})\n"
                   f"Item: {item['title'][:100]}\n"
                   f"Amount: ₹{entry['price']} (paid ₹{fmt_amount(amount_key)})\n\n"
                   f"No action needed — {'file' if item.get('dtype') == 'file' else 'link'} already sent.")
        updated = False
        if entry.get('admin_msg_id'):
            try:
                bot.edit_message_caption(caption, chat_id=ADMIN_ID, message_id=entry['admin_msg_id'])
                updated = True
            except Exception as e:
                print(f"[Auto Approve Item] Could not edit admin message: {e}")
        if not updated:
            if entry.get('photo_file_id'):
                bot.send_photo(ADMIN_ID, entry['photo_file_id'], caption=caption)
            else:
                bot.send_message(ADMIN_ID, caption)
    except Exception as e:
        bot.send_message(ADMIN_ID, f"❌ Auto delivery error for user {u_id}: {e}\n\nUse the Approve button on their proof to deliver manually.")

# --- ADD ITEM (ADMIN) ---

@bot.message_handler(commands=['additem'], func=is_admin)
def additem_start(message):
    msg = bot.send_message(ADMIN_ID,
        "🛍 Add Item for Sale\n\nStep 1/5: Send the PREVIEW — a photo or a short video that buyers see before paying.\n\nSend /cancel to stop.")
    bot.register_next_step_handler(msg, item_step_preview)

def item_step_preview(message):
    text = _text_or_none(message)
    if text and text.startswith('/'):
        bot.send_message(ADMIN_ID, "❌ Cancelled.")
        return
    if message.photo:
        ptype, fid = 'photo', message.photo[-1].file_id
    elif message.video:
        ptype, fid = 'video', message.video.file_id
    else:
        msg = bot.send_message(ADMIN_ID, "❌ Please send a photo or a video as the preview (or /cancel).")
        bot.register_next_step_handler(msg, item_step_preview)
        return
    msg = bot.send_message(ADMIN_ID,
        "Step 2/5: Send the TITLE / description shown under the preview.\n\nExample: Exclusive Video Pack — 20 clips")
    bot.register_next_step_handler(msg, item_step_title, ptype, fid)

def item_step_title(message, ptype, fid):
    text = _text_or_none(message)
    if text and text.startswith('/'):
        bot.send_message(ADMIN_ID, "❌ Cancelled.")
        return
    if not text:
        msg = bot.send_message(ADMIN_ID, "❌ Please send the title as text (or /cancel).")
        bot.register_next_step_handler(msg, item_step_title, ptype, fid)
        return
    msg = bot.send_message(ADMIN_ID, "Step 3/5: Send the PRICE in rupees (numbers only, e.g. 49):")
    bot.register_next_step_handler(msg, item_step_price, ptype, fid, text[:700])

def item_step_price(message, ptype, fid, title):
    text = _text_or_none(message)
    if text and text.startswith('/'):
        bot.send_message(ADMIN_ID, "❌ Cancelled.")
        return
    if not text or not text.isdigit() or int(text) < 1:
        msg = bot.send_message(ADMIN_ID, "❌ Send a valid price (numbers only, e.g. 49), or /cancel:")
        bot.register_next_step_handler(msg, item_step_price, ptype, fid, title)
        return
    msg = bot.send_message(ADMIN_ID,
        "Step 4/5: Send what buyers get after paying:\n\n"
        "🔗 a LINK (starts with http:// or https://)\n"
        "📎 or upload a FILE (zip, document, video or audio)\n\n"
        "You can switch between link and file later from /items.")
    bot.register_next_step_handler(msg, item_step_delivery, ptype, fid, title, int(text))

def item_step_delivery(message, ptype, fid, title, price):
    text = _text_or_none(message)
    if text and text.startswith('/'):
        bot.send_message(ADMIN_ID, "❌ Cancelled.")
        return
    delivery = parse_delivery(message)
    if delivery is None:
        msg = bot.send_message(ADMIN_ID,
            "❌ I couldn't read that. Send a link (http:// or https://) or upload a file "
            "(zip/document, video or audio). Photos aren't accepted here — send the picture as a File "
            "(document) to keep full quality. Try again, or /cancel:")
        bot.register_next_step_handler(msg, item_step_delivery, ptype, fid, title, price)
        return
    msg = bot.send_message(ADMIN_ID,
        "Step 5/5: How long should this item be on sale?\n\nExamples: 12h, 3d, 7d\nSend 0 for no time limit.")
    bot.register_next_step_handler(msg, item_step_expiry, ptype, fid, title, price, delivery)

def item_step_expiry(message, ptype, fid, title, price, delivery):
    text = _text_or_none(message)
    if text and text.startswith('/'):
        bot.send_message(ADMIN_ID, "❌ Cancelled.")
        return
    ok, expires_at = parse_expiry_input(text)
    if not ok:
        msg = bot.send_message(ADMIN_ID, "❌ Use a unit, like 12h or 3d (or 0 for no limit). Try again, or /cancel:")
        bot.register_next_step_handler(msg, item_step_expiry, ptype, fid, title, price, delivery)
        return
    item_id = uuid.uuid4().hex[:8]
    doc = {
        "_id": item_id, "title": title, "price": price,
        "ptype": ptype, "preview_id": fid, "expires_at": expires_at,
        "created_at": datetime.now(), "sold": 0, "deleted": False
    }
    doc.update(delivery)
    try:
        items_col.insert_one(doc)
    except Exception as e:
        bot.send_message(ADMIN_ID, f"❌ Could not save the item: {e}")
        return
    share = item_share_link(item_id)
    exp_text = ist_str(expires_at) if expires_at else "No time limit"
    bot.send_message(ADMIN_ID,
        f"✅ Item created!\n\n"
        f"Title: {title}\n"
        f"Price: ₹{price}\n"
        f"Delivery: {delivery_text(doc)}\n"
        f"Sale ends: {exp_text}\n\n"
        f"🔗 Share this link — buyers land straight on the preview with a Buy button (tap to copy):")
    bot.send_message(ADMIN_ID, f"`{share}`", parse_mode="Markdown")
    bot.send_message(ADMIN_ID, "👇 This is exactly what buyers will see:")
    show_item(ADMIN_ID, item_id)
    markup = InlineKeyboardMarkup()
    markup.add(InlineKeyboardButton("📢 Broadcast to All Users", callback_data=f"itembc_{item_id}"))
    markup.add(InlineKeyboardButton("⏭ Not Now", callback_data="itembcno"))
    bot.send_message(ADMIN_ID, "Want to announce this item to all users now?", reply_markup=markup)

# --- MANAGE ITEMS (ADMIN) ---

def send_items_list():
    items = list(items_col.find({"deleted": {"$ne": True}}).sort("created_at", -1).limit(20))
    if not items:
        bot.send_message(ADMIN_ID, "No items yet. Use /additem to create one.")
        return
    markup = InlineKeyboardMarkup()
    for it in items:
        dot = "🟢" if item_is_live(it) else "⚫"
        icon = "📎" if it.get('dtype') == 'file' else "🔗"
        label = f"{dot} {icon} {it['title'][:22]} — ₹{it['price']} ({it.get('sold', 0)} sold)"
        markup.add(InlineKeyboardButton(label[:60], callback_data=f"itemview_{it['_id']}"))
    bot.send_message(ADMIN_ID,
        "🛍 Your Items\n\n🟢 on sale   ⚫ sale ended   🔗 link   📎 file\n\nTap an item to see its share link or edit it.",
        reply_markup=markup)

@bot.message_handler(commands=['items'], func=is_admin)
def items_cmd(message):
    send_items_list()

@bot.callback_query_handler(func=lambda call: call.data == "itemslist")
def items_list_cb(call):
    bot.answer_callback_query(call.id)
    if call.from_user.id != ADMIN_ID:
        return
    send_items_list()

def send_item_admin_view(item_id):
    item = items_col.find_one({"_id": item_id})
    if not item or item.get('deleted'):
        bot.send_message(ADMIN_ID, "❌ Item not found.")
        return
    status = "🟢 On sale" if item_is_live(item) else "⚫ Sale ended"
    exp = ist_str(item['expires_at']) if item.get('expires_at') else "No time limit"
    protected = item_protect(item)
    bot.send_message(ADMIN_ID,
        f"🛍 {item['title']}\n\n"
        f"Status: {status}\n"
        f"Price: ₹{item['price']}\n"
        f"Sale ends: {exp}\n"
        f"Sold: {item.get('sold', 0)}\n\n"
        f"Delivery: {delivery_text(item)}\n"
        f"Protection: {'🔒 ON (no forwarding/saving)' if protected else '🔓 OFF'}\n\n"
        f"🔗 Share link (tap to copy) is in the next message:")
    markup = InlineKeyboardMarkup()
    markup.add(InlineKeyboardButton("📢 Broadcast to Users", callback_data=f"itembc_{item_id}"))
    markup.add(InlineKeyboardButton("👁 Preview as Buyer", callback_data=f"itemprev_{item_id}"))
    markup.add(InlineKeyboardButton("🔄 Change Delivery (link / file)", callback_data=f"itemdeliv_{item_id}"))
    markup.add(InlineKeyboardButton("🔓 Turn Protection OFF" if protected else "🔒 Turn Protection ON",
                                    callback_data=f"itemprot_{item_id}"))
    markup.add(InlineKeyboardButton("✏️ Change Price", callback_data=f"itemprice_{item_id}"))
    markup.add(InlineKeyboardButton("⏰ Change / Restart Sale Time", callback_data=f"itemexp_{item_id}"))
    markup.add(InlineKeyboardButton("🗑 Delete Item", callback_data=f"itemdel_{item_id}"))
    markup.add(InlineKeyboardButton("🔙 All Items", callback_data="itemslist"))
    bot.send_message(ADMIN_ID, f"`{item_share_link(item_id)}`", parse_mode="Markdown", reply_markup=markup)

@bot.callback_query_handler(func=lambda call: call.data.startswith('itemview_'))
def item_view_cb(call):
    bot.answer_callback_query(call.id)
    if call.from_user.id != ADMIN_ID:
        return
    send_item_admin_view(call.data.split('_', 1)[1])

@bot.callback_query_handler(func=lambda call: call.data.startswith('itemprev_'))
def item_preview_cb(call):
    bot.answer_callback_query(call.id)
    if call.from_user.id != ADMIN_ID:
        return
    show_item(ADMIN_ID, call.data.split('_', 1)[1])

# --- CHANGE DELIVERY / PROTECTION (ADMIN) ---

@bot.callback_query_handler(func=lambda call: call.data.startswith('itemdeliv_'))
def item_delivery_prompt(call):
    bot.answer_callback_query(call.id)
    if call.from_user.id != ADMIN_ID:
        return
    item_id = call.data.split('_', 1)[1]
    item = items_col.find_one({"_id": item_id})
    if not item or item.get('deleted'):
        bot.send_message(ADMIN_ID, "❌ Item not found.")
        return
    msg = bot.send_message(ADMIN_ID,
        f"Current delivery: {delivery_text(item)}\n\n"
        f"Send the NEW delivery:\n"
        f"🔗 a LINK (http:// or https://)\n"
        f"📎 or upload a FILE (zip, document, video or audio)\n\n"
        f"Past buyers will get the new one when they tap \"Get it again\".\n\n/cancel to stop.")
    bot.register_next_step_handler(msg, item_save_delivery, item_id)

def item_save_delivery(message, item_id):
    text = _text_or_none(message)
    if text and text.startswith('/'):
        bot.send_message(ADMIN_ID, "❌ Cancelled.")
        return
    delivery = parse_delivery(message)
    if delivery is None:
        msg = bot.send_message(ADMIN_ID,
            "❌ I couldn't read that. Send a link (http:// or https://) or upload a file "
            "(zip/document, video or audio), or /cancel:")
        bot.register_next_step_handler(msg, item_save_delivery, item_id)
        return
    items_col.update_one({"_id": item_id}, {"$set": delivery})
    item = items_col.find_one({"_id": item_id})
    bot.send_message(ADMIN_ID, f"✅ Delivery updated.\n\n{delivery_text(item)}")
    send_item_admin_view(item_id)

@bot.callback_query_handler(func=lambda call: call.data.startswith('itemprot_'))
def item_toggle_protect(call):
    bot.answer_callback_query(call.id)
    if call.from_user.id != ADMIN_ID:
        return
    item_id = call.data.split('_', 1)[1]
    item = items_col.find_one({"_id": item_id})
    if not item or item.get('deleted'):
        bot.send_message(ADMIN_ID, "❌ Item not found.")
        return
    new_value = not item_protect(item)
    items_col.update_one({"_id": item_id}, {"$set": {"protect": new_value}})
    if new_value:
        bot.send_message(ADMIN_ID,
            "🔒 Protection ON — buyers can't forward or save the message.\n\n"
            "⚠️ For zip files, test with a second account that the buyer can still open and extract it.")
    else:
        bot.send_message(ADMIN_ID, "🔓 Protection OFF — buyers can forward and save the message.")
    send_item_admin_view(item_id)

# --- BROADCAST AN ITEM (ADMIN) ---

def item_audience(item_id):
    """Returns (set of user IDs who already bought the item, total number of users)."""
    owners = set(p['user_id'] for p in payments_col.find({"item_id": item_id}, {"user_id": 1}))
    total = all_users_col.count_documents({})
    return owners, total

@bot.callback_query_handler(func=lambda call: call.data.startswith('itembc_'))
def item_broadcast_ask(call):
    bot.answer_callback_query(call.id)
    if call.from_user.id != ADMIN_ID:
        return
    item_id = call.data.split('_', 1)[1]
    item = items_col.find_one({"_id": item_id})
    if not item or item.get('deleted'):
        bot.send_message(ADMIN_ID, "❌ Item not found.")
        return
    if not item_is_live(item):
        bot.send_message(ADMIN_ID,
            "⚠️ This item's sale has ended.\n\nUse '⏰ Change / Restart Sale Time' first, then broadcast it.")
        return
    owners, total = item_audience(item_id)
    audience = max(0, total - len(owners))
    markup = InlineKeyboardMarkup()
    markup.add(InlineKeyboardButton("✅ Yes, Send It", callback_data=f"itembcyes_{item_id}"))
    markup.add(InlineKeyboardButton("❌ Cancel", callback_data="itembcno"))
    bot.send_message(ADMIN_ID,
        f"📢 Broadcast this item to users?\n\n"
        f"🛍 {item['title'][:100]}\n"
        f"💰 ₹{item['price']}\n\n"
        f"👥 Goes to about {audience} users ({len(owners)} who already bought it are skipped).\n\n"
        f"They see the preview with a Buy Now button.",
        reply_markup=markup)

@bot.callback_query_handler(func=lambda call: call.data.startswith('itembcyes_'))
def item_broadcast_go(call):
    bot.answer_callback_query(call.id)
    if call.from_user.id != ADMIN_ID:
        return
    item_id = call.data.split('_', 1)[1]
    item = items_col.find_one({"_id": item_id})
    if not item_is_live(item):
        bot.send_message(ADMIN_ID, "❌ This item is not on sale any more.")
        return
    owners, _ = item_audience(item_id)
    caption = f"🔥 New Item!\n\n🛍 {item['title'][:650]}\n\n💰 Price: ₹{item['price']}"
    if item.get('expires_at'):
        caption += f"\n⏳ Offer ends: {ist_str(item['expires_at'])}"
    markup = InlineKeyboardMarkup()
    markup.add(InlineKeyboardButton(f"💳 Buy Now - ₹{item['price']}", callback_data=f"iselect_{item_id}"))
    try:
        bot.edit_message_text("⏳ Broadcasting the item to users...",
                              call.message.chat.id, call.message.message_id)
    except Exception:
        pass
    run_broadcast_job(caption, markup, call.message.message_id,
                      "✅ *Item Broadcast Complete!*",
                      label="Item", preview=item['title'],
                      sender=lambda uid, t, m: _send_item_one(uid, item, t, m),
                      exclude_ids=owners)

@bot.callback_query_handler(func=lambda call: call.data == "itembcno")
def item_broadcast_no(call):
    bot.answer_callback_query(call.id)
    try:
        bot.edit_message_text("OK, not sent. You can broadcast it any time from /items.",
                              call.message.chat.id, call.message.message_id)
    except Exception:
        pass

@bot.callback_query_handler(func=lambda call: call.data.startswith('itemprice_'))
def item_price_prompt(call):
    bot.answer_callback_query(call.id)
    if call.from_user.id != ADMIN_ID:
        return
    item_id = call.data.split('_', 1)[1]
    item = items_col.find_one({"_id": item_id})
    if not item or item.get('deleted'):
        bot.send_message(ADMIN_ID, "❌ Item not found.")
        return
    msg = bot.send_message(ADMIN_ID, f"Send the new price (numbers only). Current: ₹{item['price']}\n\n/cancel to stop.")
    bot.register_next_step_handler(msg, item_save_price, item_id)

def item_save_price(message, item_id):
    text = _text_or_none(message)
    if text and text.startswith('/'):
        bot.send_message(ADMIN_ID, "❌ Cancelled.")
        return
    if not text or not text.isdigit() or int(text) < 1:
        msg = bot.send_message(ADMIN_ID, "❌ Send a valid price (numbers only), or /cancel:")
        bot.register_next_step_handler(msg, item_save_price, item_id)
        return
    items_col.update_one({"_id": item_id}, {"$set": {"price": int(text)}})
    bot.send_message(ADMIN_ID, f"✅ Price updated to ₹{int(text)}. New buyers see it right away.")
    send_item_admin_view(item_id)

@bot.callback_query_handler(func=lambda call: call.data.startswith('itemexp_'))
def item_exp_prompt(call):
    bot.answer_callback_query(call.id)
    if call.from_user.id != ADMIN_ID:
        return
    item_id = call.data.split('_', 1)[1]
    msg = bot.send_message(ADMIN_ID,
        "How long should the sale run from NOW?\n\nExamples: 12h, 3d, 7d\nSend 0 for no time limit.\n\n/cancel to stop.")
    bot.register_next_step_handler(msg, item_save_expiry, item_id)

def item_save_expiry(message, item_id):
    text = _text_or_none(message)
    if text and text.startswith('/'):
        bot.send_message(ADMIN_ID, "❌ Cancelled.")
        return
    ok, expires_at = parse_expiry_input(text)
    if not ok:
        msg = bot.send_message(ADMIN_ID, "❌ Use a unit, like 12h or 3d (or 0 for no limit), or /cancel:")
        bot.register_next_step_handler(msg, item_save_expiry, item_id)
        return
    items_col.update_one({"_id": item_id}, {"$set": {"expires_at": expires_at}})
    bot.send_message(ADMIN_ID,
        "✅ Sale time updated: " + (f"ends {ist_str(expires_at)}" if expires_at else "no time limit"))
    send_item_admin_view(item_id)

@bot.callback_query_handler(func=lambda call: call.data.startswith('itemdel_'))
def item_delete_ask(call):
    bot.answer_callback_query(call.id)
    if call.from_user.id != ADMIN_ID:
        return
    item_id = call.data.split('_', 1)[1]
    markup = InlineKeyboardMarkup()
    markup.add(InlineKeyboardButton("✅ Yes, Delete", callback_data=f"itemdelyes_{item_id}"))
    markup.add(InlineKeyboardButton("❌ No", callback_data=f"itemview_{item_id}"))
    bot.send_message(ADMIN_ID,
        "Delete this item? Its share link will stop working.\n\n"
        "If nobody bought it, it is removed completely. "
        "If people already paid, it is only hidden so they can still get their link or file.",
        reply_markup=markup)

@bot.callback_query_handler(func=lambda call: call.data.startswith('itemdelyes_'))
def item_delete_do(call):
    bot.answer_callback_query(call.id)
    if call.from_user.id != ADMIN_ID:
        return
    item_id = call.data.split('_', 1)[1]
    has_buyers = payments_col.count_documents({"item_id": item_id}, limit=1) > 0
    if has_buyers:
        items_col.update_one({"_id": item_id}, {"$set": {"deleted": True}})
        bot.send_message(ADMIN_ID, "🗑 Item deleted (hidden — past buyers can still get what they paid for).")
    else:
        items_col.delete_one({"_id": item_id})
        bot.send_message(ADMIN_ID, "🗑 Item deleted completely.")

# --- ITEM PAYMENT FLOW (BUYERS) ---

@bot.callback_query_handler(func=lambda call: call.data.startswith('iget_'))
def item_get_again(call):
    item_id = call.data.split('_', 1)[1]
    item = items_col.find_one({"_id": item_id})
    owned = payments_col.find_one({"user_id": call.from_user.id, "item_id": item_id})
    if not item or not owned:
        bot.answer_callback_query(call.id, "No purchase found for this item.", show_alert=True)
        return
    bot.answer_callback_query(call.id)
    try:
        if item.get('dtype') == 'file':
            send_item_file(call.message.chat.id, item,
                           f"📎 Your file for {item['title'][:300]}\n\n🔒 Please keep it private.")
        else:
            send_link_message(call.message.chat.id,
                f"🔗 Your link for {item['title'][:300]}:\n\n{item['link']}\n\n🔒 Please keep it private.",
                protect=item_protect(item))
    except Exception as e:
        print(f"[Item] Could not resend item {item_id}: {e}")
        bot.send_message(call.message.chat.id,
            "⚠️ Something went wrong. Please contact the admin.",
            reply_markup=InlineKeyboardMarkup().add(
                InlineKeyboardButton("📞 Contact Admin", url=f"https://t.me/{CONTACT_USERNAME}")))

@bot.callback_query_handler(func=lambda call: call.data.startswith('iselect_'))
def item_pay(call):
    item_id = call.data.split('_', 1)[1]
    item = items_col.find_one({"_id": item_id})
    if not item_is_live(item):
        bot.answer_callback_query(call.id, "Sorry, this offer is no longer available.", show_alert=True)
        return
    user_id = call.from_user.id
    if payments_col.find_one({"user_id": user_id, "item_id": item_id}):
        bot.answer_callback_query(call.id)
        show_item(call.message.chat.id, item_id)
        return
    price = int(item['price'])
    unique_amount = reserve_amount(price, user_id, call.from_user.first_name, 0, "0", None, price, item_id)
    if unique_amount is None:
        bot.answer_callback_query(call.id)
        bot.send_message(call.message.chat.id,
            "⏳ Many payments are in progress right now. Please try again in a minute.")
        return
    bot.answer_callback_query(call.id)
    amt_text = fmt_amount(unique_amount)
    qr_url = f"https://api.qrserver.com/v1/create-qr-code/?size=300x300&data=upi://pay?pa={UPI_ID}%26am={amt_text}%26cu=INR"
    markup = InlineKeyboardMarkup()
    markup.add(InlineKeyboardButton("✅ I Have Paid", callback_data=f"ipaid_{item_id}_{unique_amount}"))
    markup.add(InlineKeyboardButton("🔙 Back", callback_data=f"icancelpay_{item_id}_{unique_amount}"))
    markup.add(InlineKeyboardButton("📞 Contact Admin", url=f"https://t.me/{CONTACT_USERNAME}"))
    bot.send_photo(call.message.chat.id, qr_url,
        caption=(f"Item: {item['title'][:200]}\n"
                 f"Price: ₹{price}\n"
                 f"UPI ID: {UPI_ID}\n\n"
                 f"⚠️ Please pay exactly ₹{amt_text} — this unique amount helps us verify your payment automatically. "
                 f"[ INSTANT BOT VERIFICATION AND DELIVERY ]\n\n"
                 f"After paying tap 'I Have Paid' below."),
        reply_markup=markup)

@bot.callback_query_handler(func=lambda call: call.data.startswith('icancelpay_'))
def item_cancel_pay(call):
    parts = call.data.split('_')
    item_id = parts[1]
    unique_amount = int(parts[2])
    entry = pending_payments.get(unique_amount)
    if entry and entry.get('user_id') == call.from_user.id and not entry.get('photo_file_id'):
        pending_payments.pop(unique_amount, None)
    bot.answer_callback_query(call.id)
    show_item(call.message.chat.id, item_id)

@bot.callback_query_handler(func=lambda call: call.data.startswith('ipaid_'))
def item_request_proof(call):
    parts = call.data.split('_')
    item_id = parts[1]
    unique_amount = int(parts[2])
    user_id = call.from_user.id

    if not owns_pending(unique_amount, user_id):
        bot.answer_callback_query(call.id)
        recent = payments_col.find_one({
            "user_id": user_id,
            "item_id": item_id,
            "timestamp": {"$gte": datetime.now() - timedelta(hours=24)}
        })
        if recent:
            bot.send_message(call.message.chat.id, "✅ Your payment was already verified! Check above for your item.")
            return
        msg = bot.send_message(call.message.chat.id,
            "📸 Please send a screenshot of your payment as proof.\n\nThe admin will verify it shortly.")
        bot.register_next_step_handler(msg, receive_late_item_proof, item_id, unique_amount)
        return

    pending_payments[unique_amount]['last_touch'] = datetime.now()
    bot.answer_callback_query(call.id)
    markup = InlineKeyboardMarkup()
    markup.add(InlineKeyboardButton("🔙 Cancel", callback_data=f"icancelpay_{item_id}_{unique_amount}"))
    msg = bot.send_message(call.message.chat.id,
        "📸 Please send a screenshot of your payment as proof.\n\n"
        "The bot will also try to verify automatically via email.",
        reply_markup=markup)
    bot.register_next_step_handler(msg, receive_item_proof, unique_amount)

def send_item_proof_to_admin(unique_amount, data):
    markup = InlineKeyboardMarkup()
    markup.add(InlineKeyboardButton("✅ Approve", callback_data=f"iapp_{data['user_id']}_{data['item_id']}_{unique_amount}"))
    markup.add(InlineKeyboardButton("❌ Reject", callback_data=f"irej_{data['user_id']}_{unique_amount}"))
    item = items_col.find_one({"_id": data['item_id']})
    title = item['title'][:100] if item else data['item_id']
    caption = (f"🔔 New Payment Proof — ITEM (auto-check running...)\n\n"
               f"User: {data['user_name']} ({data['user_id']})\n"
               f"Item: {title}\n"
               f"Amount to match: ₹{fmt_amount(unique_amount)} (price ₹{data['price']})\n\n"
               f"If Gmail confirms it, this message updates automatically. "
               f"Otherwise verify the screenshot and tap Approve or Reject.")
    try:
        sent = bot.send_photo(ADMIN_ID, data['photo_file_id'], caption=caption, reply_markup=markup)
        return sent.message_id
    except Exception as e:
        print(f"[Admin Notify] Failed to send item proof to admin: {e}")
        return None

def receive_item_proof(message, unique_amount):
    if unique_amount not in pending_payments:
        bot.send_message(message.chat.id, "⚠️ This session was cancelled or already verified. Please open the item again.")
        return
    if not message.photo:
        item_id = pending_payments[unique_amount].get('item_id')
        markup = InlineKeyboardMarkup()
        markup.add(InlineKeyboardButton("🔙 Cancel", callback_data=f"icancelpay_{item_id}_{unique_amount}"))
        msg = bot.send_message(message.chat.id,
            "❌ That doesn't look like a photo. Please send a screenshot image of your payment.",
            reply_markup=markup)
        bot.register_next_step_handler(msg, receive_item_proof, unique_amount)
        return
    pending_payments[unique_amount]['photo_file_id'] = message.photo[-1].file_id
    pending_payments[unique_amount]['timestamp'] = datetime.now()
    bot.send_message(message.chat.id,
        "⏳ Got your screenshot!\n\n"
        "The bot is verifying your payment automatically, and the admin has also been notified.\n\n"
        "✅ If verified → your item arrives within 1 minute.\n"
        "👨‍💼 If not → admin will approve manually.\n\n"
        "Either way you're covered ❤️")
    admin_msg_id = send_item_proof_to_admin(unique_amount, pending_payments[unique_amount])
    if unique_amount in pending_payments:
        pending_payments[unique_amount]['admin_msg_id'] = admin_msg_id

def receive_late_item_proof(message, item_id, unique_amount):
    user = message.from_user
    if not message.photo:
        msg = bot.send_message(message.chat.id,
            "❌ That doesn't look like a photo. Please send a screenshot image of your payment.")
        bot.register_next_step_handler(msg, receive_late_item_proof, item_id, unique_amount)
        return
    item = items_col.find_one({"_id": item_id})
    title = item['title'][:100] if item else item_id
    markup = InlineKeyboardMarkup()
    markup.add(InlineKeyboardButton("✅ Approve", callback_data=f"iapp_{user.id}_{item_id}_{unique_amount}"))
    markup.add(InlineKeyboardButton("❌ Reject", callback_data=f"irej_{user.id}_{unique_amount}"))
    caption = (f"🔔 Payment Proof — ITEM (manual check needed)\n\n"
               f"User: {user.first_name} ({user.id})\n"
               f"Item: {title}\n"
               f"Amount asked: ₹{fmt_amount(unique_amount)}\n\n"
               f"This one is not auto-checked. Verify the screenshot and tap Approve or Reject.")
    try:
        bot.send_photo(ADMIN_ID, message.photo[-1].file_id, caption=caption, reply_markup=markup)
        bot.send_message(message.chat.id,
            "⏳ Got your screenshot!\n\nThe admin will verify it shortly and send your item.\n\nEither way you're covered ❤️")
    except Exception as e:
        print(f"[Late Item Proof] Failed to notify admin: {e}")
        bot.send_message(message.chat.id,
            "⚠️ Something went wrong. Please contact the admin with your screenshot.",
            reply_markup=InlineKeyboardMarkup().add(
                InlineKeyboardButton("📞 Contact Admin", url=f"https://t.me/{CONTACT_USERNAME}")))

@bot.callback_query_handler(func=lambda call: call.data.startswith('iapp_'))
def item_approve_now(call):
    parts = call.data.split('_')
    u_id, item_id, amount_key = int(parts[1]), parts[2], int(parts[3])
    pend = pending_payments.get(amount_key)
    owns = bool(pend and pend.get('user_id') == u_id and pend.get('item_id') == item_id)

    if not owns:
        recent = payments_col.find_one({
            "user_id": u_id,
            "item_id": item_id,
            "amount_paise": amount_key,
            "timestamp": {"$gte": datetime.now() - timedelta(hours=24)}
        })
        if recent:
            bot.answer_callback_query(call.id, "Already approved (auto-verified or approved earlier).", show_alert=True)
            try:
                bot.edit_message_caption("✅ Already approved earlier.", call.message.chat.id, call.message.message_id)
            except Exception:
                pass
            return

    bot.answer_callback_query(call.id)
    entry = pending_payments.pop(amount_key, None) if owns else None
    try:
        item = items_col.find_one({"_id": item_id})
        if not item:
            raise Exception("This item no longer exists")
        if entry:
            name = entry.get('user_name', 'Unknown')
            price = entry.get('price', item['price'])
        else:
            user_doc = all_users_col.find_one({"user_id": u_id})
            name = user_doc.get('name', 'Unknown') if user_doc else 'Unknown'
            price = item['price']
        deliver_item(u_id, item, name, price, amount_key)
        bot.edit_message_caption(
            f"✅ Manually approved by Admin\nUser: {u_id} | Item: {item['title'][:100]}",
            call.message.chat.id, call.message.message_id)
    except Exception as e:
        if entry:
            pending_payments[amount_key] = entry
        bot.send_message(ADMIN_ID, f"❌ Error: {e}")

@bot.callback_query_handler(func=lambda call: call.data.startswith('irej_'))
def item_reject_payment(call):
    parts = call.data.split('_')
    u_id = int(parts[1])
    amount_key = int(parts[2])
    owns = owns_pending(amount_key, u_id)

    if not owns:
        recent = payments_col.find_one({
            "user_id": u_id,
            "amount_paise": amount_key,
            "timestamp": {"$gte": datetime.now() - timedelta(hours=24)}
        })
        if recent:
            bot.answer_callback_query(call.id, "This payment was already approved.", show_alert=True)
            try:
                bot.edit_message_caption("✅ Already approved earlier.", call.message.chat.id, call.message.message_id)
            except Exception:
                pass
            return

    bot.answer_callback_query(call.id)
    if owns:
        pending_payments.pop(amount_key, None)
    try:
        bot.send_message(u_id,
            "❌ Your payment could not be verified. Please contact admin if you believe this is a mistake.",
            reply_markup=InlineKeyboardMarkup().add(
                InlineKeyboardButton("📞 Contact Admin", url=f"https://t.me/{CONTACT_USERNAME}")))
    except Exception:
        pass
    try:
        bot.edit_message_caption(f"❌ Rejected by Admin\nUser: {u_id}",
                                 call.message.chat.id, call.message.message_id)
    except Exception:
        pass

# --- START HANDLER ---

@bot.message_handler(commands=['start'])
def start_handler(message):
    user_id = message.from_user.id
    text = message.text.split()
    track_user(message.from_user)

    if is_bot_paused() and user_id != ADMIN_ID:
        bot.send_message(message.chat.id,
            f"🔴 *Bot is currently paused*\n\n"
            f"{get_pause_message()}\n\n"
            f"Please check back later. We apologize for the inconvenience.",
            parse_mode="Markdown")
        return

    if len(text) > 1:
        param = text[1]
        if param.startswith("ref_"):
            referrer_id = int(param.split("_")[1])
            if referrer_id != user_id:
                referrer_data = coins_col.find_one({"user_id": referrer_id})
                already_referred = referrer_data and user_id in referrer_data.get("referred_users", [])
                if not already_referred:
                    coins_col.update_one(
                        {"user_id": referrer_id},
                        {"$inc": {"coins": COINS_PER_REFERRAL}, "$push": {"referred_users": user_id}},
                        upsert=True
                    )
                    try:
                        bot.send_message(referrer_id,
                            f"🎉 Someone joined using your referral link!\n\n"
                            f"🪙 You earned 1 coin!\n"
                            f"Check your balance: tap 💰 Show My Coin Balance")
                    except Exception:
                        pass
            show_channel_list(message.chat.id)
            return
        elif param.startswith("item_"):
            show_item(message.chat.id, param[5:])
            return
        else:
            try:
                ch_id = int(param)
                ch_data = channels_col.find_one({"channel_id": ch_id})
                if ch_data:
                    show_plan_menu(message.chat.id, ch_id, ch_data)
                    return
            except Exception:
                pass

    if user_id == ADMIN_ID:
        bot.send_message(message.chat.id,
            "✅ *Admin Panel Active!*\n\n"
            "/add — Add Channel & Prices\n"
            "/editprice — Edit Prices / Add / Remove Plans\n"
            "/delete — Delete a Channel\n"
            "/channels — Manage Existing Channels\n"
            "/setdesc — Set Channel Description\n"
            "/additem — Add an Item for Sale (preview + link or file)\n"
            "/items — Manage Items, Share Links & Broadcast\n"
            "/addcoupon — Create a Discount Coupon\n"
            "/coupons — View / Delete Coupons\n"
            "/setbonus — Early-Return Bonus Time\n"
            "/stats — View Full Bot Statistics\n"
            "/storage — View Database Storage Usage\n"
            "/setcoin — Change Coin Value\n"
            "/broadcast — Broadcast Text, Photo or Video to All Users\n"
            "/unsend — Delete a Recent Broadcast from Users' Chats\n"
            "/pause — Pause Bot & Notify Users\n"
            "/resume — Resume Bot & Notify Users\n"
            "/emailstats — View Gmail Inbox Stats (read-only)\n"
            "/setlabel — Edit Button Labels",
            parse_mode="Markdown")
    else:
        show_channel_list(message.chat.id)

# --- STATS ---

@bot.message_handler(commands=['stats'], func=is_admin)
def show_stats(message):
    try:
        today = datetime.now().strftime("%Y-%m-%d")
        now_ts = datetime.now().timestamp()
        total_users = all_users_col.count_documents({})
        new_today = all_users_col.count_documents({"joined_date": today})
        active_subs = users_col.count_documents({"expiry": {"$gt": now_ts}})
        total_subs_ever = payments_col.count_documents({})
        today_revenue_pipeline = [
            {"$match": {"date": today}},
            {"$group": {"_id": None, "total": {"$sum": "$price"}}}
        ]
        today_rev_result = list(payments_col.aggregate(today_revenue_pipeline))
        today_revenue = today_rev_result[0]['total'] if today_rev_result else 0
        total_revenue_pipeline = [{"$group": {"_id": None, "total": {"$sum": "$price"}}}]
        total_rev_result = list(payments_col.aggregate(total_revenue_pipeline))
        total_revenue = total_rev_result[0]['total'] if total_rev_result else 0
        this_month = datetime.now().strftime("%Y-%m")
        month_revenue_pipeline = [
            {"$match": {"date": {"$regex": f"^{this_month}"}}},
            {"$group": {"_id": None, "total": {"$sum": "$price"}}}
        ]
        month_rev_result = list(payments_col.aggregate(month_revenue_pipeline))
        month_revenue = month_rev_result[0]['total'] if month_rev_result else 0
        payments_today = payments_col.count_documents({"date": today})
        item_sales = payments_col.count_documents({"kind": "item"})
        total_referrals = 0
        for doc in coins_col.find({}):
            total_referrals += len(doc.get("referred_users", []))
        coins_pipeline = [{"$group": {"_id": None, "total": {"$sum": "$coins"}}}]
        coins_result = list(coins_col.aggregate(coins_pipeline))
        total_coins = coins_result[0]['total'] if coins_result else 0
        total_channels = channels_col.count_documents({"admin_id": ADMIN_ID})
        state = "🟢 Running" if not is_bot_paused() else "🔴 Paused"
        mpc = get_minutes_per_coin()
        bot.send_message(ADMIN_ID,
            f"📊 *Full Bot Statistics*\n\n"
            f"━━━━━━━━━━━━━━━\n"
            f"👥 *Users*\n"
            f"→ Total Users: *{total_users}*\n"
            f"→ New Users Today: *{new_today}*\n\n"
            f"━━━━━━━━━━━━━━━\n"
            f"💰 *Revenue* (subscriptions + items)\n"
            f"→ Today: *₹{today_revenue}*\n"
            f"→ This Month: *₹{month_revenue}*\n"
            f"→ All Time: *₹{total_revenue}*\n\n"
            f"━━━━━━━━━━━━━━━\n"
            f"💳 *Sales*\n"
            f"→ Active Subscriptions: *{active_subs}*\n"
            f"→ Payments Today: *{payments_today}*\n"
            f"→ Total Payments Ever: *{total_subs_ever}*\n"
            f"→ Item Sales Ever: *{item_sales}*\n\n"
            f"━━━━━━━━━━━━━━━\n"
            f"🎁 *Referral System*\n"
            f"→ Total Referrals: *{total_referrals}*\n"
            f"→ Coins In Circulation: *{total_coins}*\n"
            f"→ Coin Value: *1 coin = {mpc} mins*\n\n"
            f"━━━━━━━━━━━━━━━\n"
            f"📢 *Channels*\n"
            f"→ Total Channels: *{total_channels}*\n\n"
            f"━━━━━━━━━━━━━━━\n"
            f"🤖 *Bot Status:* {state}",
            parse_mode="Markdown")
    except Exception as e:
        bot.send_message(ADMIN_ID, f"❌ Error fetching stats: {e}")

# --- SET COIN VALUE ---

@bot.message_handler(commands=['setcoin'], func=is_admin)
def set_coin_start(message):
    mpc = get_minutes_per_coin()
    msg = bot.send_message(ADMIN_ID,
        f"🪙 *Change Coin Value*\n\n"
        f"Current value: *1 coin = {mpc} minutes*\n\n"
        f"Send the new number of minutes per coin\n"
        f"(e.g. send *10* to make 1 coin = 10 minutes):",
        parse_mode="Markdown")
    bot.register_next_step_handler(msg, save_coin_value)

def save_coin_value(message):
    text = (message.text or "").strip()
    if not text.isdigit() or int(text) < 1:
        msg = bot.send_message(ADMIN_ID, "❌ Please send a valid number (e.g. 10).")
        bot.register_next_step_handler(msg, save_coin_value)
        return
    new_value = int(text)
    set_minutes_per_coin(new_value)
    bot.send_message(ADMIN_ID,
        f"✅ *Coin Value Updated!*\n\n"
        f"🪙 New value: *1 coin = {new_value} minutes*\n\n"
        f"This applies to all future redemptions immediately!",
        parse_mode="Markdown")

# --- EARLY-RETURN BONUS SETTING ---

@bot.message_handler(commands=['setbonus'], func=is_admin)
def setbonus_start(message):
    pct = get_bonus_percent()
    msg = bot.send_message(ADMIN_ID,
        f"🎁 Early-Return Bonus\n\n"
        f"Current: {pct}% extra time for people who buy again within {BONUS_WINDOW_HOURS} hours after their subscription expired.\n\n"
        f"Send a new percentage (0 turns it off, maximum 100):")
    bot.register_next_step_handler(msg, save_bonus)

def save_bonus(message):
    text = _text_or_none(message)
    if text and text.startswith('/'):
        bot.send_message(ADMIN_ID, "❌ Cancelled.")
        return
    if not text or not text.isdigit() or int(text) > 100:
        msg = bot.send_message(ADMIN_ID, "❌ Please send a number from 0 to 100.")
        bot.register_next_step_handler(msg, save_bonus)
        return
    bot_state_col.update_one({"_id": "bonus"}, {"$set": {"percent": int(text)}}, upsert=True)
    if int(text) == 0:
        bot.send_message(ADMIN_ID, "✅ Early-return bonus is now OFF.")
    else:
        bot.send_message(ADMIN_ID,
            f"✅ Early-return bonus set to {int(text)}%.\n\n"
            f"Example: someone buying 1 Day within {BONUS_WINDOW_HOURS} hours after expiry gets "
            f"{duration_label(max(1, int(1440 * int(text) / 100)))} extra free.")

# --- BROADCAST (TEXT, PHOTO OR VIDEO) ---

def build_media_caption(body):
    return "📢 *Message from Admin*" + (f"\n\n{body}" if body else "")

def preview_media_to_admin(kind, file_id, caption):
    """Shows the admin exactly what users will receive."""
    fn = bot.send_video if kind == 'video' else bot.send_photo
    try:
        fn(ADMIN_ID, file_id, caption=caption, parse_mode="Markdown")
    except ApiTelegramException as e:
        if e.error_code == 400 and "parse" in str(e.description).lower():
            fn(ADMIN_ID, file_id, caption=caption)
        else:
            raise

@bot.message_handler(commands=['broadcast'], func=is_admin)
def broadcast_start(message):
    msg = bot.send_message(ADMIN_ID,
        "📢 *Broadcast Message*\n\n"
        "Send what you want to broadcast to all users:\n\n"
        "→ Text\n"
        "→ A photo with a caption\n"
        "→ A video with a caption\n\n"
        "You can type *bold* and _italic_ yourself, and add emojis 🔥\n"
        f"Photo/video captions can be up to {BROADCAST_CAPTION_LIMIT} characters.\n\n"
        "Send it now (or /cancel):",
        parse_mode="Markdown")
    bot.register_next_step_handler(msg, confirm_broadcast)

def confirm_broadcast(message):
    text = _text_or_none(message)
    if text and text.startswith('/'):
        bot.send_message(ADMIN_ID, "❌ Broadcast cancelled.")
        return
    kind, file_id, body = 'text', None, text
    if message.photo:
        kind, file_id, body = 'photo', message.photo[-1].file_id, (message.caption or '').strip()
    elif message.video:
        kind, file_id, body = 'video', message.video.file_id, (message.caption or '').strip()
    elif not text:
        msg = bot.send_message(ADMIN_ID, "❌ Please send text, or a photo / video (with a caption). Or /cancel:")
        bot.register_next_step_handler(msg, confirm_broadcast)
        return
    limit = 3800 if kind == 'text' else BROADCAST_CAPTION_LIMIT
    if len(body) > limit:
        msg = bot.send_message(ADMIN_ID,
            f"❌ That's {len(body)} characters — the maximum for this type is {limit}. "
            f"Please shorten it and send again (or /cancel):")
        bot.register_next_step_handler(msg, confirm_broadcast)
        return
    markup = InlineKeyboardMarkup()
    markup.add(InlineKeyboardButton("✅ Yes Send It", callback_data="confirmbc_yes"))
    markup.add(InlineKeyboardButton("❌ Cancel", callback_data="confirmbc_no"))
    bot_state_col.update_one(
        {"_id": "pending_broadcast"},
        {"$set": {"kind": kind, "file_id": file_id, "message": body}},
        upsert=True
    )
    if kind == 'text':
        bot.send_message(ADMIN_ID,
            f"📢 *Preview of your broadcast:*\n\n"
            f"{body}\n\n"
            f"━━━━━━━━━━━━━━━\n"
            f"Send this to all users?",
            reply_markup=markup, parse_mode="Markdown")
    else:
        try:
            preview_media_to_admin(kind, file_id, build_media_caption(body))
        except Exception as e:
            bot.send_message(ADMIN_ID, f"❌ I couldn't preview that {kind}: {e}\n\nPlease try /broadcast again.")
            return
        bot.send_message(ADMIN_ID,
            "👆 This is exactly what users will receive.\n\nSend it to all users?",
            reply_markup=markup)

@bot.callback_query_handler(func=lambda call: call.data.startswith('confirmbc_'))
def handle_broadcast_confirm(call):
    action = call.data.split('_')[1]
    bot.answer_callback_query(call.id)
    if call.from_user.id != ADMIN_ID:
        return
    if action == "no":
        bot.edit_message_text("❌ Broadcast cancelled.", call.message.chat.id, call.message.message_id)
        return
    pending = bot_state_col.find_one({"_id": "pending_broadcast"})
    if not pending:
        bot.send_message(ADMIN_ID, "❌ Broadcast message not found. Please try again.")
        return
    kind = pending.get('kind', 'text')
    body = pending.get('message', '')
    file_id = pending.get('file_id')
    bot_state_col.delete_one({"_id": "pending_broadcast"})
    markup = InlineKeyboardMarkup()
    markup.add(InlineKeyboardButton("🚀 View Channels", callback_data="channellist_back"))
    bot.edit_message_text("⏳ Broadcast started... sending to all users.",
                          call.message.chat.id, call.message.message_id)
    if kind == 'text':
        full_message = f"📢 *Message from Admin*\n\n{body}"
        run_broadcast_job(full_message, markup, call.message.message_id,
                          "✅ *Broadcast Complete!*",
                          label="Broadcast", preview=body)
    else:
        full_caption = build_media_caption(body)
        run_broadcast_job(full_caption, markup, call.message.message_id,
                          "✅ *Broadcast Complete!*",
                          label=f"Broadcast ({kind})", preview=body or f"({kind})",
                          sender=lambda uid, t, m: _send_media_one(uid, kind, file_id, t, m))

# --- SET DESCRIPTION ---

@bot.message_handler(commands=['setdesc'], func=is_admin)
def set_desc_start(message):
    cursor = channels_col.find({"admin_id": ADMIN_ID})
    channels = list(cursor)
    if not channels:
        bot.send_message(ADMIN_ID, "❌ No channels found. Use /add to add a channel first.")
        return
    markup = InlineKeyboardMarkup()
    for ch in channels:
        markup.add(InlineKeyboardButton(f"📢 {ch['name']}", callback_data=f"descselect_{ch['channel_id']}"))
    bot.send_message(ADMIN_ID, "Which channel do you want to set a description for?", reply_markup=markup)

@bot.callback_query_handler(func=lambda call: call.data.startswith('descselect_'))
def desc_channel_selected(call):
    ch_id = int(call.data.split('_')[1])
    ch_data = channels_col.find_one({"channel_id": ch_id})
    bot.answer_callback_query(call.id)
    msg = bot.send_message(ADMIN_ID,
        f"📝 Setting description for: *{ch_data['name']}*\n\n"
        f"Send the description text now.",
        parse_mode="Markdown")
    bot.register_next_step_handler(msg, save_description, ch_id)

def save_description(message, ch_id):
    desc = message.text.strip()
    channels_col.update_one({"channel_id": ch_id}, {"$set": {"description": desc}})
    ch_data = channels_col.find_one({"channel_id": ch_id})
    bot.send_message(ADMIN_ID,
        f"✅ Description saved for *{ch_data['name']}*!\n\n"
        f"📋 Preview:\n{desc}",
        parse_mode="Markdown")

# --- DELETE CHANNEL ---

@bot.message_handler(commands=['delete'], func=is_admin)
def delete_channel_start(message):
    cursor = channels_col.find({"admin_id": ADMIN_ID})
    channels = list(cursor)
    if not channels:
        bot.send_message(ADMIN_ID, "❌ No channels found to delete.")
        return
    markup = InlineKeyboardMarkup()
    for ch in channels:
        markup.add(InlineKeyboardButton(f"🗑 {ch['name']}", callback_data=f"delselect_{ch['channel_id']}"))
    bot.send_message(ADMIN_ID, "Which channel do you want to delete?", reply_markup=markup)

@bot.callback_query_handler(func=lambda call: call.data.startswith('delselect_'))
def delete_channel_confirm(call):
    ch_id = int(call.data.split('_')[1])
    ch_data = channels_col.find_one({"channel_id": ch_id})
    bot.answer_callback_query(call.id)
    if not ch_data:
        bot.send_message(ADMIN_ID, "❌ Channel not found.")
        return
    markup = InlineKeyboardMarkup()
    markup.add(InlineKeyboardButton("✅ Yes, Delete It", callback_data=f"delconfirm_{ch_id}"))
    markup.add(InlineKeyboardButton("❌ Cancel", callback_data="delcancel"))
    bot.send_message(ADMIN_ID,
        f"⚠️ *Are you sure you want to delete this channel?*\n\n"
        f"📢 Channel: *{ch_data['name']}*\n\n"
        f"This will remove it from the bot's channel list. New users won't be able to see or subscribe to it anymore.\n\n"
        f"_Note: Existing active subscribers will keep their access until it naturally expires — they will not be kicked out._\n\n"
        f"This cannot be undone.",
        reply_markup=markup, parse_mode="Markdown")

@bot.callback_query_handler(func=lambda call: call.data.startswith('delconfirm_'))
def delete_channel_final(call):
    ch_id = int(call.data.split('_')[1])
    ch_data = channels_col.find_one({"channel_id": ch_id})
    bot.answer_callback_query(call.id)
    if not ch_data:
        bot.send_message(ADMIN_ID, "❌ Channel not found.")
        return
    ch_name = ch_data['name']
    channels_col.delete_one({"channel_id": ch_id})
    bot.edit_message_text(
        f"✅ *Channel Deleted*\n\n"
        f"📢 *{ch_name}* has been removed from the bot.\n\n"
        f"It no longer appears in the channel list for new users.",
        call.message.chat.id, call.message.message_id, parse_mode="Markdown")

@bot.callback_query_handler(func=lambda call: call.data == "delcancel")
def delete_channel_cancel(call):
    bot.answer_callback_query(call.id)
    bot.edit_message_text("❌ Deletion cancelled. Channel was not removed.",
                          call.message.chat.id, call.message.message_id)

# --- PAUSE ---

@bot.message_handler(commands=['pause'], func=is_admin)
def pause_bot(message):
    if is_bot_paused():
        bot.send_message(ADMIN_ID, "⚠️ Bot is already paused. Use /resume to resume it.")
        return
    msg = bot.send_message(ADMIN_ID,
        "⏸ *Pause Bot*\n\n"
        "Please send the message you want to show to users while the bot is paused.",
        parse_mode="Markdown")
    bot.register_next_step_handler(msg, confirm_pause)

def confirm_pause(message):
    pause_msg = message.text.strip()
    set_bot_paused(True, pause_msg)
    broadcast_text = (f"🔴 *Bot Paused*\n\n"
                      f"{pause_msg}\n\n"
                      f"Please check back later.")
    status = bot.send_message(ADMIN_ID, "⏳ Broadcasting pause message to all users...")
    run_broadcast_job(broadcast_text, None, status.message_id,
                      "✅ *Bot Paused Successfully!*",
                      "Use /resume when ready.",
                      label="Pause notice", preview=pause_msg)

# --- RESUME ---

@bot.message_handler(commands=['resume'], func=is_admin)
def resume_bot(message):
    if not is_bot_paused():
        bot.send_message(ADMIN_ID, "⚠️ Bot is already running. Use /pause to pause it.")
        return
    msg = bot.send_message(ADMIN_ID,
        "▶️ *Resume Bot*\n\n"
        "Please send the message you want to broadcast to all users when resuming.",
        parse_mode="Markdown")
    bot.register_next_step_handler(msg, confirm_resume)

def confirm_resume(message):
    resume_msg = message.text.strip()
    set_bot_paused(False, "")
    markup = InlineKeyboardMarkup()
    markup.add(InlineKeyboardButton("🚀 View Channels", callback_data="channellist_back"))
    broadcast_text = (f"🟢 *Bot is Back Online!*\n\n"
                      f"{resume_msg}\n\n"
                      f"Tap the button below to join! 👇")
    status = bot.send_message(ADMIN_ID, "⏳ Broadcasting resume message to all users...")
    run_broadcast_job(broadcast_text, markup, status.message_id,
                      "✅ *Bot Resumed Successfully!*",
                      "Bot is now fully operational! ✅",
                      label="Resume notice", preview=resume_msg)

# --- ADMIN CHANNEL MANAGEMENT ---

@bot.message_handler(commands=['channels'], func=is_admin)
def list_channels(message):
    markup = InlineKeyboardMarkup()
    cursor = channels_col.find({"admin_id": ADMIN_ID})
    count = 0
    for ch in cursor:
        markup.add(InlineKeyboardButton(f"Channel: {ch['name']}", callback_data=f"manage_{ch['channel_id']}"))
        count += 1
    markup.add(InlineKeyboardButton("➕ Add New Channel", callback_data="add_new"))
    if count == 0:
        bot.send_message(ADMIN_ID, "No channels found. Click below to add one.", reply_markup=markup)
    else:
        bot.send_message(ADMIN_ID, "Your Managed Channels:", reply_markup=markup)

@bot.message_handler(commands=['add'], func=is_admin)
def add_channel_start(message):
    msg = bot.send_message(ADMIN_ID, "Please ensure the bot is an Admin in your channel, then FORWARD any message from that channel here.")
    bot.register_next_step_handler(msg, get_plans)

@bot.callback_query_handler(func=lambda call: call.data == "add_new")
def cb_add_new(call):
    bot.answer_callback_query(call.id)
    msg = bot.send_message(ADMIN_ID, "Please FORWARD any message from your channel here.")
    bot.register_next_step_handler(msg, get_plans)

def get_plans(message):
    if message.forward_from_chat:
        ch_id = message.forward_from_chat.id
        ch_name = message.forward_from_chat.title
        msg = bot.send_message(ADMIN_ID,
            f"Channel Detected: *{ch_name}* 🔥\n\nHow many plans do you want to add? (e.g. 2)",
            parse_mode="Markdown")
        bot.register_next_step_handler(msg, ask_plan_count, ch_id, ch_name)
    else:
        bot.send_message(ADMIN_ID, "❌ Error: Message was not forwarded. Use /add to try again.")

def ask_plan_count(message, ch_id, ch_name):
    text = message.text.strip()
    if not text.isdigit() or int(text) < 1:
        msg = bot.send_message(ADMIN_ID, "❌ Please send a valid number (e.g. 2).")
        bot.register_next_step_handler(msg, ask_plan_count, ch_id, ch_name)
        return
    plan_state = {"ch_id": ch_id, "ch_name": ch_name, "total": int(text), "current": 1, "plans": {}}
    ask_minutes(message, plan_state)

def ask_minutes(message, plan_state):
    msg = bot.send_message(ADMIN_ID,
        f"Plan {plan_state['current']}/{plan_state['total']}\n\nEnter duration in MINUTES (e.g. 1440 for 1 Day, 43200 for 30 Days):")
    bot.register_next_step_handler(msg, save_minutes, plan_state)

def save_minutes(message, plan_state):
    text = message.text.strip()
    if not text.isdigit() or int(text) < 1:
        msg = bot.send_message(ADMIN_ID, "❌ Please send a valid number of minutes.")
        bot.register_next_step_handler(msg, save_minutes, plan_state)
        return
    plan_state["temp_minutes"] = text
    msg = bot.send_message(ADMIN_ID, f"Got it: {text} minutes.\n\nNow enter the PRICE (numbers only, e.g. 99):")
    bot.register_next_step_handler(msg, save_price, plan_state)

def save_price(message, plan_state):
    text = message.text.strip()
    if not text.isdigit() or int(text) < 1:
        msg = bot.send_message(ADMIN_ID, "❌ Please send a valid price.")
        bot.register_next_step_handler(msg, save_price, plan_state)
        return
    minutes = plan_state.pop("temp_minutes")
    plan_state["plans"][minutes] = text
    if plan_state["current"] < plan_state["total"]:
        plan_state["current"] += 1
        ask_minutes(message, plan_state)
    else:
        finalize_channel(plan_state)

def finalize_channel(plan_state):
    try:
        ch_id = plan_state["ch_id"]
        ch_name = plan_state["ch_name"]
        plans_dict = plan_state["plans"]
        channels_col.update_one(
            {"channel_id": ch_id},
            {"$set": {"name": ch_name, "plans": plans_dict, "admin_id": ADMIN_ID}},
            upsert=True
        )
        summary_lines = []
        for mins, price in plans_dict.items():
            summary_lines.append(f"• {duration_label(mins)} — ₹{price}")
        summary = "\n".join(summary_lines)
        bot_username = bot.get_me().username
        bot.send_message(ADMIN_ID,
            f"✅ Setup Successful!\n\nPlans for *{ch_name}*:\n{summary}\n\n"
            f"Users can now access this channel via your main bot link:\n`https://t.me/{bot_username}`\n\n"
            f"Or this direct link:\n`https://t.me/{bot_username}?start={ch_id}`",
            parse_mode="Markdown")
    except Exception as e:
        bot.send_message(ADMIN_ID, f"❌ Something went wrong while saving: {e}")

# --- EDIT PRICES (NO FORWARDING NEEDED) ---

def show_plan_editor(ch_id):
    ch = channels_col.find_one({"channel_id": ch_id})
    if not ch:
        bot.send_message(ADMIN_ID, "❌ Channel not found.")
        return
    markup = InlineKeyboardMarkup()
    for mins, price in ch.get('plans', {}).items():
        markup.add(InlineKeyboardButton(f"{duration_label(mins)} — ₹{price}", callback_data=f"epplan_{ch_id}_{mins}"))
    markup.add(InlineKeyboardButton("➕ Add Plan", callback_data=f"epadd_{ch_id}"))
    markup.add(InlineKeyboardButton("✅ Done", callback_data="epdone"))
    bot.send_message(ADMIN_ID,
        f"✏️ Plans for {ch['name']}\n\nTap a plan to change its price or remove it.",
        reply_markup=markup)

@bot.message_handler(commands=['editprice'], func=is_admin)
def editprice_start(message):
    channels = list(channels_col.find({"admin_id": ADMIN_ID}))
    if not channels:
        bot.send_message(ADMIN_ID, "❌ No channels found. Use /add first.")
        return
    markup = InlineKeyboardMarkup()
    for ch in channels:
        markup.add(InlineKeyboardButton(f"📢 {ch['name']}", callback_data=f"epch_{ch['channel_id']}"))
    bot.send_message(ADMIN_ID, "Which channel's prices do you want to edit?", reply_markup=markup)

@bot.callback_query_handler(func=lambda call: call.data.startswith('epch_'))
def ep_channel(call):
    bot.answer_callback_query(call.id)
    if call.from_user.id != ADMIN_ID:
        return
    show_plan_editor(int(call.data.split('_')[1]))

@bot.callback_query_handler(func=lambda call: call.data.startswith('epplan_'))
def ep_plan(call):
    bot.answer_callback_query(call.id)
    if call.from_user.id != ADMIN_ID:
        return
    _, ch_id, mins = call.data.split('_')
    ch = channels_col.find_one({"channel_id": int(ch_id)})
    price = ch['plans'].get(mins) if ch else None
    if price is None:
        bot.send_message(ADMIN_ID, "❌ Plan not found.")
        return
    markup = InlineKeyboardMarkup()
    markup.add(InlineKeyboardButton("✏️ Change Price", callback_data=f"epprice_{ch_id}_{mins}"))
    markup.add(InlineKeyboardButton("🗑 Remove Plan", callback_data=f"epdel_{ch_id}_{mins}"))
    markup.add(InlineKeyboardButton("🔙 Back", callback_data=f"epch_{ch_id}"))
    bot.send_message(ADMIN_ID, f"Plan: {duration_label(mins)} — ₹{price}\n\nWhat do you want to do?", reply_markup=markup)

@bot.callback_query_handler(func=lambda call: call.data.startswith('epprice_'))
def ep_price_prompt(call):
    bot.answer_callback_query(call.id)
    if call.from_user.id != ADMIN_ID:
        return
    _, ch_id, mins = call.data.split('_')
    ch = channels_col.find_one({"channel_id": int(ch_id)})
    price = ch['plans'].get(mins) if ch else None
    if price is None:
        bot.send_message(ADMIN_ID, "❌ Plan not found.")
        return
    msg = bot.send_message(ADMIN_ID,
        f"Send the new price for {duration_label(mins)} (numbers only). Current price: ₹{price}\n\nSend /cancel to stop.")
    bot.register_next_step_handler(msg, save_edited_price, int(ch_id), mins)

def save_edited_price(message, ch_id, mins):
    text = _text_or_none(message)
    if text and text.startswith('/'):
        bot.send_message(ADMIN_ID, "❌ Cancelled.")
        return
    if not text or not text.isdigit() or int(text) < 1:
        msg = bot.send_message(ADMIN_ID, "❌ Please send a valid price (numbers only, e.g. 99).")
        bot.register_next_step_handler(msg, save_edited_price, ch_id, mins)
        return
    ch = channels_col.find_one({"channel_id": ch_id})
    old = ch['plans'].get(mins) if ch else None
    if old is None:
        bot.send_message(ADMIN_ID, "❌ Plan not found.")
        return
    channels_col.update_one({"channel_id": ch_id}, {"$set": {f"plans.{mins}": str(int(text))}})
    bot.send_message(ADMIN_ID,
        f"✅ Price updated: {duration_label(mins)}  ₹{old} ➜ ₹{int(text)}\n\nNew buyers see it right away.")
    show_plan_editor(ch_id)

@bot.callback_query_handler(func=lambda call: call.data.startswith('epdel_'))
def ep_delete_ask(call):
    bot.answer_callback_query(call.id)
    if call.from_user.id != ADMIN_ID:
        return
    _, ch_id, mins = call.data.split('_')
    markup = InlineKeyboardMarkup()
    markup.add(InlineKeyboardButton("✅ Yes, Remove", callback_data=f"epdelyes_{ch_id}_{mins}"))
    markup.add(InlineKeyboardButton("❌ No", callback_data=f"epch_{ch_id}"))
    bot.send_message(ADMIN_ID, f"Remove the {duration_label(mins)} plan?", reply_markup=markup)

@bot.callback_query_handler(func=lambda call: call.data.startswith('epdelyes_'))
def ep_delete_do(call):
    bot.answer_callback_query(call.id)
    if call.from_user.id != ADMIN_ID:
        return
    _, ch_id, mins = call.data.split('_')
    ch_id = int(ch_id)
    ch = channels_col.find_one({"channel_id": ch_id})
    if not ch or mins not in ch.get('plans', {}):
        bot.send_message(ADMIN_ID, "❌ Plan not found.")
        return
    if len(ch['plans']) <= 1:
        bot.send_message(ADMIN_ID, "❌ A channel needs at least one plan. Add another plan first, then remove this one.")
        show_plan_editor(ch_id)
        return
    channels_col.update_one({"channel_id": ch_id}, {"$unset": {f"plans.{mins}": ""}})
    bot.send_message(ADMIN_ID, f"✅ Removed the {duration_label(mins)} plan.")
    show_plan_editor(ch_id)

@bot.callback_query_handler(func=lambda call: call.data.startswith('epadd_'))
def ep_add_prompt(call):
    bot.answer_callback_query(call.id)
    if call.from_user.id != ADMIN_ID:
        return
    ch_id = int(call.data.split('_')[1])
    msg = bot.send_message(ADMIN_ID,
        "Send the plan duration. Examples: 1d, 7d, 30d, 12h — or minutes like 1440.\n\nSend /cancel to stop.")
    bot.register_next_step_handler(msg, add_plan_duration, ch_id)

def add_plan_duration(message, ch_id):
    text = _text_or_none(message)
    if text and text.startswith('/'):
        bot.send_message(ADMIN_ID, "❌ Cancelled.")
        return
    mins = parse_duration(text)
    if not mins:
        msg = bot.send_message(ADMIN_ID, "❌ I couldn't read that. Try something like 1d, 7d, 12h or 1440.")
        bot.register_next_step_handler(msg, add_plan_duration, ch_id)
        return
    ch = channels_col.find_one({"channel_id": ch_id})
    if not ch:
        bot.send_message(ADMIN_ID, "❌ Channel not found.")
        return
    if str(mins) in ch.get('plans', {}):
        bot.send_message(ADMIN_ID, f"⚠️ A {duration_label(mins)} plan already exists. Tap it in the list to change its price.")
        show_plan_editor(ch_id)
        return
    msg = bot.send_message(ADMIN_ID, f"Duration: {duration_label(mins)}\n\nNow send the price (numbers only):")
    bot.register_next_step_handler(msg, add_plan_price, ch_id, mins)

def add_plan_price(message, ch_id, mins):
    text = _text_or_none(message)
    if text and text.startswith('/'):
        bot.send_message(ADMIN_ID, "❌ Cancelled.")
        return
    if not text or not text.isdigit() or int(text) < 1:
        msg = bot.send_message(ADMIN_ID, "❌ Please send a valid price (numbers only, e.g. 99).")
        bot.register_next_step_handler(msg, add_plan_price, ch_id, mins)
        return
    channels_col.update_one({"channel_id": ch_id}, {"$set": {f"plans.{mins}": str(int(text))}})
    bot.send_message(ADMIN_ID, f"✅ Added: {duration_label(mins)} — ₹{int(text)}")
    show_plan_editor(ch_id)

@bot.callback_query_handler(func=lambda call: call.data == "epdone")
def ep_done(call):
    bot.answer_callback_query(call.id)
    try:
        bot.edit_message_text("✅ Done.", call.message.chat.id, call.message.message_id)
    except Exception:
        pass

# --- COUPONS (ADMIN) ---

@bot.message_handler(commands=['addcoupon'], func=is_admin)
def addcoupon_start(message):
    msg = bot.send_message(ADMIN_ID,
        "🎟 Create Coupon\n\nStep 1/4: Send the coupon code (3-20 letters/numbers), e.g. OFFER20\n\nSend /cancel to stop.")
    bot.register_next_step_handler(msg, coupon_step_code)

def coupon_step_code(message):
    text = _text_or_none(message)
    if text and text.startswith('/'):
        bot.send_message(ADMIN_ID, "❌ Cancelled.")
        return
    if not text or not re.match(r'^[A-Za-z0-9]{3,20}$', text):
        msg = bot.send_message(ADMIN_ID, "❌ Use 3-20 letters/numbers only (no spaces). Try again, or /cancel:")
        bot.register_next_step_handler(msg, coupon_step_code)
        return
    code = text.upper()
    if coupons_col.find_one({"code": code}):
        msg = bot.send_message(ADMIN_ID, "❌ That code already exists. Send a different code, or /cancel:")
        bot.register_next_step_handler(msg, coupon_step_code)
        return
    msg = bot.send_message(ADMIN_ID,
        "Step 2/4: Send the discount.\n\n• 20% → 20 percent off\n• 10 → flat ₹10 off")
    bot.register_next_step_handler(msg, coupon_step_discount, code)

def coupon_step_discount(message, code):
    text = _text_or_none(message)
    if text and text.startswith('/'):
        bot.send_message(ADMIN_ID, "❌ Cancelled.")
        return
    m = re.match(r'^(\d+)\s*(%)?$', text or "")
    if not m:
        msg = bot.send_message(ADMIN_ID, "❌ Send like 20% (percent) or 10 (flat ₹10). Try again, or /cancel:")
        bot.register_next_step_handler(msg, coupon_step_discount, code)
        return
    value = int(m.group(1))
    is_pct = bool(m.group(2))
    if value < 1 or (is_pct and value > 99):
        msg = bot.send_message(ADMIN_ID, "❌ Percent must be 1-99, and flat must be at least ₹1. Try again, or /cancel:")
        bot.register_next_step_handler(msg, coupon_step_discount, code)
        return
    ctype = 'percent' if is_pct else 'flat'
    msg = bot.send_message(ADMIN_ID,
        "Step 3/4: How long should the coupon be valid?\n\nExamples: 12h, 3d, 7d\nSend 0 for no expiry.")
    bot.register_next_step_handler(msg, coupon_step_expiry, code, ctype, value)

def coupon_step_expiry(message, code, ctype, value):
    text = _text_or_none(message)
    if text and text.startswith('/'):
        bot.send_message(ADMIN_ID, "❌ Cancelled.")
        return
    ok, expires_at = parse_expiry_input(text)
    if not ok:
        msg = bot.send_message(ADMIN_ID, "❌ Use a unit, like 12h or 3d (or 0 for no expiry). Try again, or /cancel:")
        bot.register_next_step_handler(msg, coupon_step_expiry, code, ctype, value)
        return
    msg = bot.send_message(ADMIN_ID, "Step 4/4: Maximum total uses? Send a number, or 0 for unlimited.")
    bot.register_next_step_handler(msg, coupon_step_uses, code, ctype, value, expires_at)

def coupon_step_uses(message, code, ctype, value, expires_at):
    text = _text_or_none(message)
    if text and text.startswith('/'):
        bot.send_message(ADMIN_ID, "❌ Cancelled.")
        return
    if not text or not text.isdigit():
        msg = bot.send_message(ADMIN_ID, "❌ Send a number (0 for unlimited). Try again, or /cancel:")
        bot.register_next_step_handler(msg, coupon_step_uses, code, ctype, value, expires_at)
        return
    max_uses = int(text)
    try:
        coupons_col.insert_one({
            "code": code, "type": ctype, "value": value,
            "expires_at": expires_at, "max_uses": max_uses,
            "used": 0, "used_by": [], "created_at": datetime.now()
        })
    except Exception as e:
        bot.send_message(ADMIN_ID, f"❌ Could not save the coupon: {e}")
        return
    c = coupons_col.find_one({"code": code})
    bot.send_message(ADMIN_ID,
        f"✅ Coupon created!\n\n"
        f"Code: {code}\n"
        f"Discount: {coupon_discount_text(c)}\n"
        f"Expires: {coupon_expiry_text(c)}\n"
        f"Max uses: {max_uses if max_uses else 'Unlimited'}\n"
        f"Each person can use it once.\n\n"
        f"Coupons apply to channel subscriptions (not shop items).\n"
        f"Share the code — buyers tap '🎟 Have a Coupon Code?' on the plans screen.")

@bot.message_handler(commands=['coupons'], func=is_admin)
def list_coupons(message):
    items = list(coupons_col.find({}).sort("created_at", -1).limit(20))
    if not items:
        bot.send_message(ADMIN_ID, "No coupons yet. Use /addcoupon to create one.")
        return
    now = datetime.now()
    lines = []
    markup = InlineKeyboardMarkup()
    for c in items:
        expired = c.get('expires_at') and now > c['expires_at']
        uses = f"{c.get('used', 0)}/{c['max_uses']}" if c.get('max_uses') else f"{c.get('used', 0)}/unlimited"
        status = " (EXPIRED)" if expired else ""
        lines.append(f"• {c['code']} — {coupon_discount_text(c)}{status}\n   Expires: {coupon_expiry_text(c)} | Used: {uses}")
        markup.add(InlineKeyboardButton(f"🗑 Delete {c['code']}", callback_data=f"delcoupon_{c['code']}"))
    bot.send_message(ADMIN_ID, "🎟 Coupons\n\n" + "\n\n".join(lines), reply_markup=markup)

@bot.callback_query_handler(func=lambda call: call.data.startswith('delcoupon_'))
def delete_coupon(call):
    bot.answer_callback_query(call.id)
    if call.from_user.id != ADMIN_ID:
        return
    code = call.data.split('_', 1)[1]
    coupons_col.delete_one({"code": code})
    bot.send_message(ADMIN_ID, f"🗑 Coupon {code} deleted.")

# --- COUPONS (BUYERS) ---

@bot.callback_query_handler(func=lambda call: call.data.startswith('coupon_'))
def coupon_prompt(call):
    ch_id = int(call.data.split('_')[1])
    bot.answer_callback_query(call.id)
    msg = bot.send_message(call.message.chat.id, "🎟 Send your coupon code:")
    bot.register_next_step_handler(msg, process_coupon_entry, ch_id)

def process_coupon_entry(message, ch_id):
    user_id = message.from_user.id
    text = _text_or_none(message)
    if not text or text.startswith('/'):
        bot.send_message(message.chat.id, "Coupon entry cancelled.")
    else:
        code = text.upper()
        c = coupons_col.find_one({"code": code})
        problem = coupon_problem(c, user_id)
        if problem:
            bot.send_message(message.chat.id, f"❌ {problem}")
        else:
            user_coupons[user_id] = code
            bot.send_message(message.chat.id,
                f"✅ Coupon {code} applied — {coupon_discount_text(c)}! The prices below are updated. 🎉")
    ch_data = channels_col.find_one({"channel_id": ch_id})
    if ch_data:
        show_plan_menu(message.chat.id, ch_id, ch_data)

@bot.callback_query_handler(func=lambda call: call.data.startswith('couponremove_'))
def coupon_remove(call):
    ch_id = int(call.data.split('_')[1])
    bot.answer_callback_query(call.id, "Coupon removed.")
    user_coupons.pop(call.from_user.id, None)
    ch_data = channels_col.find_one({"channel_id": ch_id})
    if ch_data:
        show_plan_menu(call.message.chat.id, ch_id, ch_data)

# --- REFERRAL ---

@bot.callback_query_handler(func=lambda call: call.data.startswith('referral_'))
def show_referral(call):
    ch_id = call.data.split('_')[1]
    user = call.from_user
    bot_username = bot.get_me().username
    ref_link = f"https://t.me/{bot_username}?start=ref_{user.id}"
    mpc = get_minutes_per_coin()
    markup = InlineKeyboardMarkup()
    markup.add(InlineKeyboardButton("🔙 Back to Plans", callback_data=f"backplans_{ch_id}"))
    bot.answer_callback_query(call.id)
    bot.send_message(call.message.chat.id,
        f"🎁 FREE SUBSCRIPTION\n\n"
        f"Your personal referral link:\n{ref_link}\n\n"
        f"📌 How it works:\n"
        f"→ Share your link with friends\n"
        f"→ When a new friend opens the bot using your link you earn 1 coin\n"
        f"→ Each friend can only give you 1 coin\n"
        f"→ No purchase needed — anyone can earn!\n\n"
        f"💰 What is a coin worth?\n"
        f"→ 1 coin = {mpc} minutes free access\n"
        f"→ 5 coins = {5*mpc} minutes\n"
        f"→ 30 coins = {30*mpc} minutes\n"
        f"→ 720 coins = {720*mpc} minutes 🔥",
        reply_markup=markup)

# --- COIN BALANCE ---

@bot.callback_query_handler(func=lambda call: call.data.startswith('coinbalance_'))
def show_coin_balance(call):
    ch_id = call.data.split('_')[1]
    user = call.from_user
    data = get_coin_data(user.id)
    coins = data.get('coins', 0)
    mpc = get_minutes_per_coin()
    worth_minutes = coins * mpc
    markup = InlineKeyboardMarkup()
    markup.add(InlineKeyboardButton("🎟 Redeem My Coins", callback_data=f"redeem_{ch_id}"))
    markup.add(InlineKeyboardButton("🔙 Back to Plans", callback_data=f"backplans_{ch_id}"))
    bot.answer_callback_query(call.id)
    bot.send_message(call.message.chat.id,
        f"💰 Your Coin Balance\n\n"
        f"🪙 Coins: {coins}\n"
        f"⏱ Worth: {worth_minutes} minutes of free access\n\n"
        f"📌 How to earn coins:\n"
        f"→ Share your referral link with friends\n"
        f"→ Each new friend who opens the bot = 1 coin\n"
        f"→ Each friend can only give you 1 coin\n\n"
        f"💡 Coin value:\n"
        f"→ 1 coin = {mpc} minutes\n"
        f"→ 5 coins = {5*mpc} minutes\n"
        f"→ 30 coins = {30*mpc} minutes\n"
        f"→ 720 coins = {720*mpc} minutes 🔥",
        reply_markup=markup)

# --- REDEEM COINS ---

@bot.callback_query_handler(func=lambda call: call.data.startswith('redeem_'))
def redeem_coins_start(call):
    ch_id = call.data.split('_')[1]
    user = call.from_user
    data = get_coin_data(user.id)
    coins = data.get('coins', 0)
    mpc = get_minutes_per_coin()
    worth_minutes = coins * mpc
    bot.answer_callback_query(call.id)
    if coins == 0:
        markup = InlineKeyboardMarkup()
        markup.add(InlineKeyboardButton("🎁 FREE SUBSCRIPTION", callback_data=f"referral_{ch_id}"))
        markup.add(InlineKeyboardButton("🔙 Back to Plans", callback_data=f"backplans_{ch_id}"))
        bot.send_message(call.message.chat.id,
            "🪙 You have 0 coins\n\n"
            "You don't have any coins yet!\n\n"
            "📌 Share your referral link with friends to earn coins and get free access!",
            reply_markup=markup)
        return
    markup = InlineKeyboardMarkup()
    markup.add(InlineKeyboardButton("🔙 Cancel", callback_data=f"backplans_{ch_id}"))
    msg = bot.send_message(call.message.chat.id,
        f"🎟 Redeem Your Coins\n\n"
        f"You currently have {coins} coins\n"
        f"Worth {worth_minutes} minutes of free access\n\n"
        f"📌 How redemption works:\n"
        f"→ Enter how many coins to redeem\n"
        f"→ Each coin = {mpc} minutes access\n"
        f"→ You'll get instant access to the channel\n"
        f"→ When time is up you'll be automatically removed\n\n"
        f"How many coins do you want to redeem? (max {coins})",
        reply_markup=markup)
    bot.register_next_step_handler(msg, process_redeem, ch_id, coins)

def process_redeem(message, ch_id, max_coins):
    user = message.from_user
    text = (message.text or "").strip()
    mpc = get_minutes_per_coin()
    markup = InlineKeyboardMarkup()
    markup.add(InlineKeyboardButton("🔙 Back to Plans", callback_data=f"backplans_{ch_id}"))
    if not text.isdigit() or int(text) < 1:
        msg = bot.send_message(message.chat.id,
            f"❌ Please send a valid number between 1 and {max_coins}.",
            reply_markup=markup)
        bot.register_next_step_handler(msg, process_redeem, ch_id, max_coins)
        return
    coins_to_use = int(text)
    if coins_to_use > max_coins:
        msg = bot.send_message(message.chat.id,
            f"❌ You only have {max_coins} coins. Please enter a number between 1 and {max_coins}.",
            reply_markup=markup)
        bot.register_next_step_handler(msg, process_redeem, ch_id, max_coins)
        return
    minutes = coins_to_use * mpc
    ch_id_int = int(ch_id)
    try:
        res = grant_access(user.id, ch_id_int, minutes, allow_bonus=False)
        coins_col.update_one({"user_id": user.id}, {"$inc": {"coins": -coins_to_use}})
        bot.send_message(message.chat.id,
            access_message("🥳 Access Granted!", minutes, res, prefix=f"🪙 Coins used: {coins_to_use}\n"))
        bot.send_message(ADMIN_ID,
            f"🪙 *Coin Redemption*\n\n"
            f"User: {user.first_name} (`{user.id}`)\n"
            f"Coins used: {coins_to_use}\n"
            f"Access: {duration_label(minutes)}",
            parse_mode="Markdown")
    except Exception as e:
        bot.send_message(message.chat.id, "❌ Something went wrong. Please contact admin.")
        bot.send_message(ADMIN_ID, f"❌ Redeem error for user {user.id}: {e}")

# --- BACK TO PLANS ---

@bot.callback_query_handler(func=lambda call: call.data.startswith('backplans_'))
def back_to_plans(call):
    ch_id = int(call.data.split('_')[1])
    ch_data = channels_col.find_one({"channel_id": ch_id})
    bot.answer_callback_query(call.id)
    if not ch_data:
        bot.send_message(call.message.chat.id, "❌ Channel not found. Please use the link again.")
        return
    show_plan_menu(call.message.chat.id, ch_id, ch_data)

# --- PAYMENT FLOW (CHANNEL SUBSCRIPTIONS) ---

@bot.callback_query_handler(func=lambda call: call.data.startswith('select_'))
def user_pays(call):
    _, ch_id, mins = call.data.split('_')
    ch_data = channels_col.find_one({"channel_id": int(ch_id)})
    plan_price = ch_data['plans'].get(mins) if ch_data else None
    if plan_price is None:
        bot.answer_callback_query(call.id, "This plan is no longer available.", show_alert=True)
        if ch_data:
            show_plan_menu(call.message.chat.id, int(ch_id), ch_data)
        return
    user_id = call.from_user.id
    orig_price = int(plan_price)
    coupon = get_user_coupon(user_id)
    final_price = apply_coupon(orig_price, coupon) if coupon else orig_price
    code = coupon['code'] if coupon else None
    unique_amount = reserve_amount(final_price, user_id, call.from_user.first_name, ch_id, mins, code, orig_price)
    if unique_amount is None:
        bot.answer_callback_query(call.id)
        bot.send_message(call.message.chat.id,
            "⏳ Many payments are in progress right now. Please try again in a minute.")
        return
    bot.answer_callback_query(call.id)
    amt_text = fmt_amount(unique_amount)
    qr_url = f"https://api.qrserver.com/v1/create-qr-code/?size=300x300&data=upi://pay?pa={UPI_ID}%26am={amt_text}%26cu=INR"
    markup = InlineKeyboardMarkup()
    markup.add(InlineKeyboardButton("✅ I Have Paid", callback_data=f"paid_{ch_id}_{mins}_{unique_amount}"))
    markup.add(InlineKeyboardButton("🔙 Choose Another Plan", callback_data=f"cancelpay_{ch_id}_{unique_amount}"))
    markup.add(InlineKeyboardButton("📞 Contact Admin", url=f"https://t.me/{CONTACT_USERNAME}"))
    if coupon:
        price_line = f"Price: ₹{orig_price} ➜ ₹{final_price} (🎟 {code})"
    else:
        price_line = f"Price: ₹{orig_price}"
    bot.send_photo(call.message.chat.id, qr_url,
        caption=(f"Plan: {duration_label(mins)}\n"
                 f"{price_line}\n"
                 f"UPI ID: {UPI_ID}\n\n"
                 f"⚠️ Please pay exactly ₹{amt_text} — this unique amount helps us verify your payment automatically. "
                 f"[ INSTANT BOT VERIFICATION AND ENTRY ]\n\n"
                 f"After paying tap 'I Have Paid' below."),
        reply_markup=markup)

@bot.callback_query_handler(func=lambda call: call.data.startswith('cancelpay_'))
def cancel_pay(call):
    """User backed out of the payment screen without paying: free the reserved amount."""
    parts = call.data.split('_')
    ch_id = int(parts[1])
    unique_amount = int(parts[2])
    entry = pending_payments.get(unique_amount)
    if entry and entry.get('user_id') == call.from_user.id and not entry.get('photo_file_id'):
        pending_payments.pop(unique_amount, None)
    bot.answer_callback_query(call.id)
    ch_data = channels_col.find_one({"channel_id": ch_id})
    if not ch_data:
        bot.send_message(call.message.chat.id, "❌ Channel not found. Please use the link again.")
        return
    show_plan_menu(call.message.chat.id, ch_id, ch_data)

@bot.callback_query_handler(func=lambda call: call.data.startswith('paid_'))
def request_proof(call):
    parts = call.data.split('_')
    ch_id = parts[1]
    mins = parts[2]
    unique_amount = int(parts[3])
    user_id = call.from_user.id

    if not owns_pending(unique_amount, user_id):
        bot.answer_callback_query(call.id)
        recent = payments_col.find_one({
            "user_id": user_id,
            "amount_paise": unique_amount,
            "timestamp": {"$gte": datetime.now() - timedelta(hours=24)}
        })
        if recent:
            bot.send_message(call.message.chat.id, "✅ Your payment was already verified! Check above for your invite link.")
            return
        # Late payer: take the screenshot and pass it to the admin for manual approval
        msg = bot.send_message(call.message.chat.id,
            "📸 Please send a screenshot of your payment as proof.\n\n"
            "The admin will verify it shortly.")
        bot.register_next_step_handler(msg, receive_late_proof, int(ch_id), mins, unique_amount)
        return

    pending_payments[unique_amount]['last_touch'] = datetime.now()
    bot.answer_callback_query(call.id)
    markup = InlineKeyboardMarkup()
    markup.add(InlineKeyboardButton("🔙 Cancel / Choose Another Plan", callback_data=f"cancelproof_{ch_id}_{unique_amount}"))
    msg = bot.send_message(call.message.chat.id,
        "📸 Please send a screenshot of your payment as proof.\n\n"
        "The bot will also try to verify automatically via email.",
        reply_markup=markup)
    bot.register_next_step_handler(msg, receive_proof, unique_amount)

@bot.callback_query_handler(func=lambda call: call.data.startswith('cancelproof_'))
def cancel_proof(call):
    parts = call.data.split('_')
    ch_id = int(parts[1])
    unique_amount = int(parts[2])
    if owns_pending(unique_amount, call.from_user.id):
        pending_payments.pop(unique_amount, None)
    bot.answer_callback_query(call.id, "Cancelled.")
    ch_data = channels_col.find_one({"channel_id": ch_id})
    if not ch_data:
        bot.send_message(call.message.chat.id, "❌ Channel not found. Please use the link again.")
        return
    show_plan_menu(call.message.chat.id, ch_id, ch_data)

def send_proof_to_admin(unique_amount, data):
    """Instantly send the screenshot to the admin with Approve/Reject buttons.
    Returns the admin message id (so it can be updated later), or None."""
    markup = InlineKeyboardMarkup()
    markup.add(InlineKeyboardButton("✅ Approve", callback_data=f"app_{data['user_id']}_{data['ch_id']}_{data['mins']}_{unique_amount}"))
    markup.add(InlineKeyboardButton("❌ Reject", callback_data=f"rej_{data['user_id']}_{unique_amount}"))
    coupon_line = f"Coupon: {data['coupon']}\n" if data.get('coupon') else ""
    caption = (f"🔔 New Payment Proof (auto-check running...)\n\n"
               f"User: {data['user_name']} ({data['user_id']})\n"
               f"Plan: {duration_label(data['mins'])}\n"
               f"Amount to match: ₹{fmt_amount(unique_amount)} (base ₹{data['price']})\n"
               f"{coupon_line}\n"
               f"If Gmail confirms it, this message updates automatically. "
               f"Otherwise verify the screenshot and tap Approve or Reject.")
    try:
        sent = bot.send_photo(ADMIN_ID, data['photo_file_id'], caption=caption, reply_markup=markup)
        return sent.message_id
    except Exception as e:
        print(f"[Admin Notify] Failed to send proof to admin: {e}")
        return None

def receive_proof(message, unique_amount):
    user = message.from_user
    if unique_amount not in pending_payments:
        bot.send_message(message.chat.id, "⚠️ This session was cancelled or already verified. Please select a plan again.")
        return
    if not message.photo:
        markup = InlineKeyboardMarkup()
        ch_id = pending_payments[unique_amount]['ch_id']
        markup.add(InlineKeyboardButton("🔙 Cancel / Choose Another Plan", callback_data=f"cancelproof_{ch_id}_{unique_amount}"))
        msg = bot.send_message(message.chat.id,
            "❌ That doesn't look like a photo. Please send a screenshot image of your payment.",
            reply_markup=markup)
        bot.register_next_step_handler(msg, receive_proof, unique_amount)
        return
    photo_file_id = message.photo[-1].file_id
    pending_payments[unique_amount]['photo_file_id'] = photo_file_id
    pending_payments[unique_amount]['timestamp'] = datetime.now()
    bot.send_message(message.chat.id,
        "⏳ Got your screenshot!\n\n"
        "The bot is verifying your payment automatically, and the admin has also been notified.\n\n"
        "✅ If verified → invite link arrives within 1 minute.\n"
        "👨‍💼 If not → admin will approve manually.\n\n"
        "Either way you're covered ❤️")
    admin_msg_id = send_proof_to_admin(unique_amount, pending_payments[unique_amount])
    if unique_amount in pending_payments:
        pending_payments[unique_amount]['admin_msg_id'] = admin_msg_id

def receive_late_proof(message, ch_id, mins, unique_amount):
    """A buyer whose payment reservation was released still sends proof: pass it to the admin."""
    user = message.from_user
    if not message.photo:
        msg = bot.send_message(message.chat.id,
            "❌ That doesn't look like a photo. Please send a screenshot image of your payment.")
        bot.register_next_step_handler(msg, receive_late_proof, ch_id, mins, unique_amount)
        return
    markup = InlineKeyboardMarkup()
    markup.add(InlineKeyboardButton("✅ Approve", callback_data=f"app_{user.id}_{ch_id}_{mins}_{unique_amount}"))
    markup.add(InlineKeyboardButton("❌ Reject", callback_data=f"rej_{user.id}_{unique_amount}"))
    caption = (f"🔔 Payment Proof (manual check needed)\n\n"
               f"User: {user.first_name} ({user.id})\n"
               f"Plan: {duration_label(mins)}\n"
               f"Amount asked: ₹{fmt_amount(unique_amount)}\n\n"
               f"This one is not auto-checked. Verify the screenshot and tap Approve or Reject.")
    try:
        bot.send_photo(ADMIN_ID, message.photo[-1].file_id, caption=caption, reply_markup=markup)
        bot.send_message(message.chat.id,
            "⏳ Got your screenshot!\n\n"
            "The admin will verify it shortly and send your invite link.\n\n"
            "Either way you're covered ❤️")
    except Exception as e:
        print(f"[Late Proof] Failed to notify admin: {e}")
        bot.send_message(message.chat.id,
            "⚠️ Something went wrong. Please contact the admin with your screenshot.",
            reply_markup=InlineKeyboardMarkup().add(
                InlineKeyboardButton("📞 Contact Admin", url=f"https://t.me/{CONTACT_USERNAME}")))

# --- MANUAL APPROVAL (CHANNEL SUBSCRIPTIONS) ---

@bot.callback_query_handler(func=lambda call: call.data.startswith('app_'))
def approve_now(call):
    parts = call.data.split('_')
    u_id, ch_id, mins = int(parts[1]), int(parts[2]), int(parts[3])
    amount_key = int(parts[4]) if len(parts) > 4 else None
    owns = amount_key is not None and owns_pending(amount_key, u_id)

    # Guard: if this payment is no longer pending, check whether it was already approved
    if amount_key is not None and not owns:
        recent = payments_col.find_one({
            "user_id": u_id,
            "amount_paise": amount_key,
            "timestamp": {"$gte": datetime.now() - timedelta(hours=24)}
        })
        if recent:
            bot.answer_callback_query(call.id, "Already approved (auto-verified or approved earlier).", show_alert=True)
            try:
                bot.edit_message_caption("✅ Already approved earlier.", call.message.chat.id, call.message.message_id)
            except Exception:
                pass
            return

    bot.answer_callback_query(call.id)
    entry = pending_payments.pop(amount_key, None) if owns else None
    try:
        if entry:
            name = entry.get('user_name', 'Unknown')
            price = entry.get('price', 0)
            coupon = entry.get('coupon')
        else:
            ch_data = channels_col.find_one({"channel_id": ch_id})
            plan_price = ch_data['plans'].get(str(mins)) if ch_data else 0
            price = price_from_amount(amount_key, plan_price)
            user_doc = all_users_col.find_one({"user_id": u_id})
            name = user_doc.get('name', 'Unknown') if user_doc else 'Unknown'
            coupon = None
        res = complete_purchase(u_id, ch_id, mins, name, price, amount_key, coupon, "🥳 Payment Approved!")
        bot.edit_message_caption(
            f"✅ Manually approved by Admin\nUser: {u_id} | Plan: {duration_label(mins)}\n{purchase_notes(res, coupon)}",
            call.message.chat.id, call.message.message_id)
    except Exception as e:
        if entry:
            pending_payments[amount_key] = entry
        bot.send_message(ADMIN_ID, f"❌ Error: {e}")

@bot.callback_query_handler(func=lambda call: call.data.startswith('rej_'))
def reject_payment(call):
    parts = call.data.split('_')
    u_id = int(parts[1])
    amount_key = int(parts[2]) if len(parts) > 2 else None
    owns = amount_key is not None and owns_pending(amount_key, u_id)

    # Guard: don't reject a payment that was already approved
    if amount_key is not None and not owns:
        recent = payments_col.find_one({
            "user_id": u_id,
            "amount_paise": amount_key,
            "timestamp": {"$gte": datetime.now() - timedelta(hours=24)}
        })
        if recent:
            bot.answer_callback_query(call.id, "This payment was already approved.", show_alert=True)
            try:
                bot.edit_message_caption("✅ Already approved earlier.", call.message.chat.id, call.message.message_id)
            except Exception:
                pass
            return

    bot.answer_callback_query(call.id)
    if owns:
        pending_payments.pop(amount_key, None)
    try:
        bot.send_message(u_id,
            "❌ Your payment could not be verified. Please contact admin if you believe this is a mistake.",
            reply_markup=InlineKeyboardMarkup().add(
                InlineKeyboardButton("📞 Contact Admin", url=f"https://t.me/{CONTACT_USERNAME}")))
    except Exception:
        pass
    try:
        bot.edit_message_caption(
            f"❌ Rejected by Admin\nUser: {u_id}",
            call.message.chat.id, call.message.message_id)
    except Exception:
        pass

@bot.callback_query_handler(func=lambda call: call.data.startswith('manage_'))
def manage_ch(call):
    ch_id = int(call.data.split('_')[1])
    ch_data = channels_col.find_one({"channel_id": ch_id})
    bot_username = bot.get_me().username
    link = f"https://t.me/{bot_username}?start={ch_id}"
    bot.edit_message_text(
        f"Settings for: *{ch_data['name']}*\n\nYour Link: `{link}`\n\nTo change prices, use /editprice.",
        call.message.chat.id, call.message.message_id, parse_mode="Markdown")

# --- EXPIRY KICKER ---

def kick_expired_users():
    now_ts = datetime.now().timestamp()
    expired = list(users_col.find({"expiry": {"$lte": now_ts}}))
    for rec in expired:
        ch_id, u_id = rec['channel_id'], rec['user_id']
        try:
            bot.ban_chat_member(ch_id, u_id)
            bot.unban_chat_member(ch_id, u_id)
        except Exception as e:
            attempts = rec.get('kick_attempts', 0) + 1
            print(f"[Kicker] Could not remove {u_id} from {ch_id} (try {attempts}): {e}")
            if attempts < 5:
                users_col.update_one({"_id": rec['_id']}, {"$set": {"kick_attempts": attempts}})
                continue
            try:
                bot.send_message(ADMIN_ID,
                    f"⚠️ Could not remove user {u_id} from {channel_name(ch_id)} after 5 tries.\n"
                    f"Check that the bot is still an admin there with permission to ban users.\nError: {e}")
            except Exception:
                pass
        expired_col.update_one(
            {"user_id": u_id, "channel_id": ch_id},
            {"$set": {"expired_at": datetime.now()}},
            upsert=True
        )
        users_col.delete_one({"_id": rec['_id']})
        try:
            pct = get_bonus_percent()
            bonus_line = (f"\n\n🎁 Renew within {BONUS_WINDOW_HOURS} hours and get {pct}% extra time FREE!") if pct > 0 else ""
            markup = InlineKeyboardMarkup()
            markup.add(InlineKeyboardButton("🔄 Renew Now", callback_data=f"viewchannel_{ch_id}"))
            markup.add(InlineKeyboardButton("🎟 Redeem My Coins", callback_data=f"redeem_{ch_id}"))
            bot.send_message(u_id,
                f"⚠️ Your subscription to {channel_name(ch_id)} has expired."
                f"{bonus_line}\n\nTap Renew to pick a plan, or use your coins for free access! 🪙",
                reply_markup=markup)
        except Exception:
            pass

# --- REMINDERS ---

def remind_expiring_users():
    """One reminder, about an hour before a subscription ends."""
    if is_bot_paused():
        return
    now = datetime.now()
    now_ts = now.timestamp()
    soon_ts = now_ts + EXPIRY_REMINDER_MINUTES * 60
    due = list(users_col.find({
        "expiry": {"$gt": now_ts, "$lte": soon_ts},
        "reminded": {"$ne": True}
    }))
    for u in due:
        try:
            users_col.update_one({"_id": u["_id"]}, {"$set": {"reminded": True}})
            left_min = max(1, int((u['expiry'] - now_ts) // 60))
            name = channel_name(u['channel_id'])
            text = (f"⏰ Your subscription ends soon!\n\n"
                    f"Channel: {name}\n"
                    f"Time left: about {duration_label(left_min)}\n\n"
                    f"Renew now and the new time is added on top of what you have left — nothing is lost. 🔄")
            markup = InlineKeyboardMarkup()
            markup.add(InlineKeyboardButton("🔄 Renew Now", callback_data=f"viewchannel_{u['channel_id']}"))
            markup.add(InlineKeyboardButton("🎟 Use My Coins", callback_data=f"redeem_{u['channel_id']}"))
            bot.send_message(u['user_id'], text, reply_markup=markup)
        except Exception as e:
            print(f"[Reminder] Could not remind {u.get('user_id')}: {e}")

def remind_abandoned_payments():
    """One gentle reminder for people who were shown the QR but never sent a payment proof."""
    if is_bot_paused():
        return
    now = datetime.now()
    for amount_key, d in list(pending_payments.items()):
        try:
            if d.get('photo_file_id') or d.get('reminded'):
                continue
            idle = (now - d.get('last_touch', d['created_at'])).total_seconds()
            if idle < ABANDON_REMINDER_MINUTES * 60:
                continue
            d['reminded'] = True
            if d.get('kind') == 'item':
                item = items_col.find_one({"_id": d.get('item_id')})
                if not item_is_live(item):
                    continue
                text = (f"👋 Still thinking about it?\n\n"
                        f"You were about to get: {item['title'][:150]} for ₹{d['price']}.\n"
                        f"Your payment amount ₹{fmt_amount(amount_key)} is still reserved for you.\n\n"
                        f"✅ Already paid? Tap \"I Have Paid\" and send your screenshot.\n"
                        f"💳 Haven't paid yet? Tap \"Show QR Again\".\n\n"
                        f"Need help? Contact the admin anytime.")
                markup = InlineKeyboardMarkup()
                markup.add(InlineKeyboardButton("✅ I Have Paid", callback_data=f"ipaid_{d['item_id']}_{amount_key}"))
                markup.add(InlineKeyboardButton("🔄 Show QR Again", callback_data=f"iselect_{d['item_id']}"))
                markup.add(InlineKeyboardButton("📞 Contact Admin", url=f"https://t.me/{CONTACT_USERNAME}"))
                bot.send_message(d['user_id'], text, reply_markup=markup)
                continue
            name = channel_name(d['ch_id'])
            text = (f"👋 Still thinking about it?\n\n"
                    f"You were about to join {name} — {duration_label(d['mins'])} for ₹{d['price']}.\n"
                    f"Your payment amount ₹{fmt_amount(amount_key)} is still reserved for you.\n\n"
                    f"✅ Already paid? Tap \"I Have Paid\" and send your screenshot.\n"
                    f"💳 Haven't paid yet? Tap \"Show QR Again\".\n\n"
                    f"Need help? Contact the admin anytime.")
            markup = InlineKeyboardMarkup()
            markup.add(InlineKeyboardButton("✅ I Have Paid", callback_data=f"paid_{d['ch_id']}_{d['mins']}_{amount_key}"))
            markup.add(InlineKeyboardButton("🔄 Show QR Again", callback_data=f"select_{d['ch_id']}_{d['mins']}"))
            markup.add(InlineKeyboardButton("📞 Contact Admin", url=f"https://t.me/{CONTACT_USERNAME}"))
            bot.send_message(d['user_id'], text, reply_markup=markup)
        except Exception as e:
            print(f"[Abandoned Reminder] Error: {e}")

# ======================= UX ADD-ON (START) =======================
# Live payment status, smart replies, edit-in-place menus, QR cleanup,
# personalized welcome, and /setlabel (rename buttons).
import re
import time
import threading
from datetime import datetime, timedelta
from decimal import Decimal

from telebot.types import InlineKeyboardMarkup, InlineKeyboardButton as _OrigButton

# ---------------------------------------------------------------------------
# Editable button labels
# ---------------------------------------------------------------------------
# Plain names (no emoji). Any button whose text, ignoring emoji/spacing/case,
# matches one of these can be renamed with /setlabel.
DEFAULT_LABELS = [
    "My Subscriptions",
    "Have a Coupon Code?",
    "FREE SUBSCRIPTION",
    "Show My Coin Balance",
    "Redeem My Coins",
    "All Channels",
    "Contact Admin",
    "I Have Paid",
    "Choose Another Plan",
    "Show QR Again",
    "Renew Now",
    "Use My Coins",
    "Cancel / Choose Another Plan",
    "Back to Plans",
    "Check Status",
    "Paid but no access?",
    "See Channels",
    "View Channels",
    "Back",
    "Get My File Again",
    "Get My Link Again",
]


def _norm(text):
    """'  ✅  I Have Paid ' -> 'i have paid' (emoji, spacing, case, dots ignored)."""
    t = re.sub(r'^[^\w]+', '', text or '')
    t = re.sub(r'[^\w?!)]+$', '', t)
    t = t.replace('.', '')
    return re.sub(r'\s+', ' ', t).strip().lower()


LABEL_KEYS = [_norm(x) for x in DEFAULT_LABELS]
LABELS = {}  # key -> custom text


class LabelButton(_OrigButton):
    """Drop-in InlineKeyboardButton that applies admin-edited labels."""

    def __init__(self, text, *args, **kwargs):
        custom = LABELS.get(_norm(text)) if isinstance(text, str) else None
        super().__init__(custom or text, *args, **kwargs)


Btn = LabelButton


def _esc(s):
    return re.sub(r'([_*`\[])', r'\\\1', str(s or ''))


# ---------------------------------------------------------------------------
# Intent keywords for free-text replies ('*' = prefix match)
# ---------------------------------------------------------------------------
INTENTS = [
    ("subs", ["my sub*", "expiry", "expire*", "validity", "renew*", "how long", "days left"]),
    ("paid", ["paid", "pay", "paying", "payment*", "screenshot*", "deduct*", "debit*",
              "money", "link", "join*", "access", "invite*", "entry", "not working",
              "not received", "didnt get", "didn't get", "verify", "verif*"]),
    ("coupon", ["coupon*", "promo*", "discount*", "offer*"]),
    ("coins", ["coin*", "refer*", "free", "earn*"]),
    ("plans", ["price*", "plan*", "cost", "rate*", "fee*", "how much", "kitna", "buy",
               "subscribe", "channel*", "amount"]),
    ("contact", ["help", "support", "admin", "contact", "problem", "issue", "complaint"]),
    ("welcome", ["hi", "hello", "hey", "hlo", "hii", "start", "menu", "namaste"]),
]


def _kw_match(kw, text):
    if kw.endswith('*'):
        return re.search(r'\b' + re.escape(kw[:-1]), text) is not None
    return re.search(r'\b' + re.escape(kw) + r'\b', text) is not None


def detect_intent(text):
    t = (text or '').lower()
    for name, kws in INTENTS:
        if any(_kw_match(k, t) for k in kws):
            return name
    return None


# ---------------------------------------------------------------------------
def ux_install(ns):
    """Hook everything into the running bot. `ns` = globals() of bot.py."""
    bot = ns['bot']
    ADMIN_ID = ns['ADMIN_ID']
    CONTACT_USERNAME = ns['CONTACT_USERNAME']
    is_admin = ns['is_admin']
    channels_col = ns['channels_col']
    users_col = ns['users_col']
    all_users_col = ns['all_users_col']
    payments_col = ns['payments_col']
    bot_state_col = ns['bot_state_col']
    pending_payments = ns['pending_payments']
    duration_label = ns['duration_label']
    fmt_amount = ns['fmt_amount']
    to_paise = ns['to_paise']
    ist_str = ns['ist_str']
    channel_name = ns['channel_name']
    get_user_coupon = ns['get_user_coupon']
    apply_coupon = ns['apply_coupon']
    coupon_discount_text = ns['coupon_discount_text']

    # ---- load saved labels & switch every button in bot.py to LabelButton
    try:
        doc = bot_state_col.find_one({"_id": "labels"})
        if doc and isinstance(doc.get("map"), dict):
            LABELS.update(doc["map"])
    except Exception as e:
        print(f"[UX] Could not load labels: {e}")
    ns['InlineKeyboardButton'] = LabelButton

    def save_labels():
        bot_state_col.update_one({"_id": "labels"}, {"$set": {"map": LABELS}}, upsert=True)

    def typing(chat_id, action='typing'):
        try:
            bot.send_chat_action(chat_id, action)
        except Exception:
            pass

    # ------------------------------------------------------------------
    # #5  Edit-in-place instead of sending a new message every time
    # ------------------------------------------------------------------
    _last_cb = {}  # chat_id -> (message_id, timestamp, is_media)

    if hasattr(bot, 'process_new_callback_query'):
        _orig_pncb = bot.process_new_callback_query

        def _track_callbacks(callbacks):
            for c in callbacks:
                try:
                    m = c.message
                    if m is not None:
                        media = bool(getattr(m, 'photo', None) or getattr(m, 'video', None)
                                     or getattr(m, 'document', None))
                        _last_cb[m.chat.id] = (m.message_id, time.time(), media)
                except Exception:
                    pass
            return _orig_pncb(callbacks)

        bot.process_new_callback_query = _track_callbacks

    def smart_show(chat_id, text, markup=None, parse_mode=None):
        """If this was triggered by a button tap, edit that message; else send new."""
        ctx = _last_cb.pop(chat_id, None)
        if ctx and (time.time() - ctx[1]) < 4:
            mid, _, media = ctx
            if not media:
                try:
                    bot.edit_message_text(text, chat_id, mid, reply_markup=markup,
                                          parse_mode=parse_mode)
                    return
                except Exception as e:
                    if 'not modified' in str(e).lower():
                        return
            else:
                try:
                    bot.delete_message(chat_id, mid)  # e.g. old QR photo
                except Exception:
                    pass
        bot.send_message(chat_id, text, reply_markup=markup, parse_mode=parse_mode)

    # ------------------------------------------------------------------
    # #9  Personalized welcome
    # ------------------------------------------------------------------
    def show_channel_list(chat_id):
        channels = list(channels_col.find({"admin_id": ADMIN_ID}))
        if not channels:
            smart_show(chat_id, "❌ No channels are available right now. Please contact the admin.")
            return
        typing(chat_id)
        rec = all_users_col.find_one({"user_id": chat_id}) or {}
        name = _esc(rec.get('name') or 'there')
        now = datetime.now()
        subs = list(users_col.find({"user_id": chat_id, "expiry": {"$gt": now.timestamp()}}))
        returning = bool(subs) or payments_col.count_documents({"user_id": chat_id}, limit=1) > 0
        text = f"👋 *Welcome back, {name}!*" if returning else f"👋 *Welcome, {name}!*"
        if subs:
            lines = []
            for s in subs:
                left = max(1, int((datetime.fromtimestamp(s['expiry']) - now).total_seconds() // 60))
                lines.append(f"• {_esc(channel_name(s['channel_id']))} — {duration_label(left)} left")
            text += "\n\n✅ *Your active subscriptions:*\n" + "\n".join(lines)
        text += "\n\nPlease select a channel below to view its plans:"
        markup = InlineKeyboardMarkup()
        for ch in channels:
            markup.add(Btn(f"📢 {ch['name']}", callback_data=f"viewchannel_{ch['channel_id']}"))
        markup.add(Btn("📋 My Subscriptions", callback_data="mysubs"))
        markup.add(Btn("❓ Paid but no access?", callback_data="uxpaid"))
        smart_show(chat_id, text, markup, "Markdown")

    def show_plan_menu(chat_id, ch_id, ch_data):
        coupon = get_user_coupon(chat_id)
        markup = InlineKeyboardMarkup()
        for p_time, p_price in ch_data['plans'].items():
            label = duration_label(p_time)
            if coupon:
                btn = f"💳 {label} - ₹{p_price} ➜ ₹{apply_coupon(p_price, coupon)}"
            else:
                btn = f"💳 {label} - ₹{p_price}"
            markup.add(Btn(btn, callback_data=f"select_{ch_id}_{p_time}"))
        if coupon:
            markup.add(Btn(f"❌ Remove coupon {coupon['code']}", callback_data=f"couponremove_{ch_id}"))
        else:
            markup.add(Btn("🎟 Have a Coupon Code?", callback_data=f"coupon_{ch_id}"))
        markup.add(Btn("🎁 FREE SUBSCRIPTION", callback_data=f"referral_{ch_id}"))
        markup.add(Btn("💰 Show My Coin Balance", callback_data=f"coinbalance_{ch_id}"))
        markup.add(Btn("🎟 Redeem My Coins", callback_data=f"redeem_{ch_id}"))
        markup.add(Btn("❓ Paid but no access?", callback_data="uxpaid"))
        markup.add(Btn("🔙 All Channels", callback_data="channellist_back"))
        markup.add(Btn("📞 Contact Admin", url=f"https://t.me/{CONTACT_USERNAME}"))
        desc = ch_data.get("description", "")
        text = f"Welcome!\n\nYou are joining: *{ch_data['name']}*"
        if desc:
            text += f"\n\n📋 *About this channel:*\n{desc}"
        if coupon:
            text += f"\n\n🎟 Coupon applied: {coupon['code']} ({coupon_discount_text(coupon)})"
        text += "\n\nPlease select a subscription plan below:"
        smart_show(chat_id, text, markup, "Markdown")

    def show_my_subs(chat_id, user_id):
        typing(chat_id)
        now = datetime.now()
        subs = list(users_col.find({"user_id": user_id, "expiry": {"$gt": now.timestamp()}}))
        if not subs:
            m = InlineKeyboardMarkup()
            m.add(Btn("📢 See Channels", callback_data="channellist_back"))
            smart_show(chat_id, "📋 You don't have any active subscriptions right now.\n\n"
                                "Tap See Channels to browse.", m)
            return
        lines = []
        markup = InlineKeyboardMarkup()
        for s in subs:
            exp = datetime.fromtimestamp(s['expiry'])
            left = max(1, int((exp - now).total_seconds() // 60))
            name = channel_name(s['channel_id'])
            lines.append(f"• {name}\n   ⏳ {duration_label(left)} left (until {ist_str(exp)})")
            markup.add(Btn(f"🔄 Renew {name}"[:60], callback_data=f"viewchannel_{s['channel_id']}"))
        markup.add(Btn("🔙 All Channels", callback_data="channellist_back"))
        smart_show(chat_id, "📋 Your Subscriptions\n\n" + "\n\n".join(lines) +
                   "\n\nRenewing adds time on top of what you have left.", markup)

    ns['show_channel_list'] = show_channel_list
    ns['show_plan_menu'] = show_plan_menu
    ns['show_my_subs'] = show_my_subs

    # ------------------------------------------------------------------
    # #4  "Paid but no access?" self-diagnosis
    # ------------------------------------------------------------------
    def diagnose(chat_id, user_id):
        typing(chat_id)
        now = datetime.now()
        lines = []
        for amt, d in list(pending_payments.items()):
            if d.get('user_id') != user_id:
                continue
            if d.get('photo_file_id'):
                lines.append(f"⏳ ₹{fmt_amount(amt)} — screenshot received. The bot checks the bank "
                             f"email every minute and the admin has been notified. Your invite link "
                             f"will arrive here automatically.")
            else:
                lines.append(f"🧾 ₹{fmt_amount(amt)} — amount reserved but no screenshot yet. "
                             f"If you already paid, open the QR message, tap *I Have Paid* and send "
                             f"your screenshot.")
        recent = list(payments_col.find({"user_id": user_id,
                                         "timestamp": {"$gte": now - timedelta(hours=24)}})
                      .sort("timestamp", -1).limit(3))
        for p in recent:
            lines.append(f"✅ ₹{fmt_amount(p.get('amount_paise', p['price']))} verified for "
                         f"{channel_name(p['channel_id'])} ({duration_label(p['mins'])}). "
                         f"Your invite link was sent in this chat — scroll up, or check My Subscriptions.")
        if lines:
            text = "🔎 Here is what I found for your account:\n\n" + "\n\n".join(lines)
        else:
            text = ("🔎 I couldn't find any payment in progress or verified in the last 24 hours "
                    "for your account.\n\nIf you paid, please contact the admin with your screenshot.")
        m = InlineKeyboardMarkup()
        m.add(Btn("📋 My Subscriptions", callback_data="mysubs"))
        m.add(Btn("📞 Contact Admin", url=f"https://t.me/{CONTACT_USERNAME}"))
        smart_show(chat_id, text, m)

    @bot.callback_query_handler(func=lambda c: c.data == "uxpaid")
    def uxpaid_cb(call):
        bot.answer_callback_query(call.id)
        diagnose(call.message.chat.id, call.from_user.id)

    # ------------------------------------------------------------------
    # #6  Delete the QR once verified (track QR messages by amount)
    # ------------------------------------------------------------------
    QR_MSGS = {}  # amount_paise -> (chat_id, message_id, time)
    _orig_send_photo = bot.send_photo

    def send_photo(chat_id, photo, *args, **kwargs):
        cap = kwargs.get('caption') or ''
        m = re.search(r'pay exactly ₹\s*([\d.]+)', cap)
        if m:
            typing(chat_id, 'upload_photo')  # #2
        sent = _orig_send_photo(chat_id, photo, *args, **kwargs)
        if m:
            try:
                QR_MSGS[to_paise(m.group(1))] = (chat_id, sent.message_id, time.time())
                for k in [k for k, v in QR_MSGS.items() if time.time() - v[2] > 172800]:
                    QR_MSGS.pop(k, None)
            except Exception:
                pass
        return sent

    bot.send_photo = send_photo

    # ------------------------------------------------------------------
    # #1  Live payment status message
    # ------------------------------------------------------------------
    STATUS = {}  # amount_paise -> (chat_id, message_id, user_id)

    def status_text(amount, user_id):
        """Returns (text, is_final)."""
        e = pending_payments.get(amount)
        now = datetime.now()
        if e and e.get('user_id') == user_id:
            if e.get('photo_file_id'):
                left = int((e['timestamp'] + timedelta(minutes=ns['PROOF_HOLD_MINUTES']) - now)
                           .total_seconds() // 60)
                return (f"🔍 *Verifying your payment of ₹{fmt_amount(amount)}*\n\n"
                        f"✅ Screenshot received\n🔄 Checking bank email automatically (every minute)\n"
                        f"👨‍💼 Admin also notified\n\n"
                        f"⏱ Your amount stays reserved for about {duration_label(max(1, left))}."), False
            left = int((e.get('last_touch', e['created_at']) + timedelta(minutes=ns['UNPAID_HOLD_MINUTES'])
                        - now).total_seconds() // 60)
            return (f"⏳ *Waiting for your screenshot* (₹{fmt_amount(amount)})\n\n"
                    f"Pay exactly this amount, then send the screenshot here.\n"
                    f"⏱ Reserved for about {duration_label(max(1, left))}."), False
        paid = payments_col.find_one({"user_id": user_id, "amount_paise": amount,
                                      "timestamp": {"$gte": now - timedelta(hours=24)}})
        if paid:
            return ("✅ *Payment verified!*\n\nYour invite link was sent in this chat. "
                    "Check My Subscriptions anytime."), True
        return ("⚠️ *This payment session has ended.*\n\nIt was cancelled, expired or rejected. "
                "If you already paid, tap *Paid but no access?* or contact the admin."), True

    def status_markup(amount, final):
        m = InlineKeyboardMarkup()
        if final:
            m.add(Btn("📋 My Subscriptions", callback_data="mysubs"))
        else:
            m.add(Btn("🔄 Check Status", callback_data=f"uxst_{amount}"))
        m.add(Btn("❓ Paid but no access?", callback_data="uxpaid"))
        m.add(Btn("📞 Contact Admin", url=f"https://t.me/{CONTACT_USERNAME}"))
        return m

    _status_last = {}

    def refresh_status(amount):
        info = STATUS.get(amount)
        if not info:
            return True
        chat_id, mid, uid = info
        text, final = status_text(amount, uid)
        if _status_last.get(amount) != text:
            try:
                bot.edit_message_text(text, chat_id, mid, reply_markup=status_markup(amount, final),
                                      parse_mode="Markdown")
                _status_last[amount] = text
            except Exception as e:
                if 'not modified' not in str(e).lower():
                    print(f"[UX] status edit failed: {e}")
        if final:
            STATUS.pop(amount, None)
            _status_last.pop(amount, None)
        return final

    def _poll_status(amount):
        for _ in range(120):  # ~30 minutes
            time.sleep(15)
            try:
                if refresh_status(amount):
                    return
            except Exception as e:
                print(f"[UX] poll error: {e}")
        STATUS.pop(amount, None)
        _status_last.pop(amount, None)

    def start_status(chat_id, user_id, amount):
        text, final = status_text(amount, user_id)
        sent = bot.send_message(chat_id, text, reply_markup=status_markup(amount, final),
                                parse_mode="Markdown")
        if not final:
            STATUS[amount] = (chat_id, sent.message_id, user_id)
            _status_last[amount] = text
            threading.Thread(target=_poll_status, args=(amount,), daemon=True).start()

    @bot.callback_query_handler(func=lambda c: c.data.startswith('uxst_'))
    def uxst_cb(call):
        try:
            amount = int(call.data.split('_')[1])
        except Exception:
            bot.answer_callback_query(call.id)
            return
        text, final = status_text(amount, call.from_user.id)
        if _status_last.get(amount) == text and not final:
            bot.answer_callback_query(call.id, "Still verifying — no change yet. You'll be notified "
                                               "the moment it's approved.", show_alert=True)
            return
        bot.answer_callback_query(call.id)
        if amount in STATUS:
            refresh_status(amount)
        else:
            try:
                bot.edit_message_text(text, call.message.chat.id, call.message.message_id,
                                      reply_markup=status_markup(amount, final), parse_mode="Markdown")
            except Exception:
                pass

    # wrap receive_proof -> start the live status after the screenshot is accepted
    _orig_receive_proof = ns['receive_proof']

    def receive_proof(message, unique_amount):
        _orig_receive_proof(message, unique_amount)
        try:
            e = pending_payments.get(unique_amount)
            if e and e.get('photo_file_id') and e.get('user_id') == message.from_user.id:
                start_status(message.chat.id, message.from_user.id, unique_amount)
        except Exception as ex:
            print(f"[UX] status start failed: {ex}")

    ns['receive_proof'] = receive_proof

    # wrap complete_purchase -> delete QR + flip status to "verified"
    _orig_complete = ns['complete_purchase']

    def complete_purchase(u_id, ch_id, mins, user_name, price, amount_paise, coupon, title):
        res = _orig_complete(u_id, ch_id, mins, user_name, price, amount_paise, coupon, title)
        try:
            qr = QR_MSGS.pop(int(amount_paise), None) if amount_paise is not None else None
            if qr:
                try:
                    bot.delete_message(qr[0], qr[1])
                except Exception:
                    pass
            if amount_paise is not None and int(amount_paise) in STATUS:
                refresh_status(int(amount_paise))
        except Exception as ex:
            print(f"[UX] post-purchase cleanup failed: {ex}")
        return res

    ns['complete_purchase'] = complete_purchase

    _orig_deliver_item = ns['deliver_item']

    def deliver_item(u_id, item, user_name, price, amount_paise):
        res = _orig_deliver_item(u_id, item, user_name, price, amount_paise)
        try:
            qr = QR_MSGS.pop(int(amount_paise), None) if amount_paise is not None else None
            if qr:
                try:
                    bot.delete_message(qr[0], qr[1])
                except Exception:
                    pass
        except Exception as ex:
            print(f"[UX] item QR cleanup failed: {ex}")
        return res

    ns['deliver_item'] = deliver_item

    # ------------------------------------------------------------------
    # #3  Smart fallback replies (registered last, so commands win)
    # ------------------------------------------------------------------
    def menu_markup():
        m = InlineKeyboardMarkup()
        m.add(Btn("📢 See Channels", callback_data="channellist_back"))
        m.add(Btn("📋 My Subscriptions", callback_data="mysubs"))
        m.add(Btn("❓ Paid but no access?", callback_data="uxpaid"))
        m.add(Btn("📞 Contact Admin", url=f"https://t.me/{CONTACT_USERNAME}"))
        return m

    @bot.message_handler(content_types=['text'],
                         func=lambda m: m.chat.type == 'private'
                         and m.from_user.id != ADMIN_ID
                         and bool(m.text) and not m.text.startswith('/'))
    def fallback(message):
        chat_id, uid = message.chat.id, message.from_user.id
        typing(chat_id)
        try:
            if ns['is_bot_paused']():
                bot.send_message(chat_id, f"🔴 Bot is currently paused.\n\n{ns['get_pause_message']()}")
                return
        except Exception:
            pass
        intent = detect_intent(message.text)
        if intent == 'subs':
            show_my_subs(chat_id, uid)
        elif intent == 'paid':
            diagnose(chat_id, uid)
        elif intent in ('plans', 'welcome'):
            show_channel_list(chat_id)
        elif intent == 'coupon':
            bot.send_message(chat_id, "🎟 To use a coupon: open a channel, tap *Have a Coupon Code?* "
                                      "and send your code. The discounted price shows on the plans.",
                             parse_mode="Markdown", reply_markup=menu_markup())
        elif intent == 'coins':
            bot.send_message(chat_id, "🪙 Share your referral link to earn coins and redeem them for free "
                                      "access. Open a channel and tap *FREE SUBSCRIPTION* to get your link.",
                             parse_mode="Markdown", reply_markup=menu_markup())
        elif intent == 'contact':
            bot.send_message(chat_id, "📞 Tap below to reach the admin — or pick an option:",
                             reply_markup=menu_markup())
        else:
            bot.send_message(chat_id, "🤔 I didn't quite get that. Here's what I can help with:",
                             reply_markup=menu_markup())

    # ------------------------------------------------------------------
    # /setlabel  (admin): rename buttons
    # ------------------------------------------------------------------
    def label_list(chat_id):
        m = InlineKeyboardMarkup()
        for i, (key, default) in enumerate(zip(LABEL_KEYS, DEFAULT_LABELS)):
            cur = LABELS.get(key)
            m.add(_OrigButton(f"{'✏️ ' if cur else ''}{i + 1}. {cur or default}"[:60],
                              callback_data=f"uxlbl_{i}"))
        bot.send_message(chat_id,
                         "🏷 *Edit Button Labels*\n\nTap a button to rename it. ✏️ = already customised.\n"
                         "_Plan buttons (with prices) and channel names can't be renamed here._",
                         reply_markup=m, parse_mode="Markdown")

    @bot.message_handler(commands=['setlabel'], func=is_admin)
    def setlabel_cmd(message):
        label_list(message.chat.id)

    @bot.callback_query_handler(func=lambda c: c.data.startswith('uxlbl_') and c.from_user.id == ADMIN_ID)
    def label_pick(call):
        idx = int(call.data.split('_')[1])
        bot.answer_callback_query(call.id)
        key, default = LABEL_KEYS[idx], DEFAULT_LABELS[idx]
        msg = bot.send_message(call.message.chat.id,
                               f"Button: *{default}*\nCurrent: *{LABELS.get(key) or default}*\n\n"
                               f"Send the new text (emoji allowed, max 60 chars).\n"
                               f"Send `reset` to restore the original, or /cancel to stop.",
                               parse_mode="Markdown")
        bot.register_next_step_handler(msg, label_save, idx)

    def label_save(message, idx):
        txt = (message.text or "").strip()
        if not txt or txt.startswith('/'):
            bot.send_message(message.chat.id, "Cancelled.")
            return
        key = LABEL_KEYS[idx]
        if txt.lower() == 'reset':
            LABELS.pop(key, None)
        elif len(txt) > 60:
            msg = bot.send_message(message.chat.id, "Too long (max 60). Send a shorter label:")
            bot.register_next_step_handler(msg, label_save, idx)
            return
        else:
            LABELS[key] = txt
        save_labels()
        bot.send_message(message.chat.id, "✅ Saved. Users see the new label the next time the "
                                          "button appears.")
        label_list(message.chat.id)

    print("[UX] ux_install done")
# ======================== UX ADD-ON (END) ========================

# --- STARTUP ---
if __name__ == '__main__':
    # One-time cleanup: old records were saved by Gmail position numbers (1, 2, 3...), which shift
    # when emails are deleted and wrongly blocked new payment emails. Remove them.
    try:
        removed_old = processed_emails_col.delete_many({"_id": {"$regex": r"^\d+$"}}).deleted_count
        if removed_old:
            print(f"[Startup] Removed {removed_old} old number-based email records")
    except Exception as e:
        print(f"[Startup] Could not clean old email records: {e}")
    try:
        ux_install(globals())
    except Exception as e:
        print(f"[UX] Not loaded: {e}")
    keep_alive()
    scheduler = BackgroundScheduler()
    scheduler.add_job(kick_expired_users, 'interval', minutes=1)
    scheduler.add_job(check_gmail_payments, 'interval', minutes=1)
    scheduler.add_job(remind_expiring_users, 'interval', minutes=1)
    scheduler.add_job(remind_abandoned_payments, 'interval', minutes=1)
    scheduler.add_job(cleanup_expired_payments, 'interval', minutes=5)
    scheduler.start()
    bot.remove_webhook()
    print("Bot is running...")
    bot.infinity_polling(timeout=20, long_polling_timeout=10)