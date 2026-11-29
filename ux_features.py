"""
ux_features.py - UX add-on for the subscription bot.

Usage (in bot.py, inside `if __name__ == '__main__':`, BEFORE keep_alive()):

    import ux_features
    ux_features.install(globals())
"""
import re
import time
import threading
from datetime import datetime, timedelta
from decimal import Decimal

from telebot.types import InlineKeyboardMarkup, InlineKeyboardButton as _OrigButton

# ---------------------------------------------------------------------------
# Editable button labels
# ---------------------------------------------------------------------------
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
    "Plans",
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
def install(ns):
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
    # Edit-in-place instead of sending a new message every time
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
    # Personalized welcome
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
        markup.add(Btn("🪙 Redeem My Coins", callback_data=f"redeem_{ch_id}"))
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
            m.add(Btn("📢 Plans", callback_data="channellist_back"))
            smart_show(chat_id, "📋 You don't have any active subscriptions right now.\n\n"
                                "Tap Plans to see the channels.", m)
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
    # "Paid but no access?" self-diagnosis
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
    # Delete the QR once verified (track QR messages by amount)
    # ------------------------------------------------------------------
    QR_MSGS = {}  # amount_paise -> (chat_id, message_id, time)
    _orig_send_photo = bot.send_photo

    def send_photo(chat_id, photo, *args, **kwargs):
        cap = kwargs.get('caption') or ''
        m = re.search(r'pay exactly ₹\s*([\d.]+)', cap)
        if m:
            typing(chat_id, 'upload_photo')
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
    # Live payment status message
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

    # ------------------------------------------------------------------
    # Smart fallback replies (registered last, so commands win)
    # ------------------------------------------------------------------
    def menu_markup():
        m = InlineKeyboardMarkup()
        m.add(Btn("📢 Plans", callback_data="channellist_back"))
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

    print("[UX] ux_features installed")