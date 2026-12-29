//! Numbers, times and texts as the pages show them.

use alloc::borrow::ToOwned;
use alloc::format;
use alloc::string::{String, ToString};
use time::OffsetDateTime;

/// How long ago `seconds` is, as Reddit says it.
pub(super) fn ago(seconds: i64) -> String {
    let (minute, hour, day) = (60, 3600, 86400);
    let (month, year) = (30 * day, 365 * day);
    match seconds {
        s if s < minute => "just now".to_owned(),
        s if s < hour => format!("{} min. ago", s / minute),
        s if s < day => format!("{} hr. ago", s / hour),
        s if s < 2 * day => "1 day ago".to_owned(),
        s if s < month => format!("{} days ago", s / day),
        s if s < year => format!("{} mo. ago", s / month),
        s => format!("{} yr. ago", s / year),
    }
}

/// The same as the comments of a post have it, like `22h ago`.
pub(super) fn ago_short(seconds: i64) -> String {
    let (minute, hour, day) = (60, 3600, 86400);
    let (month, year) = (30 * day, 365 * day);
    let (unit, letter) = match seconds {
        s if s < minute => return "just now".to_owned(),
        s if s < hour => (minute, "m"),
        s if s < day => (hour, "h"),
        s if s < month => (day, "d"),
        s if s < year => (month, "mo"),
        _ => (year, "y"),
    };
    format!("{}{letter} ago", seconds / unit)
}

/// The day of `time`, like `Dec 28, 2026`.
pub(super) fn date(time: i64) -> String {
    let made = OffsetDateTime::from_unix_timestamp(time).ok();
    made.map_or_else(String::new, |made| {
        let month = made.month().to_string();
        format!("{} {}, {}", &month[..3], made.day(), made.year())
    })
}

/// `number` in at most five letters, like `48.2K`.
pub(super) fn compact(number: i64) -> String {
    let size = number.unsigned_abs();
    let sign = if number < 0 { "-" } else { "" };
    let (unit, letter) = match size {
        0..1_000 => return number.to_string(),
        1_000..1_000_000 => (1_000, 'K'),
        _ => (1_000_000, 'M'),
    };
    let (whole, tenth) = (size / unit, size % unit * 10 / unit);
    if whole < 100 && tenth > 0 {
        format!("{sign}{whole}.{tenth}{letter}")
    } else {
        format!("{sign}{whole}{letter}")
    }
}

/// `count` with the word for it, like `1 vote` and `48.2K votes`.
pub(super) fn counted(count: i64, word: &str) -> String {
    let end = if count == 1 { "" } else { "s" };
    format!("{} {word}{end}", compact(count))
}

/// `number` with all its digits, like `48,210`.
pub(super) fn whole_number(number: i64) -> String {
    let digits = number.unsigned_abs().to_string();
    let mut shown = String::from(if number < 0 { "-" } else { "" });
    for (place, digit) in digits.chars().enumerate() {
        if place > 0 && (digits.len() - place).is_multiple_of(3) {
            shown.push(',');
        }
        shown.push(digit);
    }
    shown
}

/// How much of a text a list shows, in characters. The style cuts it further,
/// to whole lines.
const PREVIEW: usize = 700;

/// The beginning of `text`, for a list.
pub(super) fn short(text: &str) -> String {
    match text.char_indices().nth(PREVIEW) {
        Some((end, _)) => format!("{}…", &text[..end]),
        None => text.to_owned(),
    }
}

/// `text` with a capital letter first.
pub(super) fn capital(text: &str) -> String {
    let mut letters = text.chars();
    let first = letters.next().map(|c| c.to_ascii_uppercase());
    first.into_iter().chain(letters).collect()
}

/// The same with a full stop last.
pub(super) fn sentence(text: &str) -> String {
    let text = capital(text);
    let end = if text.ends_with(['.', '?', '!']) {
        ""
    } else {
        "."
    };
    text + end
}

/// `text` for a place in HTML, in quotes or not.
pub(super) fn escape(text: &str) -> String {
    text.replace('&', "&amp;")
        .replace('<', "&lt;")
        .replace('>', "&gt;")
        .replace('"', "&quot;")
}
