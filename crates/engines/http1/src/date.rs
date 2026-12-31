//! UTC readings for HTTP date fields.

/// The last decimal digit of a nonnegative number.
const fn digit(value: u64) -> u8 {
    b'0' + (value % 10) as u8
}

/// Format Unix seconds as IMF-fixdate (RFC 9110 section 5.6.7).
///
/// Returns `None` outside the encoder's calendar, 1900 through 9999.
/// Unix time counts 86,400 seconds in every day. Convert the engine's
/// clock ticks to UTC seconds before calling this from [`crate::Clock`].
#[must_use]
pub const fn http_date(unix_seconds: i64) -> Option<[u8; 29]> {
    if unix_seconds < -2_208_988_800 || unix_seconds > 253_402_300_799 {
        return None;
    }
    // 1 January 1900 was a Monday.
    let seconds = (unix_seconds + 2_208_988_800) as u64;
    let days = seconds / 86_400;
    let weekday = match days % 7 {
        0 => *b"Mon",
        1 => *b"Tue",
        2 => *b"Wed",
        3 => *b"Thu",
        4 => *b"Fri",
        5 => *b"Sat",
        _ => *b"Sun",
    };

    // Count from 1 March of year zero. February then ends each year.
    // A Gregorian cycle has 146,097 days. Correct the year estimate at
    // four-year, century and cycle boundaries.
    let since_march = days + 693_901;
    let cycle_day = since_march % 146_097;
    let years = (cycle_day - cycle_day / 1460 + cycle_day / 36_524 - cycle_day / 146_096) / 365;
    let day_of_year = cycle_day - (365 * years + years / 4 - years / 100);
    // Each five-month group starting in March or August has 153 days.
    let m = (5 * day_of_year + 2) / 153;
    let day = day_of_year - (153 * m + 2) / 5 + 1;
    let year = since_march / 146_097 * 400 + years + (m >= 10) as u64;
    let month = match m {
        0 => *b"Mar",
        1 => *b"Apr",
        2 => *b"May",
        3 => *b"Jun",
        4 => *b"Jul",
        5 => *b"Aug",
        6 => *b"Sep",
        7 => *b"Oct",
        8 => *b"Nov",
        9 => *b"Dec",
        10 => *b"Jan",
        _ => *b"Feb",
    };
    let hour = seconds / 3600 % 24;
    let minute = seconds / 60 % 60;
    let second = seconds % 60;
    Some([
        weekday[0],
        weekday[1],
        weekday[2],
        b',',
        b' ',
        digit(day / 10),
        digit(day),
        b' ',
        month[0],
        month[1],
        month[2],
        b' ',
        digit(year / 1000),
        digit(year / 100),
        digit(year / 10),
        digit(year),
        b' ',
        digit(hour / 10),
        digit(hour),
        b':',
        digit(minute / 10),
        digit(minute),
        b':',
        digit(second / 10),
        digit(second),
        b' ',
        b'G',
        b'M',
        b'T',
    ])
}
