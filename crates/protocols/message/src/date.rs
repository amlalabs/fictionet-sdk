use crate::{Error, address::clean};
use core::{fmt, str::FromStr};

const MONTHS: [&str; 12] = [
    "Jan", "Feb", "Mar", "Apr", "May", "Jun", "Jul", "Aug", "Sep", "Oct", "Nov", "Dec",
];
const DAYS: [&str; 7] = ["Sun", "Mon", "Tue", "Wed", "Thu", "Fri", "Sat"];

/// A civil time with a numeric offset in minutes. None means -0000.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Date {
    /// Full year.
    pub year: u32,
    /// January is one.
    pub month: u8,
    /// Day of the month.
    pub day: u8,
    /// Hour on a 24 hour clock.
    pub hour: u8,
    /// Minute of the hour.
    pub minute: u8,
    /// Second, including 60.
    pub second: u8,
    /// Minutes east of UTC.
    pub offset: Option<i16>,
}

fn zone(s: &str) -> Result<Option<i16>, Error> {
    let upper = s.to_ascii_uppercase();
    let minutes = match upper.as_str() {
        "-0000" => return Ok(None),
        "UT" | "UTC" | "GMT" => 0,
        "EDT" => -240,
        "EST" | "CDT" => -300,
        "CST" | "MDT" => -360,
        "MST" | "PDT" => -420,
        "PST" => -480,
        _ if s.len() == 1 && s.as_bytes()[0].is_ascii_alphabetic() && upper != "J" => {
            return Ok(None);
        }
        _ => {
            if s.len() != 5 || !s.starts_with(['+', '-']) {
                return Err(Error::Date);
            }
            let n = s.parse::<i16>().map_err(|_| Error::Date)?;
            if (n % 100).abs() >= 60 {
                return Err(Error::Date);
            }
            n / 100 * 60 + n % 100
        }
    };
    Ok(Some(minutes))
}

fn num<T: FromStr>(s: &str) -> Result<T, Error> {
    s.parse().map_err(|_| Error::Date)
}

impl FromStr for Date {
    type Err = Error;
    fn from_str(s: &str) -> Result<Self, Error> {
        let text = clean(s, false).replace(',', " ");
        let mut words = text.split_ascii_whitespace();
        let first = words.next().ok_or(Error::Date)?;
        let (weekday, day) = if first.as_bytes()[0].is_ascii_alphabetic() {
            (Some(first), words.next().ok_or(Error::Date)?)
        } else {
            (None, first)
        };
        let mon = words.next().ok_or(Error::Date)?;
        let month = MONTHS
            .iter()
            .position(|m| m.eq_ignore_ascii_case(mon))
            .ok_or(Error::Date)?
            + 1;
        let y = words.next().ok_or(Error::Date)?;
        let mut year: u32 = num(y)?;
        if y.len() == 2 && year < 50 {
            year += 2000;
        } else if y.len() == 2 || y.len() == 3 {
            year += 1900;
        }
        let mut parts = words.next_back().ok_or(Error::Date)?;
        let offset = zone(parts)?;
        let time = words.collect::<alloc::string::String>();
        let mut hms = time.split(':');
        parts = hms.next().ok_or(Error::Date)?;
        let date = Self {
            year,
            month: month as u8,
            day: num(day)?,
            hour: num(parts)?,
            minute: num(hms.next().ok_or(Error::Date)?)?,
            second: num(hms.next().unwrap_or("0"))?,
            offset,
        };
        let dow = date.weekday()?;
        if hms.next().is_some() || weekday.is_some_and(|w| !w.eq_ignore_ascii_case(dow)) {
            return Err(Error::Date);
        }
        Ok(date)
    }
}

impl Date {
    pub(crate) fn weekday(self) -> Result<&'static str, Error> {
        let year = u64::from(self.year);
        if year < 1900
            || self.hour >= 24
            || self.minute >= 60
            || self.second > 60
            || self.offset.is_some_and(|v| v.unsigned_abs() >= 6000)
        {
            return Err(Error::Date);
        }
        let leap = year % 4 == 0 && (year % 100 != 0 || year % 400 == 0);
        let lengths = [
            31,
            28 + u8::from(leap),
            31,
            30,
            31,
            30,
            31,
            31,
            30,
            31,
            30,
            31,
        ];
        let m = usize::from(self.month);
        if m == 0 || m > 12 || self.day == 0 || self.day > lengths[m - 1] {
            return Err(Error::Date);
        }
        let y = year - 1;
        let mut days = y * 365 + y / 4 - y / 100 + y / 400 + u64::from(self.day);
        for &n in &lengths[..m - 1] {
            days += u64::from(n);
        }
        Ok(DAYS[(days % 7) as usize])
    }
}

impl fmt::Display for Date {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let Ok(dow) = self.weekday() else {
            return f.write_str("invalid date");
        };
        let sign = if self.offset.is_some_and(|v| v >= 0) {
            '+'
        } else {
            '-'
        };
        let n = self.offset.unwrap_or_default().unsigned_abs();
        write!(
            f,
            "{dow}, {} {} {} {:02}:{:02}:{:02} {sign}{:02}{:02}",
            self.day,
            MONTHS[usize::from(self.month) - 1],
            self.year,
            self.hour,
            self.minute,
            self.second,
            n / 60,
            n % 60
        )
    }
}
