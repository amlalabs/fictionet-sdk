use fictionet_simd::{self as simd, plain, plain::Bytes};

use crate::encode::Writer;
use crate::{Error, Order, Spelling};

const fn byte(bytes: &[u8], at: usize) -> Result<u8, Error> {
    if at >= bytes.len() {
        return Err(Error::Syntax);
    }
    Ok(bytes[at])
}

const fn is_digit(value: u8) -> bool {
    (value >= b'0') & (value <= b'9')
}

const fn plain_string_byte(value: u8) -> bool {
    matches!(value, 0x20..=0x7f) && value != b'"' && value != b'\\'
}

#[inline]
fn special_mask(block: Bytes<16>) -> u64 {
    let escapes = simd::or_16(
        simd::eq_16(block, plain::splat(b'"')),
        simd::eq_16(block, plain::splat(b'\\')),
    );
    let non_plain = simd::or_16(simd::lt_16(block, plain::splat(0x20)), block);
    simd::mask(simd::or_16(escapes, non_plain))
}

#[inline]
fn first_special(bytes: &[u8], mut at: usize) -> usize {
    while let Some(block) = plain::load::<16>(bytes, at) {
        let bits = special_mask(block);
        if bits != 0 {
            return at + plain::lowest(bits) as usize;
        }
        at += 16;
    }
    at
}

#[inline]
fn vector_plain_prefix(
    bytes: &[u8],
    at: usize,
    string_bytes_max: usize,
    decoded_bytes: usize,
) -> (usize, usize) {
    if !simd::FAST {
        return (at, decoded_bytes);
    }
    let end = first_special(bytes, at);
    let count = end - at;
    if count > string_bytes_max.saturating_sub(decoded_bytes) {
        return (at, decoded_bytes);
    }
    (end, decoded_bytes + count)
}

#[inline]
fn scan_plain_run(
    bytes: &[u8],
    mut at: usize,
    string_bytes_max: usize,
    mut decoded_bytes: usize,
) -> Result<(usize, usize), Error> {
    let (end, count) = vector_plain_prefix(bytes, at, string_bytes_max, decoded_bytes);
    at = end;
    decoded_bytes = count;
    while at < bytes.len() {
        if !plain_string_byte(bytes[at]) {
            break;
        }
        decoded_bytes += 1;
        if decoded_bytes > string_bytes_max {
            return Err(Error::StringLimit);
        }
        at += 1;
    }
    Ok((at, decoded_bytes))
}

pub fn scan_string(
    bytes: &[u8],
    start: usize,
    string_bytes_max: usize,
) -> Result<(usize, Spelling), Error> {
    if byte(bytes, start)? != b'"' {
        return Err(Error::Syntax);
    }
    let mut at = start + 1;
    let mut decoded_bytes = 0;
    let mut spelling = Spelling::Canonical;
    loop {
        let (end, count) = scan_plain_run(bytes, at, string_bytes_max, decoded_bytes)?;
        at = end;
        decoded_bytes = count;
        if byte(bytes, at)? == b'"' {
            return Ok((at + 1, spelling));
        }
        let (end, scalar, scalar_spelling) = scalar_at(bytes, at)?;
        decoded_bytes += utf8_width(scalar);
        if decoded_bytes > string_bytes_max {
            return Err(Error::StringLimit);
        }
        if matches!(scalar_spelling, Spelling::Alternate) {
            spelling = Spelling::Alternate;
        }
        at = end;
    }
}

/// Reference implementation for the string scanner proof and tests.
#[cfg(any(test, fictionet_model))]
#[allow(
    private_interfaces,
    reason = "available only in test and translation builds"
)]
pub fn scan_string_reference_body(
    bytes: &[u8],
    mut at: usize,
    string_bytes_max: usize,
    mut decoded_bytes: usize,
    mut spelling: Spelling,
) -> Result<(usize, Spelling), Error> {
    loop {
        if byte(bytes, at)? == b'"' {
            return Ok((at + 1, spelling));
        }
        let (end, scalar, scalar_spelling) = scalar_at(bytes, at)?;
        decoded_bytes += utf8_width(scalar);
        if decoded_bytes > string_bytes_max {
            return Err(Error::StringLimit);
        }
        if matches!(scalar_spelling, Spelling::Alternate) {
            spelling = Spelling::Alternate;
        }
        at = end;
    }
}

const fn utf8_width(scalar: u32) -> usize {
    match scalar {
        0..=0x7f => 1,
        0x80..=0x7ff => 2,
        0x800..=0xffff => 3,
        _ => 4,
    }
}

// Both starts identify opening quotes in already scanned strings.
pub enum NameOrder {
    Before,
    Equal,
    After,
}

pub fn compare_strings(
    bytes: &[u8],
    left_start: usize,
    right_start: usize,
) -> Result<NameOrder, Error> {
    let mut left = left_start + 1;
    let mut right = right_start + 1;
    loop {
        if byte(bytes, left)? == b'"' {
            if byte(bytes, right)? == b'"' {
                return Ok(NameOrder::Equal);
            }
            return Ok(NameOrder::Before);
        }
        if byte(bytes, right)? == b'"' {
            return Ok(NameOrder::After);
        }
        let (left_end, left_scalar) = decode_scalar(bytes, left)?;
        let (right_end, right_scalar) = decode_scalar(bytes, right)?;
        if left_scalar < right_scalar {
            return Ok(NameOrder::Before);
        }
        if left_scalar > right_scalar {
            return Ok(NameOrder::After);
        }
        left = left_end;
        right = right_end;
    }
}

pub fn decode_scalar(bytes: &[u8], at: usize) -> Result<(usize, u32), Error> {
    let (end, scalar, _) = scalar_at(bytes, at)?;
    Ok((end, scalar))
}

fn scalar_at(bytes: &[u8], at: usize) -> Result<(usize, u32, Spelling), Error> {
    let head = byte(bytes, at)?;
    match head {
        b'\\' => escape_at(bytes, at + 1),
        b'"' | 0..=0x1f => Err(Error::Syntax),
        0x20..=0x7f => Ok((at + 1, u32::from(head), Spelling::Canonical)),
        _ => utf8_at(bytes, at, head),
    }
}

fn utf8_at(bytes: &[u8], at: usize, head: u8) -> Result<(usize, u32, Spelling), Error> {
    let width = match head {
        0xc2..=0xdf => 2,
        0xe0..=0xef => 3,
        0xf0..=0xf4 => 4,
        _ => return Err(Error::InvalidUnicode),
    };
    if bytes.len() - at < width {
        return Err(Error::InvalidUnicode);
    }
    let scalar = u32::from(head & (0x7f >> width));
    utf8_continuations(bytes, at + 1, at + width, scalar, width)
}

fn utf8_continuations(
    bytes: &[u8],
    mut cursor: usize,
    end: usize,
    mut scalar: u32,
    width: usize,
) -> Result<(usize, u32, Spelling), Error> {
    loop {
        if cursor == end {
            return finish_utf8(cursor, scalar, width);
        }
        let next = bytes[cursor];
        if next & 0xc0 != 0x80 {
            return Err(Error::InvalidUnicode);
        }
        scalar = (scalar << 6) | u32::from(next & 0x3f);
        cursor += 1;
    }
}

fn finish_utf8(end: usize, scalar: u32, width: usize) -> Result<(usize, u32, Spelling), Error> {
    if utf8_width(scalar) != width {
        return Err(Error::InvalidUnicode);
    }
    validate_scalar(scalar)?;
    Ok((end, scalar, Spelling::Canonical))
}

const fn is_surrogate(scalar: u32) -> bool {
    (scalar >= 0xd800) & (scalar <= 0xdfff)
}

const fn validate_scalar(scalar: u32) -> Result<(), Error> {
    if scalar > 0x0010_ffff {
        return Err(Error::InvalidUnicode);
    }
    if is_surrogate(scalar) {
        return Err(Error::InvalidUnicode);
    }
    if (scalar >= 0xfdd0) & (scalar <= 0xfdef) {
        return Err(Error::InvalidUnicode);
    }
    if scalar & 0xffff >= 0xfffe {
        return Err(Error::InvalidUnicode);
    }
    Ok(())
}

fn escape_at(bytes: &[u8], at: usize) -> Result<(usize, u32, Spelling), Error> {
    let escape = byte(bytes, at)?;
    let scalar = match escape {
        b'"' => 0x22,
        b'\\' => 0x5c,
        b'/' => return Ok((at + 1, 0x2f, Spelling::Alternate)),
        b'b' => 0x08,
        b't' => 0x09,
        b'n' => 0x0a,
        b'f' => 0x0c,
        b'r' => 0x0d,
        b'u' => return unicode_escape(bytes, at + 1),
        _ => return Err(Error::Syntax),
    };
    Ok((at + 1, scalar, Spelling::Canonical))
}

fn hex_quad(bytes: &[u8], at: usize) -> Result<u32, Error> {
    if at > bytes.len() {
        return Err(Error::Syntax);
    }
    if bytes.len() - at < 4 {
        return Err(Error::Syntax);
    }
    let mut scalar = 0;
    let mut cursor = at;
    loop {
        if cursor == at + 4 {
            return Ok(scalar);
        }
        let value = match bytes[cursor] {
            digit @ b'0'..=b'9' => digit - b'0',
            digit @ b'a'..=b'f' => digit - b'a' + 10,
            digit @ b'A'..=b'F' => digit - b'A' + 10,
            _ => return Err(Error::Syntax),
        };
        scalar = scalar * 16 + u32::from(value);
        cursor += 1;
    }
}

fn surrogate_pair(bytes: &[u8], at: usize, high: u32) -> Result<(usize, u32, Spelling), Error> {
    if high >= 0xdc00 {
        return Err(Error::InvalidUnicode);
    }
    if at >= bytes.len() {
        return Err(Error::InvalidUnicode);
    }
    if bytes[at] != b'\\' {
        return Err(Error::InvalidUnicode);
    }
    if byte(bytes, at + 1)? != b'u' {
        return Err(Error::InvalidUnicode);
    }
    let low = hex_quad(bytes, at + 2)?;
    if (low < 0xdc00) | (low > 0xdfff) {
        return Err(Error::InvalidUnicode);
    }
    let scalar = 0x10000 + (high - 0xd800) * 0x400 + (low - 0xdc00);
    validate_scalar(scalar)?;
    Ok((at + 6, scalar, Spelling::Alternate))
}

fn unicode_escape(bytes: &[u8], at: usize) -> Result<(usize, u32, Spelling), Error> {
    let scalar = hex_quad(bytes, at)?;
    let end = at + 4;
    if is_surrogate(scalar) {
        return surrogate_pair(bytes, end, scalar);
    }
    validate_scalar(scalar)?;
    Ok((end, scalar, unicode_escape_spelling(scalar, bytes[end - 1])))
}

const fn unicode_escape_spelling(scalar: u32, last_hex: u8) -> Spelling {
    if scalar >= 0x20 {
        return Spelling::Alternate;
    }
    if matches!(scalar, 8..=10 | 12..=13) {
        return Spelling::Alternate;
    }
    if (last_hex < b'A') | (last_hex > b'F') {
        Spelling::Canonical
    } else {
        Spelling::Alternate
    }
}

// The decimal significands of (2^53 - 1) * 2^971 and 2^-1074, respectively.
// The latter has the integral significand 5^1074 and decimal scale -1074.
const BINARY64_MAX_DIGITS: [u8; 309] =
    *b"1797693134862315708145274237317043567980705675258449965989174768031572607800285\
3876058955863276687817154045895351438246423432132688946418276846754670353751698\
6049910576551282076245490090389328944075868508455133942304583236903222948165808\
559332123348274797826204144723168738177180919299881250404026184124858368";
const BINARY64_MIN_DIGITS: [u8; 751] =
    *b"4940656458412465441765687928682213723650598026143247644255856825006755072702087\
5186529983636163599237979656469544571773092665671035593979639877479601078187812\
6300713190311404527845817167848982103688718636056998730723050006387409153564984\
3873124733972731696151400317153853980741262385655911710266585566867681870395603\
1062493194527159149245532930545654440112748012970999954193198940908041656332452\
4757147869014726780159355238611550134803526493472019379026810710749170333222684\
4753335720832431936092382893458368060106011506169809753078342277318329247904982\
5247307763759272478746560847782037344696995336470179726777175851256605511991315\
0489110145103786273816725095583738973359899366480994116420570263709027924276754\
4565229087538682506419718265533447265625";

pub struct Number {
    pub end: usize,
    first: usize,
    last: usize,
    point: usize,
    exponent: i16,
    sign: Sign,
    magnitude: Magnitude,
    spelling: Spelling,
}

#[derive(Clone, Copy)]
enum Sign {
    Positive,
    Negative,
}

#[derive(Clone, Copy)]
enum Magnitude {
    Zero,
    Nonzero,
}

#[derive(Clone, Copy)]
struct Mantissa {
    first: usize,
    last: usize,
    point: usize,
    end: usize,
}

impl Mantissa {
    const fn observe(&mut self, digit: u8) {
        if digit != b'0' {
            if self.first == usize::MAX {
                self.first = self.end;
            }
            self.last = self.end;
        }
        self.end += 1;
    }

    const fn scan_digits(&mut self, bytes: &[u8]) {
        while self.end < bytes.len() {
            let digit = bytes[self.end];
            if !is_digit(digit) {
                break;
            }
            self.observe(digit);
        }
    }
}

fn scan_mantissa(bytes: &[u8], start: usize) -> Result<Mantissa, Error> {
    let first_digit = byte(bytes, start)?;
    if !is_digit(first_digit) {
        return Err(Error::Syntax);
    }
    let mut mantissa = Mantissa {
        first: usize::MAX,
        last: start,
        point: start,
        end: start,
    };
    mantissa.observe(first_digit);
    if first_digit != b'0' {
        mantissa.scan_digits(bytes);
    }
    mantissa.point = mantissa.end;
    if mantissa.end == bytes.len() {
        return Ok(mantissa);
    }
    if bytes[mantissa.end] != b'.' {
        return Ok(mantissa);
    }
    let at = mantissa.end + 1;
    if !is_digit(byte(bytes, at)?) {
        return Err(Error::Syntax);
    }
    mantissa.end = at;
    mantissa.scan_digits(bytes);
    Ok(mantissa)
}

#[derive(Clone, Copy)]
struct Exp {
    end: usize,
    value: i128,
    spelling: Spelling,
}

fn scan_exponent(bytes: &[u8], at: usize) -> Result<Exp, Error> {
    if at == bytes.len() {
        return Ok(Exp {
            end: at,
            value: 0,
            spelling: Spelling::Canonical,
        });
    }
    let marker = bytes[at];
    if !matches!(marker, b'e' | b'E') {
        return Ok(Exp {
            end: at,
            value: 0,
            spelling: Spelling::Canonical,
        });
    }
    exponent_digits(bytes, at + 1, marker)
}

fn exponent_digits(bytes: &[u8], mut at: usize, marker: u8) -> Result<Exp, Error> {
    let sign = byte(bytes, at)?;
    if matches!(sign, b'+' | b'-') {
        at += 1;
    }
    let first = byte(bytes, at)?;
    if !is_digit(first) {
        return Err(Error::Syntax);
    }
    // An exponent beyond this cap cannot reach the allowed range after
    // adjusting the decimal point by at most the input length.
    let cap = bytes.len() as i128 + 400;
    let mut value = 0;
    while at < bytes.len() {
        let digit = bytes[at];
        if !is_digit(digit) {
            break;
        }
        if value < cap {
            value = accumulate_exponent(value, digit);
        }
        at += 1;
    }
    let spelling = if (marker == b'e') & (sign != b'+') & (first != b'0') {
        Spelling::Canonical
    } else {
        Spelling::Alternate
    };
    if sign == b'-' {
        value = -value;
    }
    Ok(Exp {
        end: at,
        value,
        spelling,
    })
}

const fn accumulate_exponent(value: i128, digit: u8) -> i128 {
    value * 10 + (digit - b'0') as i128
}

pub fn scan_number(bytes: &[u8], start: usize) -> Result<Number, Error> {
    let sign = match byte(bytes, start)? {
        b'-' => Sign::Negative,
        _ => Sign::Positive,
    };
    let integer = start + usize::from(matches!(sign, Sign::Negative));
    let mantissa = scan_mantissa(bytes, integer)?;
    let exp = scan_exponent(bytes, mantissa.end)?;
    if mantissa.first == usize::MAX {
        return Ok(Number {
            end: exp.end,
            first: integer,
            last: integer,
            point: mantissa.point,
            exponent: 0,
            sign,
            magnitude: Magnitude::Zero,
            spelling: if exp.end == start + 1 {
                Spelling::Canonical
            } else {
                Spelling::Alternate
            },
        });
    }
    finish_nonzero(bytes, integer, mantissa, exp, sign)
}

fn finish_nonzero(
    bytes: &[u8],
    integer: usize,
    mantissa: Mantissa,
    exp: Exp,
    sign: Sign,
) -> Result<Number, Error> {
    let offset = mantissa.point as i128 - mantissa.first as i128;
    let shift = offset - i128::from(offset > 0);
    let adjusted = exp.value + shift;
    check_range(bytes, &mantissa, adjusted)?;
    let canonical = (mantissa.first == integer)
        & (mantissa.point == integer + 1)
        & (mantissa.last + 1 == mantissa.end)
        & (exp.value == adjusted)
        & matches!(exp.spelling, Spelling::Canonical);
    Ok(Number {
        end: exp.end,
        first: mantissa.first,
        last: mantissa.last,
        point: mantissa.point,
        // check_range bounds the exponent to -324..=308.
        exponent: adjusted as i16,
        sign,
        magnitude: Magnitude::Nonzero,
        spelling: if canonical {
            Spelling::Canonical
        } else {
            Spelling::Alternate
        },
    })
}

const fn check_range(bytes: &[u8], mantissa: &Mantissa, exponent: i128) -> Result<(), Error> {
    if (exponent < -324) | (exponent > 308) {
        return Err(Error::NumberRange);
    }
    // A significand can affect the decision only at either boundary exponent.
    let in_range = if exponent == -324 {
        compare_significands(bytes, mantissa, &BINARY64_MIN_DIGITS) >= 0
    } else if exponent == 308 {
        compare_significands(bytes, mantissa, &BINARY64_MAX_DIGITS) <= 0
    } else {
        true
    };
    if !in_range {
        return Err(Error::NumberRange);
    }
    Ok(())
}

const fn compare_significands(bytes: &[u8], mantissa: &Mantissa, limit: &[u8]) -> i8 {
    // Both sequences end in a nonzero digit. If one is a prefix of the
    // other, padding with zeroes makes the shorter sequence smaller.
    let mut at = mantissa.first;
    let mut index = 0;
    loop {
        if at > mantissa.last {
            return -((index < limit.len()) as i8);
        }
        if index == limit.len() {
            return 1;
        }
        if at == mantissa.point {
            at += 1;
        }
        let digit = bytes[at];
        if digit < limit[index] {
            return -1;
        }
        if digit > limit[index] {
            return 1;
        }
        at += 1;
        index += 1;
    }
}

/// Writes the decimal digits of `rest` at the end of `digits` and returns
/// the position of the most significant one.
const fn write_digits(mut rest: u64, digits: &mut [u8; 20]) -> usize {
    let mut at = 20;
    while rest > 0 {
        at -= 1;
        digits[at] = b'0' + (rest % 10) as u8;
        rest /= 10;
    }
    at
}

/// The position after the last nonzero digit.
const fn significant_end(digits: &[u8; 20]) -> usize {
    let mut end = 20;
    while end > 0 {
        if digits[end - 1] != b'0' {
            break;
        }
        end -= 1;
    }
    end
}

/// Orders a scanned number against a nonnegative integer. Both are exact:
/// the number keeps every digit of its fraction and exponent.
pub fn compare_integer(number: &Number, bytes: &[u8], integer: u64) -> Order {
    let magnitude = number.magnitude;
    if matches!(magnitude, Magnitude::Zero) {
        if integer == 0 {
            return Order::Equal;
        }
        return Order::Less;
    }
    let sign = number.sign;
    if matches!(sign, Sign::Negative) {
        return Order::Less;
    }
    if integer == 0 {
        return Order::Greater;
    }
    // In scientific form the integer is its digits without trailing zeros
    // times ten to the power of its digit count less one.
    let mut digits = [b'0'; 20];
    let first = write_digits(integer, &mut digits);
    let end = significant_end(&digits);
    let exponent = (19 - first) as i16;
    if number.exponent < exponent {
        return Order::Less;
    }
    if number.exponent > exponent {
        return Order::Greater;
    }
    let mantissa = Mantissa {
        first: number.first,
        last: number.last,
        point: number.point,
        end: number.end,
    };
    let order = compare_significands(bytes, &mantissa, &digits[first..end]);
    if order < 0 {
        return Order::Less;
    }
    if order > 0 {
        return Order::Greater;
    }
    Order::Equal
}

pub const fn number_spelling(number: &Number) -> Spelling {
    number.spelling
}

pub fn emit_number(number: &Number, bytes: &[u8], writer: &mut Writer<'_>) -> Result<(), Error> {
    let magnitude = number.magnitude;
    if matches!(magnitude, Magnitude::Zero) {
        return writer.put(b'0');
    }
    let sign = number.sign;
    if matches!(sign, Sign::Negative) {
        writer.put(b'-')?;
    }
    writer.put(bytes[number.first])?;
    if number.first < number.last {
        writer.put(b'.')?;
        emit_fraction(number, bytes, writer)?;
    }
    emit_exponent(number.exponent, writer)
}

fn emit_fraction(number: &Number, bytes: &[u8], writer: &mut Writer<'_>) -> Result<(), Error> {
    let mut at = number.first + 1;
    loop {
        if at > number.last {
            return Ok(());
        }
        if at != number.point {
            writer.put(bytes[at])?;
        }
        at += 1;
    }
}

fn emit_exponent(exponent: i16, writer: &mut Writer<'_>) -> Result<(), Error> {
    if exponent == 0 {
        return Ok(());
    }
    writer.put(b'e')?;
    let mut magnitude = if exponent < 0 {
        writer.put(b'-')?;
        -exponent
    } else {
        exponent
    };
    let mut divisor = 1;
    if magnitude >= 100 {
        divisor = 100;
    } else if magnitude >= 10 {
        divisor = 10;
    }
    loop {
        if divisor == 0 {
            return Ok(());
        }
        writer.put(b'0' + (magnitude / divisor) as u8)?;
        magnitude %= divisor;
        divisor /= 10;
    }
}

#[cfg(test)]
mod tests {
    use super::{Error, Spelling, byte, scan_string, scan_string_reference_body};

    fn compare(bytes: &[u8], start: usize, limit: usize) {
        let reference = match byte(bytes, start) {
            Ok(b'"') => scan_string_reference_body(bytes, start + 1, limit, 0, Spelling::Canonical),
            _ => Err(Error::Syntax),
        };
        let visible = |(end, spelling)| (end, matches!(spelling, Spelling::Canonical));
        assert_eq!(
            scan_string(bytes, start, limit).map(visible),
            reference.map(visible)
        );
    }

    #[test]
    fn plain_runs_preserve_reference_errors_and_spelling() {
        for byte in u8::MIN..=u8::MAX {
            let input = [b'"', b'a', byte, b'\\', b'n', b'"'];
            for limit in 0..=6 {
                compare(&input, 0, limit);
            }
        }
        let input = br#""a long plain run at the beginning\u0062 and after an escape""#;
        for end in 0..=input.len() {
            for limit in [0, 1, 15, 16, 17, input.len()] {
                compare(&input[..end], 0, limit);
            }
        }
    }

    #[test]
    fn string_scan_matches_reference_in_every_vector_lane() {
        let mut input = *b"\"abcdefghijklmnopq abcdefghijklmnopq\"";
        for position in 1..=16 {
            let original = input[position];
            for byte in u8::MIN..=u8::MAX {
                input[position] = byte;
                for limit in [position - 1, position, input.len()] {
                    compare(&input, 0, limit);
                }
            }
            input[position] = original;
        }
    }
}
