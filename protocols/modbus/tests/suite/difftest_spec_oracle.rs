//! The lane's differential sweep of request PDUs, in the tree. Out of the
//! tree it ran the crate against tokio-modbus 0.17 and rmodbus 0.13; both
//! accept requests the application protocol refuses, so neither is the
//! oracle. Here the oracle is the per-function state diagrams of the
//! Modbus Application Protocol V1.1b3 [APP 6.x], written out as their
//! checks, and every request the sweep's generator makes must get the
//! exception code they give: 01, 02, 03, or none.
//!
//! Only the exception code is compared. Which of several 03 checks fires
//! first is the crate's to choose, since the server answers each with the
//! same exception PDU.

use crate::support;

use support::{Refusal, decode};

/// What a server must answer a request PDU with, by [APP 6.x] and
/// [APP 7].
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum Answer {
    /// A normal response, as far as the device-independent checks go.
    Serve,
    /// Exception 01, Illegal Function.
    Function,
    /// Exception 02, Illegal Data Address.
    Address,
    /// Exception 03, Illegal Data Value.
    Value,
    /// More than 253 bytes: no ADU can carry it [APP 4.1].
    Unframeable,
}

fn be(data: &[u8], at: usize) -> u32 {
    u32::from(u16::from_be_bytes([data[at], data[at + 1]]))
}

/// A start address and quantity: the quantity in `1..=max` (03), then
/// the span inside the 16-bit address space (02).
fn span(start: u32, quantity: u32, max: u32) -> Answer {
    if quantity == 0 || quantity > max {
        Answer::Value
    } else if start + quantity > 0x1_0000 {
        Answer::Address
    } else {
        Answer::Serve
    }
}

/// The diagrams of [APP 6.1-6.21] for the functions the crate decodes.
/// A data field whose length disagrees with the function's fields is a
/// structure error, exception 03 [APP 7, code 03].
fn oracle(pdu: &[u8]) -> Answer {
    let (&code, data) = pdu.split_first().expect("a function byte");
    if !matches!(code, 1..=8 | 11 | 12 | 15..=17 | 20 | 22..=24 | 43) {
        return Answer::Function;
    }
    if pdu.len() > 253 {
        return Answer::Unframeable;
    }
    let exact = |len: usize, then: &dyn Fn() -> Answer| {
        if data.len() == len {
            then()
        } else {
            Answer::Value
        }
    };
    match code {
        // [APP 6.1, 6.2]
        1 | 2 => exact(4, &|| span(be(data, 0), be(data, 2), 2000)),
        // [APP 6.3, 6.4]
        3 | 4 => exact(4, &|| span(be(data, 0), be(data, 2), 125)),
        // [APP 6.5]: the output value is 0000 or FF00.
        5 => exact(4, &|| match be(data, 2) {
            0 | 0xFF00 => Answer::Serve,
            _ => Answer::Value,
        }),
        // [APP 6.6], [APP 6.22]
        6 | 24 => exact(if code == 6 { 4 } else { 2 }, &|| Answer::Serve),
        // [APP 6.7, 6.9, 6.10, 6.13]: no data.
        7 | 11 | 12 | 17 => exact(0, &|| Answer::Serve),
        8 => diagnostics(data),
        15 | 16 => {
            if data.len() < 5 {
                return Answer::Value;
            }
            let (max, bytes) = if code == 15 {
                (1968, be(data, 2).div_ceil(8))
            } else {
                (123, 2 * be(data, 2))
            };
            let quantity = be(data, 2);
            if quantity == 0 || quantity > max || u32::from(data[4]) != bytes {
                return Answer::Value;
            }
            exact(5 + usize::from(data[4]), &|| {
                span(be(data, 0), quantity, max)
            })
        }
        20 => file_record(data),
        // [APP 6.16]
        22 => exact(6, &|| Answer::Serve),
        23 => {
            if data.len() < 9 {
                return Answer::Value;
            }
            let (read, write) = (be(data, 2), be(data, 6));
            if read == 0 || read > 125 || write == 0 || write > 121 {
                return Answer::Value;
            }
            if u32::from(data[8]) != 2 * write || data.len() != 9 + usize::from(data[8]) {
                return Answer::Value;
            }
            match span(be(data, 0), read, 125) {
                Answer::Serve => span(be(data, 4), write, 121),
                other => other,
            }
        }
        43 => match data.first() {
            None => Answer::Value,
            // CANopen General Reference: its payload is the CANopen
            // application's [APP 6.20].
            Some(0x0D) => Answer::Serve,
            // Read Device Identification [APP 6.21]: a Read Device ID
            // code of 01 to 04.
            Some(0x0E) => exact(3, &|| match data[1] {
                1..=4 => Answer::Serve,
                _ => Answer::Value,
            }),
            Some(_) => Answer::Function,
        },
        _ => Answer::Function,
    }
}

/// [APP 6.8] and its table of subfunctions: the reserved ones are
/// exception 01; a data field that is not the one the subfunction
/// defines is exception 03.
fn diagnostics(data: &[u8]) -> Answer {
    if data.len() < 2 {
        return Answer::Value;
    }
    let field = &data[2..];
    let zero = field == [0, 0];
    match be(data, 0) {
        0 => {
            if field.len().is_multiple_of(2) {
                Answer::Serve
            } else {
                Answer::Value
            }
        }
        1 => match field {
            [0x00 | 0xFF, 0x00] => Answer::Serve,
            _ => Answer::Value,
        },
        3 => match field {
            [_, 0x00] => Answer::Serve,
            _ => Answer::Value,
        },
        2 | 4 | 10..=18 | 20 => {
            if zero {
                Answer::Serve
            } else {
                Answer::Value
            }
        }
        _ => Answer::Function,
    }
}

/// [APP 6.14]: a byte count of 07 to F5 that is a whole number of
/// seven-byte sub-requests and matches the data; a response that fits in
/// a response data length of F5 (03); then each sub-request's reference
/// type 06, file 0001-FFFF, record 0000-270F and record span (02).
fn file_record(data: &[u8]) -> Answer {
    let Some(&count) = data.first() else {
        return Answer::Value;
    };
    let count = usize::from(count);
    if !(7..=0xF5).contains(&count) || data.len() != 1 + count || count % 7 != 0 {
        return Answer::Value;
    }
    let subs = data[1..].chunks(7);
    let response: u32 = subs.clone().map(|sub| 2 + 2 * be(sub, 5)).sum();
    if response > 0xF5 {
        return Answer::Value;
    }
    let addressed = subs.into_iter().all(|sub| {
        let (file, record, length) = (be(sub, 1), be(sub, 3), be(sub, 5));
        sub[0] == 6 && file != 0 && record <= 0x270F && record + length <= 0x2710
    });
    if addressed {
        Answer::Serve
    } else {
        Answer::Address
    }
}

/// The exception code a server gives for the crate's refusal.
fn answer(pdu: &[u8]) -> Answer {
    match decode(pdu) {
        Ok(_) => Answer::Serve,
        Err(Refusal::NoDecoder | Refusal::Reserved) => Answer::Function,
        Err(Refusal::Address) => Answer::Address,
        Err(Refusal::PduTooLong) => Answer::Unframeable,
        Err(Refusal::Empty) => panic!("the generator always writes a function byte"),
        Err(
            Refusal::Quantity
            | Refusal::ByteCount
            | Refusal::Length
            | Refusal::Value
            | Refusal::ResponseTooLong,
        ) => Answer::Value,
    }
}

/// The sweep's generator: xorshift, and fields drawn from the limits of
/// [APP 6.x] or at random.
struct Rng(u64);

impl Rng {
    fn next(&mut self) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0
    }

    fn below(&mut self, n: u64) -> u64 {
        self.next() % n
    }

    fn byte(&mut self) -> u8 {
        self.next().to_le_bytes()[0]
    }

    fn field(&mut self) -> u16 {
        const EDGES: [u16; 24] = [
            0, 1, 2, 7, 8, 9, 0x79, 0x7A, 0x7B, 0x7C, 0x7D, 0x7E, 0x7B0, 0x7B1, 0x7D0, 0x7D1,
            0x2710, 0x270F, 0x8000, 0xFF00, 0xFFFE, 0xFFFF, 0x00FF, 0x1234,
        ];
        if self.below(3) == 0 {
            u16::from_le_bytes([self.byte(), self.byte()])
        } else {
            EDGES[self.below(EDGES.len() as u64) as usize]
        }
    }

    /// A length that is right, one short, one over, or anything up to 260.
    fn around(&mut self, n: usize) -> usize {
        match self.below(6) {
            0 => n.saturating_sub(1),
            1 => n + 1,
            2 => self.below(260) as usize,
            _ => n,
        }
    }
}

fn push16(bytes: &mut Vec<u8>, value: u16) {
    bytes.extend_from_slice(&value.to_be_bytes());
}

/// A request PDU built field by field, with counts and lengths that are
/// right, off by one, or random.
fn request(rng: &mut Rng) -> Vec<u8> {
    const CODES: [u8; 20] = [
        1, 2, 3, 4, 5, 6, 7, 8, 11, 12, 15, 16, 17, 20, 22, 23, 24, 43, 0x42, 0x81,
    ];
    let code = CODES[rng.below(CODES.len() as u64) as usize];
    let mut pdu = vec![code];
    match code {
        15 | 16 | 23 => {
            if code == 23 {
                push16(&mut pdu, rng.field());
                push16(&mut pdu, rng.field());
            }
            push16(&mut pdu, rng.field());
            let quantity = rng.field();
            push16(&mut pdu, quantity);
            let bytes = if code == 15 {
                usize::from(quantity).div_ceil(8)
            } else {
                2 * usize::from(quantity)
            };
            let count = rng.around(bytes).min(255);
            pdu.push(count as u8);
            for _ in 0..rng.around(count) {
                pdu.push(rng.byte());
            }
        }
        20 => {
            let subs = 1 + rng.below(36) as usize;
            pdu.push(rng.around(7 * subs).min(255) as u8);
            for _ in 0..subs {
                pdu.push(if rng.below(8) == 0 { rng.byte() } else { 6 });
                for _ in 0..3 {
                    push16(&mut pdu, rng.field());
                }
            }
            let len = rng.around(pdu.len()).max(1);
            pdu.resize(len, 0);
        }
        43 => {
            pdu.push(if rng.below(4) == 0 { rng.byte() } else { 0x0E });
            pdu.push(rng.below(7) as u8);
            pdu.push(rng.byte());
            let len = rng.around(pdu.len()).max(1);
            pdu.resize(len, 0);
        }
        8 => {
            let sub = if rng.below(2) == 0 {
                rng.below(24) as u16
            } else {
                rng.field()
            };
            push16(&mut pdu, sub);
            let extra = if rng.below(2) == 0 {
                2
            } else {
                rng.below(8) as usize
            };
            for _ in 0..extra {
                pdu.push(if rng.below(2) == 0 { 0 } else { rng.byte() });
            }
        }
        _ => {
            let words = match code {
                1..=6 => 2,
                24 => 1,
                22 => 3,
                _ => 0,
            };
            for _ in 0..words {
                push16(&mut pdu, rng.field());
            }
            let len = rng.around(pdu.len()).max(1);
            pdu.resize(len, 0xA5);
        }
    }
    pdu
}

#[test]
fn every_generated_request_gets_the_diagrams_exception_code() {
    let mut rng = Rng(0x9E37_79B9_7F4A_7C15);
    let mut seen = std::collections::BTreeSet::new();
    for _ in 0..1_000_000 {
        let pdu = request(&mut rng);
        let expected = oracle(&pdu);
        assert_eq!(answer(&pdu), expected, "{pdu:02X?}");
        seen.insert((pdu[0], expected));
    }
    // The generator must reach every answer of every function it makes,
    // or the sweep shows nothing about that answer.
    use Answer::{Address, Function, Serve, Unframeable, Value};
    for (code, answers) in [
        (1, &[Serve, Address, Value, Unframeable][..]),
        (3, &[Serve, Address, Value]),
        (5, &[Serve, Value]),
        (8, &[Serve, Function, Value]),
        (15, &[Serve, Address, Value, Unframeable]),
        (16, &[Serve, Address, Value, Unframeable]),
        (20, &[Serve, Address, Value, Unframeable]),
        (23, &[Serve, Address, Value, Unframeable]),
        (43, &[Serve, Function, Value]),
        (0x42, &[Function]),
    ] {
        for &reached in answers {
            assert!(
                seen.contains(&(code, reached)),
                "function {code:#04X} never reached {reached:?}"
            );
        }
    }
}

/// The diagrams on hand-picked edges, so that the oracle itself is
/// checked against the text and not only against the crate.
#[test]
fn the_oracle_reads_the_diagrams() {
    for (pdu, expected) in [
        (&[0x01, 0x00, 0x13, 0x00, 0x13][..], Answer::Serve),
        (&[0x01, 0xFF, 0xFF, 0x00, 0x02][..], Answer::Address),
        (&[0x01, 0x00, 0x00, 0x07, 0xD1][..], Answer::Value),
        (&[0x03, 0x00, 0x00, 0x00, 0x00][..], Answer::Value),
        (&[0x05, 0x00, 0xAC, 0xFF, 0x01][..], Answer::Value),
        (&[0x08, 0x00, 0x05, 0x00, 0x00][..], Answer::Function),
        (&[0x08, 0x00, 0x0B, 0x00, 0x01][..], Answer::Value),
        (
            &[0x0F, 0x00, 0x13, 0x00, 0x0A, 0x02, 0xCD, 0x01][..],
            Answer::Serve,
        ),
        (
            &[0x0F, 0x00, 0x13, 0x00, 0x0A, 0x01, 0xCD][..],
            Answer::Value,
        ),
        (
            &[
                0x14, 0x0E, 0x06, 0x00, 0x04, 0x00, 0x01, 0x00, 0x02, 0x06, 0x00, 0x03, 0x00, 0x09,
                0x00, 0x02,
            ][..],
            Answer::Serve,
        ),
        (
            &[0x14, 0x07, 0x06, 0x00, 0x00, 0x00, 0x01, 0x00, 0x01][..],
            Answer::Address,
        ),
        (&[0x2B, 0x0E, 0x01, 0x00][..], Answer::Serve),
        (&[0x2B, 0x0E, 0x05, 0x00][..], Answer::Value),
        (&[0x2B, 0x0F][..], Answer::Function),
        (&[0x42][..], Answer::Function),
    ] {
        assert_eq!(oracle(pdu), expected, "{pdu:02X?}");
        assert_eq!(answer(pdu), expected, "{pdu:02X?}");
    }
}
