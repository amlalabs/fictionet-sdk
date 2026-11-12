//! A MELSEC MC protocol (SLMP 3E binary) server for a station the world
//! defines.
//!
//! [`stack`] puts a [`Server`] on [`Framed`]: each 3E request goes to the
//! [`Station`], and its answer, or the end code it gives, goes back in a
//! 3E response with the request's route. A failed command's response
//! carries where it failed, as the protocol says. A request whose command
//! or subcommand the station lacks gets [`EndCode::COMMAND`]. A response
//! sent to the server, or a frame it cannot read, ends the connection.
//!
//! Before each answer the [`Responder`] charges [`MOST_HELD`], which
//! covers the request's values, the station's scratch and the reply.

use fictionet::stdlib::codec::Frames;
use fictionet::stdlib::layer::{Chain, Framed};
use fictionet::stdlib::protocols::slmp::{
    self, Clear, Command, CpuModel, Device, EndCode, Frame, MAX_LENGTH, Request, Response, Unit,
    Values,
};

use super::{Answer, Outcome, Responder};
use fictionet_buf::Audit;

/// What a MELSEC station holds, as the server asks for it. Each method
/// gets a command the codec has checked: a device in the table, a number
/// of points within the protocol's limits, and bit access only to a bit
/// device. Whether the addresses exist, and whether the station's state
/// allows it, is the station's call, answered with the end code it gives.
pub trait Station: Send + 'static {
    /// Fills `out` with the words of `device` from `head`. For a bit
    /// device each word is sixteen bits, the lowest bit the first.
    fn read_words(&mut self, device: Device, head: u32, out: &mut [u16]) -> Result<(), EndCode>;

    /// Fills `out` with the bits of the bit device `device` from `head`.
    fn read_bits(&mut self, device: Device, head: u32, out: &mut [bool]) -> Result<(), EndCode>;

    /// Writes words to `device` from `head`, laid out as for reads, all
    /// or nothing.
    fn write_words(&mut self, device: Device, head: u32, values: &[u16]) -> Result<(), EndCode>;

    /// Writes bits to the bit device `device` from `head`, all or nothing.
    fn write_bits(&mut self, device: Device, head: u32, values: &[bool]) -> Result<(), EndCode>;

    /// The CPU's model name and code.
    fn cpu_model(&self) -> CpuModel;

    /// Starts the CPU (remote RUN), clearing per `clear`; `force` runs it
    /// even when another client has stopped it.
    fn run(&mut self, force: bool, clear: Clear) -> Result<(), EndCode>;

    /// Stops the CPU (remote STOP).
    fn stop(&mut self) -> Result<(), EndCode>;
}

/// The most one answer holds at once: a write's values or a read's
/// scratch (at most 7168 bits, a byte each), and the reply's data, which
/// a frame's length bounds.
pub const MOST_HELD: usize = slmp::MAX_BIT_POINTS as usize + MAX_LENGTH;

/// The connection's stack: 3E frames over the byte stream, and the server
/// on top.
pub type Stack<S> = Chain<Framed<Frames<Frame>, Frame>, Responder<Server<S>>>;

/// The stack for one connection to `station`.
pub fn stack<S: Station>(station: S) -> Stack<S> {
    Chain::new(
        Framed::new(Frames::new()),
        Responder::new(Server::new(station)),
    )
}

/// The MELSEC half of a [`Responder`].
#[derive(Audit)]
pub struct Server<S> {
    #[audit(skip)]
    station: S,
}

impl<S: Station> Server<S> {
    /// A server for `station`.
    pub fn new(station: S) -> Server<S> {
        Server { station }
    }

    /// The station.
    pub fn station(&self) -> &S {
        &self.station
    }

    /// The response to one request.
    pub fn respond(&mut self, request: &Request) -> Response {
        let answered = Command::parse(request).and_then(|command| self.execute(command));
        let (end, data) = match answered {
            Ok(data) => (EndCode::NORMAL, data),
            Err(end) => (end, slmp::error_data(request)),
        };
        Response {
            route: request.route,
            end,
            data,
        }
    }

    fn execute(&mut self, command: Command) -> Result<Vec<u8>, EndCode> {
        let s = &mut self.station;
        Ok(match command {
            Command::BatchRead {
                unit: Unit::Word,
                device,
                head,
                points,
            } => {
                let mut words = vec![0; usize::from(points)];
                s.read_words(device, head, &mut words)?;
                slmp::read_data(&Values::Words(words))
            }
            Command::BatchRead {
                unit: Unit::Bit,
                device,
                head,
                points,
            } => {
                let mut bits = vec![false; usize::from(points)];
                s.read_bits(device, head, &mut bits)?;
                slmp::read_data(&Values::Bits(bits))
            }
            Command::BatchWrite {
                device,
                head,
                values,
                ..
            } => {
                match &values {
                    Values::Words(words) => s.write_words(device, head, words)?,
                    Values::Bits(bits) => s.write_bits(device, head, bits)?,
                }
                Vec::new()
            }
            Command::ReadCpuModel => s.cpu_model().to_data(),
            Command::RemoteRun { force, clear } => {
                s.run(force, clear)?;
                Vec::new()
            }
            Command::RemoteStop => {
                s.stop()?;
                Vec::new()
            }
            Command::Other { .. } => return Err(EndCode::COMMAND),
        })
    }
}

impl<S: Station> Answer for Server<S> {
    type Decoder = Frames<Frame>;
    type Reply = Frame;

    fn most_held(&self) -> usize {
        MOST_HELD
    }

    fn held(reply: &Frame) -> usize {
        match reply {
            Frame::Response(r) => r.data.capacity(),
            Frame::Request(r) => r.data.capacity(),
        }
    }

    fn answer(&mut self, frame: Frame) -> Outcome<Frame> {
        match frame {
            Frame::Request(request) => Outcome::Reply(Frame::Response(self.respond(&request))),
            Frame::Response(_) => Outcome::End,
        }
    }
}

#[cfg(kani)]
#[path = "../../../../verification/ot/kani/slmp_resources.rs"]
mod proofs;

#[cfg(test)]
mod tests {
    use super::*;
    use fictionet::Seed;
    use fictionet::stdlib::codec::Wire;
    use fictionet::stdlib::layer::Harness;
    use fictionet::stdlib::protocols::slmp::Route;

    /// 1024 data registers and 1024 internal relays.
    struct R08 {
        d: Vec<u16>,
        m: Vec<bool>,
        running: bool,
    }

    impl R08 {
        fn new() -> R08 {
            R08 {
                d: vec![0; 1024],
                m: vec![false; 1024],
                running: true,
            }
        }
    }

    fn span(len: usize, head: u32, n: usize) -> Result<core::ops::Range<usize>, EndCode> {
        let start = head as usize;
        if start + n > len {
            return Err(EndCode::ADDRESS);
        }
        Ok(start..start + n)
    }

    impl Station for R08 {
        fn read_words(
            &mut self,
            device: Device,
            head: u32,
            out: &mut [u16],
        ) -> Result<(), EndCode> {
            match device {
                Device::DataRegister => {
                    out.copy_from_slice(&self.d[span(self.d.len(), head, out.len())?])
                }
                Device::InternalRelay => {
                    let bits = &self.m[span(self.m.len(), head, 16 * out.len())?];
                    for (word, chunk) in out.iter_mut().zip(bits.chunks(16)) {
                        *word = chunk
                            .iter()
                            .enumerate()
                            .map(|(i, &b)| u16::from(b) << i)
                            .sum();
                    }
                }
                _ => return Err(EndCode::REQUEST),
            }
            Ok(())
        }
        fn read_bits(
            &mut self,
            device: Device,
            head: u32,
            out: &mut [bool],
        ) -> Result<(), EndCode> {
            if device != Device::InternalRelay {
                return Err(EndCode::REQUEST);
            }
            out.copy_from_slice(&self.m[span(self.m.len(), head, out.len())?]);
            Ok(())
        }
        fn write_words(
            &mut self,
            device: Device,
            head: u32,
            values: &[u16],
        ) -> Result<(), EndCode> {
            if device != Device::DataRegister {
                return Err(EndCode::REQUEST);
            }
            let range = span(self.d.len(), head, values.len())?;
            self.d[range].copy_from_slice(values);
            Ok(())
        }
        fn write_bits(
            &mut self,
            device: Device,
            head: u32,
            values: &[bool],
        ) -> Result<(), EndCode> {
            if device != Device::InternalRelay {
                return Err(EndCode::REQUEST);
            }
            let range = span(self.m.len(), head, values.len())?;
            self.m[range].copy_from_slice(values);
            Ok(())
        }
        fn cpu_model(&self) -> CpuModel {
            CpuModel::new(b"R08CPU", 0x4801).unwrap()
        }
        fn run(&mut self, _: bool, _: Clear) -> Result<(), EndCode> {
            self.running = true;
            Ok(())
        }
        fn stop(&mut self) -> Result<(), EndCode> {
            self.running = false;
            Ok(())
        }
    }

    fn exchange(harness: &mut Harness<Stack<R08>>, command: &Command) -> Response {
        let request = command.to_request(Route::default(), 4).unwrap();
        harness
            .push(&Frame::Request(request).to_bytes().unwrap())
            .unwrap();
        let Frame::Response(response) = Frame::parse(&harness.take_output()).unwrap() else {
            panic!("a response")
        };
        assert_eq!(response.route, Route::default());
        response
    }

    #[test]
    fn words_and_bits_read_what_was_written() {
        let mut h = Harness::new(Seed::from_u64(1), stack(R08::new()));
        let write = Command::BatchWrite {
            unit: Unit::Word,
            device: Device::DataRegister,
            head: 100,
            values: Values::Words(vec![1, 0xffff, 0x1234]),
        };
        assert_eq!(exchange(&mut h, &write).end, EndCode::NORMAL);
        let read = Command::BatchRead {
            unit: Unit::Word,
            device: Device::DataRegister,
            head: 99,
            points: 5,
        };
        let response = exchange(&mut h, &read);
        assert_eq!(response.end, EndCode::NORMAL);
        assert_eq!(
            response.data,
            slmp::read_data(&Values::Words(vec![0, 1, 0xffff, 0x1234, 0]))
        );
        let bits = vec![true, false, true, true, false];
        let write = Command::BatchWrite {
            unit: Unit::Bit,
            device: Device::InternalRelay,
            head: 3,
            values: Values::Bits(bits.clone()),
        };
        assert_eq!(exchange(&mut h, &write).end, EndCode::NORMAL);
        let read = Command::BatchRead {
            unit: Unit::Bit,
            device: Device::InternalRelay,
            head: 3,
            points: 5,
        };
        assert_eq!(
            exchange(&mut h, &read).data,
            slmp::read_data(&Values::Bits(bits))
        );
        // In word units a bit device reads sixteen bits a word.
        let read = Command::BatchRead {
            unit: Unit::Word,
            device: Device::InternalRelay,
            head: 0,
            points: 1,
        };
        assert_eq!(exchange(&mut h, &read).data, (0b1101u16 << 3).to_le_bytes());
    }

    #[test]
    fn cpu_model_and_remote_control() {
        let mut h = Harness::new(Seed::from_u64(2), stack(R08::new()));
        let model = exchange(&mut h, &Command::ReadCpuModel);
        assert_eq!(
            CpuModel::parse(&model.data),
            Ok(CpuModel::new(b"R08CPU", 0x4801).unwrap())
        );
        assert_eq!(exchange(&mut h, &Command::RemoteStop).end, EndCode::NORMAL);
        assert!(!h.layer().upper().answer().station().running);
        let run = Command::RemoteRun {
            force: false,
            clear: Clear::None,
        };
        assert_eq!(exchange(&mut h, &run).end, EndCode::NORMAL);
        assert!(h.layer().upper().answer().station().running);
    }

    #[test]
    fn failures_carry_their_end_code_and_where_they_failed() {
        let mut h = Harness::new(Seed::from_u64(3), stack(R08::new()));
        let read = Command::BatchRead {
            unit: Unit::Word,
            device: Device::DataRegister,
            head: 1020,
            points: 10,
        };
        let request = read.to_request(Route::default(), 4).unwrap();
        let response = exchange(&mut h, &read);
        assert_eq!(response.end, EndCode::ADDRESS);
        assert_eq!(response.data, slmp::error_data(&request));
        let other = Command::Other {
            command: 0x0619,
            subcommand: 0,
            data: vec![1, 0, 0x41],
        };
        assert_eq!(exchange(&mut h, &other).end, EndCode::COMMAND);
        // Requests the codec refuses: bit access to a word device, a
        // device code outside the table, points out of range, a length
        // that does not match, a subcommand that does not exist.
        for (command, subcommand, data, end) in [
            (0x0401, 1, vec![0, 0, 0, 0xa8, 1, 0], EndCode::REQUEST),
            (0x0401, 0, vec![0, 0, 0, 0x01, 1, 0], EndCode::REQUEST),
            (0x0401, 0, vec![0, 0, 0, 0xa8, 0xc1, 0x03], EndCode::POINTS),
            (
                0x0401,
                0,
                vec![0, 0, 0, 0xa8, 1, 0, 9],
                EndCode::LENGTH_MISMATCH,
            ),
            (0x0401, 2, vec![0, 0, 0, 0xa8, 1, 0], EndCode::COMMAND),
            (0x1002, 0, vec![1], EndCode::LENGTH_MISMATCH),
        ] {
            let request = Request {
                route: Route::default(),
                timer: 4,
                command,
                subcommand,
                data,
            };
            h.push(&Frame::Request(request).to_bytes().unwrap())
                .unwrap();
            let Frame::Response(response) = Frame::parse(&h.take_output()).unwrap() else {
                panic!("a response")
            };
            assert_eq!(response.end, end, "{command:04x} {subcommand}");
        }
        // A request too short for its command is answered too.
        h.push(&[0x50, 0, 0, 0xff, 0xff, 0x03, 0, 2, 0, 4, 0])
            .unwrap();
        let Frame::Response(response) = Frame::parse(&h.take_output()).unwrap() else {
            panic!("a response")
        };
        assert_eq!(response.end, EndCode::LENGTH_MISMATCH);
    }

    /// Each answer of a long session holds at most the responder's charge
    /// and asks for at most that much (per input byte 0, fixed
    /// [`MOST_HELD`], as in the counted proofs).
    #[test]
    fn costed_slmp_answers_stay_within_the_charge() {
        use crate::cost::{Charged, Costs, Linear};
        use fictionet::Entropy;
        let entropy = fictionet::SeededEntropy::new(Seed::from_u64(5007));
        let linear = Linear {
            num: 0,
            den: 1,
            fixed: MOST_HELD,
        };
        let mut server = Server::new(R08 {
            d: vec![0; 65536],
            m: vec![false; 65536],
            running: true,
        });
        let mut costs = Costs::new("MELSEC 3E answers");
        let mut last = None;
        for _ in 0..fictionet::stdlib::test_support::rounds(20_000) {
            let below = |n: u64| entropy.random_below(n);
            let words = [1, 960, below(960) as u16 + 1][below(3) as usize];
            let bits = [1, 7168, below(7168) as u16 + 1][below(3) as usize];
            let command = match below(6) {
                0 => Command::BatchRead {
                    unit: Unit::Word,
                    device: Device::DataRegister,
                    head: below(64000) as u32,
                    points: words,
                },
                1 => Command::BatchRead {
                    unit: Unit::Bit,
                    device: Device::InternalRelay,
                    head: below(58000) as u32,
                    points: bits,
                },
                2 => Command::BatchWrite {
                    unit: Unit::Word,
                    device: Device::DataRegister,
                    head: below(64000) as u32,
                    values: Values::Words(vec![7; usize::from(words)]),
                },
                3 => Command::BatchWrite {
                    unit: Unit::Bit,
                    device: Device::InternalRelay,
                    head: below(58000) as u32,
                    values: Values::Bits(vec![true; usize::from(bits)]),
                },
                4 => Command::ReadCpuModel,
                _ => Command::Other {
                    command: 0x0619,
                    subcommand: 0,
                    data: vec![0; below(64) as usize],
                },
            };
            let request = command.to_request(Route::default(), 4).unwrap();
            let input = 15 + request.data.len();
            let reply = costs.step(input, MOST_HELD, linear, || {
                drop(last.take());
                Charged::new(server.answer(Frame::Request(request)), 0)
            });
            last = Some(reply);
        }
        costs.print();
    }
}
