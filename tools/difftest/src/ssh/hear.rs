//! Takes in what the server says while a script is played.

use super::fields::{Reader, Writer};
use super::passages as p;
use super::play::{Play, Slot};
use super::step::{Step, far};
use super::transcript::{Answer, End, Exit, Known, Stream};

impl Play<'_> {
    /// One packet of the server.
    pub fn take(&mut self, payload: &[u8]) {
        let Some((&number, fields)) = payload.split_first() else {
            return self.wrong(p::PACKET, "an empty packet".to_owned());
        };
        let mut fields = Reader(fields);
        if self.message(number, &mut fields).is_none() {
            self.wrong(p::PACKET, format!("message {number} is cut short"));
        }
    }

    fn message(&mut self, number: u8, fields: &mut Reader<'_>) -> Option<()> {
        let answer = match number {
            1 => {
                self.seen.end = Some(End::Disconnect(fields.uint32()?));
                return Some(());
            }
            // What a server may send at any time.
            2 | 4 | 53 => return Some(()),
            3 => {
                let sequence = fields.uint32()?;
                if self.probe == Some(sequence) {
                    self.probe = None;
                } else if let Some(&step) = self.numbers.get(&sequence) {
                    self.seen.unimplemented.insert(step);
                    // A KEXINIT that the server does not know began nothing.
                    let kexinit = matches!(self.script.steps[step].0, Step::KexInit { .. });
                    self.wire.exchanging &= !kexinit;
                } else {
                    let what = format!("no packet has the number {sequence}");
                    self.wrong(p::UNIMPLEMENTED, what);
                }
                return Some(());
            }
            6 => Answer::Service,
            20 => Answer::KexInit,
            21 => Answer::NewKeys,
            31 => Answer::DhReply,
            51 => {
                let names = fields.string()?;
                if names
                    .split(|&octet| octet == b',')
                    .any(|name| name == b"none")
                {
                    self.wrong(p::AUTH_NONE_LISTED, "\"none\" is listed".to_owned());
                }
                Answer::AuthFailure
            }
            52 => {
                self.logged_in = true;
                Answer::AuthSuccess
            }
            60 => Answer::KeyOk,
            80 => {
                fields.string()?;
                if fields.boolean()? {
                    self.send(&Writer::message(82).0);
                }
                return Some(());
            }
            81 if !fields.0.is_empty() => {
                self.picked = fields.uint32()?;
                if !(1024..=65_535).contains(&self.picked) {
                    let what = format!("the port {} was picked", self.picked);
                    self.wrong(p::FORWARD_PICKED, what);
                }
                Answer::Bound
            }
            81 | 82 => Answer::Global(number == 81),
            90 => return self.forwarded(fields),
            91..=100 => return self.channel(number, fields),
            _ => Answer::Other(number),
        };
        self.answers.push(answer);
        Some(())
    }

    /// The server opens a channel (RFC 4254 section 7.2). It may do so only
    /// for the connection that the client is making to a forwarded port.
    fn forwarded(&mut self, fields: &mut Reader<'_>) -> Option<()> {
        let kind = fields.string()?;
        let recipient = fields.uint32()?;
        let (room, server_most) = (fields.uint32()?, fields.uint32()?);
        let _address = fields.string()?;
        let port = fields.uint32()?;
        let _originator = (fields.string()?, fields.uint32()?);
        let near = self.dialed.iter().find(|&(&channel, dialed)| {
            dialed.port == port && !self.slots.contains_key(&far(channel))
        });
        let Some((&near, _)) = near.filter(|_| kind == b"forwarded-tcpip") else {
            let what = format!("a channel for port {port}, where nothing connected");
            self.wrong(p::FORWARDED, what);
            return Some(());
        };
        let (window, most) = self.asked[&near];
        let known = Known {
            room: u64::from(room),
            most: server_most,
            granted: u64::from(window),
            closed: false,
        };
        let slot = Slot {
            recipient,
            known,
            most,
            runs: true,
            ended: false,
            closed: false,
        };
        self.slots.insert(far(near), slot);
        self.seen.streams.insert(far(near), Stream::default());
        let confirmation = Writer::message(91).uint32(recipient).uint32(far(near));
        self.send(&confirmation.uint32(window).uint32(most).0);
        self.connected();
        Some(())
    }

    /// A message about a channel (RFC 4254 section 5).
    fn channel(&mut self, number: u8, fields: &mut Reader<'_>) -> Option<()> {
        let channel = fields.uint32()?;
        if number == 91
            && let Some(&(window, most)) = self.asked.get(&channel)
        {
            let slot = Slot {
                recipient: fields.uint32()?,
                known: Known {
                    room: u64::from(fields.uint32()?),
                    most: fields.uint32()?,
                    granted: u64::from(window),
                    closed: false,
                },
                most,
                runs: self.dialed.contains_key(&channel),
                ended: false,
                closed: false,
            };
            self.slots.insert(channel, slot);
            self.seen.streams.insert(channel, Stream::default());
            self.answers.push(Answer::Opened);
            self.connected();
            return Some(());
        }
        if number == 92 {
            self.answers.push(Answer::NotOpened(fields.uint32()?));
            self.dialed.remove(&channel);
            return Some(());
        }
        let (Some(slot), Some(stream)) = (
            self.slots.get_mut(&channel),
            self.seen.streams.get_mut(&channel),
        ) else {
            let what = format!("message {number} for no channel");
            self.wrong(p::CHANNEL_NUMBER, what);
            return Some(());
        };
        let late = stream.closed;
        match number {
            93 => slot.known.room += u64::from(fields.uint32()?),
            94 | 95 => {
                let code = if number == 95 { fields.uint32()? } else { 0 };
                let data = fields.last()?;
                self.data(channel, code, data);
            }
            96 => stream.eof = true,
            97 => {
                stream.closed = true;
                slot.known.closed = true;
            }
            98 => stream.exit = Some(exit(fields)?),
            _ => self.answers.push(Answer::Request(number == 99)),
        }
        if late {
            self.wrong(p::CLOSED, format!("message {number} after CLOSE"));
        }
        Some(())
    }

    /// Data that a program printed, of the type `code`.
    fn data(&mut self, channel: u32, code: u32, data: &[u8]) {
        let (Some(slot), Some(stream)) = (
            self.slots.get_mut(&channel),
            self.seen.streams.get_mut(&channel),
        ) else {
            return;
        };
        let len = data.len() as u64;
        let limits = [
            (stream.eof, p::EOF, "data after EOF"),
            (len > slot.known.granted, p::WINDOW, "data past the window"),
            (
                len > slot.most.into(),
                p::MOST_DATA,
                "too much data at once",
            ),
        ];
        slot.known.granted = slot.known.granted.saturating_sub(len);
        match code {
            0 => stream.stdout.extend_from_slice(data),
            _ => stream.stderr.extend_from_slice(data),
        }
        for (_, passage, what) in limits.into_iter().filter(|&(broken, ..)| broken) {
            self.wrong(passage, what.to_owned());
        }
    }
}

/// RFC 4254 section 6.10.
fn exit(fields: &mut Reader<'_>) -> Option<Exit> {
    let name = fields.string()?;
    fields.boolean()?;
    if name == b"exit-status" {
        return fields.uint32().map(Exit::Status);
    }
    let signal = String::from_utf8_lossy(fields.string()?);
    Some(Exit::Signal(signal.into_owned()))
}
