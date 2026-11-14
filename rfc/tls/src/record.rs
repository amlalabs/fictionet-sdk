//! RFC 8446's rules for the protected records of one connection
//! (sections 4.6.3, 5.2, 5.3, 6.1 and 6.2), written from the RFC's text,
//! apart from the code: nothing here asks an implementation what is
//! allowed.
//!
//! An endpoint is seen as an [`Endpoint`]: the traffic keys it makes each
//! way, in order, and each protected record it sends or takes, by the key
//! and sequence number it is protected under, its inner content type and
//! its content. Which key and sequence number a record is under is for the
//! caller to find out, by opening the record itself; the rules say which
//! ones are allowed. [`Endpoint::send`] and [`Endpoint::take`] judge one
//! record against every rule at once, and a broken rule names itself
//! ([`Broken`]).
//!
//! Handshake messages are read from the handshake records under each key
//! by section 4 alone: a one-byte type, a three-byte length, the body.

/// The content types of section 5.1.
pub const ALERT: u8 = 21;
pub const HANDSHAKE: u8 = 22;
pub const APPLICATION_DATA: u8 = 23;

/// The handshake message types the rules read (section 4).
pub const FINISHED: u8 = 20;
pub const KEY_UPDATE: u8 = 24;

/// Handshake messages a record completed: (type, body), in order.
pub type Messages = Vec<(u8, Vec<u8>)>;

/// A traffic key, one way: its place in the order the endpoint made its
/// keys that way, from 0.
pub type Key = usize;

/// A rule a record broke.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Broken {
    /// Section 6.2: after a fatal alert, sent or taken, the connection is
    /// closed and nothing more is protected.
    AfterFailure,
    /// Section 6.1: close_notify says the sender will send no more
    /// messages on the connection.
    AfterClose,
    /// Section 4.6.3: after a KeyUpdate every record is protected under
    /// the next key.
    RetiredKey,
    /// Sections 4.6.3 and 7.3: a key once left for the next is not used
    /// again.
    OldKey,
    /// Section 5.3: the sequence number is 0 for the first record under a
    /// key and goes up by one for each record after it.
    Sequence { expected: u64, got: u64 },
    /// Section 4.6.3: a KeyUpdate with update_requested is answered by a
    /// KeyUpdate before the next application data.
    ReplyNotFirst,
    /// Section 5.3: a key no one made.
    NoSuchKey,
}

/// One direction's keys, as the rules count them.
#[derive(Clone, Debug, Default, PartialEq, Eq, Hash)]
pub struct Direction {
    /// For each key made, the sequence number of its next record.
    next: Vec<u64>,
    /// The key in use: the last one a record went under.
    at: Option<Key>,
    /// The current key sent or took a KeyUpdate: it carries no more
    /// records.
    retired: bool,
    /// Handshake bytes under the key in use, not yet a whole message.
    partial: Vec<u8>,
}

impl Direction {
    /// The key in use: the last one a record went under.
    pub fn at(&self) -> Option<Key> {
        self.at
    }

    /// The sequence number of the next record under `key`, as counted:
    /// 0 for a key no record went under.
    pub fn next(&self, key: Key) -> u64 {
        self.next.get(key).copied().unwrap_or(0)
    }

    /// The key in use carried a KeyUpdate: it carries no more records.
    pub fn retired(&self) -> bool {
        self.retired
    }

    /// The keys made this way.
    pub fn keys(&self) -> usize {
        self.next.len()
    }

    /// A record under `key` at `seq`: the key in use at its next number,
    /// or a newer one from 0.
    fn record(&mut self, key: Key, seq: u64) -> Result<(), Broken> {
        let Some(&next) = self.next.get(key) else {
            return Err(Broken::NoSuchKey);
        };
        match self.at {
            Some(at) if key < at => return Err(Broken::OldKey),
            Some(at) if key == at && self.retired => return Err(Broken::RetiredKey),
            _ => {}
        }
        let expected = if Some(key) == self.at { next } else { 0 };
        if seq != expected {
            return Err(Broken::Sequence { expected, got: seq });
        }
        if Some(key) != self.at {
            self.partial.clear();
            self.retired = false;
        }
        self.at = Some(key);
        self.next[key] = seq + 1;
        Ok(())
    }

    /// The handshake messages `content` completes under the key in use.
    fn messages(&mut self, content: &[u8]) -> Vec<(u8, Vec<u8>)> {
        self.partial.extend_from_slice(content);
        let mut out = Vec::new();
        while self.partial.len() >= 4 {
            let len = usize::from(self.partial[1]) << 16
                | usize::from(self.partial[2]) << 8
                | usize::from(self.partial[3]);
            if self.partial.len() < 4 + len {
                break;
            }
            let body = self.partial[4..4 + len].to_vec();
            out.push((self.partial[0], body));
            self.partial.drain(..4 + len);
        }
        out
    }
}

/// An endpoint's protected records, both ways.
#[derive(Clone, Debug, Default, PartialEq, Eq, Hash)]
pub struct Endpoint {
    pub send: Direction,
    pub take: Direction,
    /// A fatal alert was sent or taken, or the endpoint failed.
    failed: bool,
    /// It sent close_notify.
    closed: bool,
    /// It sent a fatal alert.
    sent_fatal: bool,
    /// It took a KeyUpdate with update_requested and has not answered.
    owed: bool,
    /// It sent its Finished, and took the peer's.
    pub sent_finished: bool,
    pub took_finished: bool,
}

impl Endpoint {
    /// The endpoint made its next sending key.
    pub fn send_key(&mut self) -> Key {
        self.send.next.push(0);
        self.send.next.len() - 1
    }

    /// The endpoint made its next receiving key.
    pub fn take_key(&mut self) -> Key {
        self.take.next.push(0);
        self.take.next.len() - 1
    }

    /// The endpoint failed: it stops at a fatal error of its own.
    pub fn fail(&mut self) {
        self.failed = true;
    }

    pub fn failed(&self) -> bool {
        self.failed
    }

    pub fn closed(&self) -> bool {
        self.closed
    }

    /// The endpoint ended the connection with a fatal alert of its own
    /// (section 6.2).
    pub fn sent_fatal(&self) -> bool {
        self.sent_fatal
    }

    /// Whether the endpoint may protect a record now: not after a fatal
    /// alert or failure (section 6.2), nor after close_notify (6.1).
    pub fn may_send(&self) -> Result<(), Broken> {
        if self.failed {
            Err(Broken::AfterFailure)
        } else if self.closed {
            Err(Broken::AfterClose)
        } else {
            Ok(())
        }
    }

    /// The endpoint protected a record of inner type `typ` with `content`
    /// under its sending key `key` at `seq`. Returns the handshake
    /// messages it completes.
    pub fn send(
        &mut self,
        key: Key,
        seq: u64,
        typ: u8,
        content: &[u8],
    ) -> Result<Messages, Broken> {
        self.may_send()?;
        self.send.record(key, seq)?;
        let mut messages = Vec::new();
        match typ {
            HANDSHAKE => {
                messages = self.send.messages(content);
                for (msg, body) in &messages {
                    match *msg {
                        KEY_UPDATE => {
                            self.send.retired = true;
                            if body[..] == [0] {
                                self.owed = false;
                            }
                        }
                        FINISHED => self.sent_finished = true,
                        _ => {}
                    }
                }
            }
            APPLICATION_DATA if self.owed => return Err(Broken::ReplyNotFirst),
            ALERT => match content {
                [1, 0] => self.closed = true,
                [2, _] => {
                    self.failed = true;
                    self.sent_fatal = true;
                }
                _ => {}
            },
            _ => {}
        }
        Ok(messages)
    }

    /// The endpoint took a protected record of inner type `typ` with
    /// `content` under its receiving key `key` at `seq`, and went on.
    /// Returns the handshake messages it completes.
    pub fn take(
        &mut self,
        key: Key,
        seq: u64,
        typ: u8,
        content: &[u8],
    ) -> Result<Messages, Broken> {
        if self.failed {
            return Err(Broken::AfterFailure);
        }
        self.take.record(key, seq)?;
        let mut messages = Vec::new();
        match typ {
            HANDSHAKE => {
                messages = self.take.messages(content);
                for (msg, body) in &messages {
                    match *msg {
                        KEY_UPDATE => {
                            self.take.retired = true;
                            if body[..] == [1] {
                                self.owed = true;
                            }
                        }
                        FINISHED => self.took_finished = true,
                        _ => {}
                    }
                }
            }
            ALERT if content.first() == Some(&2) => self.failed = true,
            _ => {}
        }
        Ok(messages)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn key_update(requested: u8) -> [u8; 5] {
        [KEY_UPDATE, 0, 0, 1, requested]
    }

    #[test]
    fn records_go_up_by_one_from_zero_under_each_key() {
        let mut e = Endpoint::default();
        let k = e.send_key();
        assert_eq!(e.send(k, 0, APPLICATION_DATA, b"a").map(drop), Ok(()));
        assert_eq!(
            e.send(k, 2, APPLICATION_DATA, b"b").map(drop),
            Err(Broken::Sequence {
                expected: 1,
                got: 2
            })
        );
    }

    #[test]
    fn a_key_update_retires_the_key_and_a_request_is_answered_first() {
        let mut e = Endpoint::default();
        let (s, t) = (e.send_key(), e.take_key());
        assert_eq!(e.take(t, 0, HANDSHAKE, &key_update(1)).map(drop), Ok(()));
        assert_eq!(
            e.send(s, 0, APPLICATION_DATA, b"x").map(drop),
            Err(Broken::ReplyNotFirst)
        );
        let mut e = Endpoint::default();
        let s = e.send_key();
        e.send_key();
        assert_eq!(e.send(s, 0, HANDSHAKE, &key_update(0)).map(drop), Ok(()));
        assert_eq!(
            e.send(s, 1, APPLICATION_DATA, b"x").map(drop),
            Err(Broken::RetiredKey)
        );
        assert_eq!(e.send(s + 1, 0, APPLICATION_DATA, b"x").map(drop), Ok(()));
    }

    #[test]
    fn nothing_after_close_notify_or_a_fatal_alert() {
        let mut e = Endpoint::default();
        let s = e.send_key();
        assert_eq!(e.send(s, 0, ALERT, &[1, 0]).map(drop), Ok(()));
        assert_eq!(
            e.send(s, 1, ALERT, &[1, 0]).map(drop),
            Err(Broken::AfterClose)
        );
        let mut e = Endpoint::default();
        let t = e.take_key();
        let s = e.send_key();
        assert_eq!(e.take(t, 0, ALERT, &[2, 20]).map(drop), Ok(()));
        assert_eq!(
            e.send(s, 0, APPLICATION_DATA, b"x").map(drop),
            Err(Broken::AfterFailure)
        );
    }
}
