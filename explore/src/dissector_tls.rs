//! Authenticated records through the production passive TLS session.
//!
//! The peer seals records independently with ring. The protocol behind TLS
//! records calls on its public interface, including missing bytes and ends.

use std::sync::{Arc, Mutex};

pub use fictionet::stdlib::dissect::tls::TlsMutation;
use fictionet::stdlib::dissect::tls::{TlsSession, TlsSnapshot};
use fictionet::stdlib::dissect::{Decoded, KeyLine, KeyLog, Match, Place, Protocol, Registry};
use fictionet::stdlib::layer::Termination;

use crate::{Model, StateKey};

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
enum Kind {
    Early,
    Handshake,
    RefusedData,
    Data,
    Other,
    Update,
}

struct Record {
    wire: Vec<u8>,
    kind: Kind,
}

/// Records rejected by endpoints accompany early data in the first case.
/// The second case follows two consecutive key updates in each direction.
pub struct TlsRecords {
    pub early: bool,
    pub updates: u8,
    pub refused: bool,
    records: [Vec<Record>; 2],
    mutation: TlsMutation,
}

impl TlsRecords {
    pub fn new(early: bool, updates: u8, refused: bool) -> Self {
        let records = std::array::from_fn(|dir| {
            let mut records = Vec::new();
            let mut push = |secret: &[u8], seq, typ, kind| {
                let id = records.len() as u8 + 1;
                let bytes: &[u8] = match kind {
                    Kind::Handshake => &[20, 0, 0, 0],
                    Kind::Update => &[24, 0, 0, 1, 0],
                    _ => std::slice::from_ref(&id),
                };
                records.push(Record {
                    wire: seal(secret, seq, typ, bytes),
                    kind,
                });
            };
            if early && dir == 0 {
                push(&[9; 32], 0, 23, Kind::Early);
            }
            let handshake = [1 + dir as u8 * 2; 32];
            push(&handshake, 0, 22, Kind::Handshake);
            if refused {
                push(&handshake, 1, 23, Kind::RefusedData);
            }
            let mut application = vec![2 + dir as u8 * 2; 32];
            for generation in 0..=updates {
                push(&application, 0, 23, Kind::Data);
                let seq = if refused && generation == 0 {
                    push(&application, 1, 24, Kind::Other);
                    2
                } else {
                    1
                };
                if generation < updates {
                    push(&application, seq, 22, Kind::Update);
                    application = expand_label(&application, "traffic upd", 32);
                }
            }
            records
        });
        Self {
            early,
            updates,
            refused,
            records,
            mutation: TlsMutation::Correct,
        }
    }

    pub fn with_mutation(mut self, mutation: TlsMutation) -> Self {
        self.mutation = mutation;
        self
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
enum Inner {
    Byte(u8),
    Gap,
    End { clean: bool },
}

#[derive(Clone, Default, Debug, PartialEq, Eq, Hash)]
struct Received {
    dirs: [Vec<Inner>; 2],
}

struct Recorder {
    received: Arc<Mutex<Received>>,
}
impl Protocol for Recorder {
    fn data(&mut self, reverse: bool, bytes: &[u8], _: Place, _: &mut Decoded) {
        self.received.lock().unwrap().dirs[usize::from(reverse)]
            .extend(bytes.iter().copied().map(Inner::Byte));
    }
    fn waiting(&self, _: bool) -> bool {
        false
    }
    fn lost(&mut self, reverse: bool) {
        self.received.lock().unwrap().dirs[usize::from(reverse)].push(Inner::Gap);
    }
    fn end(&mut self, reverse: bool, how: Termination, _: &mut Decoded) {
        self.received.lock().unwrap().dirs[usize::from(reverse)].push(Inner::End {
            clean: how.is_clean(),
        });
    }
}

/// An environment move: the next genuine record, one old record in either
/// direction, or a FIN at a boundary or inside the next record.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Choice {
    Send(usize),
    Inject {
        into: usize,
        from: usize,
        index: usize,
    },
    Fin {
        dir: usize,
        cut: bool,
    },
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
struct Source {
    dir: usize,
    index: usize,
}

/// Every field used to continue the reader or its peer is in the key.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Key {
    tls: TlsSnapshot,
    received: Received,
    sent: [usize; 2],
    offsets: [u64; 2],
    injected: bool,
    ended: [bool; 2],
    cut: [bool; 2],
    opened: [Vec<Source>; 2],
}

pub struct State {
    tls: TlsSession,
    received: Arc<Mutex<Received>>,
    sent: [usize; 2],
    offsets: [u64; 2],
    injected: bool,
    ended: [bool; 2],
    cut: [bool; 2],
    opened: [Vec<Source>; 2],
}

impl State {
    fn feed(&mut self, dir: usize, bytes: &[u8]) -> bool {
        let mut packet = Decoded::default();
        self.tls.data(
            dir != 0,
            bytes,
            Place {
                stream_start: self.offsets[dir],
                len: bytes.len(),
                ..Place::default()
            },
            &mut packet,
        );
        self.offsets[dir] += bytes.len() as u64;
        packet.tags.contains(&"decrypted")
    }
}

impl StateKey for State {
    type Key = Key;
    type Clock = ();
    fn key(&self) -> Key {
        Key {
            tls: self.tls.snapshot(),
            received: self.received.lock().unwrap().clone(),
            sent: self.sent,
            offsets: self.offsets,
            injected: self.injected,
            ended: self.ended,
            cut: self.cut,
            opened: self.opened.clone(),
        }
    }
    fn clock(&self) {}
}

/// The former record properties and explicit application delivery.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Property {
    OpenedInOrder,
    NoSilentHole,
    InnerEndClean,
    KeysInStep,
    InnerOnlyAppData,
    ApplicationDelivered,
}

impl Model for TlsRecords {
    type State = State;
    type Choice = Choice;
    type Violation = Property;
    fn start(&self) -> State {
        let received = Arc::new(Mutex::new(Received::default()));
        let sink = received.clone();
        let mut registry = Registry::new();
        registry.register_protocol(
            "recording",
            |_| Match::Yes,
            move |_, _| {
                Box::new(Recorder {
                    received: sink.clone(),
                })
            },
        );
        let keys = KeyLog::default();
        keys.extend(
            [
                ("CLIENT_HANDSHAKE_TRAFFIC_SECRET", 1),
                ("CLIENT_TRAFFIC_SECRET_0", 2),
                ("SERVER_HANDSHAKE_TRAFFIC_SECRET", 3),
                ("SERVER_TRAFFIC_SECRET_0", 4),
            ]
            .into_iter()
            .map(|(label, secret)| KeyLine {
                label: label.into(),
                client_random: vec![7; 32],
                secret: vec![secret; 32],
            }),
        );
        let mut state = State {
            tls: TlsSession::new((40000, 443), registry, keys).with_mutation(self.mutation),
            received,
            sent: [0; 2],
            offsets: [0; 2],
            injected: false,
            ended: [false; 2],
            cut: [false; 2],
            opened: [Vec::new(), Vec::new()],
        };
        for (dir, hello) in hellos().iter().enumerate() {
            state.feed(dir, hello);
        }
        state
    }
    fn choices(&self, state: &State, out: &mut Vec<Choice>) {
        for dir in 0..2 {
            if state.ended[dir] {
                continue;
            }
            out.push(Choice::Fin { dir, cut: false });
            if state.sent[dir] < self.records[dir].len() {
                out.push(Choice::Send(dir));
                out.push(Choice::Fin { dir, cut: true });
            }
            if !state.injected {
                for from in 0..2 {
                    for index in 0..state.sent[from] {
                        out.push(Choice::Inject {
                            into: dir,
                            from,
                            index,
                        });
                    }
                }
            }
        }
    }
    fn apply(&self, state: &mut State, choice: Choice) {
        match choice {
            Choice::Send(dir) => {
                let index = state.sent[dir];
                if state.feed(dir, &self.records[dir][index].wire) {
                    state.opened[dir].push(Source { dir, index });
                }
                state.sent[dir] += 1;
            }
            Choice::Inject { into, from, index } => {
                if state.feed(into, &self.records[from][index].wire) {
                    state.opened[into].push(Source { dir: from, index });
                }
                state.injected = true;
            }
            Choice::Fin { dir, cut } => {
                if cut {
                    let record = &self.records[dir][state.sent[dir]].wire;
                    state.feed(dir, &record[..record.len() - 1]);
                }
                state
                    .tls
                    .end(dir != 0, Termination::Fin, &mut Decoded::default());
                state.ended[dir] = true;
                state.cut[dir] = cut;
            }
        }
    }
    fn check(&self, state: &State) -> Result<(), Property> {
        let received = state.received.lock().unwrap();
        for dir in 0..2 {
            let opened = &state.opened[dir];
            if opened.iter().any(|source| source.dir != dir)
                || opened.windows(2).any(|pair| pair[0].index >= pair[1].index)
            {
                return Err(Property::OpenedInOrder);
            }
            if opened
                .iter()
                .map(|source| source.index)
                .ne((0..state.sent[dir])
                    .filter(|&index| self.records[dir][index].kind != Kind::Early))
            {
                return Err(Property::KeysInStep);
            }
            let events = &received.dirs[dir];
            for (position, event) in events.iter().enumerate() {
                match *event {
                    Inner::Byte(id) => {
                        let index = usize::from(id)
                            .checked_sub(1)
                            .ok_or(Property::InnerOnlyAppData)?;
                        if self.records[dir]
                            .get(index)
                            .is_none_or(|record| record.kind != Kind::Data)
                        {
                            return Err(Property::InnerOnlyAppData);
                        }
                        for missing in 0..index {
                            if matches!(self.records[dir][missing].kind, Kind::Data | Kind::Early)
                                && !events[..position].contains(&Inner::Byte(missing as u8 + 1))
                                && !marked(&events[..position], missing as u8 + 1)
                            {
                                return Err(Property::NoSilentHole);
                            }
                        }
                    }
                    Inner::End { clean: true } => {
                        if state.cut[dir] {
                            return Err(Property::InnerEndClean);
                        }
                        for missing in 0..state.sent[dir] {
                            if matches!(self.records[dir][missing].kind, Kind::Data | Kind::Early)
                                && !events[..position].contains(&Inner::Byte(missing as u8 + 1))
                                && !marked(&events[..position], missing as u8 + 1)
                            {
                                return Err(Property::InnerEndClean);
                            }
                        }
                    }
                    _ => {}
                }
            }
            let delivered = events.iter().filter_map(|event| match event {
                Inner::Byte(id) => Some(*id),
                _ => None,
            });
            let expected = (0..state.sent[dir])
                .filter(|&index| self.records[dir][index].kind == Kind::Data)
                .map(|index| index as u8 + 1);
            if delivered.ne(expected) {
                return Err(Property::ApplicationDelivered);
            }
        }
        Ok(())
    }
    fn settled(&self, _: &State) -> bool {
        true
    }
}

fn marked(events: &[Inner], missing: u8) -> bool {
    events
        .iter()
        .rposition(|event| *event == Inner::Gap)
        .is_some_and(|gap| {
            events[gap + 1..]
                .iter()
                .all(|event| !matches!(event, Inner::Byte(id) if *id <= missing))
        })
}

fn expand_label(secret: &[u8], label: &str, len: usize) -> Vec<u8> {
    struct Len(usize);
    impl ring::hkdf::KeyType for Len {
        fn len(&self) -> usize {
            self.0
        }
    }
    let prk = ring::hkdf::Prk::new_less_safe(ring::hkdf::HKDF_SHA256, secret);
    let label = format!("tls13 {label}");
    let info = [
        &(len as u16).to_be_bytes()[..],
        &[label.len() as u8],
        label.as_bytes(),
        &[0],
    ];
    let mut out = vec![0; len];
    prk.expand(&info, Len(len)).unwrap().fill(&mut out).unwrap();
    out
}

fn seal(secret: &[u8], seq: u64, typ: u8, plain: &[u8]) -> Vec<u8> {
    use ring::aead::{AES_128_GCM, Aad, LessSafeKey, Nonce, UnboundKey};
    let key =
        LessSafeKey::new(UnboundKey::new(&AES_128_GCM, &expand_label(secret, "key", 16)).unwrap());
    let mut nonce: [u8; 12] = expand_label(secret, "iv", 12).try_into().unwrap();
    for (byte, seq) in nonce[4..].iter_mut().zip(seq.to_be_bytes()) {
        *byte ^= seq;
    }
    let mut body = plain.to_vec();
    body.push(typ);
    let length = body.len() + 16;
    let header = [23, 3, 3, (length >> 8) as u8, length as u8];
    key.seal_in_place_append_tag(
        Nonce::assume_unique_for_key(nonce),
        Aad::from(header),
        &mut body,
    )
    .unwrap();
    [header.as_slice(), body.as_slice()].concat()
}

fn hellos() -> [Vec<u8>; 2] {
    let mut client = vec![3, 3];
    client.extend_from_slice(&[7; 32]);
    client.extend_from_slice(&[0, 0, 2, 0x13, 1, 1, 0, 0, 0]);
    let mut server = vec![3, 3];
    server.extend_from_slice(&[8; 32]);
    server.extend_from_slice(&[0, 0x13, 1, 0, 0, 6, 0, 43, 0, 2, 3, 4]);
    [(1, client), (2, server)].map(|(kind, body)| {
        let message = [vec![kind, 0, 0, body.len() as u8], body].concat();
        [vec![22, 3, 3, 0, message.len() as u8], message].concat()
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{Bounds, Verdict, explore};

    #[test]
    fn authenticated_records_preserve_the_inner_stream() {
        for model in [
            TlsRecords::new(true, 1, true),
            TlsRecords::new(false, 2, false),
        ] {
            let report = explore(
                &model,
                Bounds {
                    states: 500_000,
                    depth: 32,
                },
            );
            assert!(matches!(report.verdict, Verdict::Holds), "{report}");
        }
    }

    #[test]
    fn broken_record_rules_are_rejected() {
        for (model, expected) in [
            (
                TlsRecords::new(true, 1, false).with_mutation(TlsMutation::MarkUnopened),
                Property::NoSilentHole,
            ),
            (
                TlsRecords::new(true, 1, false).with_mutation(TlsMutation::WholeEnd),
                Property::InnerEndClean,
            ),
            (
                TlsRecords::new(false, 1, false).with_mutation(TlsMutation::CheckSeq),
                Property::OpenedInOrder,
            ),
            (
                TlsRecords::new(false, 1, false).with_mutation(TlsMutation::KeepSeq),
                Property::KeysInStep,
            ),
            (
                TlsRecords::new(false, 1, false).with_mutation(TlsMutation::AppAtZero),
                Property::KeysInStep,
            ),
            (
                TlsRecords::new(false, 1, false).with_mutation(TlsMutation::UpdateOwn),
                Property::KeysInStep,
            ),
            (
                TlsRecords::new(false, 1, false).with_mutation(TlsMutation::ResetSeq),
                Property::KeysInStep,
            ),
            (
                TlsRecords::new(true, 1, true).with_mutation(TlsMutation::AppDataOnly),
                Property::InnerOnlyAppData,
            ),
        ] {
            let report = explore(
                &model,
                Bounds {
                    states: 500_000,
                    depth: 32,
                },
            );
            assert!(
                matches!(report.verdict, Verdict::Violated { violation, .. } if violation == expected),
                "{report}"
            );
        }
    }
}
