//! Selection, missing bytes, placement and stream ends on production drivers.

use crate::{Model, StateKey};
use fictionet::stdlib::codec::{Decode, Step};
pub use fictionet::stdlib::dissect::StreamMutation as Mutation;
use fictionet::stdlib::dissect::{
    Conversation, Decoded, KeyLog, Layer, Match, PacketPlacement, Pair, PairSnapshot, Place,
    Present, Protocol, Registry, Selection, SelectionState,
};
use fictionet::stdlib::layer::Termination;
use fictionet::stdlib::network::Transport;
use std::convert::Infallible;
use std::sync::{Arc, Mutex};

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Kind {
    Stop,
    Head,
    Close,
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Reader {
    kind: Kind,
    stopped: bool,
    seeking: bool,
}
impl Decode for Reader {
    type Item = Vec<u8>;
    type Error = Infallible;
    const NAME: &'static str = "Tokens";
    fn capacity(&self) -> usize {
        16
    }
    fn decode(&mut self, input: &[u8], eof: bool) -> Result<Step<Vec<u8>>, Infallible> {
        if self.stopped {
            return Ok(Step::End);
        }
        if self.kind == Kind::Close {
            return Ok(if !eof {
                Step::Need
            } else if input.is_empty() {
                Step::End
            } else {
                Step::Item(input.to_vec(), input.len())
            });
        }
        if self.seeking && input.first().is_some_and(|byte| byte % 2 == 0) {
            return Ok(Step::Skip(1));
        }
        if input.is_empty() {
            return Ok(Step::Need);
        }
        self.seeking = false;
        Ok(if input.len() < 2 {
            Step::Need
        } else {
            Step::Item(input[..2].to_vec(), 2)
        })
    }
}
impl Present for Reader {
    fn summary(_: &Vec<u8>) -> String {
        String::new()
    }
    fn fields(_: &Vec<u8>, _: &[u8], _: &mut Layer) {}
    fn reset(&mut self) {
        self.stopped |= self.kind == Kind::Stop;
        self.seeking = self.kind == Kind::Head;
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum End {
    Fin,
    Reset,
    Truncated,
    Finalized,
}
impl End {
    fn termination(self) -> Termination {
        match self {
            Self::Fin => Termination::Fin,
            Self::Reset => Termination::Reset,
            Self::Truncated => Termination::Truncated,
            Self::Finalized => Termination::Finalized,
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Choice {
    Data {
        count: usize,
        source: u8,
        choose: bool,
    },
    Gap,
    Choose,
    Packet,
    Finish,
    End(End),
}

struct Shared {
    pair: Arc<Mutex<Pair<Reader>>>,
}
impl Protocol for Shared {
    fn data(&mut self, reverse: bool, bytes: &[u8], at: Place, packet: &mut Decoded) {
        self.pair.lock().unwrap().data(reverse, bytes, at, packet);
    }
    fn waiting(&self, reverse: bool) -> bool {
        self.pair.lock().unwrap().waiting(reverse)
    }
    fn lost(&mut self, reverse: bool) {
        self.pair.lock().unwrap().lost(reverse);
    }
    fn end(&mut self, reverse: bool, how: Termination, packet: &mut Decoded) {
        self.pair.lock().unwrap().end(reverse, how, packet);
    }
}

pub struct Stream {
    pub kind: Kind,
    pub mutation: Mutation,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Violation {
    ItemsAreMessages,
    NoJoinAcrossGap,
    StopsAfterGap,
    PointsOnlyIntoItsPacket,
    FinFinishesHeld,
    OthersDiscardHeld,
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
struct Environment {
    next: u8,
    packet: u8,
    last: u8,
    source: [u8; 6],
    gap: Option<u8>,
    chosen: bool,
    ended: Option<End>,
    close_shown: bool,
    failures: Vec<Violation>,
}

pub struct State {
    conversation: Conversation,
    pair: Arc<Mutex<Pair<Reader>>>,
    choose: Arc<Mutex<bool>>,
    environment: Environment,
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Key {
    selection: SelectionState,
    pair: PairSnapshot<Reader>,
    choose: bool,
    environment: Environment,
}
impl StateKey for State {
    type Key = Key;
    type Clock = ();
    fn key(&self) -> Key {
        Key {
            selection: self.conversation.selection_state(),
            pair: self.pair.lock().unwrap().exploration_key(),
            choose: *self.choose.lock().unwrap(),
            environment: self.environment.clone(),
        }
    }
    fn clock(&self) {}
}

impl Stream {
    fn fail(&self, env: &mut Environment, violation: Violation) {
        if !env.failures.contains(&violation) {
            env.failures.push(violation);
        }
    }
    fn total(&self) -> u8 {
        if self.kind == Kind::Close { 2 } else { 6 }
    }
    fn inspect(
        &self,
        state: &mut State,
        packet: &Decoded,
        raw: &[u8],
        end: Option<End>,
        waiting: bool,
    ) {
        let env = &mut state.environment;
        let mut shown = false;
        for layer in &packet.layers {
            if layer.name != Reader::NAME {
                continue;
            }
            let bytes = if layer.buf == 0 {
                raw
            } else {
                &packet.extra[layer.buf - 1].1
            };
            let Some(bytes) = bytes.get(layer.range.0..layer.range.1) else {
                self.fail(env, Violation::PointsOnlyIntoItsPacket);
                continue;
            };
            // The peer direction's selection marker is outside this direction's alphabet.
            if bytes.iter().any(|byte| *byte > 6) {
                continue;
            }
            shown = true;
            env.close_shown |= self.kind == Kind::Close && bytes == [1, 2];
            if (self.kind == Kind::Close && bytes != [1, 2])
                || (self.kind != Kind::Close
                    && (bytes.len() != 2 || bytes[0] % 2 == 0 || bytes[1] != bytes[0] + 1))
            {
                self.fail(env, Violation::ItemsAreMessages);
            }
            if let Some(gap) = env.gap {
                if bytes.iter().any(|byte| *byte < gap) && bytes.iter().any(|byte| *byte > gap) {
                    self.fail(env, Violation::NoJoinAcrossGap);
                }
                if self.kind == Kind::Stop && bytes.iter().any(|byte| *byte > gap) {
                    self.fail(env, Violation::StopsAfterGap);
                }
            }
            if layer.buf == 0
                && (env.packet == 0
                    || bytes
                        .iter()
                        .any(|byte| env.source[*byte as usize - 1] != env.packet))
            {
                self.fail(env, Violation::PointsOnlyIntoItsPacket);
            }
        }
        if end == Some(End::Fin) && waiting && self.kind == Kind::Close && !shown {
            self.fail(env, Violation::FinFinishesHeld);
        }
        if end == Some(End::Fin)
            && waiting
            && self.kind != Kind::Close
            && !packet.tags.contains(&"malformed")
        {
            self.fail(env, Violation::FinFinishesHeld);
        }
        if end.is_some_and(|end| end != End::Fin)
            && (shown
                || packet.tags.contains(&"malformed")
                || (waiting && !packet.tags.contains(&"incomplete")))
        {
            self.fail(env, Violation::OthersDiscardHeld);
        }
    }
}

impl Model for Stream {
    type State = State;
    type Choice = Choice;
    type Violation = Vec<Violation>;
    fn start(&self) -> State {
        let kind = self.kind;
        let selection = Selection {
            transport: Transport::Tcp,
            ports: (1, 2),
            first: &[],
            protocol: None,
            alpn: None,
        };
        let make = move |_: Selection<'_>| {
            std::array::from_fn(|_| Reader {
                kind,
                stopped: false,
                seeking: false,
            })
        };
        let pair = Arc::new(Mutex::new(
            Pair::new(selection, 16, make).with_mutation(self.mutation),
        ));
        let choose = Arc::new(Mutex::new(false));
        let mut registry = Registry::new();
        let matching = choose.clone();
        let factory = pair.clone();
        registry.register_protocol(
            "tokens",
            move |_| {
                if *matching.lock().unwrap() {
                    Match::Yes
                } else {
                    Match::More
                }
            },
            move |_, _| {
                Box::new(Shared {
                    pair: factory.clone(),
                })
            },
        );
        State {
            conversation: Conversation::new(1, 2, registry, KeyLog::default())
                .with_mutation(self.mutation),
            pair,
            choose,
            environment: Environment {
                next: 1,
                packet: 1,
                last: 1,
                source: [0; 6],
                gap: None,
                chosen: false,
                ended: None,
                close_shown: false,
                failures: Vec::new(),
            },
        }
    }
    fn choices(&self, state: &State, out: &mut Vec<Choice>) {
        let env = &state.environment;
        if !env.chosen {
            out.push(Choice::Choose);
        }
        if env.ended.is_some() {
            return;
        }
        if env.next <= self.total() {
            for count in 1..=2usize.min((self.total() + 1 - env.next) as usize) {
                for source in 1..=env.last {
                    out.push(Choice::Data {
                        count,
                        source,
                        choose: false,
                    });
                    if !env.chosen {
                        out.push(Choice::Data {
                            count,
                            source,
                            choose: true,
                        });
                    }
                }
            }
            if env.gap.is_none() && self.kind != Kind::Close {
                out.push(Choice::Gap);
            }
        }
        if env.packet != 0 {
            if env.last < 3 {
                out.push(Choice::Packet);
            }
            out.push(Choice::Finish);
            if env.next > self.total() {
                out.push(Choice::End(End::Fin));
            }
            out.push(Choice::End(End::Reset));
        } else {
            out.extend([Choice::End(End::Truncated), Choice::End(End::Finalized)]);
        }
    }
    fn apply(&self, state: &mut State, choice: Choice) {
        let mut packet = Decoded::default();
        let mut raw = Vec::new();
        let waiting = state.conversation.waiting(false);
        let mut end = None;
        match choice {
            Choice::Data {
                count,
                source,
                choose,
            } => {
                if choose {
                    *state.choose.lock().unwrap() = true;
                    state.environment.chosen = true;
                }
                let start = state.environment.next;
                raw.extend(start..start + count as u8);
                for byte in &raw {
                    state.environment.source[*byte as usize - 1] = source;
                }
                let offset = PacketPlacement::new(
                    (state.environment.packet != 0).then_some(u64::from(state.environment.packet)),
                    u64::from(state.environment.last),
                )
                .with_mutation(self.mutation)
                .offset(Some((u64::from(source), 0)));
                state.conversation.data(
                    false,
                    &raw,
                    Place {
                        stream_start: u64::from(start - 1),
                        len: count,
                        offset,
                        buf: 0,
                    },
                    &mut packet,
                );
                state.environment.next += count as u8;
            }
            Choice::Choose => {
                *state.choose.lock().unwrap() = true;
                state.environment.chosen = true;
                state
                    .conversation
                    .data(true, &[9, 10], Place::default(), &mut packet);
                if state.environment.ended == Some(End::Fin) {
                    end = Some(End::Fin);
                }
            }
            Choice::Gap => {
                state.environment.gap = Some(state.environment.next);
                state.environment.next += 1;
                state.conversation.lost(false);
            }
            Choice::Packet => {
                state.environment.last += 1;
                state.environment.packet = state.environment.last;
            }
            Choice::Finish => state.environment.packet = 0,
            Choice::End(how) => {
                state.environment.ended = Some(how);
                end = Some(how);
                state
                    .conversation
                    .end_captured(false, how.termination(), &mut packet);
            }
        }
        self.inspect(state, &packet, &raw, end, waiting);
        if let Some(end) = end
            && state.conversation.waiting(false)
        {
            self.fail(
                &mut state.environment,
                if end == End::Fin {
                    Violation::FinFinishesHeld
                } else {
                    Violation::OthersDiscardHeld
                },
            );
        }
        if self.kind == Kind::Close
            && state.environment.chosen
            && state.environment.ended == Some(End::Fin)
            && !state.environment.close_shown
        {
            self.fail(&mut state.environment, Violation::FinFinishesHeld);
        }
    }
    fn check(&self, state: &State) -> Result<(), Vec<Violation>> {
        if state.environment.failures.is_empty() {
            Ok(())
        } else {
            Err(state.environment.failures.clone())
        }
    }
    fn settled(&self, _: &State) -> bool {
        true
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{Bounds, Verdict, Watch, explore};
    #[test]
    fn selected_streams_preserve_boundaries_and_placement() {
        for kind in [Kind::Stop, Kind::Head, Kind::Close] {
            let report = explore(
                &Stream {
                    kind,
                    mutation: Mutation::Correct,
                },
                Bounds {
                    states: 2_000_000,
                    depth: 16,
                },
            );
            println!("{kind:?}: {report}");
            assert!(matches!(report.verdict, Verdict::Holds), "{report}");
        }
    }
    #[test]
    fn production_boundary_mutations_violate_the_named_property() {
        for (kind, mutation, expected) in [
            (
                Kind::Close,
                Mutation::DiscardFin,
                Violation::FinFinishesHeld,
            ),
            (
                Kind::Head,
                Mutation::FinishReset,
                Violation::OthersDiscardHeld,
            ),
            (
                Kind::Close,
                Mutation::FinishReset,
                Violation::OthersDiscardHeld,
            ),
            (Kind::Stop, Mutation::OmitGap, Violation::StopsAfterGap),
            (
                Kind::Stop,
                Mutation::KeepReading,
                Violation::ItemsAreMessages,
            ),
            (
                Kind::Head,
                Mutation::KeepAlignment,
                Violation::ItemsAreMessages,
            ),
            (Kind::Head, Mutation::KeepBuffer, Violation::NoJoinAcrossGap),
            (
                Kind::Close,
                Mutation::KeepPlacement,
                Violation::PointsOnlyIntoItsPacket,
            ),
            (
                Kind::Head,
                Mutation::LastPacket,
                Violation::PointsOnlyIntoItsPacket,
            ),
            (
                Kind::Close,
                Mutation::OmitEarlyEnd,
                Violation::FinFinishesHeld,
            ),
        ] {
            let report = explore(
                &Watch {
                    model: &Stream { kind, mutation },
                    property: expected,
                },
                Bounds {
                    states: 2_000_000,
                    depth: 16,
                },
            );
            assert!(
                matches!(report.verdict, Verdict::Violated { violation, .. } if violation == expected),
                "{report}"
            );
        }
    }
}
