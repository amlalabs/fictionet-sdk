//! Actual endpoint and passive HPACK decoders under missing capture evidence.

use crate::{Model, StateKey};
use fictionet::Budget;
pub use fictionet::stdlib::dissect::http2::HpackMutation as Mutation;
use fictionet::stdlib::dissect::http2::PartialTable;
use fictionet::stdlib::protocols::{fields::Fields, hpack, prefix_int};

/// How one encoded block reaches the capture.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Delivery {
    Read,
    Unread,
    Gap,
}

/// Header blocks include literal and indexed names and capacity changes.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Block {
    Literal(usize),
    Named(usize, usize),
    Resize(usize),
}

/// One direction sends one block.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Choice {
    pub direction: usize,
    pub block: Block,
    pub delivery: Delivery,
}

/// Exhaustively varies the blocks and capture delivery in each direction.
pub struct Hpack {
    pub blocks: usize,
    pub directions: usize,
    pub mutation: Mutation,
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
struct Direction {
    endpoint: hpack::Table,
    passive: PartialTable,
    sent: usize,
    stopped: bool,
}

/// Both production tables and the environment counters form the key.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct State {
    dirs: [Direction; 2],
    failure: Option<Violation>,
}

/// The passive reader must not invent headers or refuse valid evidence.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Violation {
    InStep,
    NeverFails,
    EndpointRejected,
}

impl StateKey for State {
    type Key = Self;
    type Clock = ();
    fn key(&self) -> Self {
        self.clone()
    }
    fn clock(&self) {}
}

fn block_bytes(block: Block, serial: usize) -> Vec<u8> {
    let mut bytes = Vec::new();
    match block {
        Block::Resize(size) => prefix_int::write(&mut bytes, 5, 0x20, size as u64).unwrap(),
        Block::Literal(size) | Block::Named(_, size) => {
            let index = match block {
                Block::Named(index, _) => index as u64,
                _ => 0,
            };
            prefix_int::write(&mut bytes, 6, 0x40, index).unwrap();
            if index == 0 {
                bytes.push(0);
            }
            prefix_int::write(&mut bytes, 7, 0, size as u64).unwrap();
            bytes.extend(std::iter::repeat_n(serial as u8, size));
        }
    }
    bytes
}

fn endpoint_read(table: &mut hpack::Table, bytes: &[u8]) -> Result<Fields, hpack::Error> {
    let mut fields = Fields::default();
    table.decode_block(bytes, &mut fields, &Budget::unlimited(), hpack::MAX_DECODED)?;
    Ok(fields)
}

fn agreement(dir: &Direction) -> Result<(), Violation> {
    if dir.stopped {
        return Ok(());
    }
    if !dir.passive.is_unsure() && dir.passive.table_len() < dir.endpoint.table_len() {
        return Err(Violation::InStep);
    }
    for index in 62..62 + dir.passive.table_len().min(dir.endpoint.table_len()) {
        let mut bytes = Vec::new();
        prefix_int::write(&mut bytes, 7, 0x80, index as u64).unwrap();
        let endpoint = endpoint_read(&mut dir.endpoint.clone(), &bytes)
            .map_err(|_| Violation::EndpointRejected)?;
        let passive = dir
            .passive
            .clone()
            .decode_block(&bytes, hpack::MAX_DECODED)
            .map_err(|_| Violation::NeverFails)?;
        let expected = endpoint.iter().next().unwrap();
        let actual = &passive.headers[0];
        if actual.name.as_deref() != Some(expected.0) || actual.value.as_deref() != Some(expected.1)
        {
            return Err(Violation::InStep);
        }
    }
    Ok(())
}

impl Model for Hpack {
    type State = State;
    type Choice = Choice;
    type Violation = Violation;
    fn start(&self) -> State {
        assert!((1..=2).contains(&self.directions));
        State {
            dirs: std::array::from_fn(|_| Direction {
                endpoint: {
                    let mut table = hpack::Table::new(hpack::MAX_TABLE);
                    endpoint_read(&mut table, &block_bytes(Block::Resize(96), 0)).unwrap();
                    table
                },
                passive: {
                    let mut table = PartialTable::explore(112, self.mutation);
                    table
                        .decode_block(&block_bytes(Block::Resize(96), 0), hpack::MAX_DECODED)
                        .unwrap();
                    table
                },
                sent: 0,
                stopped: false,
            }),
            failure: None,
        }
    }
    fn choices(&self, state: &State, out: &mut Vec<Choice>) {
        for direction in 0..self.directions {
            let dir = &state.dirs[direction];
            if dir.sent == self.blocks {
                continue;
            }
            let mut blocks = vec![Block::Literal(0), Block::Literal(16)];
            for index in 62..62 + dir.endpoint.table_len().min(2) {
                blocks.extend([Block::Named(index, 0), Block::Named(index, 16)]);
            }
            blocks.extend([0, 32, 64, 80, 128].map(Block::Resize));
            for block in blocks {
                for delivery in [Delivery::Read, Delivery::Unread, Delivery::Gap] {
                    out.push(Choice {
                        direction,
                        block,
                        delivery,
                    });
                }
            }
        }
    }
    fn apply(&self, state: &mut State, choice: Choice) {
        let dir = &mut state.dirs[choice.direction];
        dir.sent += 1;
        let bytes = block_bytes(choice.block, dir.sent);
        if endpoint_read(&mut dir.endpoint, &bytes).is_err() {
            state.failure = Some(Violation::EndpointRejected);
            return;
        }
        if !dir.stopped {
            match choice.delivery {
                Delivery::Read => {
                    if dir
                        .passive
                        .decode_block(&bytes, hpack::MAX_DECODED)
                        .is_err()
                    {
                        state.failure = Some(Violation::NeverFails);
                    }
                }
                Delivery::Unread => dir.passive.forget(),
                Delivery::Gap => {
                    dir.stopped = dir.passive.capture_gap();
                }
            }
        }
    }
    fn check(&self, state: &State) -> Result<(), Violation> {
        check(state)
    }
    fn settled(&self, _: &State) -> bool {
        true
    }
}

/// Checks production table evidence against the endpoint decoders.
pub fn check(state: &State) -> Result<(), Violation> {
    if let Some(failure) = state.failure {
        return Err(failure);
    }
    state.dirs.iter().try_for_each(agreement)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{Bounds, Verdict, explore};

    #[test]
    fn uncertainty_survives_exact_minimum_and_storage_cap_boundaries() {
        let mut passive = PartialTable::default();
        passive.forget();
        passive
            .decode_block(&block_bytes(Block::Resize(hpack::ENTRY_OVERHEAD), 0), 128)
            .unwrap();
        assert!(passive.is_unsure());
        let missing = passive.decode_block(&[0xbe], 128).unwrap();
        assert!(missing.headers[0].name.is_none());

        for maximum in [hpack::MAX_TABLE, hpack::MAX_TABLE + 1] {
            let mut passive = PartialTable::default();
            passive
                .decode_block(&block_bytes(Block::Resize(maximum), 0), 128)
                .unwrap();
            let value = hpack::MAX_TABLE - hpack::ENTRY_OVERHEAD;
            passive
                .decode_block(&block_bytes(Block::Literal(value + 1), 1), 128)
                .unwrap();
            assert_eq!(passive.table_len(), 0);
            assert!(passive.table_size() <= hpack::MAX_TABLE);
            assert_eq!(passive.is_unsure(), maximum > hpack::MAX_TABLE);
            if maximum > hpack::MAX_TABLE {
                assert!(
                    passive.decode_block(&[0xbe], 128).unwrap().headers[0]
                        .name
                        .is_none()
                );
            } else {
                assert_eq!(passive.decode_block(&[0xbe], 128), Err(hpack::Error::Index));
            }
        }

        let mut passive = PartialTable::default();
        let maximum = hpack::MAX_TABLE + 2;
        passive
            .decode_block(&block_bytes(Block::Resize(maximum), 0), 128)
            .unwrap();
        let value = hpack::MAX_TABLE / 2 - hpack::ENTRY_OVERHEAD;
        for serial in [1, 2] {
            passive
                .decode_block(&block_bytes(Block::Literal(value + 1), serial), 128)
                .unwrap();
        }
        assert_eq!(passive.table_len(), 1);
        assert!(passive.is_unsure());
        let newest = passive.decode_block(&[0xbe], hpack::MAX_DECODED).unwrap();
        assert_eq!(
            newest.headers[0].value.as_deref(),
            Some(vec![2; value + 1].as_slice())
        );
        let older = passive.decode_block(&[0xbf], 128).unwrap();
        assert!(older.headers[0].name.is_none());
    }

    #[test]
    fn tables_keep_known_indices_through_missing_blocks() {
        // The two directions keep separate tables and never name each
        // other's entries, so four blocks in one direction reach every
        // table either direction can, and two blocks each way cover the
        // interleaving. `cargo xtask explore dissector` runs three and four
        // blocks each way.
        for (blocks, directions) in [(4, 1), (2, 2)] {
            let report = explore(
                &Hpack {
                    blocks,
                    directions,
                    mutation: Mutation::Correct,
                },
                Bounds {
                    states: 2_000_000,
                    depth: 8,
                },
            );
            println!("{report}");
            assert!(matches!(report.verdict, Verdict::Holds), "{report}");
        }
    }

    #[test]
    fn missing_capture_notifications_break_table_agreement() {
        for mutation in [
            Mutation::StrictSure,
            Mutation::ForgetUnsure,
            Mutation::CapUnsure,
            Mutation::UnknownNameForgets,
            Mutation::GapStops,
        ] {
            let report = explore(
                &Hpack {
                    blocks: 4,
                    directions: 1,
                    mutation,
                },
                Bounds {
                    states: 100_000,
                    depth: 4,
                },
            );
            println!("{mutation:?}: {report}");
            assert!(
                matches!(
                    report.verdict,
                    Verdict::Violated {
                        violation: Violation::InStep,
                        ..
                    }
                ),
                "{report}"
            );
        }
    }
}
