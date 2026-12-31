//! An owed reset waits only for the older ones to its own host. RFC 4861
//! section 7.2.2 has a queue "for each neighbor".

use crate::common::{F_ACK, bytes_of, made, prepare, pull, seq_of};
use fictionet_core::layer::Layer;
use fictionet_layer_tcp::{RESETS, Syns};
use fictionet_proto_tcp::segment::{Network, Outgoing, Summary};

const HOST: u32 = 0x0a00_0001;
/// The hosts the resets go to; the layer below has no link address for the
/// first `SILENT`.
const PEERS: u32 = 3;
const SILENT: u32 = 2;

/// Every order of 7 steps, each a segment from one of the hosts, a send, or
/// the time moving on: the reset chosen is the oldest one to a host that no
/// older one waits for, and none is lost or sent twice.
#[test]
fn a_reset_waits_only_for_those_to_its_own_host() {
    const STEPS: u32 = PEERS + 2;
    for run in 0..STEPS.pow(7) {
        let mut a = made(1 << 12, 3);
        // The resets owed, oldest first: the host each goes to, its sequence
        // number, and whether it waits.
        let mut owed: Vec<(u32, u32, bool)> = Vec::new();
        let (mut now, mut steps) = (0, run);
        for id in 0..7 {
            let step = steps % STEPS;
            steps /= STEPS;
            match step {
                0..PEERS => {
                    let from = Network::V4 {
                        source: HOST + 1 + step,
                        destination: HOST,
                    };
                    let stray = Outgoing {
                        source_port: 80,
                        destination_port: 9,
                        sequence: 1,
                        acknowledgment: id,
                        flags: F_ACK,
                        window: 0,
                        urgent: 0,
                        options: Summary::absent(),
                    };
                    let _ = a.take(&from, &bytes_of(&from, &stray, &[]), Syns::Taken, 0, now, 0);
                    if owed.len() < RESETS {
                        owed.push((step, id, false));
                    }
                }
                PEERS => {
                    let next = owed
                        .iter()
                        .position(|r| !owed.iter().any(|w| w.2 && w.0 == r.0));
                    assert_eq!(prepare(&mut a, now).is_some(), next.is_some(), "{run}");
                    let Some(next) = next else { continue };
                    if owed[next].0 < SILENT {
                        Layer::deferred(&mut a, now);
                        owed[next].2 = true;
                    } else {
                        let (to, sequence, _) = owed.remove(next);
                        let mut out = [0; 64];
                        let (_, sent) = pull(&mut a, &mut out, now).expect("the reset");
                        let Network::V4 { destination, .. } = sent else {
                            panic!("IPv4")
                        };
                        let expected = (HOST + 1 + to, sequence);
                        assert_eq!((destination, seq_of(&out)), expected, "{run}");
                    }
                    assert_eq!(a.waits_below(), owed.iter().any(|r| r.2), "{run}");
                }
                _ => {
                    now += 1;
                    for reset in &mut owed {
                        reset.2 = false;
                    }
                }
            }
        }
    }
}
