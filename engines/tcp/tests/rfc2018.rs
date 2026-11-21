//! RFC 2018 scenarios. smoltcp_control::listen_sack_option and
//! syn_sent_sack_option cover permission on SYN only and forbidding
//! reports without the peer's permission. Permission is directional under
//! sections 2 and 4: both SYNs need not carry it for one direction to use
//! SACK. smoltcp_receive::established_rfc2018_cases covers the newest
//! block for a single growing run; established_sack_no_overflow_on_near_max_seqnumber
//! covers wrap. Here multiple independent runs exercise ordering and space.

mod support;

use fictionet_engine_tcp::{Config, Options, State, Timestamps, UserCall, flags};
use support::*;

fn reports_with_holes(stamps: bool) {
    let mut c = active(
        with_receive(
            Config {
                sack_enabled: true,
                timestamps_enabled: stamps,
                ..plain()
            },
            64,
        ),
        1000,
        5000,
        Options {
            sack_permitted: true,
            timestamps: stamps.then_some(Timestamps {
                value: 100,
                echo: 0,
            }),
            ..Options::absent()
        },
    );
    let bytes: Vec<u8> = (0..40).collect();
    let mut held = Vec::new();
    for offset in [4, 12, 20, 28, 36] {
        let mut p = segment(
            c.peer_next + offset,
            1001,
            flags::ACK,
            65535,
            &bytes[offset as usize..offset as usize + 2],
        );
        p.options.timestamps = stamps.then_some(Timestamps {
            value: 101 + offset,
            echo: 0,
        });
        assert!(c.host.arrive(p));
        held.push((c.peer_next + offset, c.peer_next + offset + 2));
        assert!(c.host.read().is_empty());
        let out = c.host.sent();
        acknowledges(&out, 1001, c.peer_next);
        let reports: Vec<_> = out.iter().filter(|p| p.options.sack_len > 0).collect();
        assert!(
            !reports.is_empty(),
            "SACK-enabled receiver SHOULD report held text"
        );
        for p in &out {
            assert!(!p.options.sack_permitted);
        }
        for p in reports {
            let count = p.options.sack_len as usize;
            assert!(count <= if stamps { 3 } else { 4 }, "option space");
            if stamps {
                assert!(p.options.timestamps.is_some());
            }
            let first = p.options.sack[0];
            assert!(
                first.left <= c.peer_next + offset && first.right >= c.peer_next + offset + 2,
                "first block must contain the triggering segment"
            );
            for block in &p.options.sack[..count] {
                assert!(block.left > p.ack && block.left < block.right);
                assert!(block.right <= c.peer_next + 64);
                assert!(
                    held.iter()
                        .any(|&(low, high)| low <= block.left && block.right <= high),
                    "block {}..{} must describe received contiguous text",
                    block.left,
                    block.right
                );
            }
        }
    }
    let mut fill = segment(c.peer_next, 1001, flags::ACK, 65535, &bytes);
    fill.options.timestamps = stamps.then_some(Timestamps {
        value: 200,
        echo: 0,
    });
    assert!(c.host.arrive(fill));
    assert_eq!(c.host.read(), bytes);
    let out = c.host.sent();
    acknowledges(&out, 1001, c.peer_next + 40);
    for p in &out {
        assert!(!p.options.sack_permitted);
        for block in &p.options.sack[..p.options.sack_len as usize] {
            assert!(
                block.left > p.ack && block.right > block.left,
                "no SACK block may cover cumulatively acknowledged text"
            );
        }
    }
    assert_eq!(c.host.tcp.state(), State::Established);
    assert!(c.host.command(UserCall::Close));
    let out = c.host.sent();
    assert!(out.iter().any(|p| has(p, flags::FIN)));
    assert!(out.iter().all(|p| !p.options.sack_permitted));
}

/// RFC 2018 section 4: "The first SACK block ... MUST specify the
/// contiguous block of data containing the segment which triggered this ACK".
/// Section 3: "Each block represents received bytes of data that are
/// contiguous and isolated". "the 40 bytes available for TCP options
/// can specify a maximum of 4 blocks."
#[test]
fn sack_blocks_describe_held_runs_and_newest_arrival() {
    reports_with_holes(false);
}

/// RFC 2018 section 4: "the maximum available option space may not be
/// sufficient to report all blocks present in the receiver's queue".
/// Section 3: "A SACK option that specifies n blocks will have a length
/// of 8*n+2 bytes".
/// Ten timestamp bytes plus SACK framing allow at most three blocks.
#[test]
fn timestamp_option_leaves_space_for_at_most_three_sack_blocks() {
    reports_with_holes(true);
}
