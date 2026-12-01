//! Crossed SYNs (RFC 9293 section 3.5, figure 7) with every mix of
//! SACK-permitted offers on the two SYNs and the two crossing SYN,ACKs:
//! after every arrival and every emit, on both rows, `agreed.sack` is On
//! exactly when the congestion state repairs by SACK (`Repair::Sack`).
//! `agree` (arrive.rs) sets both from the same offer; the crossing SYN,ACK
//! (`crossing_syn_ack`) touches neither.
#![allow(missing_docs, clippy::pedantic, clippy::nursery)]

mod witness_common;

use fictionet_layer_tcp::{Ends, Repair, Sack, State, Syns};
use witness_common::*;

fn agreed(h: &Host, at: &str) {
    let i = h.rows[0].incarnation;
    assert_eq!(
        i.agreed.sack == Sack::On,
        i.congestion.repair == Repair::Sack,
        "{at}: agreed.sack {:?} repair {:?} state {:?}",
        i.agreed.sack,
        i.congestion.repair,
        i.state
    );
}

fn maybe_strip(net: &fictionet_proto_tcp::segment::Network, s: &[u8], strip: bool) -> Vec<u8> {
    if strip && flags_of(s) & F_SYN != 0 {
        strip_sack_permitted(net, s)
    } else {
        s.to_vec()
    }
}

#[test]
fn crossing_keeps_sack_and_repair_together() {
    let mut runs = 0;
    for mask in 0u8..16 {
        let (strip_syn_a, strip_syn_b, strip_sa_a, strip_sa_b) =
            (mask & 1 != 0, mask & 2 != 0, mask & 4 != 0, mask & 8 != 0);
        let mut a = made(65536, 11);
        let mut b = made(65536, 12);
        a.connect(
            0,
            Ends {
                network: A_TO_B,
                local_port: 10000,
                remote_port: 20000,
            },
            1,
        )
        .unwrap();
        b.connect(
            0,
            Ends {
                network: B_TO_A,
                local_port: 20000,
                remote_port: 10000,
            },
            1,
        )
        .unwrap();
        agreed(&a, "a open");
        agreed(&b, "b open");
        let syn_a = drain(&mut a, 1);
        let syn_b = drain(&mut b, 1);
        let syn_a = maybe_strip(&A_TO_B, &syn_a[0], strip_syn_a);
        let syn_b = maybe_strip(&B_TO_A, &syn_b[0], strip_syn_b);
        let _ = a.take(&B_TO_A, &syn_b, Syns::Taken, 2);
        let _ = b.take(&A_TO_B, &syn_a, Syns::Taken, 2);
        agreed(&a, "a crossing syn");
        agreed(&b, "b crossing syn");
        assert_eq!(a.rows[0].incarnation.state, State::SynReceived);
        assert_eq!(b.rows[0].incarnation.state, State::SynReceived);
        let sa_a = drain(&mut a, 3);
        let sa_b = drain(&mut b, 3);
        agreed(&a, "a emits syn,ack");
        agreed(&b, "b emits syn,ack");
        for s in &sa_b {
            let s = maybe_strip(&B_TO_A, s, strip_sa_b);
            let _ = a.take(&B_TO_A, &s, Syns::Taken, 4);
            agreed(&a, &format!("a crossing syn,ack mask {mask}"));
        }
        for s in &sa_a {
            let s = maybe_strip(&A_TO_B, s, strip_sa_a);
            let _ = b.take(&A_TO_B, &s, Syns::Taken, 4);
            agreed(&b, &format!("b crossing syn,ack mask {mask}"));
        }
        // Everything after: ACKs, both ways, until quiet; SYNs keep the mix.
        for now in 5..40 {
            for s in drain(&mut a, now) {
                let s = maybe_strip(&A_TO_B, &s, strip_sa_a);
                let _ = b.take(&A_TO_B, &s, Syns::Taken, now);
                agreed(&b, &format!("b at {now} mask {mask}"));
            }
            agreed(&a, &format!("a emit at {now} mask {mask}"));
            for s in drain(&mut b, now) {
                let s = maybe_strip(&B_TO_A, &s, strip_sa_b);
                let _ = a.take(&B_TO_A, &s, Syns::Taken, now);
                agreed(&a, &format!("a at {now} mask {mask}"));
            }
            agreed(&b, &format!("b emit at {now} mask {mask}"));
        }
        let (sa, sb) = (a.rows[0].incarnation, b.rows[0].incarnation);
        eprintln!(
            "mask {mask}: a {:?} sack {:?} repair {:?}; b {:?} sack {:?} repair {:?}",
            sa.state, sa.agreed.sack, sa.congestion.repair, sb.state, sb.agreed.sack, sb.congestion.repair
        );
        runs += 1;
    }
    assert_eq!(runs, 16);
}
