//! The peer's SYN comes again with text while its connection is not open, by
//! the rule of `OldSyn`
//! (`crates/layers/tcp/verification/acceptance/LayerTcpAcceptance/OldSyn.lean`): the SYN is
//! before the window, so only the text counts.

use crate::common::{
    A_TO_B, F_ACK, F_RST, F_SYN, Host, Opens, drain, fix, flags_of, made, row_set, seq_of, text_at,
    text_len, with_ack, with_flags,
};
use fictionet_interface_streams::tcp::{TcpSetting, TcpState};
use fictionet_layer_tcp::{Bound, Ends, Syns};

fn state(host: &Host) -> TcpState {
    host.row_state(0).expect("a row in use")
}

/// A listener that took a SYN, that SYN, and its SYN,ACK when `answered`.
fn half_open(stamps: bool, answered: bool) -> (Host, Vec<u8>, Option<Vec<u8>>) {
    let (mut a, mut b) = (made(4096, 1), made(4096, 2));
    let _ = b.listen(0, 80, Bound::Any).expect("a free place");
    let ends = Ends {
        network: A_TO_B,
        local_port: 10_000,
        remote_port: 80,
    };
    let _ = a.connect(0, ends, 1).expect("a free place");
    row_set(&mut a, 0, TcpSetting::Timestamps(stamps));
    let syn = drain(&mut a, 1).remove(0);
    let _ = b.take(&A_TO_B, &syn, Syns::Taken, 0, 1, 0);
    let reply = answered.then(|| drain(&mut b, 1).remove(0));
    assert_eq!(state(&b), TcpState::SynReceived);
    (b, syn, reply)
}

/// The peer's SYN with `text` comes again; its SYN,ACK was lost. What the
/// host does with the ACK of its first SYN,ACK afterwards.
fn again(stamps: bool, answered: bool, text: &[u8]) -> (TcpState, TcpState) {
    let (mut b, syn, reply) = half_open(stamps, answered);
    let more = text_at(&A_TO_B, &syn, seq_of(&syn), text);
    let _ = b.take(&A_TO_B, &more, Syns::Taken, 0, 1_000, 0);
    let after = state(&b);
    let sent = drain(&mut b, 1_000);
    let Some(reply) = reply.or_else(|| sent.first().cloned()) else {
        return (after, state(&b));
    };
    for s in &sent {
        assert_eq!(flags_of(s) & (F_SYN | F_ACK | F_RST), F_SYN | F_ACK);
        assert_eq!((seq_of(s), text_len(s)), (seq_of(&reply), 0));
    }
    let ack = with_flags(&A_TO_B, &syn, F_ACK, F_SYN);
    let mut ack = text_at(&A_TO_B, &ack, seq_of(&syn).wrapping_add(1), &[]);
    ack = with_ack(&A_TO_B, &ack, seq_of(&reply).wrapping_add(1));
    fix(&A_TO_B, &mut ack);
    let _ = b.take(&A_TO_B, &ack, Syns::Taken, 0, 1_001, 0);
    (after, state(&b))
}

#[test]
fn a_syn_again_with_text_keeps_the_connection() {
    for stamps in [false, true] {
        for answered in [false, true] {
            for text in [&[][..], &[7], &[7, 8, 9]] {
                assert_eq!(
                    again(stamps, answered, text),
                    (TcpState::SynReceived, TcpState::Established),
                    "timestamps {stamps}, answered {answered}, {} octets",
                    text.len()
                );
            }
        }
    }
}

/// With an ACK the text's segment goes on to the fifth check: a right ACK
/// opens the connection and the text is taken; ACK = ISS gets a reset.
#[test]
fn an_old_syn_ack_with_text_counts_as_its_text() {
    for right in [true, false] {
        let (mut b, syn, reply) = half_open(false, true);
        let iss = seq_of(&reply.expect("the SYN,ACK"));
        let seg = with_flags(&A_TO_B, &syn, F_ACK, 0);
        let seg = with_ack(&A_TO_B, &seg, iss.wrapping_add(u32::from(right)));
        let seg = text_at(&A_TO_B, &seg, seq_of(&syn), &[7]);
        let _ = b.take(&A_TO_B, &seg, Syns::Taken, 0, 2, 0);
        if right {
            assert_eq!(state(&b), TcpState::Established);
            assert_eq!(b.row_unread(0), 1);
        } else {
            assert_eq!(state(&b), TcpState::SynReceived);
            let sent = drain(&mut b, 2);
            assert_eq!(sent.len(), 1);
            assert_eq!((flags_of(&sent[0]), seq_of(&sent[0])), (F_RST, iss));
        }
    }
}

/// A SYN three before the peer's own, with an ACK. Its SYN is before the
/// window, so the ACK decides (RFC 9293 section 3.10.7.4, fifth check): the
/// ACK of our SYN opens the connection. ACK = ISS gets a reset at that number
/// (`<SEQ=SEG.ACK><CTL=RST>`), and an ACK past our SYN a challenge ACK (RFC
/// 5961 section 5.2); neither opens it.
#[test]
fn an_old_syn_at_another_number_opens_only_with_the_ack_of_ours() {
    for (past_iss, answer) in [(1, None), (0, Some(F_RST)), (2, Some(F_ACK))] {
        let (mut b, syn, reply) = half_open(false, true);
        let ack = seq_of(&reply.expect("the SYN,ACK")).wrapping_add(past_iss);
        let seg = with_flags(&A_TO_B, &syn, F_ACK, 0);
        let seg = with_ack(&A_TO_B, &seg, ack);
        let older = seq_of(&syn).wrapping_sub(3);
        let seg = text_at(&A_TO_B, &seg, older, &[1, 2, 3, 4, 5]);
        let _ = b.take(&A_TO_B, &seg, Syns::Taken, 0, 2, 0);
        if let Some(flags) = answer {
            assert_eq!(state(&b), TcpState::SynReceived);
            assert_eq!(b.row_unread(0), 0);
            let sent = drain(&mut b, 2);
            assert_eq!(sent.len(), 1);
            assert_eq!(flags_of(&sent[0]), flags);
            if flags == F_RST {
                assert_eq!(seq_of(&sent[0]), ack);
            }
        } else {
            assert_eq!(state(&b), TcpState::Established);
            assert_eq!(b.row_unread(0), 2);
        }
    }
}
