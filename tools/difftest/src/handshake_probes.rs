//! Probes of segments that open a connection and carry more than the
//! handshake needs: text, a FIN, an echo of a time never sent. And of a
//! stream that ends before text that already came.

use crate::probe::{Ctx, Probe, Role, Step, acks, established, keep, nothing_but_syn, rst_at};
use crate::wire::{Tcp, flag};

const OPENS: u8 = flag::SYN | flag::ACK;

/// Waits for the SYN of a stack that connects.
fn its_syn() -> Step {
    Step {
        label: "(its SYN)",
        make: None,
        judge: |_, a| match a {
            [t, ..] if t.has(flag::SYN) => Ok(()),
            _ => Err("must send a SYN".into()),
        },
        after: |c, a| {
            if let Some(t) = a.iter().find(|t| t.has(flag::SYN)) {
                c.their_isn = t.seq;
                c.rcv_nxt = t.seq.wrapping_add(1);
                c.their_tsval = t.options.timestamps.map_or(0, |(value, _)| value);
            }
        },
    }
}

/// Every octet up to `len` after the harness's SYN is acknowledged.
fn acks_after_syn(c: &Ctx, a: &[Tcp], len: u32) -> Result<(), String> {
    acks(a, c.snd_nxt.wrapping_add(1 + len))
}

/// The host took this many octets more, a SYN and a FIN counted as one each.
const fn took(c: &mut Ctx, octets: u32) {
    c.snd_nxt = c.snd_nxt.wrapping_add(octets);
}

/// Ten octets in order.
fn ten_more() -> Step {
    Step {
        label: "then 10 octets in order",
        make: Some(|c| c.data(10)),
        judge: |c, a| acks(a, c.snd_nxt.wrapping_add(10)),
        after: |c, _| took(c, 10),
    }
}

fn connecting(name: &'static str, role: Role, steps: Vec<Step>) -> Probe {
    let steps = std::iter::once(its_syn()).chain(steps).collect();
    Probe { name, role, steps }
}

/// A SYN,ACK with text or a FIN on it, and one with a wrong echo.
fn syn_ack_probes() -> Vec<Probe> {
    vec![
        connecting(
            "synsent-text-on-syn-ack",
            Role::Connect,
            vec![
                // RFC 9293 3.10.7.3 fourth: "If there are other controls or text in the segment, then continue processing at the sixth step under Section 3.10.7.4 where the URG bit is checked; otherwise, return."
                // Its seventh step takes the text: "Data from segments can be moved into buffers until either the buffer is full or the segment is empty."
                Step {
                    label: "SYN,ACK with 10 octets",
                    make: Some(|c| c.seg(OPENS, c.snd_nxt, c.rcv_nxt, 10)),
                    judge: |c, a| acks_after_syn(c, a, 10),
                    after: |c, _| took(c, 11),
                },
                // Linux leaves the text; a sender that gets no acknowledgment of it sends it again (RFC 6298 5.4), and then it must be taken.
                Step {
                    label: "the 10 octets again",
                    make: Some(|c| c.seg(flag::ACK, c.snd_nxt.wrapping_sub(10), c.rcv_nxt, 10)),
                    judge: |c, a| acks(a, c.snd_nxt),
                    after: keep,
                },
                ten_more(),
            ],
        ),
        connecting(
            "synsent-fin-on-syn-ack",
            Role::Connect,
            vec![
                // As above, and then the eighth step of 3.10.7.4: "If the FIN bit is set, signal the user "connection closing" ..., advance RCV.NXT over the FIN, and send an acknowledgment for the FIN."
                Step {
                    label: "SYN,ACK with 10 octets and a FIN",
                    make: Some(|c| c.seg(OPENS | flag::FIN, c.snd_nxt, c.rcv_nxt, 10)),
                    judge: |c, a| acks_after_syn(c, a, 11),
                    after: |c, _| took(c, 12),
                },
                Step {
                    label: "the octets and the FIN again",
                    make: Some(|c| {
                        let at = c.snd_nxt.wrapping_sub(11);
                        c.seg(flag::ACK | flag::FIN, at, c.rcv_nxt, 10)
                    }),
                    judge: |c, a| acks(a, c.snd_nxt),
                    after: keep,
                },
            ],
        ),
        // No RFC says what a host does with an echo of a time it never sent:
        // judged by Linux (tcp_rcv_synsent_state_process, PAWSActiveRejected),
        // which answers as to a wrong ACK number and waits on.
        connecting(
            "synsent-echo-never-sent",
            Role::ConnectTimestamps,
            vec![
                Step {
                    label: "SYN,ACK that echoes a time 1,000 s ahead",
                    make: Some(|c| {
                        let echo = c.their_tsval.wrapping_add(1_000_000);
                        c.seg_ts(OPENS, c.snd_nxt, c.rcv_nxt, 1000, echo)
                    }),
                    judge: |c, a| rst_at(a, c.rcv_nxt, None),
                    after: keep,
                },
                Step {
                    label: "then the right SYN,ACK",
                    make: Some(|c| c.seg_ts(OPENS, c.snd_nxt, c.rcv_nxt, 1000, c.their_tsval)),
                    judge: |c, a| acks_after_syn(c, a, 0),
                    after: keep,
                },
            ],
        ),
    ]
}

/// Two SYNs that cross, with text on the harness's.
fn crossing_probes() -> Vec<Probe> {
    vec![connecting(
        "simultaneous-open-text",
        Role::Connect,
        vec![
            // RFC 9293 3.10.7.3 fourth: "enter SYN-RECEIVED, form a SYN,ACK segment <SEQ=ISS><ACK=RCV.NXT><CTL=SYN,ACK> and send it. ... If there are other controls or text in the segment, queue them for processing after the ESTABLISHED state has been reached".
            Step {
                label: "a SYN of our own with 10 octets",
                make: Some(|c| c.seg(flag::SYN, c.snd_nxt, 0, 10)),
                judge: |c, a| {
                    let right = |t: &Tcp| {
                        let taken = t.ack.wrapping_sub(c.snd_nxt);
                        t.has(OPENS) && t.seq == c.their_isn && [1, 11].contains(&taken)
                    };
                    if a.iter().any(right) {
                        Ok(())
                    } else {
                        Err("must answer <SEQ=ISS><ACK=RCV.NXT><CTL=SYN,ACK>".into())
                    }
                },
                after: |c, _| took(c, 1),
            },
            // The sender repeats what nobody acknowledged (RFC 6298 5.4); whatever the host kept of the text, the whole of it is taken once the connection is open.
            Step {
                label: "the 10 octets with the ACK of its SYN",
                make: Some(|c| c.data(10)),
                judge: |c, a| acks(a, c.snd_nxt.wrapping_add(10)),
                after: |c, _| took(c, 10),
            },
            ten_more(),
        ],
    )]
}

/// The harness ends its stream before text that it sent already.
fn early_end_probe() -> Probe {
    established(
        "fin-before-held-text",
        vec![
            // RFC 9293 3.10.7.4: "segments with higher beginning sequence numbers SHOULD be held for later processing (SHLD-31)". RFC 5681 4.2: "Out-of-order data segments SHOULD be acknowledged immediately".
            Step {
                label: "octets 20 to 30",
                make: Some(|c| c.seg(flag::ACK, c.snd_nxt.wrapping_add(20), c.rcv_nxt, 10)),
                judge: |c, a| acks(a, c.snd_nxt),
                after: keep,
            },
            Step {
                label: "octets 5 to 10 and a FIN",
                make: Some(|c| {
                    let at = c.snd_nxt.wrapping_add(5);
                    c.seg(flag::ACK | flag::FIN, at, c.rcv_nxt, 5)
                }),
                judge: |c, a| acks(a, c.snd_nxt),
                after: keep,
            },
            // The stream ends at the FIN. RFC 9293 3.10.7.4, text in CLOSE-WAIT: "This should not occur since a FIN has been received from the remote side. Ignore the segment text."
            Step {
                label: "octets 0 to 5: the stream is whole",
                make: Some(|c| c.data(5)),
                judge: |c, a| acks(a, c.snd_nxt.wrapping_add(11)),
                after: |c, _| took(c, 11),
            },
            Step {
                label: "octets 20 to 30 again, past the FIN",
                make: Some(|c| c.seg(flag::ACK, c.snd_nxt.wrapping_add(9), c.rcv_nxt, 10)),
                judge: |c, a| {
                    if a.iter().all(|t| t.has(flag::ACK) && t.ack == c.snd_nxt) {
                        Ok(())
                    } else {
                        Err("must not take text past the FIN".into())
                    }
                },
                after: keep,
            },
        ],
    )
}

/// A reset for a SYN in SYN-SENT that acknowledges nothing.
fn reset_probe() -> Probe {
    connecting(
        "synsent-rst-without-ack",
        Role::Connect,
        vec![
            // RFC 9293 3.10.7.3 second: "Otherwise (no ACK), drop the segment and return."
            Step {
                label: "RST without an ACK",
                make: Some(|c| c.seg(flag::RST, c.snd_nxt, 0, 0)),
                judge: nothing_but_syn,
                after: keep,
            },
            Step {
                label: "then the SYN,ACK (still in SYN-SENT)",
                make: Some(|c| c.seg(OPENS, c.snd_nxt, c.rcv_nxt, 0)),
                judge: |c, a| acks_after_syn(c, a, 0),
                after: keep,
            },
        ],
    )
}

pub fn all() -> Vec<Probe> {
    let mut all = syn_ack_probes();
    all.extend(crossing_probes());
    all.extend([early_end_probe(), reset_probe()]);
    all
}
