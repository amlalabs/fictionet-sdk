use super::*;
use crate::iface::{Config, SocketSet};
use crate::wire::{Ipv4Address, TcpPacket, TcpSum};

type TestResult<T = ()> = Result<T, &'static str>;

fn context(seed: u64) -> TestResult<Context> {
    Context::new(
        Config {
            ip_addr: Ipv4Address::new(192, 0, 2, 1).into(),
            random_seed: seed,
        },
        1500,
        Instant::ZERO,
    )
    .ok_or("context")
}

fn socket(capacity: usize) -> Socket<'static> {
    Socket::new(
        SocketBuffer::new(vec![0; capacity]),
        SocketBuffer::new(vec![0; capacity]),
    )
}

fn established(capacity: usize) -> TestResult<(Socket<'static>, Context)> {
    let mut cx = context(capacity as u64)?;
    let mut s = socket(capacity);
    let local = IpEndpoint::new(Ipv4Address::new(192, 0, 2, 1).into(), 80);
    let remote = IpEndpoint::new(Ipv4Address::new(192, 0, 2, 2).into(), 1234);
    s.tuple = Some(Tuple { local, remote });
    s.state = State::Established;
    s.local_seq_no = cx.initial_seq(local, remote);
    s.remote_seq_no = cx.initial_seq(remote, local);
    s.remote_last_seq = s.local_seq_no;
    s.local_seq_max = s.local_seq_no;
    s.remote_last_ack = Some(s.remote_seq_no);
    s.remote_win_len = capacity;
    s.remote_last_win = s.scaled_window();
    s.remote_win_end = Some(s.remote_seq_no + capacity);
    s.set_ack_delay(None);
    s.set_nagle_enabled(false);
    Ok((s, cx))
}

fn segment<'b, O>(s: &Socket<'_, O>, payload: &'b [u8]) -> TestResult<(IpRepr, TcpRepr<'b>)> {
    let tuple = s.tuple.ok_or("tuple")?;
    let repr = TcpRepr {
        src_port: tuple.remote.port,
        dst_port: tuple.local.port,
        control: TcpControl::None,
        seq_number: s.remote_seq_no + s.rx_buffer.len(),
        ack_number: Some(s.local_seq_no),
        window_len: u16::MAX,
        window_scale: None,
        max_seg_size: None,
        sack_permitted: false,
        sack_ranges: [None; 3],
        timestamp: None,
        extra: &[],
        layout: crate::wire::OptionLayout::default(),
        payload,
    };
    let ip = IpRepr::new(
        tuple.remote.addr,
        tuple.local.addr,
        IpProtocol::Tcp,
        repr.buffer_len(),
        64,
    );
    Ok((ip, repr))
}

fn receive<O: SegmentOptions>(
    s: &mut Socket<'_, O>,
    cx: &mut Context,
    payload: &[u8],
    offset: usize,
    control: TcpControl,
) -> TestResult<Option<(IpRepr, TcpRepr<'static>)>> {
    let (ip, mut repr) = segment(s, payload)?;
    repr.seq_number += offset;
    repr.control = control;
    Ok(s.process(cx, &ip, &repr, repr.extra))
}

#[test]
fn unread_bytes_survive_abort_and_peek_does_not_consume_them() -> TestResult {
    for count in 1..64 {
        let (mut s, mut cx) = established(64)?;
        let input: Vec<_> = (0..count).map(|i| i as u8).collect();
        receive(&mut s, &mut cx, &input, 0, TcpControl::None)?;
        let queued = s.recv_queue();
        assert!(
            s.peek(usize::MAX)
                .map_err(|_| "peek")?
                .iter()
                .eq(input.iter())
        );
        assert_eq!(s.recv_queue(), queued);
        s.abort();
        let mut output = vec![0; count];
        let n = s
            .recv_slice(&mut output)
            .map_err(|_| "read aborted bytes")?;
        assert_eq!(n, input.len());
        assert_eq!(output, input);
    }
    Ok(())
}

#[test]
fn fin_discards_every_range_after_its_position() -> TestResult {
    for text in [&[][..], &b"ab"[..]] {
        let (mut s, mut cx) = established(64)?;
        receive(&mut s, &mut cx, b"past the finish", 8, TcpControl::None)?;
        assert!(s.has_pending_recv());
        receive(&mut s, &mut cx, text, 0, TcpControl::Fin)?;
        assert!(!s.has_pending_recv());
        assert_eq!(s.state(), State::CloseWait);
        let mut output = vec![0; text.len()];
        if !text.is_empty() {
            let n = s.recv_slice(&mut output).map_err(|_| "finish text")?;
            assert_eq!(n, text.len());
            assert_eq!(output, text);
        }
        assert_eq!(s.recv_slice(&mut [0; 1]), Err(RecvError::Finished));
    }
    Ok(())
}

#[test]
fn fin_outside_the_window_waits_for_the_missing_text() -> TestResult {
    let (mut s, mut cx) = established(8)?;
    receive(&mut s, &mut cx, b"later", 4, TcpControl::Fin)?;
    assert!(!s.rx_fin_received);
    assert_eq!(s.state(), State::Established);
    let text = b"abcdefgh";
    receive(&mut s, &mut cx, text, 0, TcpControl::None)?;
    let mut out = [0; 8];
    s.recv_slice(&mut out).map_err(|_| "text")?;
    assert!(s.may_recv());
    receive(&mut s, &mut cx, &[], 0, TcpControl::Fin)?;
    assert_eq!(s.recv_slice(&mut out), Err(RecvError::Finished));
    Ok(())
}

#[test]
fn ambiguous_acknowledgments_never_advance_or_dequeue_sent_data() -> TestResult {
    for close_before_syn in [false, true] {
        let (mut s, mut cx) = established(64)?;
        if close_before_syn {
            s.state = State::SynReceived;
            s.close();
        } else {
            s.send_slice(b"unacknowledged").map_err(|_| "write")?;
            s.dispatch(&mut cx, |_, _| Ok(()))?;
        }
        let before = s.local_seq_no;
        let queued = s.send_queue();
        let (ip, mut repr) = segment(&s, &[])?;
        repr.ack_number = Some(TcpSeqNumber(before.0.wrapping_add(i32::MIN)));
        assert!(s.process(&mut cx, &ip, &repr, &[]).is_some());
        assert_eq!(s.local_seq_no, before);
        assert_eq!(s.send_queue(), queued);
    }
    Ok(())
}

#[test]
fn bad_active_handshake_acknowledgments_reset_with_any_other_flag() -> TestResult {
    for control in [TcpControl::None, TcpControl::Psh, TcpControl::Fin] {
        let (mut s, mut cx) = established(64)?;
        s.state = State::SynSent;
        let (ip, mut repr) = segment(&s, &[])?;
        repr.control = control;
        repr.ack_number = Some(s.local_seq_no + 2);
        let (_, reply) = s.process(&mut cx, &ip, &repr, &[]).ok_or("reset reply")?;
        assert!(reply.is_reset());
        assert_eq!(s.state(), State::SynSent);
        s.close();
        let mut sent = false;
        s.dispatch(&mut cx, |_, _| {
            sent = true;
            Ok(())
        })?;
        assert!(!sent);
    }
    Ok(())
}

#[test]
fn a_second_fin_still_acknowledges_our_finish() -> TestResult {
    for state in [State::LastAck, State::Closing] {
        let (mut s, mut cx) = established(64)?;
        s.state = state;
        s.rx_fin_received = true;
        s.local_seq_max = s.local_seq_no + 1;
        s.remote_last_seq = s.local_seq_max;
        let (ip, mut repr) = segment(&s, &[])?;
        repr.control = TcpControl::Fin;
        repr.ack_number = Some(s.local_seq_max);
        s.process(&mut cx, &ip, &repr, &[]);
        assert_eq!(
            s.state(),
            if state == State::LastAck {
                State::Closed
            } else {
                State::TimeWait
            }
        );
    }
    Ok(())
}

#[test]
fn repeated_fin_is_acknowledged_even_during_challenge_rate_limiting() -> TestResult {
    let (mut s, mut cx) = established(64)?;
    s.state = State::TimeWait;
    s.rx_fin_received = true;
    s.challenge_ack_timer = Instant::from_micros(i64::MAX);
    let (ip, mut repr) = segment(&s, &[])?;
    repr.seq_number = repr.seq_number - 1;
    repr.control = TcpControl::Fin;
    assert!(s.process(&mut cx, &ip, &repr, &[]).is_some());
    Ok(())
}

#[test]
fn time_wait_answers_data_at_a_closed_window() -> TestResult {
    let (mut s, mut cx) = established(0)?;
    s.state = State::TimeWait;
    s.rx_fin_received = true;
    assert!(receive(&mut s, &mut cx, b"probe", 0, TcpControl::None)?.is_some());
    assert!(!s.can_recv());
    Ok(())
}

#[test]
fn refused_retransmissions_retain_a_future_retry() -> TestResult {
    for fast in [false, true] {
        let (mut s, mut cx) = established(128)?;
        let input = b"retained through refused retransmission";
        s.send_slice(input).map_err(|_| "write")?;
        s.dispatch(&mut cx, |_, (_, repr)| {
            assert_eq!(repr.payload, input);
            Ok(())
        })?;
        if fast {
            s.timer.set_for_fast_retransmit();
        } else {
            let PollAt::Time(at) = s.timer.poll_at() else {
                return Err("retransmission timer");
            };
            cx.set_now(at);
        }
        let failed: Result<(), ()> = s.dispatch(&mut cx, |_, _| Err(()));
        assert!(failed.is_err());
        let PollAt::Time(retry) = s.poll_at(&mut cx) else {
            return Err("future retry");
        };
        assert!(retry > cx.now());
        cx.set_now(retry);
        let mut emitted = false;
        s.dispatch(&mut cx, |_, (_, repr)| {
            emitted = true;
            assert_eq!(repr.payload, input);
            Ok(())
        })?;
        assert!(emitted);
    }
    Ok(())
}

#[test]
fn partial_acknowledgments_remove_only_acknowledged_bytes() -> TestResult {
    let (mut s, mut cx) = established(128)?;
    let input: Vec<_> = (0..96).collect();
    s.send_slice(&input).map_err(|_| "write")?;
    s.dispatch(&mut cx, |_, _| Ok(()))?;
    let mut remaining = input.len();
    while remaining > 0 {
        let count = remaining.min(7);
        let (ip, mut repr) = segment(&s, &[])?;
        repr.ack_number = Some(s.local_seq_no + count);
        s.process(&mut cx, &ip, &repr, &[]);
        remaining -= count;
        assert_eq!(s.send_queue(), remaining);
    }
    Ok(())
}

#[test]
fn small_segments_preserve_the_advertised_byte_window() -> TestResult {
    for size in [1, 2, 7, 31] {
        let (mut s, mut cx) = established(128)?;
        let mut input = Vec::new();
        for value in 0..128 / size {
            let part = vec![value as u8; size];
            input.extend_from_slice(&part);
            receive(&mut s, &mut cx, &part, 0, TcpControl::None)?;
            assert_eq!(s.recv_queue(), input.len());
            assert!(s.recv_queue() <= s.recv_capacity());
            let previous_end = s.remote_win_end;
            s.dispatch(&mut cx, |_, (_, repr)| {
                let end = repr.ack_number.ok_or("ack")? + usize::from(repr.window_len);
                assert!(end >= previous_end.unwrap_or(end));
                Ok(())
            })?;
        }
        let mut output = vec![0; input.len()];
        s.recv_slice(&mut output).map_err(|_| "read")?;
        assert_eq!(output, input);
    }
    Ok(())
}

#[derive(Clone, Debug, Default)]
struct Options {
    held: Vec<u8>,
    hold: bool,
    oversized: bool,
    reject: bool,
    seen: usize,
}

impl SegmentOptions for Options {
    fn room(&self) -> usize {
        4
    }
    fn sent(&mut self, _: &Outgoing<'_>, out: &mut Vec<u8>) {
        out.extend_from_slice(&[253, 2]);
    }
    fn received(&mut self, _: &Incoming<'_>) -> Verdict {
        self.seen = self.seen.saturating_add(1);
        if self.reject {
            Verdict::Reset(Vec::new())
        } else {
            Verdict::Acknowledge
        }
    }
    fn arrived(&mut self, _: u32, data: &[u8], room: usize, out: &mut Vec<u8>) -> Verdict {
        if self.hold {
            self.held.extend_from_slice(data);
        } else {
            out.extend(data.iter().copied().filter(|byte| *byte != b'x'));
        }
        if self.oversized {
            out.resize(room.saturating_add(1), 0);
        }
        Verdict::Take
    }
    fn drain(&mut self, room: usize, out: &mut Vec<u8>) -> Verdict {
        let count = room.min(self.held.len());
        out.extend(self.held.drain(..count));
        Verdict::Take
    }
}

#[test]
fn typed_hooks_filter_bytes_and_survive_independent_cloning() -> TestResult {
    let (plain, mut cx) = established(64)?;
    let mut s = plain
        .with_options(Some(Options::default()))
        .map_err(|_| "options")?;
    let input = b"axbxcxd";
    receive(&mut s, &mut cx, input, 0, TcpControl::None)?;
    let mut copy = s.clone();
    let mut output = [0; 16];
    let n = copy.recv_slice(&mut output).map_err(|_| "read clone")?;
    assert!(
        output
            .get(..n)
            .ok_or("output")?
            .iter()
            .copied()
            .eq(input.iter().copied().filter(|byte| *byte != b'x'))
    );
    assert!(s.can_recv());
    assert!(!copy.can_recv());
    copy.abort();
    assert_eq!(s.state(), State::Established);
    s.dispatch(&mut cx, |_, (_, repr)| {
        assert!(
            crate::wire::TcpOptions::new(repr.extra)
                .any(|option| matches!(option, Ok(TcpOption::Unknown { kind: 253, .. })))
        );
        Ok(())
    })?;
    Ok(())
}

#[test]
fn hooks_reset_on_oversized_output_and_discard_rejected_unread_bytes() -> TestResult {
    for oversized in [false, true] {
        let (plain, mut cx) = established(64)?;
        let mut s = plain
            .with_options(Some(Options::default()))
            .map_err(|_| "options")?;
        receive(&mut s, &mut cx, b"readable", 0, TcpControl::None)?;
        assert!(s.can_recv());
        let options = s.segment_options.as_mut().ok_or("installed options")?;
        options.oversized = oversized;
        options.reject = !oversized;
        receive(&mut s, &mut cx, b"rejected", 0, TcpControl::None)?;
        assert_eq!(s.state(), State::Closed);
        assert!(!s.can_recv());
    }
    Ok(())
}

#[test]
fn reads_release_held_hook_bytes_without_a_peer_segment() -> TestResult {
    let (mut plain, mut cx) = established(16)?;
    receive(&mut plain, &mut cx, b"ready", 0, TcpControl::None)?;
    let mut s = plain
        .with_options(Some(Options {
            hold: true,
            ..Options::default()
        }))
        .map_err(|_| "options")?;
    let held = b"held";
    receive(&mut s, &mut cx, held, 0, TcpControl::None)?;
    let mut ready = [0; 5];
    s.recv_slice(&mut ready).map_err(|_| "first read")?;
    assert_eq!(s.recv_queue(), held.len());
    let mut output = [0; 4];
    s.recv_slice(&mut output).map_err(|_| "released read")?;
    assert_eq!(&output, held);
    Ok(())
}

#[test]
fn a_cloned_socket_keeps_ready_pending_and_unacknowledged_bytes() -> TestResult {
    let (mut s, mut cx) = established(64)?;
    receive(&mut s, &mut cx, b"ready", 0, TcpControl::None)?;
    receive(&mut s, &mut cx, b"later", 3, TcpControl::None)?;
    let input = b"outgoing";
    s.send_slice(input).map_err(|_| "write")?;
    let mut copy = s.clone();
    let mut copied_context = cx.clone();
    copy.recv_slice(&mut [0; 5]).map_err(|_| "copy read")?;
    assert!(s.can_recv());
    assert!(copy.has_pending_recv() && s.has_pending_recv());
    copy.dispatch(&mut copied_context, |_, (_, repr)| {
        assert_eq!(repr.payload, input);
        Ok(())
    })?;
    assert_eq!(s.flight_size(), 0);
    assert!(copy.flight_size() > s.flight_size());
    Ok(())
}

#[test]
fn socket_observations_are_unique_and_removed_slots_have_no_pending_work() -> TestResult {
    let mut set = SocketSet::default();
    let handle = set.add(socket(64));
    for _ in 0..8 {
        set.mark_changed(handle);
        set.get_mut(handle).ok_or("socket")?;
    }
    assert_eq!(set.changed().count(), set.iter().count());
    set.acknowledge_changed(handle);
    assert!(set.changed().next().is_none());
    let removed = set.remove(handle).ok_or("remove")?;
    assert!(set.get(handle).is_none());
    assert!(set.remove(handle).is_none());
    assert!(set.changed().next().is_none());
    let replacement = set.add(removed);
    assert_eq!(replacement, handle);
    assert!(set.get(replacement).is_some());
    Ok(())
}

#[test]
fn ready_sockets_rotate_under_backpressure_and_restart_in_slot_order() -> TestResult {
    let mut cx = context(91)?;
    let mut set = SocketSet::default();
    for _ in 0..4 {
        let (mut s, _) = established(64)?;
        s.abort();
        set.add(s);
    }
    assert_eq!(set.prepare(&mut cx, Instant::ZERO), set.iter().count());
    let first = set.next_ready().ok_or("first")?;
    set.dispatched(first, true);
    assert_eq!(set.next_ready(), Some(first));
    let mut previous = first;
    for _ in 1..set.iter().count() {
        set.dispatched(previous, false);
        let next = set.next_ready().ok_or("next")?;
        assert!(next > previous);
        previous = next;
    }
    set.finish_egress();
    assert_eq!(set.next_ready(), Some(first));
    Ok(())
}

fn deliver(
    source: &mut Socket<'_>,
    destination: &mut Socket<'_>,
    source_context: &mut Context,
    destination_context: &mut Context,
) -> TestResult<bool> {
    let mut emitted = false;
    let mut reply = None;
    source.dispatch(source_context, |_, (ip, repr)| {
        emitted = true;
        let mut bytes = vec![0; ip.buffer_len()];
        let (header, payload) = bytes.split_at_mut(ip.header_len());
        ip.emit(header);
        repr.emit(
            &mut TcpPacket::new_unchecked(payload),
            &ip.src_addr(),
            &ip.dst_addr(),
        );
        let parsed_ip = IpRepr::parse(&bytes).map_err(|_| "IP parse")?;
        let payload = bytes.get(parsed_ip.header_len()..).ok_or("TCP bytes")?;
        let packet = TcpPacket::new_checked(payload).map_err(|_| "TCP packet")?;
        let parsed = TcpRepr::parse(&packet, &parsed_ip.src_addr(), &parsed_ip.dst_addr())
            .map_err(|_| "TCP parse")?;
        assert!(destination.accepts(destination_context, &parsed_ip, &parsed));
        reply = destination.process(destination_context, &parsed_ip, &parsed, packet.options());
        Ok(())
    })?;
    if let Some((ip, repr)) = reply {
        source.process(source_context, &ip, &repr, repr.extra);
    }
    Ok(emitted)
}

#[test]
fn literal_ports_complete_handshakes_transfer_bytes_and_close() -> TestResult {
    for local_port in [0, 1, u16::MAX] {
        for remote_port in [0, 1, u16::MAX] {
            let local = IpEndpoint::new(Ipv4Address::new(192, 0, 2, 1).into(), local_port);
            let remote = IpEndpoint::new(Ipv4Address::new(192, 0, 2, 2).into(), remote_port);
            let mut client_context = context(u64::from(local_port))?;
            let mut server_context = context(u64::from(remote_port))?;
            let mut client = socket(512);
            let mut server = socket(512);
            client.set_ack_delay(None);
            server.set_ack_delay(None);
            server.listen(remote).map_err(|_| "listen")?;
            client
                .connect(&mut client_context, remote, local)
                .map_err(|_| "connect")?;
            assert!(deliver(
                &mut client,
                &mut server,
                &mut client_context,
                &mut server_context
            )?);
            assert!(deliver(
                &mut server,
                &mut client,
                &mut server_context,
                &mut client_context
            )?);
            assert!(deliver(
                &mut client,
                &mut server,
                &mut client_context,
                &mut server_context
            )?);
            assert_eq!(client.state(), State::Established);
            assert_eq!(server.state(), State::Established);
            let input: Vec<_> = (0..257).map(|i| i as u8).collect();
            assert_eq!(client.send_slice(&input).map_err(|_| "write")?, input.len());
            deliver(
                &mut client,
                &mut server,
                &mut client_context,
                &mut server_context,
            )?;
            deliver(
                &mut server,
                &mut client,
                &mut server_context,
                &mut client_context,
            )?;
            let mut output = vec![0; input.len()];
            server.recv_slice(&mut output).map_err(|_| "read")?;
            assert_eq!(output, input);
            assert_eq!(client.send_queue(), 0);
            client.close();
            deliver(
                &mut client,
                &mut server,
                &mut client_context,
                &mut server_context,
            )?;
            assert_eq!(server.state(), State::CloseWait);
            assert_eq!(server.recv_slice(&mut output), Err(RecvError::Finished));
        }
    }
    Ok(())
}

#[test]
fn small_syn_windows_do_not_cause_repeated_syn_acknowledgments() -> TestResult {
    let (mut s, mut cx) = established(128)?;
    let tuple = s.tuple.ok_or("tuple")?;
    s.forget();
    s.listen(tuple.local).map_err(|_| "listen")?;
    s.set_settings(Settings {
        syn_window: Some(16),
        ..Settings::default()
    });
    let mut peer = socket(128);
    peer.connect(&mut cx, tuple.local, tuple.remote)
        .map_err(|_| "connect")?;
    let mut peer_context = context(11)?;
    deliver(&mut peer, &mut s, &mut peer_context, &mut cx)?;
    let mut sent = false;
    let syn_window = s.settings.syn_window;
    s.dispatch(&mut cx, |_, (_, repr)| {
        sent = true;
        assert_eq!(Some(repr.window_len), syn_window);
        Ok(())
    })?;
    assert!(sent);
    assert!(matches!(s.poll_at(&mut cx), PollAt::Time(at) if at > cx.now()));
    Ok(())
}

#[test]
fn configured_hop_limit_identification_mss_and_options_reach_the_wire() -> TestResult {
    for mss in [
        SynMss::Interface,
        SynMss::Fixed(900),
        SynMss::Peer { max: 1200 },
    ] {
        let (mut s, mut cx) = established(128)?;
        let tuple = s.tuple.ok_or("tuple")?;
        s.forget();
        s.set_syn_mss(mss);
        s.set_hop_limit(Some(43));
        s.set_ipv4_identification(u16::MAX);
        s.connect(&mut cx, tuple.remote, tuple.local)
            .map_err(|_| "connect")?;
        let options = [TcpOption::Unknown {
            kind: 253,
            data: b"hi",
        }];
        s.set_syn_options(&options).map_err(|_| "options")?;
        let hop_limit = s.hop_limit;
        s.dispatch(&mut cx, |_, (ip, repr)| {
            let IpRepr::Ipv4(ip) = ip else {
                return Err("IPv4");
            };
            assert_eq!(Some(ip.hop_limit), hop_limit);
            assert_eq!(ip.identification, u16::MAX);
            let advertised = repr.max_seg_size.ok_or("MSS")?;
            match mss {
                SynMss::Fixed(value) => assert_eq!(advertised, value),
                SynMss::Peer { max } => assert!(advertised <= max),
                SynMss::Interface => {
                    assert!(usize::from(advertised) + ip.buffer_len() + TCP_HEADER_LEN <= 1500)
                }
            }
            assert!(
                TcpOptions::new(repr.extra)
                    .map(|option| option.ok())
                    .eq(options.into_iter().map(Some))
            );
            Ok(())
        })?;
        assert_eq!(s.ipv4_identification, Some(0));
    }
    Ok(())
}

#[test]
fn packet_checksums_reject_mutation_and_extensions_can_be_ignored() -> TestResult {
    let (s, _) = established(64)?;
    let input = b"checksummed payload";
    let (ip, mut repr) = segment(&s, input)?;
    repr.window_scale = Some(7);
    repr.sack_permitted = true;
    let mut bytes = vec![0; repr.buffer_len()];
    repr.emit(
        &mut TcpPacket::new_unchecked(&mut bytes),
        &ip.src_addr(),
        &ip.dst_addr(),
    );
    let packet = TcpPacket::new_checked(&bytes).map_err(|_| "packet")?;
    let mut parsed =
        TcpRepr::parse(&packet, &ip.src_addr(), &ip.dst_addr()).map_err(|_| "checksum")?;
    assert_eq!(parsed.payload, input);
    parsed.ignore_extensions(false, false);
    assert!(parsed.window_scale.is_none() && !parsed.sack_permitted);
    assert!(parsed.sack_ranges.iter().all(Option::is_none));
    *bytes.last_mut().ok_or("payload")? ^= 1;
    let packet = TcpPacket::new_checked(&bytes).map_err(|_| "mutated packet")?;
    assert!(TcpRepr::parse(&packet, &ip.src_addr(), &ip.dst_addr()).is_err());
    assert!(
        TcpRepr::parse_with(
            &packet,
            &ip.src_addr(),
            &ip.dst_addr(),
            false,
            TcpSum::Check
        )
        .is_err()
    );
    let mut header = vec![0; ip.header_len()];
    ip.emit(&mut header);
    assert!(IpRepr::parse(&header).is_err());
    let mut complete = vec![0; ip.buffer_len()];
    ip.emit(&mut complete);
    assert!(IpRepr::parse(&complete).is_ok());
    *complete.get_mut(8).ok_or("hop limit")? ^= 1;
    assert!(IpRepr::parse(&complete).is_err());
    Ok(())
}

#[test]
fn exact_resets_close_synchronized_states_and_restore_passive_listeners() -> TestResult {
    for state in [
        State::SynReceived,
        State::Established,
        State::FinWait1,
        State::FinWait2,
        State::CloseWait,
        State::Closing,
        State::LastAck,
        State::TimeWait,
    ] {
        let (mut s, mut cx) = established(64)?;
        let local = s.local_endpoint().ok_or("local")?;
        s.state = state;
        if state == State::SynReceived {
            s.listen_endpoint = Some(local.into());
        }
        receive(&mut s, &mut cx, &[], 0, TcpControl::Rst)?;
        assert_eq!(
            s.state(),
            if state == State::SynReceived {
                State::Listen
            } else {
                State::Closed
            }
        );
    }
    Ok(())
}

#[test]
fn window_reopening_resends_the_bytes_a_closed_window_may_have_refused() -> TestResult {
    let (mut s, mut cx) = established(64)?;
    let input = b"refused data";
    let first_sequence = s.local_seq_no;
    s.send_slice(input).map_err(|_| "write")?;
    s.dispatch(&mut cx, |_, _| Ok(()))?;
    let (ip, mut repr) = segment(&s, &[])?;
    repr.window_len = 0;
    s.process(&mut cx, &ip, &repr, &[]);
    repr.window_len = 64;
    s.process(&mut cx, &ip, &repr, &[]);
    let mut sent = false;
    s.dispatch(&mut cx, |_, (_, repr)| {
        sent = true;
        assert_eq!(repr.seq_number, first_sequence);
        assert_eq!(repr.payload, input);
        Ok(())
    })?;
    assert!(sent);
    Ok(())
}

#[test]
fn a_socket_cloned_from_borrowed_storage_owns_independent_bytes() -> TestResult {
    let mut receive_storage = [0; 32];
    let mut send_storage = [0; 32];
    let mut original = Socket::new(
        SocketBuffer::new(&mut receive_storage[..]),
        SocketBuffer::new(&mut send_storage[..]),
    );
    let input = b"independent";
    assert_eq!(original.rx_buffer.enqueue_slice(input), input.len());
    let mut copy = original.clone();
    original.rx_buffer.clear();
    assert_eq!(
        original.rx_buffer.enqueue_slice(&[0xff; 32]),
        original.recv_capacity()
    );
    let mut out = [0; 32];
    let count = copy.rx_buffer.dequeue_slice(&mut out);
    assert!(
        out.get(..count)
            .ok_or("copied bytes")?
            .iter()
            .eq(input.iter())
    );
    Ok(())
}

#[test]
fn ipv6_packets_transfer_bytes_with_their_own_pseudo_header() -> TestResult {
    let local = IpEndpoint::new(core::net::Ipv6Addr::LOCALHOST.into(), 80);
    let remote = IpEndpoint::new(
        core::net::Ipv6Addr::new(0x2001, 0xdb8, 0, 0, 0, 0, 0, 2).into(),
        1234,
    );
    let mut client = socket(128);
    let mut server = socket(128);
    let mut client_context = Context::new(
        Config {
            ip_addr: local.addr,
            random_seed: 19,
        },
        1280,
        Instant::ZERO,
    )
    .ok_or("client context")?;
    let mut server_context = Context::new(
        Config {
            ip_addr: remote.addr,
            random_seed: 71,
        },
        1280,
        Instant::ZERO,
    )
    .ok_or("server context")?;
    client.set_ack_delay(None);
    server.set_ack_delay(None);
    server.listen(remote).map_err(|_| "listen")?;
    client
        .connect(&mut client_context, remote, local)
        .map_err(|_| "connect")?;
    deliver(
        &mut client,
        &mut server,
        &mut client_context,
        &mut server_context,
    )?;
    deliver(
        &mut server,
        &mut client,
        &mut server_context,
        &mut client_context,
    )?;
    deliver(
        &mut client,
        &mut server,
        &mut client_context,
        &mut server_context,
    )?;
    let input = b"IPv6 payload";
    client.send_slice(input).map_err(|_| "write")?;
    deliver(
        &mut client,
        &mut server,
        &mut client_context,
        &mut server_context,
    )?;
    let mut output = [0; 128];
    let count = server.recv_slice(&mut output).map_err(|_| "read")?;
    assert!(output.get(..count).ok_or("bytes")?.iter().eq(input.iter()));
    Ok(())
}

#[test]
fn overlapping_retransmissions_preserve_the_first_retained_copy() -> TestResult {
    let (mut s, mut cx) = established(64)?;
    let first = b"early";
    let later = b"abcdefghijkl";
    let offset = 4;
    receive(&mut s, &mut cx, first, offset, TcpControl::None)?;
    receive(&mut s, &mut cx, later, 0, TcpControl::None)?;
    let mut output = vec![0; later.len()];
    s.recv_slice(&mut output).map_err(|_| "read")?;
    let expected = later.iter().copied().enumerate().map(|(index, byte)| {
        index
            .checked_sub(offset)
            .and_then(|at| first.get(at))
            .copied()
            .unwrap_or(byte)
    });
    assert!(output.iter().copied().eq(expected));
    Ok(())
}

#[test]
fn structural_state_is_invariant_when_the_socket_and_clock_move_together() -> TestResult {
    let (mut s, mut cx) = established(64)?;
    s.send_slice(b"pending").map_err(|_| "write")?;
    s.dispatch(&mut cx, |_, _| Ok(()))?;
    let before = s.explore_state(cx.now()).ok_or("state")?;
    let delta = Duration::from_micros(1000);
    s.shift_times(|at| at.checked_add(delta).unwrap_or(at));
    cx.set_now(cx.now().checked_add(delta).ok_or("clock shift")?);
    assert_eq!(s.explore_state(cx.now()), Some(before));
    assert!(s.timer_at().is_some_and(|at| at > cx.now()));
    Ok(())
}

#[test]
fn tcp_option_encoding_preserves_every_option_and_its_successor() -> TestResult {
    for kind in [30, 253, 254] {
        for count in 0..16 {
            let input = vec![kind; count];
            let options = [
                TcpOption::Unknown { kind, data: &input },
                TcpOption::MaxSegmentSize(1400),
            ];
            let bytes =
                encode_options_within(&options, TCP_OPTIONS_MAX_LEN).map_err(|_| "encode")?;
            assert!(
                TcpOptions::new(&bytes)
                    .map(|option| option.ok())
                    .eq(options.into_iter().map(Some))
            );
        }
    }
    Ok(())
}

#[test]
fn sequence_offsets_are_reversible_across_wrapping_and_half_space_is_unordered() {
    for bits in [0, 1, i32::MAX as u32, u32::MAX] {
        let sequence = TcpSeqNumber::new(bits);
        for offset in [0, 1, i32::MAX as u32, 1 << 31, u32::MAX] {
            assert_eq!(sequence.at_offset(offset).relative_to(sequence), offset);
        }
        let opposite = sequence.at_offset(1 << 31);
        assert!(sequence.partial_cmp(&opposite).is_none());
        assert!(opposite.partial_cmp(&sequence).is_none());
    }
}

#[test]
fn reset_takes_precedence_over_every_other_wire_control_flag() -> TestResult {
    let (s, _) = established(64)?;
    let (ip, mut repr) = segment(&s, &[])?;
    repr.control = TcpControl::Rst;
    for syn in [false, true] {
        for fin in [false, true] {
            let mut bytes = vec![0; repr.buffer_len()];
            let mut packet = TcpPacket::new_unchecked(&mut bytes);
            repr.emit(&mut packet, &ip.src_addr(), &ip.dst_addr());
            packet.set_syn(syn);
            packet.set_fin(fin);
            packet.fill_checksum(&ip.src_addr(), &ip.dst_addr());
            let packet = TcpPacket::new_checked(&bytes).map_err(|_| "packet")?;
            let parsed =
                TcpRepr::parse(&packet, &ip.src_addr(), &ip.dst_addr()).map_err(|_| "parse")?;
            assert!(parsed.is_reset());
        }
    }
    Ok(())
}
