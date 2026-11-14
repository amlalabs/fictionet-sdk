use super::super::*;
use super::*;
use fictionet::stdlib::layer::Closing;
use fictionet::stdlib::layer::Env;
use fictionet::stdlib::layer::ScopeSource;
use fictionet::stdlib::layer::Timetable;
use fictionet::stdlib::network::ConnectionExt;
use fictionet::stdlib::network::ip::{set_header_checksum, transport_checksum};
use fictionet::stdlib::network::ports::{Event, Ports};
use fictionet::stdlib::test_support::rounds;
use fictionet::{Packet, Seed, block_on, lab, pair, run};

fn pool() -> Pool {
    Pool::new(&Budget::unlimited(), PACKET_SLOT, EGRESS_PACKETS)
}

/// Byte-slice reads and writes on a socket, over the chunks it takes and
/// gives, as the tests were written.
trait Bytes {
    /// Queues as many of `data` as the send buffer has room for.
    fn send_slice(&mut self, data: &[u8]) -> Result<usize, stcp::SendError>;
    /// Reads into `data` as many bytes as are ready and fit.
    fn recv_slice(&mut self, data: &mut [u8]) -> Result<usize, stcp::RecvError>;
}

impl Bytes for EngineSocket {
    fn send_slice(&mut self, data: &[u8]) -> Result<usize, stcp::SendError> {
        let n = data.len().min(self.send_capacity() - self.send_queue());
        let chunk = Chunk::unpaid(data[..n].to_vec());
        self.push(chunk).map(|()| n).map_err(|(error, _)| error)
    }

    fn recv_slice(&mut self, data: &mut [u8]) -> Result<usize, stcp::RecvError> {
        let mut n = 0;
        while n < data.len() && self.can_recv() {
            let Some(chunk) = self.pop(data.len() - n)? else {
                break;
            };
            data[n..n + chunk.len()].copy_from_slice(&chunk);
            n += chunk.len();
        }
        if n == 0 {
            self.pop(0)?;
        }
        Ok(n)
    }
}

#[test]
fn stopping_releases_native_factories_without_polling_applications() {
    use std::sync::atomic::{AtomicBool, Ordering};
    struct Capture(Arc<Shared>, Arc<AtomicBool>);
    impl Drop for Capture {
        fn drop(&mut self) {
            assert!(self.0.state.try_lock().is_some());
            self.1.store(true, Ordering::SeqCst);
        }
    }
    block_on(lab(Seed::from_u64(1), |cx| async move {
        let (endpoint, driver) = prepare_transport(
            &cx,
            "10.0.0.1".parse()?,
            Options::default(),
            &Factory::default(),
        );
        let released = Arc::new(AtomicBool::new(false));
        let capture = Capture(endpoint.shared.clone(), released.clone());
        let mut listener = endpoint.listen(80)?;
        listener.attach(Application {
            make: Arc::new(move |_, _, _| {
                let _ = &capture;
                panic!("no incoming connection");
            }),
            budget: Arc::new(|_, _| Budget::unlimited()),
        });
        assert!(!released.load(Ordering::SeqCst));
        drop(driver);
        assert!(released.load(Ordering::SeqCst));
        drop(listener);
        cx.cancel();
        Ok(())
    }))
    .unwrap();
}

#[derive(Debug)]
struct TestCookies;

impl SynCookies for TestCookies {
    fn issue(&self, input: &CookieInput<'_>) -> CookieReply {
        let key = ring::hmac::Key::new(ring::hmac::HMAC_SHA256, input.key);
        let mut message = Vec::new();
        put_ends(&mut message, [input.local, input.remote]);
        message.extend_from_slice(&input.sequence.to_be_bytes());
        message.extend_from_slice(&(input.now.as_secs() / 37).to_be_bytes());
        let tag = ring::hmac::sign(&key, &message);
        CookieReply {
            sequence: u32::from_be_bytes(tag.as_ref()[..4].try_into().unwrap()),
            options: Vec::new(),
            ecn: false,
        }
    }

    fn validate(&self, input: &CookieInput<'_>, cookie: u32) -> Option<CookieState> {
        (self.issue(input).sequence == cookie).then_some(CookieState {
            mss: 536,
            scale: None,
            sack: false,
            ecn: false,
            timestamp: None,
        })
    }
}

fn cookie_options() -> Options {
    Options::default().settings(Settings {
        cookies: Some(&TestCookies),
        ..Settings::default()
    })
}

/// The run's time, as smoltcp counts it.
fn smol_now(fcx: &Cx) -> smoltcp::time::Instant {
    smol(fcx.now())
}

/// Hands over `h`, a connection a test took out of its accept queue by
/// hand, to the endpoint's handles, as an accept would.
fn accept_by_hand(ep: &Endpoint, host: &mut Host, h: Id) -> TcpConnection {
    let port = host.conn(h).local.port();
    host.adopt(h);
    host.pump();
    host.accepted(&ep.shared, port)
        .expect("the listener took the connection")
}

/// Sets the IP length fields and the checksums of a TCP packet that ends at
/// `packet.len()` and whose TCP header starts at `tcp_at`.
fn fix_lengths(packet: &mut [u8], tcp_at: usize, src: IpAddr, dst: IpAddr) {
    let len = packet.len();
    if src.is_ipv4() {
        packet[2..4].copy_from_slice(&(len as u16).to_be_bytes());
        let ihl = (packet[0] & 15) as usize * 4;
        set_header_checksum(&mut packet[..ihl]);
    } else {
        packet[4..6].copy_from_slice(&((len - 40) as u16).to_be_bytes());
    }
    packet[tcp_at + 16..tcp_at + 18].copy_from_slice(&[0, 0]);
    let sum = transport_checksum(src, dst, TCP, &packet[tcp_at..]);
    packet[tcp_at + 16..tcp_at + 18].copy_from_slice(&sum.to_be_bytes());
}

#[test]
fn closed_port_observations_follow_validation_and_release_the_lock() {
    block_on(lab(Seed::from_u64(1), |fcx| async move {
        let (mut raw, side) = pair();
        let local: SocketAddr = "10.0.0.1:80".parse()?;
        let peer: SocketAddr = "10.0.0.2:1234".parse()?;
        let endpoint = endpoint(&fcx, side, local.ip());
        let shared = Arc::downgrade(&endpoint.shared);
        let observed = Arc::new(std::sync::atomic::AtomicUsize::new(0));
        let count = observed.clone();
        endpoint.on_refused(Arc::new(move |_, _| {
            assert!(shared.upgrade().unwrap().state.try_lock().is_some());
            count.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
        }));
        let valid = segment(peer, local, 7, 0, 2);
        let mut invalid = valid.clone();
        invalid.make_mut(&fictionet::Budget::unlimited()).unwrap()[36] ^= 1;
        raw.send(invalid);
        raw.send(valid);
        fcx.recv(&mut raw).await?;
        assert_eq!(observed.load(std::sync::atomic::Ordering::Relaxed), 1);
        fcx.cancel();
        Ok(())
    }))
    .unwrap();
}

/// A reader's waker runs once the endpoint is unlocked: a waker runs code
/// of its own, which may lock the endpoint again.
#[test]
fn wakers_run_once_the_endpoint_is_unlocked() {
    use std::sync::atomic::{AtomicUsize, Ordering::SeqCst};
    struct Probe {
        shared: std::sync::Weak<Shared>,
        woken: AtomicUsize,
        while_locked: AtomicUsize,
    }
    impl std::task::Wake for Probe {
        fn wake(self: Arc<Self>) {
            self.wake_by_ref();
        }
        fn wake_by_ref(self: &Arc<Self>) {
            self.woken.fetch_add(1, SeqCst);
            if let Some(shared) = self.shared.upgrade()
                && shared.state.try_lock().is_none()
            {
                self.while_locked.fetch_add(1, SeqCst);
            }
        }
    }
    let result = block_on(lab(Seed::from_u64(1), |fcx| async move {
        let (a, b) = pair();
        let server = endpoint(&fcx, a, "10.0.0.1".parse().unwrap());
        let client = endpoint(&fcx, b, "10.0.0.2".parse().unwrap());
        let mut listener = server.listen(80)?;
        let mut c = client.connect(&fcx, "10.0.0.1:80".parse().unwrap()).await?;
        let mut s = listener.accept(&fcx).await?;
        let probe = Arc::new(Probe {
            shared: Arc::downgrade(&server.shared),
            woken: AtomicUsize::new(0),
            while_locked: AtomicUsize::new(0),
        });
        let waker = Waker::from(probe.clone());
        let mut buf = [0u8; 4];
        // The read waits on the probe, not the task's waker, so the test sees
        // whether the endpoint wakes it while it holds its lock.
        let read = s.poll_take(&waker, buf.len(), 0, |routes, id| routes.read(id, &mut buf));
        assert!(read.is_pending());
        fcx.until_cancelled(c.write_all(b"ping")).await?;
        while probe.woken.load(SeqCst) == 0 {
            fcx.sleep(Duration::from_millis(1)).await?;
        }
        assert_eq!(
            probe.while_locked.load(SeqCst),
            0,
            "a waker ran while the endpoint was locked"
        );
        Err::<(), fictionet::Error>(fictionet::Error::msg("done"))
    }));
    assert_eq!(result.unwrap_err().to_string(), "done");
}

#[test]
fn a_syn_changes_only_the_listener_that_accepts_it() {
    use std::sync::atomic::{AtomicUsize, Ordering};
    static OFFSETS: AtomicUsize = AtomicUsize::new(0);
    block_on(run(Seed::from_u64(1), |fcx| async move {
        let (_raw, side) = pair();
        let local: SocketAddr = "10.0.0.1:80".parse()?;
        let peer: SocketAddr = "10.0.0.2:1234".parse()?;
        let ep = endpoint(&fcx, side, local.ip());
        let _listener = ep.listen(local.port())?;
        let mut st = ep.shared.lock();
        st.settings.timestamp_offset = Some(|_, _, _| {
            OFFSETS.fetch_add(1, Ordering::Relaxed);
            0
        });
        let mut idle = Vec::new();
        for _ in 0..8 {
            let mut socket = new_socket(MIN_BUFFER, &Budget::unlimited(), &pool());
            socket.listen(local.port()).unwrap();
            idle.push(st.add_socket(&fcx, socket));
        }
        st.listeners
            .get_mut(&local.port())
            .unwrap()
            .idle
            .extend(idle.iter().copied());
        for slot in st.sockets.set.changed().collect::<Vec<_>>() {
            st.sockets.set.acknowledge_changed(slot);
        }
        st.ingress(
            &fcx,
            &Budget::unlimited(),
            smol_now(&fcx),
            Packet::new(segment(peer, local, 100, 0, 2).into_vec()),
        );
        let accepted = st.by_tuple[&(local, peer)];
        assert_eq!(OFFSETS.load(Ordering::Relaxed), 1);
        let changed: Vec<_> = st
            .sockets
            .set
            .changed()
            .map(|slot| st.sockets.id_of(slot))
            .collect();
        assert_eq!(changed, [accepted]);
        assert_eq!(accepted, idle[0]);
        assert!(
            idle[1..]
                .iter()
                .all(|&h| st.get(h).state() == TcpState::Listen)
        );
        assert_eq!(egress(&mut st, smol_now(&fcx)).len(), 1);
        for slot in st.sockets.set.changed().collect::<Vec<_>>() {
            st.sockets.set.acknowledge_changed(slot);
        }
        st.ingress(
            &fcx,
            &Budget::unlimited(),
            smol_now(&fcx),
            Packet::new(segment(peer, local, 100, 0, 2).into_vec()),
        );
        assert!(
            st.sockets
                .set
                .changed()
                .all(|slot| { st.sockets.id_of(slot) == accepted })
        );
        assert_eq!(st.by_tuple[&(local, peer)], accepted);
        assert!(
            idle[1..]
                .iter()
                .all(|&h| st.get(h).state() == TcpState::Listen)
        );
        Ok(())
    }))
    .unwrap();
}

/// A connection that was reset while its child is still open keeps its
/// tuple. A SYN for that tuple belongs to it, not to a listening socket:
/// no idle socket answers it or changes.
#[test]
fn a_syn_for_a_reset_connection_still_held_is_not_taken_by_a_listener() {
    block_on(run(Seed::from_u64(1), |fcx| async move {
        let (_raw, side) = pair();
        let local: SocketAddr = "10.0.0.1:80".parse()?;
        let peer: SocketAddr = "10.0.0.2:1234".parse()?;
        let ep = endpoint(&fcx, side, local.ip());
        let _listener = ep.listen(local.port())?;
        let mut st = ep.shared.lock();
        let now = smol_now(&fcx);
        let (h, _) = established(&mut st, now, local, peer);
        let _child = st.adopt(h);
        st.ingress(
            &fcx,
            &Budget::unlimited(),
            now,
            Packet::new(segment(peer, local, 101, 0, 4).into_vec()),
        );
        assert_eq!(st.get(h).state(), TcpState::Closed);
        assert_eq!(st.by_tuple[&(local, peer)], h);
        let mut idle = Vec::new();
        for _ in 0..4 {
            let mut socket = new_socket(MIN_BUFFER, &Budget::unlimited(), &pool());
            socket.listen(local.port()).unwrap();
            idle.push(st.add_socket(&fcx, socket));
        }
        st.listeners
            .get_mut(&local.port())
            .unwrap()
            .idle
            .extend(idle.iter().copied());
        let _ = egress(&mut st, now);
        for slot in st.sockets.set.changed().collect::<Vec<_>>() {
            st.sockets.set.acknowledge_changed(slot);
        }
        st.ingress(
            &fcx,
            &Budget::unlimited(),
            now,
            Packet::new(segment(peer, local, 9000, 0, 2).into_vec()),
        );
        assert!(
            idle.iter().all(|&i| st.get(i).state() == TcpState::Listen),
            "an idle listening socket took a SYN for a tuple a connection holds"
        );
        assert!(
            st.sockets
                .set
                .changed()
                .all(|slot| st.sockets.id_of(slot) == h),
            "only the connection that owns the tuple may change"
        );
        assert_eq!(st.by_tuple[&(local, peer)], h);
        let answers = egress(&mut st, now);
        assert!(
            answers.iter().all(|p| {
                let t = Header::parse_whole(p).unwrap().payload(p);
                t[13] & 0x12 != 0x12
            }),
            "no SYN-ACK answers a SYN for a held tuple"
        );
        drop(st);
        fcx.cancel();
        Ok(())
    }))
    .unwrap();
}

#[test]
fn receive_credit_survives_a_full_event_queue() {
    block_on(run(Seed::from_u64(1), |fcx| async move {
        let (_raw, side) = pair();
        let local: SocketAddr = "10.0.0.1:80".parse()?;
        let peer: SocketAddr = "10.0.0.2:1234".parse()?;
        let ep = endpoint(&fcx, side, local.ip());
        let _listener = ep.listen(local.port())?;
        let mut st = ep.shared.lock();
        let now = smol_now(&fcx);
        let (h, ack) = established(&mut st, now, local, peer);
        let child = st.adopt(h);
        st.ingress(
            &fcx,
            &Budget::unlimited(),
            now,
            Packet::new(data_segment(peer, local, 101, ack, 16, &[1; 100]).into_vec()),
        );
        st.refresh_all();
        let child_handle = st
            .up
            .drain(..)
            .find_map(|event| match event {
                MuxEvent::Opened(handle, _, _) if handle.id() == child => Some(handle),
                _ => None,
            })
            .unwrap();
        st.up.clear();
        st.up
            .extend((0..UP_ROOM).map(|_| MuxEvent::Credit(child, 1)));
        st.work = false;
        let budget = Budget::unlimited();
        let mut observations = fictionet::stdlib::layer::Observations::new(0);
        let mut timers: Timetable<()> = Timetable::new();
        let mut env = Env::new(fcx.now(), &fcx, &budget, &mut observations, &mut timers);
        assert!(matches!(
            st.on_command(&mut env, child_handle.grant(100)),
            Ok(Admit::Taken)
        ));
        while st.take_event().is_some() {}
        assert!(st.advance(&mut env).unwrap());
        let mut received = 0;
        while let Some(event) = st.take_event() {
            if let MuxEvent::Child(id, StreamEvent::Data(bytes)) = event {
                assert_eq!(id, child);
                received += bytes.len();
            }
        }
        assert_eq!(received, 100);
        assert_eq!(st.get(h).recv_queue(), 0);
        Ok(())
    }))
    .unwrap();
}

#[test]
fn a_timer_whose_connection_went_steps_and_arms_nothing() {
    block_on(run(Seed::from_u64(1), |fcx| async move {
        let (_raw, side) = pair();
        let local: SocketAddr = "10.0.0.1:80".parse()?;
        let peer: SocketAddr = "10.0.0.2:1234".parse()?;
        let ep = endpoint(&fcx, side, local.ip());
        let _listener = ep.listen(local.port())?;
        let mut st = ep.shared.lock();
        let (h, ack) = established(&mut st, smol_now(&fcx), local, peer);
        st.sock(h)
            .set_keep_alive(Some(smoltcp::time::Duration::from_secs(1)));
        st.ingress(
            &fcx,
            &Budget::unlimited(),
            smol_now(&fcx),
            Packet::new(data_segment(peer, local, 101, ack, 16, &[7]).into_vec()),
        );
        let budget = Budget::unlimited();
        let mut observations = fictionet::stdlib::layer::Observations::new(0);
        let mut timers: Timetable<()> = Timetable::new();
        let mut env = Env::new(fcx.now(), &fcx, &budget, &mut observations, &mut timers);
        st.step(&mut env);
        let at = timers.next().expect("the keepalive is armed");
        assert!(at > fcx.now());
        st.remove_conn(h);
        // Its time comes: the driver takes the timer out and hands it over.
        assert_eq!(timers.take_due(at), Some(()));
        let mut env = Env::new(at, &fcx, &budget, &mut observations, &mut timers);
        st.on_timer(&mut env, ()).unwrap();
        // The step it asks for has nothing left to move: no change.
        assert!(!st.advance(&mut env).unwrap());
        assert!(st.sockets.len() == 0);
        assert!(st.next_expiry().is_none());
        assert!(timers.is_empty());
        assert!(timers.take_refused().is_none());
        drop(st);
        fcx.cancel();
        Ok(())
    }))
    .unwrap();
}

/// Events the layer above has not taken never hold up a write: its
/// completion goes ahead of them (layer rule 6). Only the urgent queue
/// that carries completions bounds writes.
#[test]
fn a_write_is_taken_while_the_event_queue_is_full() {
    block_on(run(Seed::from_u64(1), |fcx| async move {
        let (_raw, side) = pair();
        let local: SocketAddr = "10.0.0.1:80".parse()?;
        let peer: SocketAddr = "10.0.0.2:1234".parse()?;
        let ep = endpoint(&fcx, side, local.ip());
        let _listener = ep.listen(local.port())?;
        let mut st = ep.shared.lock();
        let (h, _) = established(&mut st, smol_now(&fcx), local, peer);
        let child = st.adopt(h);
        st.refresh_all();
        let handle = st
            .up
            .drain(..)
            .find_map(|event| match event {
                MuxEvent::Opened(handle, _, _) if handle.id() == child => Some(handle),
                _ => None,
            })
            .unwrap();
        st.up.clear();
        st.urgent.clear();
        while st.up.len() < UP_ROOM {
            st.up.push_back(MuxEvent::Control(MessageEvent::Message(
                TcpNotice::ListenFailed { port: 1 },
            )));
        }
        let budget = Budget::unlimited();
        let mut observations = fictionet::stdlib::layer::Observations::new(0);
        let mut timers: Timetable<()> = Timetable::new();
        let mut env = Env::new(fcx.now(), &fcx, &budget, &mut observations, &mut timers);
        let write = |n: usize| handle.send(StreamCommand::Write(Chunk::unpaid(vec![5; n])));
        assert!(matches!(
            st.on_command(&mut env, write(8)),
            Ok(Admit::Taken)
        ));
        assert!(st.urgent.iter().any(
            |event| matches!(event, MuxEvent::Child(id, StreamEvent::Written(8)) if *id == child)
        ));
        // Completions the layer above has not taken do bound writes.
        while st.urgent.len() < UP_ROOM {
            st.urgent
                .push_back(MuxEvent::Child(child, StreamEvent::Written(0)));
        }
        assert!(matches!(
            st.on_command(&mut env, write(8)),
            Ok(Admit::Blocked(_))
        ));
        drop(st);
        fcx.cancel();
        Ok(())
    }))
    .unwrap();
}

/// A write in a chunk with room for the headers in front, that fits one
/// segment, goes out as that chunk: the packet shares its bytes, and the
/// sums are marked verified. Sent again while that packet is still held,
/// it goes in a copy, and the chunk's bytes are never written over.
#[test]
fn a_write_with_headroom_is_sent_in_place() {
    block_on(run(Seed::from_u64(1), |fcx| async move {
        let (_raw, side) = pair();
        let local: SocketAddr = "10.0.0.1:80".parse()?;
        let peer: SocketAddr = "10.0.0.2:1234".parse()?;
        let ep = endpoint(&fcx, side, local.ip());
        let _listener = ep.listen(local.port())?;
        let mut st = ep.shared.lock();
        let now = smol_now(&fcx);
        let (h, _) = established(&mut st, now, local, peer);
        let child = st.adopt(h);
        st.refresh_all();
        let handle = st
            .up
            .drain(..)
            .find_map(|event| match event {
                MuxEvent::Opened(handle, _, _) if handle.id() == child => Some(handle),
                _ => None,
            })
            .unwrap();
        st.up.clear();
        let budget = Budget::unlimited();
        let mut observations = fictionet::stdlib::layer::Observations::new(0);
        let mut timers: Timetable<()> = Timetable::new();
        let mut env = Env::new(fcx.now(), &fcx, &budget, &mut observations, &mut timers);
        // The peer named no MSS, so a segment carries up to 536 bytes.
        let payload = vec![9; 400];
        let mut chunk = Chunk::block(&budget, stcp::HEADROOM, stcp::HEADROOM + 400).unwrap();
        chunk.extend_within(&payload).unwrap();

        let write = handle.send(StreamCommand::Write(chunk));
        assert!(matches!(st.on_command(&mut env, write), Ok(Admit::Taken)));
        while st.egress(now) {}
        let sent: Vec<Packet> = std::mem::take(&mut st.output.tx);
        let data: Vec<&Packet> = sent.iter().filter(|p| p.len() > 400).collect();
        assert_eq!(data.len(), 1);
        // The packet is the written block itself, headers in its headroom.
        assert_eq!(data[0].chunk().capacity(), stcp::HEADROOM + 400, "no copy");
        assert!(data[0].checksums().transport);
        assert!(data[0].ends_with(&payload));

        // The peer has acknowledged nothing; the retransmission comes while
        // the first packet is still held.
        let later = now + smoltcp::time::Duration::from_secs(5);
        while st.egress(later) {}
        let again: Vec<Packet> = std::mem::take(&mut st.output.tx);
        let resent: Vec<&Packet> = again.iter().filter(|p| p.len() > 400).collect();
        assert_eq!(resent.len(), 1);
        assert!(
            !resent[0].chunk().shares(data[0].chunk()),
            "copied while shared"
        );
        assert_ne!(resent[0].chunk().capacity(), stcp::HEADROOM + 400);
        assert!(resent[0].ends_with(&payload));
        assert!(data[0].ends_with(&payload), "the first packet is unchanged");
        drop((sent, again));
        drop(st);
        fcx.cancel();
        Ok(())
    }))
    .unwrap();
}

/// Bytes come up in the chunk the segment arrived in, with no copy: a
/// segment of at least 128 bytes is kept as it is, and what the layer above
/// reads is that chunk, with the payment it came with. The reader's budget
/// pays nothing more, so a full one does not hold the bytes back.
#[test]
fn bytes_come_up_in_the_chunk_they_arrived_in() {
    block_on(run(Seed::from_u64(1), |fcx| async move {
        let (_raw, side) = pair();
        let local: SocketAddr = "10.0.0.1:80".parse()?;
        let peer: SocketAddr = "10.0.0.2:1234".parse()?;
        let ep = endpoint(&fcx, side, local.ip());
        let _listener = ep.listen(local.port())?;
        let mut st = ep.shared.lock();
        let now = smol_now(&fcx);
        let (h, ack) = established(&mut st, now, local, peer);
        let child = st.adopt(h);
        st.refresh_all();
        let handle = st
            .up
            .drain(..)
            .find_map(|event| match event {
                MuxEvent::Opened(handle, _, _) if handle.id() == child => Some(handle),
                _ => None,
            })
            .unwrap();
        st.up.clear();

        let payload = vec![7; MTU / 2];
        let arrival = Budget::unlimited();
        let bytes = data_segment(peer, local, 101, ack, 16, &payload).into_vec();
        let segment = Chunk::copy_of(&arrival, &bytes).unwrap();
        let paid = arrival.used();
        st.ingress(&fcx, &arrival, now, Packet::from_chunk(segment.clone()));
        assert_eq!(st.get(h).recv_queue(), payload.len());

        // The reader's budget is full: the bytes come up all the same.
        let reader = Budget::new(64);
        let _full = reader.charge(64).unwrap();
        let mut observations = fictionet::stdlib::layer::Observations::new(0);
        let mut timers: Timetable<()> = Timetable::new();
        let mut env = Env::new(fcx.now(), &fcx, &reader, &mut observations, &mut timers);
        let grant = handle.grant(payload.len() as u64);
        assert!(matches!(st.on_command(&mut env, grant), Ok(Admit::Taken)));
        let chunk = st
            .up
            .drain(..)
            .find_map(|event| match event {
                MuxEvent::Child(id, StreamEvent::Data(chunk)) if id == child => Some(chunk),
                _ => None,
            })
            .expect("the bytes came up");
        assert_eq!(&chunk[..], &payload[..]);
        assert!(chunk.shares(&segment), "the bytes are not copied");
        assert_eq!(arrival.used(), paid, "they keep the payment they came with");
        assert_eq!(reader.used(), 64, "the reader pays nothing more");
        drop((chunk, segment));
        assert_eq!(st.get(h).held(), 0);
        assert_eq!(arrival.used(), 0);
        drop(st);
        fcx.cancel();
        Ok(())
    }))
    .unwrap();
}

/// A child whose receiver lent its window gets its bytes made in that
/// window: the endpoint pays nothing for them, the child's budget pays
/// nothing more, and nothing moves when the receiver takes them. The window
/// is lent, not given: once the receiver lets it go, its budget gets it
/// back at once, and later bytes come up with the payment they arrived with.
#[test]
fn bytes_come_up_in_the_window_their_receiver_lent() {
    block_on(run(Seed::from_u64(1), |fcx| async move {
        let (_raw, side) = pair();
        let local: SocketAddr = "10.0.0.1:80".parse()?;
        let peer: SocketAddr = "10.0.0.2:1234".parse()?;
        let ep = endpoint(&fcx, side, local.ip());
        let _listener = ep.listen(local.port())?;
        let mut st = ep.shared.lock();
        let now = smol_now(&fcx);
        let (h, ack) = established(&mut st, now, local, peer);
        let child = st.adopt(h);
        let payload = vec![7; MTU / 2];
        let segment = |seq| data_segment(peer, local, seq, ack, 16, &payload).into_vec();
        let engine = Budget::unlimited();
        st.ingress(&fcx, &engine, now, Packet::new(segment(101)));
        st.refresh_all();
        let handle = st
            .up
            .drain(..)
            .find_map(|event| match event {
                MuxEvent::Opened(handle, _, _) if handle.id() == child => Some(handle),
                _ => None,
            })
            .unwrap();
        st.up.clear();
        let data = |st: &mut TcpLayer| {
            st.up
                .drain(..)
                .find_map(|event| match event {
                    MuxEvent::Child(id, StreamEvent::Data(chunk)) if id == child => Some(chunk),
                    _ => None,
                })
                .expect("the bytes came up")
        };

        let sandbox = Budget::new(1 << 16);
        let window = Arc::new(sandbox.charge(payload.len()).unwrap());
        let (engine_before, sandbox_before) = (engine.used(), sandbox.used());
        let mut observations = fictionet::stdlib::layer::Observations::new(0);
        let mut timers: Timetable<()> = Timetable::new();
        let mut env = Env::new(fcx.now(), &fcx, &engine, &mut observations, &mut timers);
        let lend = handle.lend_window(payload.len() as u64, &window);
        assert!(matches!(st.on_command(&mut env, lend), Ok(Admit::Taken)));
        let chunk = data(&mut st);
        assert_eq!(&chunk[..], &payload[..]);
        assert_eq!(engine.used(), engine_before, "the endpoint pays nothing");
        assert_eq!(sandbox.used(), sandbox_before, "the window paid already");
        assert_eq!(Arc::strong_count(&window), 2, "the bytes are in the window");
        drop(chunk);
        assert_eq!(Arc::strong_count(&window), 1);

        // The receiver lets go of the window: its budget gets it back,
        // although the endpoint still has the connection.
        drop(window);
        assert_eq!(sandbox.used(), 0);
        st.ingress(
            &fcx,
            &engine,
            now,
            Packet::new(segment(101 + payload.len() as u32)),
        );
        let grant = handle.grant(payload.len() as u64);
        assert!(matches!(st.on_command(&mut env, grant), Ok(Admit::Taken)));
        let chunk = data(&mut st);
        assert_eq!(&chunk[..], &payload[..]);
        assert_eq!(engine.used(), engine_before, "the reader pays nothing more");
        assert!(chunk.charged() >= chunk.len(), "paid for when they arrived");
        drop((chunk, st));
        fcx.cancel();
        Ok(())
    }))
    .unwrap();
}

#[test]
fn engine_storage_belongs_to_the_first_environment_until_drop() {
    use fictionet::{SeededEntropy, stdlib::layer::Observations};
    let entropy = SeededEntropy::new(Seed::from_u64(1));
    let first = Budget::unlimited();
    let second = Budget::unlimited();
    let mut observed = Observations::new(0);
    let mut timers: Timetable<()> = Timetable::new();
    let mut tcp = TcpLayer::new(
        &ScopeSource::default(),
        "10.0.0.1".parse().unwrap(),
        Options::default(),
        &entropy,
        Instant::ZERO,
    );
    assert_eq!(first.used(), 0);
    tcp.advance(&mut Env::new(
        Instant::ZERO,
        &entropy,
        &first,
        &mut observed,
        &mut timers,
    ))
    .unwrap();
    let paid = first.used();
    assert!(paid >= 2 * UP_ROOM * size_of::<Up>() + EGRESS_PACKETS * PACKET_SLOT);
    tcp.advance(&mut Env::new(
        Instant::ZERO,
        &entropy,
        &second,
        &mut observed,
        &mut timers,
    ))
    .unwrap();
    assert_eq!(first.used(), paid);
    assert_eq!(second.used(), 0);
    // The reserve pays for as many blocks as the engine may hold, and they
    // come back to its pool paid as before, round after round.
    let pool = tcp.output.pool.clone().expect("reserved with the storage");
    for _ in 0..3 {
        let blocks: Vec<Chunk> = (0..EGRESS_PACKETS)
            .map(|_| {
                pool.take_control(0)
                    .expect("the reserve covers the allowance")
            })
            .collect();
        assert!(blocks.iter().all(|block| block.charged() == PACKET_SLOT));
        assert_eq!(first.used(), paid, "blocks from the reserve cost no more");
        drop(blocks);
        assert_eq!(pool.free(), EGRESS_PACKETS);
        assert_eq!(first.used(), paid);
    }
    drop((tcp, pool));
    assert_eq!(first.used(), 0);
}

/// What the engine's pool charges for its control reserve.
fn engine_reserve() -> usize {
    let probe = Budget::unlimited();
    let pool = Pool::new(&probe, PACKET_SLOT, EGRESS_PACKETS);
    assert!(pool.reserve_control(&probe, EGRESS_PACKETS));
    probe.used()
}

#[test]
fn control_notices_stop_admission_until_the_event_queue_drains() {
    use fictionet::{SeededEntropy, stdlib::layer::Observations};
    let entropy = SeededEntropy::new(Seed::from_u64(1));
    let budget = Budget::unlimited();
    let mut observed = Observations::new(0);
    let mut timers: Timetable<()> = Timetable::new();
    let mut tcp = TcpLayer::new(
        &ScopeSource::default(),
        "10.0.0.1".parse().unwrap(),
        Options::default(),
        &entropy,
        Instant::ZERO,
    );
    let mut env = Env::new(Instant::ZERO, &entropy, &budget, &mut observed, &mut timers);
    let listen = || {
        MuxCommand::control(MessageCommand::Send(TcpControl::Listen {
            port: 80,
            backlog: None,
            answer: None,
        }))
    };
    for _ in 0..UP_ROOM {
        assert!(matches!(
            tcp.on_command(&mut env, listen()),
            Ok(Admit::Taken)
        ));
    }
    let used = budget.used();
    let command = match tcp.on_command(&mut env, listen()).unwrap() {
        Admit::Blocked(command) => command,
        _ => panic!("control notices must stop at the queue allowance"),
    };
    assert_eq!(budget.used(), used);
    assert!(tcp.take_event().is_some());
    assert!(matches!(
        tcp.on_command(&mut env, command),
        Ok(Admit::Taken)
    ));
}

#[test]
fn refused_engine_storage_keeps_the_first_budget_and_allocates_nothing() {
    use fictionet::{SeededEntropy, stdlib::layer::Observations};
    let entropy = SeededEntropy::new(Seed::from_u64(1));
    let fixed = TcpLayer::storage_bytes(STORAGE_FLOOR).unwrap() + engine_reserve();
    let first = Budget::new(fixed);
    let second = Budget::unlimited();
    let held = first.charge(1).unwrap();
    let mut observed = Observations::new(0);
    let mut timers: Timetable<()> = Timetable::new();
    let mut tcp = TcpLayer::new(
        &ScopeSource::default(),
        "10.0.0.1".parse().unwrap(),
        Options::default(),
        &entropy,
        Instant::ZERO,
    );
    let command = MuxCommand::control(MessageCommand::Send(TcpControl::Listen {
        port: 80,
        backlog: None,
        answer: None,
    }));
    let command = match tcp
        .on_command(
            &mut Env::new(Instant::ZERO, &entropy, &first, &mut observed, &mut timers),
            command,
        )
        .unwrap()
    {
        Admit::Blocked(command) => command,
        _ => panic!("the entire initial reservation must fit"),
    };
    assert_eq!(first.used(), held.bytes());
    assert_eq!(
        tcp.up.capacity()
            + tcp.urgent.capacity()
            + tcp.output.tx.capacity()
            + tcp.output.out.capacity(),
        0
    );
    assert!(tcp.listeners.is_empty());
    tcp.advance(&mut Env::new(
        Instant::ZERO,
        &entropy,
        &second,
        &mut observed,
        &mut timers,
    ))
    .unwrap();
    assert_eq!(second.used(), 0);
    assert_eq!(first.used(), held.bytes());
    drop(held);
    assert!(matches!(
        tcp.on_command(
            &mut Env::new(Instant::ZERO, &entropy, &second, &mut observed, &mut timers),
            command
        ),
        Ok(Admit::Taken)
    ));
    assert_eq!(first.used(), fixed);
    assert_eq!(second.used(), 0);
    drop(tcp);
    assert_eq!(first.used(), 0);
}

#[test]
fn routing_capacity_grows_on_its_original_budget_and_survives_removal() {
    use fictionet::{SeededEntropy, stdlib::layer::Observations};
    let entropy = SeededEntropy::new(Seed::from_u64(1));
    let first = Budget::unlimited();
    let second = Budget::unlimited();
    let mut observed = Observations::new(0);
    let mut timers: Timetable<()> = Timetable::new();
    let mut tcp = TcpLayer::new(
        &ScopeSource::default(),
        "10.0.0.1".parse().unwrap(),
        Options::default(),
        &entropy,
        Instant::ZERO,
    );
    tcp.advance(&mut Env::new(
        Instant::ZERO,
        &entropy,
        &first,
        &mut observed,
        &mut timers,
    ))
    .unwrap();
    let places = tcp.storage_places;
    assert!(places > 0);
    let initial = first.used();
    let mut env = Env::new(Instant::ZERO, &entropy, &second, &mut observed, &mut timers);
    for port in 1..=places as u16 {
        tcp.control(
            &env,
            TcpControl::Listen {
                port,
                backlog: None,
                answer: None,
            },
        );
    }
    assert_eq!(tcp.listeners.len(), places);
    assert_eq!(first.used(), initial);
    let elsewhere = first.charge(first.limit() - first.used()).unwrap();
    let next_port = places as u16 + 1;
    tcp.control(
        &env,
        TcpControl::Listen {
            port: next_port,
            backlog: None,
            answer: None,
        },
    );
    assert_eq!(tcp.listeners.len(), places);
    assert_eq!(first.used() - elsewhere.bytes(), initial);
    drop(elsewhere);
    tcp.control(
        &env,
        TcpControl::Listen {
            port: next_port,
            backlog: None,
            answer: None,
        },
    );
    assert_eq!(tcp.listeners.len(), places + 1);
    assert!(first.used() > initial);
    assert!(tcp.storage_places >= tcp.listeners.len());
    let retained = first.used();
    for port in 1..=next_port {
        tcp.control(&env, TcpControl::Unlisten { port });
    }
    tcp.advance(&mut env).unwrap();
    assert!(tcp.listeners.is_empty());
    assert_eq!(first.used(), retained);
    assert_eq!(second.used(), 0);
    drop(tcp);
    assert_eq!(first.used(), 0);
}

#[test]
fn receive_refresh_rotates_after_the_event_queue_fills() {
    block_on(run(Seed::from_u64(1), |fcx| async move {
        let (_raw, side) = pair();
        let local: SocketAddr = "10.0.0.1:80".parse()?;
        let ep = endpoint(&fcx, side, local.ip());
        let _listener = ep.listen(local.port())?;
        let mut st = ep.shared.lock();
        let now = smol_now(&fcx);
        let peers = ["10.0.0.2:1234".parse()?, "10.0.0.2:1235".parse()?];
        let mut connections = Vec::new();
        for peer in peers {
            let (h, ack) = established(&mut st, now, local, peer);
            let child = st.adopt(h);
            st.sockets.conn_mut(h).unwrap().recv_credit = 200;
            st.ingress(
                &fcx,
                &Budget::unlimited(),
                now,
                Packet::new(data_segment(peer, local, 101, ack, 16, &[1; 100]).into_vec()),
            );
            connections.push((h, child, ack));
        }
        for turn in 0..2 {
            st.up.clear();
            for _ in 0..UP_ROOM - 1 {
                st.up.push_back(MuxEvent::Credit(connections[0].1, 1));
            }
            st.refresh_all();
            let received: Vec<_> = st
                .up
                .iter()
                .filter_map(|event| match event {
                    MuxEvent::Child(id, StreamEvent::Data(_)) => Some(*id),
                    _ => None,
                })
                .collect();
            assert_eq!(received, [connections[turn].1]);
            if turn == 0 {
                st.ingress(
                    &fcx,
                    &Budget::unlimited(),
                    now,
                    Packet::new(
                        data_segment(peers[0], local, 201, connections[0].2, 16, &[2; 100])
                            .into_vec(),
                    ),
                );
            }
        }
        Ok(())
    }))
    .unwrap();
}

#[test]
fn transmit_batches_retain_descriptor_capacity() {
    block_on(run(Seed::from_u64(1), |fcx| async move {
        let (_raw, side) = pair();
        let ep = endpoint(&fcx, side, "10.0.0.1".parse()?);
        let mut host = ep.shared.lock();
        let peer = "10.0.0.2:1234".parse()?;
        let local = "10.0.0.1:80".parse()?;
        for n in 0..8 {
            host.output
                .tx
                .push(Packet::new(segment(local, peer, n, 0, 4).into_vec()));
        }
        let capacity = host.output.tx.capacity();
        host.flush_transmit();
        assert!(host.output.tx.is_empty());
        assert!(host.output.tx.capacity() >= capacity);
        assert_eq!(host.output.out.len(), 8);
        for (n, packet) in host.output.out.iter().enumerate() {
            let tcp = Header::parse_whole(packet).unwrap().payload(packet);
            assert_eq!(u32::from_be_bytes(tcp[4..8].try_into().unwrap()), n as u32);
        }
        Ok(())
    }))
    .unwrap();
}

#[test]
fn output_yields_until_queued_packets_are_drained() {
    let budget = Budget::unlimited();
    let pool = Pool::new(&budget, PACKET_SLOT, EGRESS_PACKETS);
    assert!(pool.reserve_control(&budget, EGRESS_PACKETS));
    let mut output = Output {
        pool: Some(pool),
        budget: Some(budget),
        ..Output::default()
    };
    let local = "10.0.0.1:80".parse().unwrap();
    let peer = "10.0.0.2:1234".parse().unwrap();
    let packet = segment(local, peer, 13, 29, 0x10);
    let ip = smoltcp::wire::IpRepr::parse(&packet).unwrap();
    let wire = TcpPacket::new_unchecked(&packet[ip.header_len()..]);
    let tcp = TcpRepr::parse(&wire, &ip.src_addr(), &ip.dst_addr()).unwrap();
    for _ in 0..EGRESS_PACKETS {
        output.emit(ip.clone(), tcp, None).unwrap();
    }
    let queued = output.tx.len();
    assert!(output.emit(ip.clone(), tcp, None).is_err());
    assert_eq!(output.tx.len(), queued);
    for packet in &output.tx {
        let sent = smoltcp::wire::IpRepr::parse(packet).unwrap();
        let wire = TcpPacket::new_unchecked(&packet[sent.header_len()..]);
        assert_eq!(
            TcpRepr::parse(&wire, &sent.src_addr(), &sent.dst_addr()).unwrap(),
            tcp
        );
    }
    output.tx.clear();
    assert!(output.emit(ip.clone(), tcp, None).is_ok());
    assert!(!output.full());
}

#[test]
fn a_reserved_ack_leaves_while_the_data_budget_is_full() {
    use fictionet::{SeededEntropy, stdlib::layer::Observations};
    let entropy = SeededEntropy::new(Seed::from_u64(1));
    let budget = Budget::new(1024 * 1024);
    let mut observed = Observations::new(0);
    let mut timers: Timetable<()> = Timetable::new();
    let local: SocketAddr = "10.0.0.1:80".parse().unwrap();
    let peer = "10.0.0.2:1234".parse().unwrap();
    let mut layer = TcpLayer::new(
        &ScopeSource::default(),
        local.ip(),
        Options::default(),
        &entropy,
        Instant::ZERO,
    );
    assert!(layer.reserve_storage(&budget));
    let held = budget.charge(budget.limit() - budget.used()).unwrap();
    let packet = segment(local, peer, 13, 29, 0x10);
    let ip = smoltcp::wire::IpRepr::parse(&packet).unwrap();
    let wire = TcpPacket::new_unchecked(&packet[ip.header_len()..]);
    let tcp = TcpRepr::parse(&wire, &ip.src_addr(), &ip.dst_addr()).unwrap();
    layer.output.emit(ip, tcp, None).unwrap();
    layer.flush_transmit();
    let mut env = Env::new(Instant::ZERO, &entropy, &budget, &mut observed, &mut timers);
    let Some(PacketCommand::Send(ack)) = layer.take_command(&mut env) else {
        panic!("a reserved ACK must not wait for more data memory");
    };
    assert!(ack.checksums().transport);
    assert!(ack.chunk().charged() >= ack.len());
    assert!(budget.used() <= budget.limit());
    drop((ack, held, layer));
    assert_eq!(budget.used(), 0);
}

#[test]
fn data_packets_cannot_spend_the_control_reserve() {
    let budget = Budget::new(1024 * 1024);
    let pool = Pool::new(&budget, PACKET_SLOT, EGRESS_PACKETS);
    assert!(pool.reserve_control(&budget, EGRESS_PACKETS));
    let mut output = Output {
        pool: Some(pool),
        budget: Some(budget.clone()),
        ..Output::default()
    };
    let held = budget.charge(budget.limit() - budget.used()).unwrap();
    assert!(
        output
            .block(100, false, None, |bytes| bytes.fill(0))
            .is_none()
    );
    let mut controls = Vec::new();
    for _ in 0..EGRESS_PACKETS {
        controls.push(output.block(40, true, None, |bytes| bytes.fill(0)).unwrap());
    }
    assert!(controls.iter().all(|block| block.charged() >= block.len()));
    assert!(
        output
            .block(40, true, None, |bytes| bytes.fill(0))
            .is_none()
    );
    assert!(budget.used() <= budget.limit());
    drop((controls, held, output));
    assert_eq!(budget.used(), 0);
}

#[test]
fn returning_a_control_block_wakes_and_retries_the_engine() {
    use fictionet::{SeededEntropy, stdlib::layer::Driver};
    let entropy = Arc::new(SeededEntropy::new(Seed::from_u64(1)));
    let budget = Budget::new(1024 * 1024);
    let tcp = TcpLayer::new(
        &ScopeSource::default(),
        "10.0.0.1".parse().unwrap(),
        Options::default(),
        &*entropy,
        Instant::ZERO,
    );
    let mut driver = Driver::new(tcp, entropy, budget.clone(), Instant::ZERO);
    assert!(matches!(
        driver.command(MuxCommand::control(MessageCommand::Send(
            TcpControl::Connect {
                request: Request(0),
                remote: "10.0.0.2:80".parse().unwrap(),
            }
        ))),
        Ok(Admit::Taken)
    ));
    let pool = driver.layer().output.pool.clone().unwrap();
    let mut held_controls: Vec<_> = (0..EGRESS_PACKETS)
        .map(|_| pool.take_control(0).unwrap())
        .collect();
    let held = budget.charge(budget.limit() - budget.used()).unwrap();
    driver.run().unwrap();
    assert!(!driver.exhausted());
    assert!(driver.take_command().is_none());
    assert!(!driver.woken());
    assert!(driver.deadline().is_none_or(|at| at > Instant::ZERO));
    drop(held_controls.pop());
    assert_eq!(budget.used(), budget.limit());
    assert!(
        driver.woken(),
        "a returned block is work even without a budget release"
    );
    driver.run().unwrap();
    let Some(PacketCommand::Send(packet)) = driver.take_command() else {
        panic!("the pending SYN must retry after its control block returns");
    };
    assert!(packet.checksums().transport);
    drop((packet, held_controls, held, pool, driver));
    assert_eq!(budget.used(), 0);
}

#[test]
fn a_pending_ack_passes_data_waiting_for_packet_memory() {
    use fictionet::{SeededEntropy, stdlib::layer::Observations};
    let entropy = SeededEntropy::new(Seed::from_u64(1));
    let budget = Budget::new(1024 * 1024);
    let mut observed = Observations::new(0);
    let mut timers: Timetable<()> = Timetable::new();
    let local: SocketAddr = "10.0.0.1:80".parse().unwrap();
    let peer = "10.0.0.2:1234".parse().unwrap();
    let mut layer = TcpLayer::new(
        &ScopeSource::default(),
        local.ip(),
        Options::default(),
        &entropy,
        Instant::ZERO,
    );
    let mut env = Env::new(Instant::ZERO, &entropy, &budget, &mut observed, &mut timers);
    assert!(matches!(
        layer.on_command(
            &mut env,
            MuxCommand::control(MessageCommand::Send(TcpControl::Listen {
                port: local.port(),
                backlog: None,
                answer: None,
            }))
        ),
        Ok(Admit::Taken)
    ));
    let now = smol(Instant::ZERO);
    let (h, seq) = established(&mut layer, now, local, peer);
    let outgoing = vec![9; 400];
    layer
        .sock(h)
        .push(Chunk::copy_of(&Budget::unlimited(), &outgoing).unwrap())
        .unwrap();
    layer.sock(h).set_ack_delay(None);
    let incoming = vec![3; 200];
    layer.ingress(
        &entropy,
        &budget,
        now,
        data_segment(peer, local, 101, seq, 0x10, &incoming),
    );
    let held = budget.charge(budget.limit() - budget.used()).unwrap();
    layer.advance(&mut env).unwrap();
    let Some(PacketCommand::Send(ack)) = layer.take_command(&mut env) else {
        panic!("the receive acknowledgement must pass the blocked data");
    };
    let ip = smoltcp::wire::IpRepr::parse(&ack).unwrap();
    let wire = TcpPacket::new_unchecked(&ack[ip.header_len()..]);
    let acknowledged = u32::from_be_bytes(
        ack[ip.header_len() + 8..ip.header_len() + 12]
            .try_into()
            .unwrap(),
    );
    let ack = TcpRepr::parse(&wire, &ip.src_addr(), &ip.dst_addr()).unwrap();
    assert!(ack.payload.is_empty());
    assert_eq!(acknowledged, 101 + incoming.len() as u32);
    assert_eq!(layer.get(h).send_queue(), outgoing.len());
    // The data waiting for memory keeps no time that has come.
    assert!(timers.take_refused().is_none());
    assert!(timers.next().is_none_or(|at| at > Instant::ZERO));
    let mut env = Env::new(Instant::ZERO, &entropy, &budget, &mut observed, &mut timers);
    drop(held);
    layer.advance(&mut env).unwrap();
    let Some(PacketCommand::Send(data)) = layer.take_command(&mut env) else {
        panic!("data must retry once packet memory is available");
    };
    let ip = smoltcp::wire::IpRepr::parse(&data).unwrap();
    let wire = TcpPacket::new_unchecked(&data[ip.header_len()..]);
    let data = TcpRepr::parse(&wire, &ip.src_addr(), &ip.dst_addr()).unwrap();
    assert_eq!(data.payload, &outgoing);
}

#[test]
fn one_released_control_payment_wakes_the_engine_without_recycling() {
    use fictionet::{SeededEntropy, stdlib::layer::Driver};
    let entropy = Arc::new(SeededEntropy::new(Seed::from_u64(1)));
    let budget = Budget::new(1024 * 1024);
    let tcp = TcpLayer::new(
        &ScopeSource::default(),
        "10.0.0.1".parse().unwrap(),
        Options::default(),
        &*entropy,
        Instant::ZERO,
    );
    let mut driver = Driver::new(tcp, entropy, budget.clone(), Instant::ZERO);
    assert!(matches!(
        driver.command(MuxCommand::control(MessageCommand::Send(
            TcpControl::Connect {
                request: Request(0),
                remote: "10.0.0.2:80".parse().unwrap(),
            }
        ))),
        Ok(Admit::Taken)
    ));
    let pool = driver.layer().output.pool.clone().unwrap();
    let mut controls: Vec<_> = (0..EGRESS_PACKETS)
        .map(|_| pool.take_control(0).unwrap())
        .collect();
    let held = budget.charge(budget.limit() - budget.used()).unwrap();
    let before = driver.refusals();
    driver.run().unwrap();
    driver.wake_when_freed(before);
    assert!(!driver.exhausted());
    assert!(driver.take_command().is_none());
    assert!(!driver.woken());
    // Handoff releases one payment without returning a backing. A block
    // freed on a contended recycle has the same budget effect.
    let recipient = Budget::unlimited();
    let control = controls.last_mut().unwrap();
    let payment = control.charged();
    assert!(control.repay(&recipient));
    assert_eq!(budget.limit() - budget.used(), payment);
    assert_eq!(pool.free(), 0);
    assert!(
        driver.woken(),
        "one slot suffices for the pending control packet"
    );
    driver.run().unwrap();
    let Some(PacketCommand::Send(packet)) = driver.take_command() else {
        panic!("the pending SYN must not wait for the whole reserve to refill");
    };
    assert!(packet.checksums().transport);
    drop((packet, controls, held, pool, driver));
    assert_eq!(budget.used(), 0);
    assert_eq!(recipient.used(), 0);
}

#[test]
fn orphan_waits_for_reset_when_output_is_full() {
    block_on(run(Seed::random(), |fcx| async move {
        let (_raw, side) = pair();
        let local: SocketAddr = "10.0.0.1:80".parse().unwrap();
        let peer: SocketAddr = "10.0.0.2:1234".parse().unwrap();
        let ep = endpoint(&fcx, side, local.ip());
        let _listener = ep.listen(local.port())?;
        let now = smol_now(&fcx);
        let mut st = ep.shared.lock();
        st.ingress(
            &fcx,
            &Budget::unlimited(),
            now,
            Packet::new(segment(peer, local, 100, 0, 2).into_vec()),
        );
        let syn_ack = egress(&mut st, now);
        let t = Header::parse_whole(&syn_ack[0])
            .unwrap()
            .payload(&syn_ack[0]);
        let ack = u32::from_be_bytes(t[4..8].try_into().unwrap()).wrapping_add(1);
        st.ingress(
            &fcx,
            &Budget::unlimited(),
            now,
            Packet::new(segment(peer, local, 101, ack, 16).into_vec()),
        );
        st.housekeeping();
        let h = st
            .listeners
            .get_mut(&80)
            .unwrap()
            .ready
            .pop_front()
            .unwrap();
        st.orphan(h, true);
        for _ in 0..EGRESS_PACKETS {
            st.output.tx.push(Packet::new(vec![0; 40]));
        }
        let st: &mut TcpLayer = &mut st;
        st.egress(now);
        st.housekeeping();
        assert!(
            st.sockets.conn(h).is_some(),
            "unsent reset must keep its socket"
        );
        st.output.tx.clear();
        let packets = egress(st, now);
        assert_eq!(packets.len(), 1);
        let t = Header::parse_whole(&packets[0])
            .unwrap()
            .payload(&packets[0]);
        assert_eq!(t[13] & 4, 4);
        st.housekeeping();
        assert!(!st.sockets.conn(h).is_some());
        Ok(())
    }))
    .unwrap();
}

/// The entropy of helpers that make sockets with the default settings,
/// which draw nothing for a socket.
struct NoDraws;

impl Entropy for NoDraws {
    fn fill_random(&self, _: &mut [u8]) {
        unreachable!("default settings draw nothing for a socket")
    }
}

const NO_DRAWS: NoDraws = NoDraws;

/// Handshakes a connection. Returns its socket and next send sequence.
fn established(
    st: &mut TcpLayer,
    now: smoltcp::time::Instant,
    local: SocketAddr,
    peer: SocketAddr,
) -> (Id, u32) {
    st.ingress(
        &NO_DRAWS,
        &Budget::unlimited(),
        now,
        Packet::new(segment(peer, local, 100, 0, 2).into_vec()),
    );
    let syn_ack = egress(st, now);
    let t = Header::parse_whole(&syn_ack[0])
        .unwrap()
        .payload(&syn_ack[0]);
    let ack = u32::from_be_bytes(t[4..8].try_into().unwrap()).wrapping_add(1);
    st.ingress(
        &NO_DRAWS,
        &Budget::unlimited(),
        now,
        Packet::new(segment(peer, local, 101, ack, 16).into_vec()),
    );
    st.housekeeping();
    let l = st.listeners.get_mut(&local.port()).unwrap();
    let h = l.ready.pop_front().unwrap();
    l.left(peer.ip());
    (h, ack)
}

/// Handshakes and actively closes a connection, leaving its final ACK
/// for egress. Returns the dropped socket and the peer's FIN.
fn time_wait(
    st: &mut TcpLayer,
    now: smoltcp::time::Instant,
    local: SocketAddr,
    peer: SocketAddr,
) -> (Id, Packet) {
    let (h, ack) = established(st, now, local, peer);
    st.sock(h).close();
    let fin = egress(st, now);
    assert_eq!(
        Header::parse_whole(&fin[0]).unwrap().payload(&fin[0])[13],
        0x11
    );
    let peer_fin = segment(peer, local, 101, ack.wrapping_add(1), 0x11);
    st.ingress(
        &NO_DRAWS,
        &Budget::unlimited(),
        now,
        Packet::new(peer_fin.to_vec()),
    );
    assert_eq!(st.get(h).state(), TcpState::TimeWait);
    st.orphan(h, false);
    (h, peer_fin)
}

#[test]
fn time_wait_survives_full_output_and_expires_after_retransmission() {
    block_on(lab(Seed::from_u64(1), |fcx| async move {
        let (_raw, side) = pair();
        let local: SocketAddr = "10.0.0.1:80".parse()?;
        let peer: SocketAddr = "10.0.0.2:1234".parse()?;
        let ep = endpoint(&fcx, side, local.ip());
        let _listener = ep.listen(local.port())?;
        let now = smol_now(&fcx);
        let mut st = ep.shared.lock();
        let (h, fin) = time_wait(&mut st, now, local, peer);
        let id = st.adopt(h);
        drop(st);
        let watch = GoneWatch {
            shared: ep.shared.clone(),
            id,
        };
        let held = Arc::new(());
        watch.hold_until_gone(Box::new(held.clone()));
        let log = Arc::new(Mutex::new(Vec::new()));
        let waker = Waker::from(Arc::new(WakeLog(0, log.clone())));
        assert!(
            watch
                .poll_gone(&mut Context::from_waker(&waker))
                .is_pending()
        );
        let mut st = ep.shared.lock();
        while st.output.tx.len() < EGRESS_PACKETS {
            st.output.tx.push(Packet::new(vec![0; 40]));
        }
        let later = now + smoltcp::time::Duration::from_millis(20);
        {
            let st: &mut TcpLayer = &mut st;
            st.egress(later);
        }
        st.housekeeping();
        st.pump();
        assert!(
            st.sockets.conn(h).is_some(),
            "full egress must retain TIME-WAIT"
        );
        assert_eq!(Arc::strong_count(&held), 1);
        assert!(log.lock().is_empty());
        drop(st);
        assert_eq!(*log.lock(), [0]);
        assert!(watch.poll_gone(&mut Context::from_waker(&waker)).is_ready());
        watch.reset();
        watch.hold_until_gone(Box::new(held.clone()));
        assert_eq!(Arc::strong_count(&held), 1);
        let mut st = ep.shared.lock();
        let st: &mut TcpLayer = &mut st;
        assert_eq!(st.get(h).state(), TcpState::TimeWait);
        st.output.tx.clear();
        let packets = egress(st, later);
        assert_eq!(packets.len(), 1);
        let t = Header::parse_whole(&packets[0])
            .unwrap()
            .payload(&packets[0]);
        assert_eq!(t[13], 0x10);
        assert_eq!(u32::from_be_bytes(t[8..12].try_into().unwrap()), 102);
        // FINs near expiry restart the two-MSL timer, even past the
        // orphan timeout for sockets that have not reached TIME-WAIT.
        for seconds in [239, 478, 717, 956, 1195, 1434, 1673] {
            let retry = now + smoltcp::time::Duration::from_secs(seconds);
            st.ingress(&fcx, &Budget::unlimited(), retry, Packet::new(fin.to_vec()));
            let packets = egress(st, retry);
            assert_eq!(packets.len(), 1);
            let t = Header::parse_whole(&packets[0])
                .unwrap()
                .payload(&packets[0]);
            assert_eq!(t[13], 0x10);
        }
        let before = now + smoltcp::time::Duration::from_secs(1912);
        assert!(egress(st, before).is_empty());
        st.housekeeping();
        assert!(st.sockets.conn(h).is_some());
        let expiry = now + smoltcp::time::Duration::from_secs(1913);
        assert!(egress(st, expiry).is_empty());
        st.housekeeping();
        assert!(!st.sockets.conn(h).is_some());
        assert!(!st.sockets.contains(h));
        assert!(!st.by_tuple.contains_key(&(local, peer)));
        assert!(!st.orphans.contains(&h));
        assert!(st.time_wait.is_empty());
        assert_eq!(Arc::strong_count(&held), 1);
        Ok(())
    }))
    .unwrap();
}

#[test]
fn time_wait_overflow_evicts_the_oldest_dropped_connections() {
    block_on(lab(Seed::from_u64(1), |fcx| async move {
        let (_raw, side) = pair();
        let local: SocketAddr = "10.0.0.1:80".parse()?;
        let peer: IpAddr = "10.0.0.2".parse()?;
        let ep = endpoint_with(
            &fcx,
            side,
            local.ip(),
            Options::default().buffer(MIN_BUFFER),
        );
        let _listener = ep.listen(local.port())?;
        let now = smol_now(&fcx);
        let mut st = ep.shared.lock();
        let (kept, _) = time_wait(&mut st, now, local, SocketAddr::new(peer, 1000));
        // Model a TIME-WAIT socket whose application still holds it.
        st.orphans.clear();
        egress(&mut st, now);
        let recent_peer = SocketAddr::new(peer, 1001);
        let (recent, ack) = established(&mut st, now, local, recent_peer);
        let mut dropped = Vec::new();
        for port in 1002..1002 + MAX_TIME_WAIT as u16 {
            let (h, _) = time_wait(&mut st, now, local, SocketAddr::new(peer, port));
            dropped.push(h);
            egress(&mut st, now);
            st.housekeeping();
        }
        // The older connection enters TIME-WAIT last. Evict by entry
        // order, even when the orphan list has been rearranged.
        st.orphans.reverse();
        let later = now + smoltcp::time::Duration::from_secs(1);
        st.sock(recent).close();
        assert_eq!(egress(&mut st, later).len(), 1);
        let fin = segment(recent_peer, local, 101, ack.wrapping_add(1), 0x11);
        st.ingress(&fcx, &Budget::unlimited(), later, Packet::new(fin.to_vec()));
        assert_eq!(st.get(recent).state(), TcpState::TimeWait);
        st.orphan(recent, false);
        egress(&mut st, later);
        st.housekeeping();
        assert_eq!(st.orphans.len(), MAX_TIME_WAIT);
        assert_eq!(st.time_wait.len(), MAX_TIME_WAIT);
        assert!(st.sockets.conn(kept).is_some());
        assert!(st.sockets.conn(recent).is_some());
        assert!(!st.sockets.conn(dropped[0]).is_some());
        assert!(!st.sockets.contains(dropped[0]));
        assert!(
            !st.by_tuple
                .contains_key(&(local, SocketAddr::new(peer, 1002)))
        );
        assert!(dropped[1..].iter().all(|h| st.sockets.conn(*h).is_some()));
        // Eviction itself emits nothing. Normal expiry frees the rest.
        assert!(egress(&mut st, later).is_empty());
        let expiry = later + smoltcp::time::Duration::from_secs(240);
        assert!(egress(&mut st, expiry).is_empty());
        st.housekeeping();
        assert!(st.orphans.is_empty());
        assert!(st.time_wait.is_empty());
        assert_eq!(st.sockets.conns().count(), 1);
        assert!(st.sockets.conn(kept).is_some());
        Ok(())
    }))
    .unwrap();
}

struct WakeLog(u16, Arc<Mutex<Vec<u16>>>);
impl std::task::Wake for WakeLog {
    fn wake(self: Arc<Self>) {
        self.1.lock().push(self.0);
    }
}

#[test]
fn local_reset_wakes_watches_before_rst_egress() {
    for reset in 0..3 {
        block_on(lab(Seed::from_u64(1), move |fcx| async move {
            let (a, b) = pair();
            let server = endpoint(&fcx, a, "10.0.0.1".parse().unwrap());
            let client = endpoint(&fcx, b, "10.0.0.2".parse().unwrap());
            let mut listener = server.listen(80)?;
            let _client = client.connect(&fcx, "10.0.0.1:80".parse().unwrap()).await?;
            let conn = listener.accept(&fcx).await?;
            let h = server.shared.lock().socket_of(conn.id);
            let watches = [conn.gone_watch(), conn.gone_watch()];
            let log = Arc::new(Mutex::new(Vec::new()));
            for (i, watch) in watches.iter().enumerate() {
                let waker = Waker::from(Arc::new(WakeLog(i as u16, log.clone())));
                assert!(
                    watch
                        .poll_gone(&mut Context::from_waker(&waker))
                        .is_pending()
                );
            }
            let mut conn = Some(conn);
            match reset {
                0 => watches[0].reset(),
                1 => conn.take().unwrap().reset(),
                _ => server.abort_peers(|peer| peer == client.addr()),
            }
            assert_eq!(*log.lock(), [0, 1]);
            let cx = &mut Context::from_waker(Waker::noop());
            for watch in &watches {
                assert!(watch.poll_gone(cx).is_ready());
            }
            if let Some(conn) = &mut conn {
                assert!(matches!(
                    fcx.poll_unless_cancelled(cx, |env| conn.poll_read(env, &mut [0])),
                    Poll::Ready(Err(ConnError::Reset))
                ));
                assert!(matches!(
                    fcx.poll_unless_cancelled(cx, |env| conn.poll_write(env, b"x")),
                    Poll::Ready(Err(ConnError::Reset))
                ));
            }
            let now = smol_now(&fcx);
            {
                let mut st = server.shared.lock();
                st.output.tx.clear();
                for _ in 0..EGRESS_PACKETS {
                    st.output.tx.push(Packet::new(vec![0; 40]));
                }
                let st: &mut TcpLayer = &mut st;
                st.egress(now);
                st.housekeeping();
                assert!(
                    st.sockets.conn(h).is_some(),
                    "unsent reset must keep its socket"
                );
                assert!(st.get(h).remote_endpoint().is_some());
                st.output.tx.clear();
                let packets = egress(st, now);
                assert_eq!(packets.len(), 1);
                let t = Header::parse_whole(&packets[0])
                    .unwrap()
                    .payload(&packets[0]);
                assert_eq!(t[13] & 4, 4);
                st.housekeeping();
                assert_eq!(st.sockets.conn(h).is_some(), conn.is_some());
            }
            drop(conn);
            let mut st = server.shared.lock();
            st.housekeeping();
            assert!(!st.sockets.conn(h).is_some());
            drop(st);
            fcx.cancel();
            Ok(())
        }))
        .unwrap();
    }
}

#[test]
fn stop_wakes_watches_with_retained_connection() {
    block_on(lab(Seed::from_u64(1), |fcx| async move {
        let (a, b) = pair();
        let server = endpoint(&fcx, a, "10.0.0.1".parse().unwrap());
        let client = endpoint(&fcx, b, "10.0.0.2".parse().unwrap());
        let mut listener = server.listen(80)?;
        let _client = client.connect(&fcx, "10.0.0.1:80".parse().unwrap()).await?;
        let mut conn = listener.accept(&fcx).await?;
        let watches = [conn.gone_watch(), conn.gone_watch()];
        let log = Arc::new(Mutex::new(Vec::new()));
        for (i, watch) in watches.iter().enumerate() {
            let waker = Waker::from(Arc::new(WakeLog(i as u16, log.clone())));
            assert!(
                watch
                    .poll_gone(&mut Context::from_waker(&waker))
                    .is_pending()
            );
        }
        server.shared.stop();
        assert_eq!(*log.lock(), [0, 1]);
        let cx = &mut Context::from_waker(Waker::noop());
        for watch in &watches {
            assert!(watch.poll_gone(cx).is_ready());
        }
        assert!(matches!(
            fcx.poll_unless_cancelled(cx, |env| conn.poll_read(env, &mut [0])),
            Poll::Ready(Err(ConnError::Closed))
        ));
        assert!(matches!(
            fcx.poll_unless_cancelled(cx, |env| conn.poll_write(env, b"x")),
            Poll::Ready(Err(ConnError::Closed))
        ));
        {
            let st = server.shared.lock();
            assert!(st.sockets.conn(st.socket_of(conn.id)).is_some());
        }
        fcx.cancel();
        Ok(())
    }))
    .unwrap();
}

#[test]
fn stop_wakes_listeners_in_port_order() {
    block_on(run(fictionet::Seed::random(), |fcx| async move {
        let (_raw, side) = pair();
        let ep = endpoint(&fcx, side, "10.0.0.1".parse().unwrap());
        let log = Arc::new(Mutex::new(Vec::new()));
        let mut listeners = Vec::new();
        for port in [9000, 80, 443, 22, 8080] {
            listeners.push(ep.listen(port)?);
            ep.shared
                .state
                .lock()
                .routes
                .listeners
                .get_mut(&port)
                .unwrap()
                .waker = Some(Waker::from(Arc::new(WakeLog(port, log.clone()))));
        }
        ep.shared.stop();
        assert_eq!(*log.lock(), [22, 80, 443, 8080, 9000]);
        fcx.cancel();
        Ok(())
    }))
    .unwrap();
}

#[test]
fn abort_peers_wakes_connections_in_socket_order() {
    block_on(run(fictionet::Seed::random(), |fcx| async move {
        let (_raw, side) = pair();
        let ep = endpoint(&fcx, side, "10.0.0.1".parse().unwrap());
        let log = Arc::new(Mutex::new(Vec::new()));
        {
            let mut st = ep.shared.lock();
            for port in [9000, 80, 443, 22, 8080] {
                let id = st.add_socket(&fcx, new_socket(MIN_BUFFER, &Budget::unlimited(), &pool()));
                let conn = Conn::new(
                    "10.0.0.1:80".parse().unwrap(),
                    SocketAddr::new("10.0.0.2".parse().unwrap(), port),
                    Side::Server,
                );
                st.sockets.insert_conn(id, conn);
                let child = st.adopt(id);
                st.routes
                    .watches
                    .entry(child)
                    .or_default()
                    .push(Waker::from(Arc::new(WakeLog(port, log.clone()))));
            }
        }
        let peer: IpAddr = "10.0.0.2".parse().unwrap();
        ep.abort_peers(|p| p == peer);
        assert_eq!(*log.lock(), [9000, 80, 443, 22, 8080]);
        fcx.cancel();
        Ok(())
    }))
    .unwrap();
}

/// The socket slab against a model, over random adds and removes, with
/// and without connections. A new socket takes the lowest free slot; the
/// id of a removed socket finds neither a socket nor a connection, even
/// once a new socket holds its slot; the slab never has more slots than
/// the most sockets held at once; and the connections and the refresh
/// both go in slot order.
#[test]
fn the_socket_slab_reuses_slots_and_forgets_stale_ids() {
    for seed in 0..4 {
        block_on(run(Seed::from_u64(seed), |fcx| async move {
            let (_raw, side) = pair();
            let ep = endpoint(&fcx, side, "10.0.0.1".parse().unwrap());
            let mut st = ep.shared.lock();
            let local: SocketAddr = "10.0.0.1:80".parse().unwrap();
            // The model: the live ids with whether each has a connection,
            // and every id that was removed.
            let mut live: BTreeMap<Id, bool> = BTreeMap::new();
            let mut gone: Vec<Id> = Vec::new();
            let mut most = 0;
            for _ in 0..300 {
                if live.is_empty() || fcx.random_below(5) < 3 {
                    let lowest_free = (0..)
                        .find(|&i| !live.keys().any(|id| id.slot.index() == i))
                        .unwrap();
                    let id =
                        st.add_socket(&fcx, new_socket(MIN_BUFFER, &Budget::unlimited(), &pool()));
                    assert_eq!(id.slot.index(), lowest_free, "the lowest free slot");
                    let with_conn = fcx.random_below(2) == 0;
                    if with_conn {
                        let peer = SocketAddr::new("10.0.0.2".parse().unwrap(), 1000);
                        st.sockets
                            .insert_conn(id, Conn::new(local, peer, Side::Server));
                    }
                    assert!(live.insert(id, with_conn).is_none(), "ids are never reused");
                    assert!(!gone.contains(&id), "ids are never reused");
                } else {
                    let at = fcx.random_below(live.len() as u64) as usize;
                    let id = *live.keys().nth(at).unwrap();
                    live.remove(&id);
                    st.remove_socket(id);
                    gone.push(id);
                }
                most = most.max(live.len());
                assert_eq!(st.sockets.len(), live.len());
                assert!(st.sockets.slots.len() <= most);
                for (&id, &with_conn) in &live {
                    assert!(st.sockets.contains(id));
                    assert_eq!(st.sockets.conn(id).is_some(), with_conn);
                }
                for &id in &gone {
                    assert!(!st.sockets.contains(id));
                    assert!(st.sockets.conn(id).is_none());
                    assert!(st.sockets.conn_mut(id).is_none());
                }
                let conns: Vec<Id> = st.sockets.conns().map(|(id, _)| id).collect();
                let expected: Vec<Id> = live
                    .iter()
                    .filter(|(_, c)| **c)
                    .map(|(&id, _)| id)
                    .collect();
                assert_eq!(conns, expected, "connections in slot order");
            }
            // Every live socket changed: a refresh starting after one of
            // them visits the later ones in slot order, then wraps.
            let ids: Vec<Id> = live.keys().copied().collect();
            for &id in &ids {
                st.sockets.mark(id);
            }
            let split = ids.len() / 2;
            st.sockets.after = Some(ids[split]);
            assert_eq!(st.sockets.prepare_refresh(), ids.len());
            let expected = ids[split + 1..].iter().chain(&ids[..=split]);
            for &id in expected {
                assert_eq!(st.sockets.next(), Some(id));
                st.sockets.acknowledge(id);
            }
            assert_eq!(st.sockets.pending(), 0);
            drop(st);
            fcx.cancel();
            Ok(())
        }))
        .unwrap();
    }
}

/// What one world saw, in order: every packet each endpoint sent, and
/// what its applications saw.
#[derive(Debug, Default, PartialEq, Eq)]
struct Seen {
    /// Whether the server sent it, and its bytes.
    packets: Vec<(bool, Vec<u8>)>,
    events: Vec<Seeing>,
}

#[derive(Debug, PartialEq, Eq)]
enum Seeing {
    /// The server accepted a connection from this client port.
    Accepted(u16),
    /// The server read this many bytes from this client port, to the end.
    Received(u16, usize),
    /// A read on one side of the connection from this client port: the
    /// server's side if true.
    Read(bool, u16, Result<usize, ConnError>),
}

/// Logs every packet an endpoint sends into the returned end on its way
/// to `inner`, from a filter between them.
fn tap(fcx: &Cx, inner: fictionet::End, server: bool, seen: Arc<Mutex<Seen>>) -> fictionet::End {
    fictionet::stdlib::network::filter(fcx, inner, move |_, direction, packet| {
        if direction == fictionet::stdlib::network::Direction::ToInner {
            seen.lock().packets.push((server, packet.to_vec()));
        }
        true
    })
}

/// A world that churns connections: waves of connects, most of them
/// moving data at once and closing while others stay open, so later
/// waves take the slots earlier ones left out of order; then every
/// connection still open is aborted. Returns what it saw.
fn churn(seed: u64) -> Seen {
    let seen = Arc::new(Mutex::new(Seen::default()));
    let log = seen.clone();
    block_on(lab(Seed::from_u64(seed), move |fcx| async move {
        let (a, b) = pair();
        let server = endpoint(
            &fcx,
            tap(&fcx, a, true, log.clone()),
            "10.0.0.1".parse().unwrap(),
        );
        let client = endpoint(
            &fcx,
            tap(&fcx, b, false, log.clone()),
            "10.0.0.2".parse().unwrap(),
        );
        let mut listener = server.listen(80)?;
        let mut kept = Vec::new();
        let mut opened = 0;
        for wave in 0..4 {
            let mut tasks = Vec::new();
            for k in 0..12 {
                let mut c = client.connect(&fcx, "10.0.0.1:80".parse().unwrap()).await?;
                let mut s = listener.accept(&fcx).await?;
                let port = s.peer_addr().port();
                log.lock().events.push(Seeing::Accepted(port));
                opened += 1;
                if (wave + k) % 5 == 0 {
                    kept.push((port, c, s));
                    continue;
                }
                // Sizes from a few segments to more than a window, so the
                // transfers overlap and the engine rotates among them.
                let size = 40_000 * (1 + (wave * 12 + k) % 7);
                tasks.push(fcx.spawn(move |fcx| async move {
                    fcx.until_cancelled(c.write_all(&pattern(size, k as u8)))
                        .await?;
                    fcx.until_cancelled(c.shutdown()).await?;
                    Ok(())
                }));
                let log = log.clone();
                tasks.push(fcx.spawn(move |fcx| async move {
                    let mut buf = [0; 4096];
                    let mut got = 0;
                    loop {
                        match fcx.until_cancelled(s.read(&mut buf)).await? {
                            0 => break,
                            n => got += n,
                        }
                    }
                    log.lock().events.push(Seeing::Received(port, got));
                    Ok(())
                }));
            }
            for task in tasks {
                task.join(&fcx).await?;
            }
            fcx.sleep(Duration::from_secs(1)).await?;
        }
        {
            let st = server.shared.lock();
            assert!(
                st.sockets.slots.len() < opened,
                "{} slots for {opened} connections: later ones reused slots",
                st.sockets.slots.len()
            );
        }
        // A reader waits on each side of every connection still open, in
        // the order the connections were made; each says what it got as
        // it wakes, so the events show the order the aborts reached them.
        let mut readers = Vec::new();
        for (port, c, s) in kept {
            for (server, mut conn) in [(true, s), (false, c)] {
                let log = log.clone();
                readers.push(fcx.spawn(move |fcx| async move {
                    let mut buf = [0; 16];
                    let read = fcx.until_cancelled(conn.read(&mut buf)).await;
                    log.lock().events.push(Seeing::Read(server, port, read));
                    Ok(())
                }));
            }
        }
        fcx.sleep(Duration::from_millis(10)).await?;
        server.abort_peers(|_| true);
        for reader in readers {
            reader.join(&fcx).await?;
        }
        fcx.cancel();
        Ok(())
    }))
    .unwrap();
    std::mem::take(&mut *seen.lock())
}

/// The engine keeps no order of its own beyond its lists and its slots:
/// the same world run twice, with the slots reused out of order and the
/// keyed hash maps seeded differently each time, sends the same packets
/// and shows its applications the same events, in the same order.
#[test]
fn the_same_world_twice_sends_the_same_packets_in_the_same_order() {
    let first = churn(7);
    assert!(
        first
            .events
            .iter()
            .any(|e| matches!(e, Seeing::Read(false, _, Err(ConnError::Reset))))
    );
    let second = churn(7);
    assert_eq!(first.events, second.events);
    assert!(first.packets == second.packets, "the packets differ");
}

/// The memory the chunks every socket on `e` retains keep alive.
fn held(e: &Endpoint) -> usize {
    let st = e.shared.lock();
    st.sockets.set.iter().map(|(_, socket)| socket.held()).sum()
}

fn pattern(n: usize, salt: u8) -> Vec<u8> {
    (0..n)
        .map(|i| (i as u8).wrapping_mul(31).wrapping_add(salt))
        .collect()
}

/// A TCP segment from `src` to `dst` with no options.
fn segment(src: SocketAddr, dst: SocketAddr, seq: u32, ack: u32, flags: u8) -> Packet {
    data_segment(src, dst, seq, ack, flags, &[])
}

fn data_segment(
    src: SocketAddr,
    dst: SocketAddr,
    seq: u32,
    ack: u32,
    flags: u8,
    payload: &[u8],
) -> Packet {
    let mut t = vec![0u8; 20];
    t.extend_from_slice(payload);
    t[0..2].copy_from_slice(&src.port().to_be_bytes());
    t[2..4].copy_from_slice(&dst.port().to_be_bytes());
    t[4..8].copy_from_slice(&seq.to_be_bytes());
    t[8..12].copy_from_slice(&ack.to_be_bytes());
    t[12] = 5 << 4;
    t[13] = flags;
    t[14..16].copy_from_slice(&65535u16.to_be_bytes());
    let sum = transport_checksum(src.ip(), dst.ip(), TCP, &t);
    t[16..18].copy_from_slice(&sum.to_be_bytes());
    fictionet::stdlib::network::ip::packet(src.ip(), dst.ip(), TCP, &t)
}

/// Drives the stack at one fixed time, without running its background task.
/// Its storage is reserved first, as every entry point of the layer does
/// before it sends: the packets it writes come from that pool.
fn egress(st: &mut TcpLayer, now: smoltcp::time::Instant) -> Vec<Vec<u8>> {
    assert!(st.reserve_storage(&Budget::unlimited()));
    while st.egress(now) {}
    let mut packets = std::mem::take(&mut st.output.tx);
    for p in &mut packets {
        st.sent(p);
    }
    packets.into_iter().map(Packet::into_vec).collect()
}

#[test]
fn icmp_requires_the_current_syn_and_a_valid_quote() {
    use fictionet::stdlib::network::{icmp, ip};

    block_on(lab(Seed::from_u64(1), |fcx| async move {
        let (_raw, side) = pair();
        let local: SocketAddr = "10.0.0.1:49152".parse().unwrap();
        let peer: SocketAddr = "10.0.0.2:80".parse().unwrap();
        let ep = endpoint(&fcx, side, local.ip());
        let mut st = ep.shared.lock();
        let mut previous = None;
        for (attempt, options) in [false, true].into_iter().enumerate() {
            // The second attempt comes a millisecond later. Its initial
            // sequence number then differs from the first's, which on
            // the same endpoints at the same instant it would not
            // (RFC 6528).
            let now = smol_now(&fcx) + smoltcp::time::Duration::from_millis(attempt as u64);
            st.context.set_now(now);
            let mut socket = new_socket(MIN_BUFFER, &Budget::unlimited(), &pool());
            socket.connect(&mut st.context, peer, local).unwrap();
            let h = st.add_socket(&fcx, socket);
            st.sockets
                .insert_conn(h, Conn::new(local, peer, Side::Client));
            st.by_tuple.insert((local, peer), h);
            st.take_port(local.port());
            let syn = egress(&mut st, now).remove(0);
            if let Some(old) = previous.take() {
                // The same local port and peer now belong to a new attempt.
                st.ingress(&fcx, &Budget::unlimited(), now, old);
                assert_eq!(st.get(h).state(), TcpState::SynSent);
            }
            let fragmentation_needed =
                icmp::error(&syn, "10.0.0.254".parse().unwrap(), 3, 4, 1400).unwrap();
            st.ingress(
                &fcx,
                &Budget::unlimited(),
                now,
                Packet::new(fragmentation_needed.to_vec()),
            );
            assert_eq!(st.get(h).state(), TcpState::SynSent, "fragmentation needed");
            let error = icmp::host_unreachable(&syn, "10.0.0.254".parse().unwrap())
                .unwrap()
                .to_vec();
            for fault in [
                "outer_ip",
                "icmp_checksum",
                "type",
                "code",
                "destination",
                "version",
                "quoted_ip",
                "protocol",
                "fragment",
                "local_ip",
                "remote_ip",
                "local_port",
                "remote_port",
                "sequence",
                "flags",
                "tcp_checksum",
                "length",
            ] {
                let mut p = error.clone();
                match fault {
                    "outer_ip" => p[10] ^= 1,
                    "icmp_checksum" => p[22] ^= 1,
                    "type" => p[20] = 11,
                    "code" => p[21] = 16,
                    "destination" => p[19] ^= 1,
                    "version" => p[28] = 0x65,
                    "quoted_ip" => p[38] ^= 1,
                    "protocol" => p[37] = 17,
                    "fragment" => p[35] = 1,
                    "local_ip" => p[43] ^= 1,
                    "remote_ip" => p[47] ^= 1,
                    "local_port" => p[49] ^= 1,
                    "remote_port" => p[51] ^= 1,
                    "sequence" => p[55] ^= 1,
                    "flags" => p[61] = 0x10,
                    "tcp_checksum" => p[64] ^= 1,
                    "length" => p[31] = 28,
                    _ => unreachable!(),
                }
                if matches!(
                    fault,
                    "local_ip" | "remote_ip" | "local_port" | "remote_port" | "sequence"
                ) {
                    // The minimum quote has no TCP checksum to mask a tuple mismatch.
                    p.truncate(56);
                    p[2..4].copy_from_slice(&56u16.to_be_bytes());
                }
                // Keep unrelated checksums valid so each rejection is tested.
                if !matches!(
                    fault,
                    "outer_ip" | "icmp_checksum" | "quoted_ip" | "version"
                ) {
                    ip::set_header_checksum(&mut p[28..48]);
                    ip::set_header_checksum(&mut p[..20]);
                }
                if fault != "icmp_checksum" {
                    p[22..24].fill(0);
                    let sum = checksum(&p[20..]);
                    p[22..24].copy_from_slice(&sum.to_be_bytes());
                }
                st.ingress(&fcx, &Budget::unlimited(), now, Packet::new(p));
                assert_eq!(st.get(h).state(), TcpState::SynSent, "{fault}");
            }
            // A truncated quote must contain all eight identity bytes.
            for len in 0..28 {
                let mut message = vec![3, 1, 0, 0, 0, 0, 0, 0];
                message.extend_from_slice(&syn[..len]);
                let sum = checksum(&message);
                message[2..4].copy_from_slice(&sum.to_be_bytes());
                let p = ip::packet(peer.ip(), local.ip(), ICMP, &message);
                st.ingress(&fcx, &Budget::unlimited(), now, Packet::new(p.to_vec()));
                assert_eq!(st.get(h).state(), TcpState::SynSent, "quote length {len}");
            }
            // Also accept the minimum quote with IPv4 options.
            let mut valid = error.clone();
            if options {
                valid.splice(48..48, [1; 4]);
                valid[28] = 0x46;
                let total = u16::from_be_bytes([valid[30], valid[31]]) + 4;
                valid[30..32].copy_from_slice(&total.to_be_bytes());
                ip::set_header_checksum(&mut valid[28..52]);
                valid.truncate(60);
                valid[2..4].copy_from_slice(&60u16.to_be_bytes());
                ip::set_header_checksum(&mut valid[..20]);
                valid[22..24].fill(0);
                let sum = checksum(&valid[20..]);
                valid[22..24].copy_from_slice(&sum.to_be_bytes());
            }
            st.ingress(&fcx, &Budget::unlimited(), now, Packet::new(valid));
            assert_eq!(st.get(h).state(), TcpState::Closed);
            assert_eq!(st.closed_reason(h), ConnError::Unreachable(1));
            previous = Some(Packet::new(error));
            st.remove_conn(h);
        }
        drop(st);
        fcx.cancel();
        Ok(())
    }))
    .unwrap();
}

#[test]
fn syn_rst_does_not_prepare_a_listening_socket() {
    block_on(lab(Seed::from_u64(1), |fcx| async move {
        let (_raw, side) = pair();
        let local: SocketAddr = "10.0.0.1:80".parse()?;
        let peer: SocketAddr = "10.0.0.2:1234".parse()?;
        let ep = endpoint(&fcx, side, local.ip());
        let _listener = ep.listen(local.port())?;
        let now = smol_now(&fcx);
        let mut st = ep.shared.lock();
        st.ingress(
            &fcx,
            &Budget::unlimited(),
            now,
            Packet::new(segment(peer, local, 7, 0, 0x02).into_vec()),
        );
        egress(&mut st, now);
        assert!(st.listeners[&80].idle.is_empty());
        let count = st.sockets.set.iter().count();
        let other = SocketAddr::new(peer.ip(), peer.port() + 1);
        st.ingress(
            &fcx,
            &Budget::unlimited(),
            now,
            Packet::new(segment(other, local, 7, 0, 0x06).into_vec()),
        );
        assert_eq!(st.sockets.set.iter().count(), count);
        assert!(st.listeners[&80].idle.is_empty());
        assert!(!st.by_tuple.contains_key(&(local, other)));
        assert!(egress(&mut st, now).is_empty());
        drop(st);
        fcx.cancel();
        Ok(())
    }))
    .unwrap();
}

#[test]
fn rejected_syn_acks_leave_handshake_bookkeeping_unchanged() {
    rejected_syn_acks(false);
}

#[test]
fn unsolicited_syn_acks_leave_established_bookkeeping_unchanged() {
    rejected_syn_acks(true);
}

fn rejected_syn_acks(established: bool) {
    for (local, peer) in [
        ("10.0.0.1:1234", "10.0.0.2:80"),
        ("[fd00::1]:1234", "[fd00::2]:80"),
    ] {
        let local: SocketAddr = local.parse().unwrap();
        let peer: SocketAddr = peer.parse().unwrap();
        block_on(lab(Seed::from_u64(1), |fcx| async move {
            let (_raw, side) = pair();
            let ep = endpoint_with(
                &fcx,
                side,
                local.ip(),
                Options::default().buffer(MIN_BUFFER),
            );
            let now = smol_now(&fcx);
            let mut st = ep.shared.lock();
            let mut s = new_socket(MIN_BUFFER, &Budget::unlimited(), &pool());
            s.connect(&mut st.context, peer, local).unwrap();
            let h = st.add_socket(&fcx, s);
            st.sockets
                .insert_conn(h, Conn::new(local, peer, Side::Client));
            st.by_tuple.insert((local, peer), h);
            let packets = egress(&mut st, now);
            let t = Header::parse_whole(&packets[0])
                .unwrap()
                .payload(&packets[0]);
            let ack = u32::from_be_bytes(t[4..8].try_into().unwrap()).wrapping_add(1);
            let irs = u32::MAX - 3;
            if established {
                st.ingress(
                    &fcx,
                    &Budget::unlimited(),
                    now,
                    Packet::new(segment(peer, local, irs, ack, 0x12).into_vec()),
                );
                egress(&mut st, now);
                assert_eq!(st.get(h).state(), TcpState::Established);
            }
            let before = st.get(h).state();
            for fault in [
                "empty_checksum",
                "checksum",
                "ack",
                "offset",
                "options",
                "flags",
                "ip",
                "none",
            ] {
                // A valid SYN-ACK can establish, and RST can close the socket.
                if matches!(fault, "none" | "flags") && !established
                    || fault == "ip" && local.is_ipv6()
                {
                    continue;
                }
                // This origin would put the receive edge at the first real byte.
                let seq = irs.wrapping_sub(MIN_BUFFER as u32);
                let mut p = segment(peer, local, seq, ack, 0x12).into_vec();
                let tcp_at = Header::parse_whole(&p).unwrap().payload.start;
                if !matches!(fault, "empty_checksum" | "none") {
                    p.extend_from_slice(b"ignored");
                }
                match fault {
                    "ack" => p[tcp_at + 8..tcp_at + 12]
                        .copy_from_slice(&ack.wrapping_add(1).to_be_bytes()),
                    "offset" => p[tcp_at + 12] = 4 << 4,
                    "options" => {
                        p[tcp_at + 12] = 6 << 4;
                        p[tcp_at + 20..tcp_at + 24].copy_from_slice(&[2, 1, 0, 0]);
                    }
                    "flags" => p[tcp_at + 13] |= 4,
                    _ => {}
                }
                fix_lengths(&mut p, tcp_at, peer.ip(), local.ip());
                if matches!(fault, "empty_checksum" | "checksum") {
                    p[tcp_at + 16] ^= 1;
                } else if fault == "ip" {
                    p[10] ^= 1;
                }
                st.ingress(&fcx, &Budget::unlimited(), now, Packet::new(p));
                assert_eq!(st.get(h).state(), before, "{fault}");
                assert_eq!(st.get(h).recv_queue(), 0, "{fault}");
                assert!(!st.get(h).has_pending_recv(), "{fault}");
                egress(&mut st, now);
            }
            if !established {
                st.ingress(
                    &fcx,
                    &Budget::unlimited(),
                    now,
                    Packet::new(segment(peer, local, irs, ack, 0x12).into_vec()),
                );
                egress(&mut st, now);
            }
            assert_eq!(st.get(h).state(), TcpState::Established);
            // Out-of-order data crosses zero. Releasing quiet pages must
            // preserve it until the gap fills.
            let expected = b"abcdefgh";
            for begin in [4usize, 0] {
                let seq = irs.wrapping_add(1).wrapping_add(begin as u32);
                let mut p = segment(peer, local, seq, ack, 0x10).into_vec();
                let tcp_at = Header::parse_whole(&p).unwrap().payload.start;
                p.extend_from_slice(&expected[begin..begin + 4]);
                fix_lengths(&mut p, tcp_at, peer.ip(), local.ip());
                st.ingress(&fcx, &Budget::unlimited(), now, Packet::new(p));
                egress(&mut st, now);
            }
            let mut got = [0; 8];
            assert_eq!(st.sock(h).recv_slice(&mut got).unwrap(), expected.len());
            assert_eq!(&got, expected);
            if !established {
                let local = SocketAddr::new(local.ip(), local.port() + 1);
                let mut s = new_socket(MIN_BUFFER, &Budget::unlimited(), &pool());
                s.connect(&mut st.context, peer, local).unwrap();
                let h = st.add_socket(&fcx, s);
                st.sockets
                    .insert_conn(h, Conn::new(local, peer, Side::Client));
                st.by_tuple.insert((local, peer), h);
                let packets = egress(&mut st, now);
                let t = Header::parse_whole(&packets[0])
                    .unwrap()
                    .payload(&packets[0]);
                let ack = u32::from_be_bytes(t[4..8].try_into().unwrap()).wrapping_add(1);
                let seq = irs.wrapping_sub(MIN_BUFFER as u32);
                let mut p = segment(peer, local, seq, ack, 0x16).into_vec();
                let tcp_at = Header::parse_whole(&p).unwrap().payload.start;
                p.extend_from_slice(b"ignored");
                fix_lengths(&mut p, tcp_at, peer.ip(), local.ip());
                // RFC 9293 section 3.10.7.3 accepts RST with an acceptable ACK in SYN-SENT.
                st.ingress(&fcx, &Budget::unlimited(), now, Packet::new(p));
                assert_eq!(st.get(h).state(), TcpState::Closed);
                assert_eq!(st.closed_reason(h), ConnError::Reset);
                assert_eq!(st.get(h).recv_queue(), 0, "flags");
                assert!(!st.get(h).has_pending_recv(), "flags");
                assert!(egress(&mut st, now).is_empty());
            }
            drop(st);
            fcx.cancel();
            Ok(())
        }))
        .unwrap();
    }
}

#[test]
fn simultaneous_open_records_the_accepted_syn_origin() {
    block_on(lab(Seed::from_u64(1), |fcx| async move {
        let (_raw, side) = pair();
        let local: SocketAddr = "10.0.0.1:1234".parse()?;
        let peer: SocketAddr = "10.0.0.2:80".parse()?;
        let ep = endpoint(&fcx, side, local.ip());
        let now = smol_now(&fcx);
        let mut st = ep.shared.lock();
        let mut s = new_socket(MIN_BUFFER, &Budget::unlimited(), &pool());
        s.connect(&mut st.context, peer, local).unwrap();
        let h = st.add_socket(&fcx, s);
        st.sockets
            .insert_conn(h, Conn::new(local, peer, Side::Client));
        st.by_tuple.insert((local, peer), h);
        egress(&mut st, now);
        st.ingress(
            &fcx,
            &Budget::unlimited(),
            now,
            Packet::new(segment(peer, local, u32::MAX, 0, 0x02).into_vec()),
        );
        assert_eq!(st.get(h).state(), TcpState::SynReceived);
        let packets = egress(&mut st, now);
        let t = Header::parse_whole(&packets[0])
            .unwrap()
            .payload(&packets[0]);
        assert_eq!(t[13], 0x12);
        assert_eq!(u32::from_be_bytes(t[8..12].try_into().unwrap()), 0);
        drop(st);
        fcx.cancel();
        Ok(())
    }))
    .unwrap();
}

#[test]
fn a_window_update_after_shutdown_retransmits_refused_data() {
    for drop_handle in [false, true] {
        window_reopens(drop_handle, b"abcdefghijkl");
    }
}

#[test]
fn a_window_update_retransmits_the_last_unacked_bytes() {
    window_reopens(false, b"abcdefgh");
}

#[test]
fn far_future_ack_does_not_free_send_buffer() {
    ack_window_boundary(7);
}

#[test]
fn wraparound_window_boundary() {
    ack_window_boundary(u32::MAX - MIN_BUFFER as u32 / 2);
}

#[test]
fn a_rejected_ack_does_not_free_send_buffer() {
    block_on(lab(Seed::from_u64(1), |fcx| async move {
        let (_raw, side) = pair();
        let local: SocketAddr = "10.0.0.1:80".parse()?;
        let peer: SocketAddr = "10.0.0.2:1234".parse()?;
        let ep = endpoint(&fcx, side, local.ip());
        let _listener = ep.listen(local.port())?;
        let now = smol_now(&fcx);
        let mut st = ep.shared.lock();
        // No window has been advertised for this tuple.
        st.ingress(
            &fcx,
            &Budget::unlimited(),
            now,
            Packet::new(segment(peer, local, 102, 100, 0x10).into_vec()),
        );
        let packets = egress(&mut st, now);
        assert_eq!(packets.len(), 1);
        assert_eq!(
            Header::parse_whole(&packets[0])
                .unwrap()
                .payload(&packets[0])[13],
            4
        );
        assert!(!st.by_tuple.contains_key(&(local, peer)));
        let (h, start) = established(&mut st, now, local, peer);
        assert_eq!(st.sock(h).send_slice(b"abcdefgh").unwrap(), 8);
        egress(&mut st, now);
        for (seq, corrupt) in [(102, true), (100, false)] {
            let mut p = segment(peer, local, seq, start.wrapping_add(4), 0x10).into_vec();
            if corrupt {
                p[36] ^= 1;
            }
            st.ingress(&fcx, &Budget::unlimited(), now, Packet::new(p));
            assert_eq!(st.get(h).send_queue(), 8);
            assert_eq!(st.get(h).recv_queue(), 0);
            let packets = egress(&mut st, now);
            if corrupt {
                assert!(packets.is_empty());
            } else {
                assert_eq!(packets.len(), 1);
                let t = Header::parse_whole(&packets[0])
                    .unwrap()
                    .payload(&packets[0]);
                assert_eq!(u32::from_be_bytes(t[8..12].try_into().unwrap()), 101);
            }
        }
        st.ingress(
            &fcx,
            &Budget::unlimited(),
            now,
            Packet::new(segment(peer, local, 101, start.wrapping_add(4), 0x10).into_vec()),
        );
        assert_eq!(st.get(h).send_queue(), 4);
        drop(st);
        fcx.cancel();
        Ok(())
    }))
    .unwrap();
}

/// Bytes the peer sent before its FIN were acknowledged, so they stay
/// readable after TIME-WAIT ends, as a kernel keeps them until the
/// application closes the socket. The application reads them, then
/// end of stream.
#[test]
fn unread_bytes_outlive_time_wait() {
    block_on(lab(Seed::from_u64(1), |fcx| async move {
        let (_raw, side) = pair();
        let local: SocketAddr = "10.0.0.1:80".parse()?;
        let peer: SocketAddr = "10.0.0.2:1234".parse()?;
        let ep = endpoint(&fcx, side, local.ip());
        let _listener = ep.listen(local.port())?;
        let now = smol_now(&fcx);
        let mut conn = {
            let mut st = ep.shared.lock();
            let (h, ack) = established(&mut st, now, local, peer);
            let conn = accept_by_hand(&ep, &mut st, h);
            // This side shuts down first; the peer answers with its last
            // bytes, its FIN and the ACK of this side's FIN.
            st.sockets.conn_mut(h).unwrap().shut = true;
            st.close_if_drained(h);
            egress(&mut st, now);
            let mut last = segment(peer, local, 101, ack.wrapping_add(1), 0x19).into_vec();
            last.extend_from_slice(b"last words");
            fix_lengths(&mut last, 20, peer.ip(), local.ip());
            st.ingress(&fcx, &Budget::unlimited(), now, Packet::new(last));
            assert_eq!(st.get(h).state(), TcpState::TimeWait);
            assert_eq!(st.get(h).recv_queue(), 10);
            egress(&mut st, now);
            // The application reads only after TIME-WAIT is over.
            egress(&mut st, now + smoltcp::time::Duration::from_secs(241));
            assert_eq!(st.get(h).state(), TcpState::Closed);
            st.housekeeping();
            conn
        };
        let mut buf = [0; 32];
        let n = fcx.until_cancelled(conn.read(&mut buf)).await?;
        assert_eq!(&buf[..n], b"last words");
        assert_eq!(fcx.until_cancelled(conn.read(&mut buf)).await?, 0);
        drop(conn);
        fcx.cancel();
        Ok(())
    }))
    .unwrap();
}

#[test]
fn client_advertised_window_uses_negotiated_scale() {
    for scaled in [false, true] {
        block_on(lab(Seed::from_u64(1), move |fcx| async move {
            let (_raw, side) = pair();
            let local: SocketAddr = "10.0.0.1:1234".parse()?;
            let peer: SocketAddr = "10.0.0.2:80".parse()?;
            let ep = endpoint(&fcx, side, local.ip());
            let now = smol_now(&fcx);
            let mut st = ep.shared.lock();
            let mut socket = new_socket(BUFFER, &Budget::unlimited(), &pool());
            socket.connect(&mut st.context, peer, local).unwrap();
            let h = st.add_socket(&fcx, socket);
            st.sockets
                .insert_conn(h, Conn::new(local, peer, Side::Client));
            st.by_tuple.insert((local, peer), h);
            let packets = egress(&mut st, now);
            let t = Header::parse_whole(&packets[0])
                .unwrap()
                .payload(&packets[0]);
            assert_eq!(
                TcpPacket::new_unchecked(t)
                    .options_summary()
                    .unwrap()
                    .window_scale,
                Some(3)
            );
            assert_eq!(t[13] & 16, 0, "a SYN has no ACK");
            let start = st.conn(h).iss.unwrap().wrapping_add(1);
            let mut p = segment(peer, local, 7, start, 0x12).into_vec();
            if scaled {
                p[32] = 6 << 4;
                p.extend_from_slice(&[1, 3, 3, 7]);
                fix_lengths(&mut p, 20, peer.ip(), local.ip());
            }
            st.ingress(&fcx, &Budget::unlimited(), now, Packet::new(p));
            assert_eq!(st.get(h).state(), TcpState::Established);
            let packets = egress(&mut st, now);
            let t = Header::parse_whole(&packets[0])
                .unwrap()
                .payload(&packets[0]);
            let shift = if scaled { 3 } else { 0 };
            let win = (u16::from_be_bytes([t[14], t[15]]) as u32) << shift;
            assert_eq!(win, if scaled { BUFFER as u32 } else { 65535 });
            assert_eq!(
                u32::from_be_bytes(t[8..12].try_into().unwrap()).wrapping_add(win),
                8 + win
            );
            drop(st);
            fcx.cancel();
            Ok(())
        }))
        .unwrap();
    }
}

#[test]
fn legitimate_rounded_window_recovery() {
    for irs in [7u32, u32::MAX - BUFFER as u32 / 2] {
        block_on(lab(Seed::from_u64(1), move |fcx| async move {
            let (_raw, side) = pair();
            let local: SocketAddr = "10.0.0.1:80".parse()?;
            let peer: SocketAddr = "10.0.0.2:1234".parse()?;
            let ep = endpoint(&fcx, side, local.ip());
            let _listener = ep.listen(local.port())?;
            let now = smol_now(&fcx);
            let mut st = ep.shared.lock();
            let mut syn = segment(peer, local, irs, 0, 0x02).into_vec();
            syn[32] = 6 << 4;
            syn.extend_from_slice(&[1, 3, 3, 7]);
            fix_lengths(&mut syn, 20, peer.ip(), local.ip());
            st.ingress(&fcx, &Budget::unlimited(), now, Packet::new(syn));
            let syn_ack = egress(&mut st, now).remove(0);
            let t = Header::parse_whole(&syn_ack).unwrap().payload(&syn_ack);
            let start = u32::from_be_bytes(t[4..8].try_into().unwrap()).wrapping_add(1);
            let origin = irs.wrapping_add(1);
            let h = st.by_tuple[&(local, peer)];
            assert_eq!(
                TcpPacket::new_unchecked(t)
                    .options_summary()
                    .unwrap()
                    .window_scale,
                Some(3)
            );
            assert_eq!(
                u32::from_be_bytes(t[8..12].try_into().unwrap())
                    .wrapping_add(u16::from_be_bytes([t[14], t[15]]) as u32),
                origin.wrapping_add(65535)
            );
            st.ingress(
                &fcx,
                &Budget::unlimited(),
                now,
                Packet::new(segment(peer, local, origin, start, 0x10).into_vec()),
            );
            st.sock(h).set_ack_delay(None);
            assert_eq!(st.sock(h).send_slice(b"abcdefgh").unwrap(), 8);
            let sent = egress(&mut st, now);
            assert!(sent.iter().any(|p| {
                let t = Header::parse_whole(p).unwrap().payload(p);
                &t[((t[12] >> 4) as usize) * 4..] == b"abcdefgh"
            }));
            let edge = origin.wrapping_add(BUFFER as u32);
            let t = Header::parse_whole(&sent[0]).unwrap().payload(&sent[0]);
            assert_eq!(
                u32::from_be_bytes(t[8..12].try_into().unwrap())
                    .wrapping_add((u16::from_be_bytes([t[14], t[15]]) as u32) << 3),
                edge
            );
            let expected = pattern(BUFFER, 7);
            let incoming = |begin: usize, end: usize, ack: u32| {
                let mut p =
                    segment(peer, local, origin.wrapping_add(begin as u32), ack, 0x10).into_vec();
                p.extend_from_slice(&expected[begin..end]);
                fix_lengths(&mut p, 20, peer.ip(), local.ip());
                p
            };
            // Fill to the advertised edge out of order, leaving two
            // bytes missing. Then advance the ACK by just one byte.
            for begin in (2..BUFFER).step_by(1024) {
                st.ingress(
                    &fcx,
                    &Budget::unlimited(),
                    now,
                    Packet::new(incoming(begin, (begin + 1024).min(BUFFER), start)),
                );
                egress(&mut st, now);
            }
            assert_eq!(st.get(h).recv_queue(), 0);
            st.ingress(
                &fcx,
                &Budget::unlimited(),
                now,
                Packet::new(incoming(0, 1, start)),
            );
            let sent = egress(&mut st, now);
            let t = Header::parse_whole(sent.last().unwrap())
                .unwrap()
                .payload(sent.last().unwrap());
            let ack = u32::from_be_bytes(t[8..12].try_into().unwrap());
            let win = (u16::from_be_bytes([t[14], t[15]]) as u32) << 3;
            assert_eq!(ack, origin.wrapping_add(1));
            assert_eq!(ack.wrapping_add(win), edge.wrapping_sub(7));
            assert_eq!(st.get(h).recv_queue(), 1);
            // The peer is at the old edge. An ACK outside our send
            // range must still be rejected even at that sequence.
            st.ingress(
                &fcx,
                &Budget::unlimited(),
                now,
                Packet::new(segment(peer, local, edge, start.wrapping_add(9), 0x10).into_vec()),
            );
            assert_eq!(st.get(h).send_queue(), 8);
            st.ingress(
                &fcx,
                &Budget::unlimited(),
                now,
                Packet::new(segment(peer, local, edge, start.wrapping_add(4), 0x10).into_vec()),
            );
            assert_eq!(
                st.get(h).send_queue(),
                4,
                "the rounded window must not strand ACKs"
            );
            st.ingress(
                &fcx,
                &Budget::unlimited(),
                now,
                Packet::new(incoming(1, 2, start.wrapping_add(4))),
            );
            assert_eq!(
                st.get(h).recv_queue(),
                BUFFER,
                "the hole's retransmission must be accepted"
            );
            let mut got = vec![0; BUFFER];
            assert_eq!(st.sock(h).recv_slice(&mut got).unwrap(), BUFFER);
            assert_eq!(got, expected);
            let sent = egress(&mut st, now);
            let t = Header::parse_whole(sent.last().unwrap())
                .unwrap()
                .payload(sent.last().unwrap());
            assert_eq!(
                u32::from_be_bytes(t[8..12].try_into().unwrap())
                    .wrapping_add((u16::from_be_bytes([t[14], t[15]]) as u32) << 3),
                edge.wrapping_add(BUFFER as u32)
            );
            drop(st);
            fcx.cancel();
            Ok(())
        }))
        .unwrap();
    }
}

fn ack_window_boundary(irs: u32) {
    for reopened in [false, true] {
        block_on(lab(Seed::from_u64(1), move |fcx| async move {
            let (_raw, side) = pair();
            let local: SocketAddr = "10.0.0.1:80".parse()?;
            let peer: SocketAddr = "10.0.0.2:1234".parse()?;
            let ep = endpoint_with(
                &fcx,
                side,
                local.ip(),
                Options::default().buffer(MIN_BUFFER),
            );
            let _listener = ep.listen(local.port())?;
            let now = smol_now(&fcx);
            let mut st = ep.shared.lock();
            st.ingress(
                &fcx,
                &Budget::unlimited(),
                now,
                Packet::new(segment(peer, local, irs, 0, 0x02).into_vec()),
            );
            let syn_ack = egress(&mut st, now).remove(0);
            let t = Header::parse_whole(&syn_ack).unwrap().payload(&syn_ack);
            let start = u32::from_be_bytes(t[4..8].try_into().unwrap()).wrapping_add(1);
            let rcv_nxt = irs.wrapping_add(1);
            let edge = rcv_nxt.wrapping_add(u16::from_be_bytes([t[14], t[15]]) as u32);
            assert_eq!(edge, rcv_nxt.wrapping_add(MIN_BUFFER as u32));
            st.ingress(
                &fcx,
                &Budget::unlimited(),
                now,
                Packet::new(segment(peer, local, rcv_nxt, start, 0x10).into_vec()),
            );
            let h = st.by_tuple[&(local, peer)];
            assert_eq!(st.get(h).state(), TcpState::Established);
            assert_eq!(
                st.sock(h).send_slice(&vec![0x5a; MIN_BUFFER]).unwrap(),
                MIN_BUFFER
            );
            let sent = egress(&mut st, now);
            assert!(sent.iter().any(|p| {
                let t = Header::parse_whole(p).unwrap().payload(p);
                t.len() - ((t[12] >> 4) as usize) * 4 >= 4
            }));
            if reopened {
                let mut p = segment(peer, local, rcv_nxt, start, 0x10).into_vec();
                p[34..36].copy_from_slice(&0u16.to_be_bytes());
                fix_lengths(&mut p, 20, peer.ip(), local.ip());
                st.ingress(&fcx, &Budget::unlimited(), now, Packet::new(p));
                egress(&mut st, now);
            }
            for seq in [rcv_nxt.wrapping_add(10_000_000), edge.wrapping_add(1), edge] {
                let p = segment(peer, local, seq, start.wrapping_add(4), 0x10).into_vec();
                st.ingress(&fcx, &Budget::unlimited(), now, Packet::new(p));
                let accepted = seq == edge;
                assert_eq!(
                    st.get(h).send_queue(),
                    MIN_BUFFER - if accepted { 4 } else { 0 },
                    "seq={seq}, edge={edge}, reopened={reopened}"
                );
                if !accepted && reopened {
                    assert!(
                        egress(&mut st, now).iter().all(|p| {
                            let t = Header::parse_whole(p).unwrap().payload(p);
                            t.len() == ((t[12] >> 4) as usize) * 4
                        }),
                        "an out-of-window ACK must not reopen the send window"
                    );
                }
            }
            drop(st);
            fcx.cancel();
            Ok(())
        }))
        .unwrap();
    }
}

#[test]
fn sack_ack_ahead_without_advertised_window_is_unchanged() {
    block_on(lab(Seed::from_u64(1), |fcx| async move {
        let (_raw, side) = pair();
        let local: SocketAddr = "10.0.0.1:80".parse()?;
        let peer: SocketAddr = "10.0.0.2:1234".parse()?;
        let ep = endpoint(&fcx, side, local.ip());
        let _listener = ep.listen(local.port())?;
        let now = smol_now(&fcx);
        let mut st = ep.shared.lock();
        let mut p = segment(peer, local, 9, 100, 0x10).into_vec();
        p[32] = 8 << 4;
        p[34..36].copy_from_slice(&456u16.to_be_bytes());
        p.extend_from_slice(&[5, 10, 0, 0, 0, 104, 0, 0, 0, 105, 0, 0]);
        fix_lengths(&mut p, 20, peer.ip(), local.ip());
        st.ingress(&fcx, &Budget::unlimited(), now, Packet::new(p));
        assert!(!st.by_tuple.contains_key(&(local, peer)));
        let packets = egress(&mut st, now);
        assert_eq!(packets.len(), 1);
        let t = Header::parse_whole(&packets[0])
            .unwrap()
            .payload(&packets[0]);
        assert_eq!(t[13], 4);
        assert_eq!(u32::from_be_bytes(t[4..8].try_into().unwrap()), 100);
        assert_eq!(transport_checksum(local.ip(), peer.ip(), TCP, t), 0);
        drop(st);
        fcx.cancel();
        Ok(())
    }))
    .unwrap();
}

#[test]
fn sack_acks_preserve_zero_window_changes() {
    for (old, win) in [(123u16, 0u16), (0, 123), (123, 456)] {
        block_on(lab(Seed::from_u64(1), |fcx| async move {
            let (_raw, side) = pair();
            let local: SocketAddr = "10.0.0.1:80".parse()?;
            let peer: SocketAddr = "10.0.0.2:1234".parse()?;
            let ep = endpoint(&fcx, side, local.ip());
            let _listener = ep.listen(local.port())?;
            let now = smol_now(&fcx);
            let mut st = ep.shared.lock();
            let mut syn = segment(peer, local, 7, 0, 2).into_vec();
            syn[32] = 6 << 4;
            syn.extend_from_slice(&[4, 2, 0, 0]);
            fix_lengths(&mut syn, 20, peer.ip(), local.ip());
            st.ingress(&fcx, &Budget::unlimited(), now, Packet::new(syn));
            let packets = egress(&mut st, now);
            let t = Header::parse_whole(&packets[0])
                .unwrap()
                .payload(&packets[0]);
            assert!(
                TcpPacket::new_unchecked(t)
                    .options_summary()
                    .unwrap()
                    .sack_permitted
            );
            let start = u32::from_be_bytes(t[4..8].try_into().unwrap()).wrapping_add(1);
            st.ingress(
                &fcx,
                &Budget::unlimited(),
                now,
                Packet::new(segment(peer, local, 8, start, 16).into_vec()),
            );
            let h = st.by_tuple[&(local, peer)];
            let ack = |window: u16, sack: bool| {
                let mut p = segment(peer, local, 8, start, 16).into_vec();
                p[34..36].copy_from_slice(&window.to_be_bytes());
                if sack {
                    p[32] = 8 << 4;
                    p.extend_from_slice(&[5, 10]);
                    p.extend_from_slice(&start.wrapping_add(4).to_be_bytes());
                    p.extend_from_slice(&start.wrapping_add(5).to_be_bytes());
                    p.extend_from_slice(&[0, 0]);
                }
                fix_lengths(&mut p, 20, peer.ip(), local.ip());
                p
            };
            st.ingress(
                &fcx,
                &Budget::unlimited(),
                now,
                Packet::new(ack(old, false)),
            );
            assert_eq!(st.sock(h).send_slice(b"abcdefgh").unwrap(), 8);
            let packets = egress(&mut st, now);
            assert_eq!(packets.len(), usize::from(old != 0));
            if old != 0 {
                let t = Header::parse_whole(&packets[0])
                    .unwrap()
                    .payload(&packets[0]);
                assert_eq!(&t[((t[12] >> 4) as usize) * 4..], b"abcdefgh");
            }
            for i in 0..3 {
                // Changing nonzero windows still count toward fast retransmit.
                st.ingress(
                    &fcx,
                    &Budget::unlimited(),
                    now,
                    Packet::new(ack(if win == 456 { win - i } else { win }, true)),
                );
                let packets = egress(&mut st, now);
                let sends = old == 0 && i == 0 || old != 0 && win != 0 && i == 2;
                assert_eq!(packets.len(), usize::from(sends));
                for p in packets {
                    let t = Header::parse_whole(&p).unwrap().payload(&p);
                    assert_eq!(u32::from_be_bytes(t[4..8].try_into().unwrap()), start);
                    assert_eq!(&t[((t[12] >> 4) as usize) * 4..], b"abcdefgh");
                    assert_eq!(transport_checksum(local.ip(), peer.ip(), TCP, t), 0);
                }
            }
            assert_eq!(st.get(h).send_queue(), 8);
            drop(st);
            fcx.cancel();
            Ok(())
        }))
        .unwrap();
    }
}

#[test]
fn payload_at_buffer_end_preserves_data_and_defers_fin() {
    for (local, peer) in [
        ("10.0.0.1:80", "10.0.0.2:1234"),
        ("[fd00::1]:80", "[fd00::2]:1234"),
    ] {
        let local: SocketAddr = local.parse().unwrap();
        let peer: SocketAddr = peer.parse().unwrap();
        for (offset, keep) in [(-10i32, 10usize), (0, 0), (10, 0), (-20, 20)] {
            block_on(lab(Seed::from_u64(1), |fcx| async move {
                let (_raw, side) = pair();
                let ep = endpoint_with(
                    &fcx,
                    side,
                    local.ip(),
                    Options::default().buffer(MIN_BUFFER),
                );
                let _listener = ep.listen(local.port())?;
                let now = smol_now(&fcx);
                let mut st = ep.shared.lock();
                let irs = u32::MAX - MIN_BUFFER as u32;
                let origin = irs.wrapping_add(1);
                st.ingress(
                    &fcx,
                    &Budget::unlimited(),
                    now,
                    Packet::new(segment(peer, local, irs, 0, 2).into_vec()),
                );
                let packets = egress(&mut st, now);
                let t = Header::parse_whole(&packets[0])
                    .unwrap()
                    .payload(&packets[0]);
                let start = u32::from_be_bytes(t[4..8].try_into().unwrap()).wrapping_add(1);
                st.ingress(
                    &fcx,
                    &Budget::unlimited(),
                    now,
                    Packet::new(segment(peer, local, origin, start, 16).into_vec()),
                );
                let h = st.by_tuple[&(local, peer)];
                st.sock(h).set_ack_delay(None);
                let expected = pattern(MIN_BUFFER + 49, 7);
                let incoming = |begin: usize, end: usize, fin: bool| {
                    let mut p = segment(
                        peer,
                        local,
                        origin.wrapping_add(begin as u32),
                        start,
                        16 | u8::from(fin),
                    )
                    .to_vec();
                    let tcp_at = Header::parse_whole(&p).unwrap().payload.start;
                    p.extend_from_slice(&expected[begin..end]);
                    fix_lengths(&mut p, tcp_at, peer.ip(), local.ip());
                    p
                };
                st.ingress(
                    &fcx,
                    &Budget::unlimited(),
                    now,
                    Packet::new(incoming(0, 19, false)),
                );
                egress(&mut st, now);
                let mut prefix = [0; 19];
                assert_eq!(st.sock(h).recv_slice(&mut prefix).unwrap(), 19);
                assert_eq!(prefix, expected[..19]);
                // A duplicate elicits the window opened by the read.
                st.ingress(
                    &fcx,
                    &Budget::unlimited(),
                    now,
                    Packet::new(incoming(0, 19, false)),
                );
                egress(&mut st, now);
                let edge = 19 + MIN_BUFFER;
                let begin = edge.checked_add_signed(offset as isize).unwrap();
                let p = incoming(begin, begin + 20, true);
                let mut bad = p.clone();
                let tcp_at = Header::parse_whole(&bad).unwrap().payload.start;
                bad[tcp_at + 16] ^= 1;
                st.ingress(&fcx, &Budget::unlimited(), now, Packet::new(bad));
                assert!(egress(&mut st, now).is_empty());
                assert_eq!(st.get(h).recv_queue(), 0);
                assert!(!st.get(h).has_pending_recv());
                assert!(!st.conn(h).fin);
                st.ingress(&fcx, &Budget::unlimited(), now, Packet::new(p));
                assert_eq!(st.get(h).recv_queue(), 0);
                assert_eq!(st.get(h).has_pending_recv(), keep != 0);
                assert_eq!(st.get(h).state(), TcpState::Established);
                assert!(!st.conn(h).fin);
                let packets = egress(&mut st, now);
                assert_eq!(packets.len(), 1);
                let t = Header::parse_whole(&packets[0])
                    .unwrap()
                    .payload(&packets[0]);
                assert_eq!(
                    u32::from_be_bytes(t[8..12].try_into().unwrap()),
                    origin.wrapping_add(19)
                );
                assert_eq!(transport_checksum(local.ip(), peer.ip(), TCP, t), 0);
                let gap_end = edge - keep;
                for at in (19..gap_end).step_by(1024) {
                    st.ingress(
                        &fcx,
                        &Budget::unlimited(),
                        now,
                        Packet::new(incoming(at, (at + 1024).min(gap_end), false)),
                    );
                    egress(&mut st, now);
                }
                let mut got = vec![0; MIN_BUFFER];
                assert_eq!(st.sock(h).recv_slice(&mut got).unwrap(), MIN_BUFFER);
                assert_eq!(got, expected[19..edge]);
                assert!(!st.conn(h).fin);
                egress(&mut st, now);
                // The discarded tail and FIN fit after the application reads.
                st.ingress(
                    &fcx,
                    &Budget::unlimited(),
                    now,
                    Packet::new(incoming(edge, begin + 20, true)),
                );
                let packets = egress(&mut st, now);
                assert_eq!(packets.len(), 1);
                let t = Header::parse_whole(&packets[0])
                    .unwrap()
                    .payload(&packets[0]);
                assert_eq!(
                    u32::from_be_bytes(t[8..12].try_into().unwrap()),
                    origin.wrapping_add((begin + 21) as u32)
                );
                assert_eq!(transport_checksum(local.ip(), peer.ip(), TCP, t), 0);
                let mut tail = [0; 30];
                if begin + 20 != edge {
                    let len = st.sock(h).recv_slice(&mut tail).unwrap();
                    assert_eq!(len, begin + 20 - edge);
                    assert_eq!(&tail[..len], &expected[edge..begin + 20]);
                }
                assert_eq!(
                    st.sock(h).recv_slice(&mut tail),
                    Err(stcp::RecvError::Finished)
                );
                assert!(st.conn(h).fin);
                drop(st);
                fcx.cancel();
                Ok(())
            }))
            .unwrap();
        }
    }
}

#[test]
fn scaled_syn_ack_data_crossing_buffer_end() {
    scaled_syn_ack_buffer_end(false);
}

#[test]
fn scaled_syn_ack_data_past_buffer_end() {
    scaled_syn_ack_buffer_end(true);
}

fn scaled_syn_ack_buffer_end(read_as_received: bool) {
    for (local, peer) in [
        ("10.0.0.1:80", "10.0.0.2:1234"),
        ("[fd00::1]:80", "[fd00::2]:1234"),
    ] {
        let local: SocketAddr = local.parse().unwrap();
        let peer: SocketAddr = peer.parse().unwrap();
        let result = block_on(run(fictionet::Seed::random(), move |fcx| async move {
            let (side, _raw) = pair();
            let server = endpoint_with(&fcx, side, local.ip(), Options::default());
            let mut listener = server.listen(local.port())?;
            let now = smoltcp::time::Instant::from_millis(100);
            let tcp_at = if local.is_ipv4() { 20 } else { 40 };
            // Cross sequence number zero while filling the buffer.
            let irs = u32::MAX - 131072;
            let start = {
                let mut syn = segment(peer, local, irs, 0, 0x02).into_vec();
                syn[tcp_at + 12] = 6 << 4;
                syn.extend_from_slice(&[1, 3, 3, 7]);
                fix_lengths(&mut syn, tcp_at, peer.ip(), local.ip());
                let mut st = server.shared.lock();
                st.ingress(&fcx, &Budget::unlimited(), now, Packet::new(syn));
                let packets = egress(&mut st, now);
                let t = Header::parse_whole(&packets[0])
                    .unwrap()
                    .payload(&packets[0]);
                assert_eq!(t[13], 0x12);
                let start = u32::from_be_bytes(t[4..8].try_into().unwrap()).wrapping_add(1);
                st.ingress(
                    &fcx,
                    &Budget::unlimited(),
                    now,
                    Packet::new(segment(peer, local, irs.wrapping_add(1), start, 0x10).into_vec()),
                );
                st.housekeeping();
                egress(&mut st, now);
                start
            };
            let mut conn = listener.accept(&fcx).await?;
            let capacity = {
                let st = server.shared.lock();
                st.get(st.socket_of(conn.id)).recv_capacity()
            };
            assert_eq!(capacity, 256 * 1024);
            // Vary the pattern across buffer laps so overwritten bytes differ.
            let expected: Vec<u8> = (0..(capacity + 4096).div_ceil(997))
                .flat_map(|i| pattern(997, i as u8))
                .collect();
            let incoming = |begin: usize, end: usize| {
                let seq = irs.wrapping_add(1).wrapping_add(begin as u32);
                let mut p = segment(peer, local, seq, start, 0x10).into_vec();
                p.extend_from_slice(&expected[begin..end]);
                fix_lengths(&mut p, tcp_at, peer.ip(), local.ip());
                let mut st = server.shared.lock();
                st.ingress(&fcx, &Budget::unlimited(), now, Packet::new(p));
                egress(&mut st, now);
            };
            let ahead = if read_as_received {
                capacity + 37
            } else {
                capacity - 37
            };
            incoming(ahead, ahead + 100);
            let mut got = vec![0; expected.len()];
            let mut read = 0;
            let first_end = if read_as_received {
                expected.len()
            } else {
                ahead
            };
            for begin in (0..first_end).step_by(1024) {
                let end = (begin + 1024).min(first_end);
                incoming(begin, end);
                if read_as_received {
                    while read < end {
                        let n = fcx.until_cancelled(conn.read(&mut got[read..end])).await?;
                        assert!(n > 0);
                        read += n;
                    }
                    assert_eq!(
                        got[..end],
                        expected[..end],
                        "stream differs at offset {begin}"
                    );
                }
            }
            if !read_as_received {
                while read < capacity {
                    let n = fcx
                        .until_cancelled(conn.read(&mut got[read..capacity]))
                        .await?;
                    assert!(n > 0);
                    read += n;
                }
                assert_eq!(got[..capacity], expected[..capacity]);
                // Resend the trimmed tail once application reads make room.
                egress(&mut server.shared.lock(), now);
                incoming(capacity, expected.len());
                while read < expected.len() {
                    let n = fcx.until_cancelled(conn.read(&mut got[read..])).await?;
                    assert!(n > 0);
                    read += n;
                }
            }
            assert_eq!(got, expected);
            Err::<(), fictionet::Error>(fictionet::Error::msg("done"))
        }));
        assert_eq!(result.unwrap_err().to_string(), "done");
    }
}

fn window_reopens(drop_handle: bool, data: &'static [u8]) {
    let result = block_on(run(fictionet::Seed::random(), move |fcx| async move {
        let (side, _raw) = pair();
        let local: SocketAddr = "10.0.0.1:80".parse().unwrap();
        let peer: SocketAddr = "10.0.0.2:1234".parse().unwrap();
        let server = endpoint(&fcx, side, local.ip());
        let mut listener = server.listen(local.port())?;
        let now = smoltcp::time::Instant::from_millis(100);
        let incoming = |seq, ack, flags, win: u16| {
            let mut p = segment(peer, local, seq, ack, flags).into_vec();
            p[34..36].copy_from_slice(&win.to_be_bytes());
            fix_lengths(&mut p, 20, peer.ip(), local.ip());
            p
        };
        let start = {
            let mut st = server.shared.lock();
            st.ingress(
                &fcx,
                &Budget::unlimited(),
                now,
                Packet::new(incoming(7, 0, 0x02, 8)),
            );
            let packets = egress(&mut st, now);
            let t = Header::parse_whole(&packets[0])
                .unwrap()
                .payload(&packets[0]);
            assert_eq!(t[13], 0x12);
            let start = u32::from_be_bytes(t[4..8].try_into().unwrap()).wrapping_add(1);
            // The peer closes its send half before reading the reply.
            st.ingress(
                &fcx,
                &Budget::unlimited(),
                now,
                Packet::new(incoming(8, start, 0x11, 8)),
            );
            st.housekeeping();
            egress(&mut st, now);
            start
        };
        let mut conn = listener.accept(&fcx).await?;
        let h = server.shared.lock().socket_of(conn.id);
        fcx.until_cancelled(conn.write_all(data)).await?;
        if drop_handle {
            drop(conn);
        } else {
            fcx.until_cancelled(conn.shutdown()).await?;
            assert_eq!(
                fcx.until_cancelled(conn.write_all(b"late")).await,
                Err(ConnError::Closed)
            );
        }
        let mut st = server.shared.lock();
        let sent = egress(&mut st, now);
        assert!(sent.iter().any(|p| {
            let t = Header::parse_whole(p).unwrap().payload(p);
            t[((t[12] >> 4) as usize) * 4..] == data[..8]
        }));
        // Only the first four bytes arrived. The other four were sent
        // on a stale window and refused after the window closed.
        st.ingress(
            &fcx,
            &Budget::unlimited(),
            now,
            Packet::new(incoming(9, start.wrapping_add(4), 0x10, 0)),
        );
        assert_eq!(st.get(h).send_queue(), data.len() - 4);
        egress(&mut st, now);
        st.ingress(
            &fcx,
            &Budget::unlimited(),
            now,
            Packet::new(incoming(9, start.wrapping_add(4), 0x10, 32768)),
        );
        let sent = egress(&mut st, now);
        drop(st);
        assert!(
            sent.iter().any(|p| {
                let t = Header::parse_whole(p).unwrap().payload(p);
                u32::from_be_bytes(t[4..8].try_into().unwrap()) == start.wrapping_add(4)
                    && t[((t[12] >> 4) as usize) * 4..].starts_with(b"efgh")
            }),
            "the refused bytes must be retransmitted when the window opens"
        );
        // The FIN follows the data's ACK, so a hole cannot hide it.
        assert!(
            sent.iter()
                .all(|p| Header::parse_whole(p).unwrap().payload(p)[13] & 1 == 0)
        );
        let end = start.wrapping_add(data.len() as u32);
        let mut st = server.shared.lock();
        st.ingress(
            &fcx,
            &Budget::unlimited(),
            now,
            Packet::new(incoming(9, end, 0x10, 32768)),
        );
        let sent = egress(&mut st, now);
        assert!(
            sent.iter().any(|p| {
                let t = Header::parse_whole(p).unwrap().payload(p);
                t[13] & 1 != 0 && u32::from_be_bytes(t[4..8].try_into().unwrap()) == end
            }),
            "all data was acknowledged, so the FIN must follow"
        );
        st.ingress(
            &fcx,
            &Budget::unlimited(),
            now,
            Packet::new(incoming(9, end.wrapping_add(1), 0x10, 32768)),
        );
        assert_eq!(st.get(h).state(), TcpState::Closed);
        drop(st);
        Err::<(), fictionet::Error>(fictionet::Error::msg("done"))
    }));
    assert_eq!(result.unwrap_err().to_string(), "done");
}

/// A listening port holds at most its backlog of connections not
/// accepted yet. Further SYNs get SYN cookies, until the connections
/// waiting for accept alone fill the backlog: then SYNs, and ACKs that
/// return cookies, are dropped until accept takes one.
#[test]
fn syns_past_the_backlog_get_cookies_until_accept_falls_behind() {
    assert_eq!(Options::default().backlog, 4096);
    assert_eq!(
        (
            Options::default().backlog(0).backlog,
            Options::default().backlog(1 << 20).backlog
        ),
        (1, MAX_BACKLOG)
    );
    block_on(lab(Seed::from_u64(1), |fcx| async move {
        let (mut raw, side) = pair();
        let server = endpoint_with(
            &fcx,
            side,
            "10.0.0.1".parse().unwrap(),
            cookie_options().backlog(4),
        );
        let mut listener = server.listen(80)?;
        let to: SocketAddr = "10.0.0.1:80".parse().unwrap();
        let from = |port| SocketAddr::new("10.0.0.2".parse().unwrap(), port);
        for port in 1000..1010u16 {
            raw.send(segment(from(port), to, 7, 0, 0x02));
        }
        let mut iss = BTreeMap::new();
        while iss.len() < 10 {
            let p = fcx.recv(&mut raw).await?;
            let t = Header::parse_whole(&p[..])
                .unwrap()
                .payload(&p[..])
                .to_vec();
            assert_eq!(t[13], 0x12, "a SYN-ACK");
            let port = u16::from_be_bytes([t[2], t[3]]);
            iss.insert(port, u32::from_be_bytes([t[4], t[5], t[6], t[7]]));
        }
        for (&port, &iss) in &iss {
            raw.send(segment(from(port), to, 8, iss.wrapping_add(1), 0x10));
        }
        /// Whether a second passes with nothing from the endpoint.
        async fn quiet(fcx: &Cx, raw: &mut crate::End) -> bool {
            let deadline = fcx.now() + Duration::from_secs(1);
            fcx.race(Some(deadline), fcx.recv(raw)).await.is_err()
        }
        assert!(
            quiet(&fcx, &mut raw).await,
            "cookie ACKs past a full queue are dropped"
        );
        assert_eq!(server.shared.lock().listeners[&80].ready.len(), 4);
        raw.send(segment(from(2000), to, 7, 0, 0x02));
        assert!(
            quiet(&fcx, &mut raw).await,
            "a SYN to a full queue is dropped"
        );

        let first = listener.accept(&fcx).await?;
        assert_eq!(first.peer_addr().port(), 1000);
        raw.send(segment(from(1009), to, 8, iss[&1009].wrapping_add(1), 0x10));
        let mut ports = Vec::new();
        for _ in 0..4 {
            ports.push(listener.accept(&fcx).await?.peer_addr().port());
        }
        assert_eq!(ports, [1001, 1002, 1003, 1009]);
        fcx.cancel();
        Ok(())
    }))
    .unwrap();
}

#[test]
fn spoofed_syns_cannot_block_a_real_peer_cookie_handshake() {
    block_on(lab(Seed::from_u64(1), |fcx| async move {
        let (_raw, side) = pair();
        let local: SocketAddr = "10.0.0.1:80".parse()?;
        let peer = |port| SocketAddr::new("10.0.0.2".parse().unwrap(), port);
        let server = endpoint_with(&fcx, side, local.ip(), cookie_options());
        let mut listener = server.listen(local.port())?;
        let now = smol_now(&fcx);
        {
            let mut st = server.shared.lock();
            for port in 1000..1000 + BACKLOG_PER_PEER as u16 {
                st.ingress(
                    &fcx,
                    &Budget::unlimited(),
                    now,
                    Packet::new(segment(peer(port), local, 7, 0, 0x02).into_vec()),
                );
                egress(&mut st, now);
            }
            st.ingress(
                &fcx,
                &Budget::unlimited(),
                now,
                Packet::new(segment(peer(9000), local, 0, 0, 0x02).into_vec()),
            );
            let packets = egress(&mut st, now);
            assert_eq!(packets.len(), 1);
            let t = Header::parse_whole(&packets[0])
                .unwrap()
                .payload(&packets[0]);
            assert_eq!(t[13], 0x12);
            let iss = u32::from_be_bytes(t[4..8].try_into().unwrap());
            assert_eq!(st.listeners[&80].embryonic.len(), BACKLOG_PER_PEER);
            st.ingress(
                &fcx,
                &Budget::unlimited(),
                now,
                Packet::new(segment(peer(9000), local, 1, iss.wrapping_add(1), 0x10).into_vec()),
            );
            assert_eq!(st.listeners[&80].ready.len(), 1);
        }
        let accepted = listener.accept(&fcx).await?;
        let handshake = accepted.handshake().unwrap();
        assert_eq!(handshake.origin, HandshakeOrigin::Cookie);
        assert_eq!(handshake.irs, 0);
        assert!(handshake.syn.is_none());
        fcx.cancel();
        Ok(())
    }))
    .unwrap();
}

/// The connections waiting for accept never outnumber the backlog, whether
/// a handshake was kept or answered with a cookie. Two kept handshakes
/// and one cookie fill a backlog of two the moment the cookie's ACK and
/// one kept ACK arrive; the other kept ACK waits, and completes once
/// accept has taken one.
#[test]
fn kept_handshakes_complete_only_while_the_backlog_has_room() {
    block_on(lab(Seed::from_u64(1), |fcx| async move {
        let (_raw, side) = pair();
        let local: SocketAddr = "10.0.0.1:80".parse()?;
        let peer = |port| SocketAddr::new("10.0.0.2".parse().unwrap(), port);
        let server = endpoint_with(&fcx, side, local.ip(), cookie_options().backlog(2));
        let mut listener = server.listen(local.port())?;
        let now = smol_now(&fcx);
        let syn_ack_iss = |packets: Vec<Vec<u8>>| {
            assert_eq!(packets.len(), 1);
            let t = Header::parse_whole(&packets[0])
                .unwrap()
                .payload(&packets[0]);
            assert_eq!(t[13], 0x12, "a SYN-ACK");
            u32::from_be_bytes(t[4..8].try_into().unwrap())
        };
        let ack =
            |port, iss: u32| segment(peer(port), local, 1, iss.wrapping_add(1), 0x10).into_vec();
        let mut iss = BTreeMap::new();
        {
            let mut st = server.shared.lock();
            for port in [1000, 1001, 1002] {
                st.ingress(
                    &fcx,
                    &Budget::unlimited(),
                    now,
                    Packet::new(segment(peer(port), local, 0, 0, 0x02).into_vec()),
                );
                iss.insert(port, syn_ack_iss(egress(&mut st, now)));
            }
            assert_eq!(
                st.listeners[&80].embryonic.len(),
                2,
                "the third SYN got a cookie"
            );
            // The cookie's ACK and one kept ACK fill the backlog.
            st.ingress(
                &fcx,
                &Budget::unlimited(),
                now,
                Packet::new(ack(1002, iss[&1002])),
            );
            st.ingress(
                &fcx,
                &Budget::unlimited(),
                now,
                Packet::new(ack(1000, iss[&1000])),
            );
            assert_eq!(st.listeners[&80].ready.len(), 2);
            // The other kept ACK finds no room: its handshake stays open.
            st.ingress(
                &fcx,
                &Budget::unlimited(),
                now,
                Packet::new(ack(1001, iss[&1001])),
            );
            let l = &st.listeners[&80];
            assert!(
                l.ready.len() <= l.backlog,
                "{} connections wait for accept with a backlog of {}",
                l.ready.len(),
                l.backlog
            );
            assert_eq!(l.embryonic.len(), 1, "the handshake is still open");
            let h = st.by_tuple[&(local, peer(1001))];
            assert_eq!(st.get(h).state(), TcpState::SynReceived);
        }
        let first = listener.accept(&fcx).await?;
        assert_eq!(first.peer_addr().port(), 1002);
        {
            // The peer answers the SYN-ACK sent again.
            let mut st = server.shared.lock();
            st.ingress(
                &fcx,
                &Budget::unlimited(),
                now,
                Packet::new(ack(1001, iss[&1001])),
            );
            assert_eq!(st.listeners[&80].ready.len(), 2);
            assert!(st.listeners[&80].embryonic.is_empty());
        }
        let mut ports = Vec::new();
        for _ in 0..2 {
            ports.push(listener.accept(&fcx).await?.peer_addr().port());
        }
        assert_eq!(ports, [1000, 1001]);
        fcx.cancel();
        Ok(())
    }))
    .unwrap();
}

/// A burst of handshakes that the peer resets in SYN-RECEIVED leaves
/// at most one spare listening socket, not one per SYN.
#[test]
fn a_burst_of_reset_handshakes_leaves_no_pool_of_sockets() {
    let result = block_on(run(fictionet::Seed::random(), |fcx| async move {
        let (mut raw, side) = pair();
        let server = endpoint(&fcx, side, "10.0.0.1".parse().unwrap());
        let _listener = server.listen(80)?;
        let to: SocketAddr = "10.0.0.1:80".parse().unwrap();
        for port in 1000..1250u16 {
            raw.send(segment(
                SocketAddr::new("10.0.0.2".parse().unwrap(), port),
                to,
                7,
                0,
                0x02,
            ));
        }
        let mut acks = 0;
        while acks < 250 {
            let p = fcx.recv(&mut raw).await?;
            let ip = Header::parse_whole(&p[..]).unwrap();
            let t = ip.payload(&p[..]);
            assert_eq!(t[13], 0x12, "a SYN-ACK");
            let port = u16::from_be_bytes([t[2], t[3]]);
            let isn = u32::from_be_bytes([t[4], t[5], t[6], t[7]]);
            let from = SocketAddr::new("10.0.0.2".parse().unwrap(), port);
            raw.send(segment(from, to, 8, isn.wrapping_add(1), 0x04));
            acks += 1;
        }
        fcx.sleep(Duration::from_millis(100)).await?;
        let st = server.shared.lock();
        let l = &st.listeners[&80];
        assert!(l.embryonic.is_empty() && l.ready.is_empty());
        assert!(
            l.idle.len() <= 1,
            "{} spare listening sockets",
            l.idle.len()
        );
        assert!(st.sockets.set.iter().count() <= 1);
        drop(st);
        Err::<(), fictionet::Error>(fictionet::Error::msg("done"))
    }));
    assert_eq!(result.unwrap_err().to_string(), "done");
}

/// SYNs from many addresses that never answer the SYN-ACK, as spoofed
/// ones do, are forgotten once the handshake times out: no connection,
/// socket or per-peer count is left behind for any of them.
#[test]
fn unanswered_syns_from_many_addresses_leave_nothing_behind() {
    block_on(lab(Seed::from_u64(1), |fcx| async move {
        let (mut raw, side) = pair();
        let server = endpoint(&fcx, side, "10.0.0.1".parse().unwrap());
        let _listener = server.listen(80)?;
        let to: SocketAddr = "10.0.0.1:80".parse().unwrap();
        let sources = 1000u32;
        for n in 0..sources {
            let from = std::net::Ipv4Addr::from(0x0b00_0000 + n);
            raw.send(segment(SocketAddr::new(from.into(), 4000), to, 7, 0, 0x02));
        }
        let mut syn_acks = 0;
        while syn_acks < sources {
            let p = fcx.recv(&mut raw).await?;
            let t = Header::parse_whole(&p[..])
                .unwrap()
                .payload(&p[..])
                .to_vec();
            assert_eq!(t[13], 0x12, "a SYN-ACK");
            syn_acks += 1;
        }
        {
            let st = server.shared.lock();
            let l = &st.listeners[&80];
            assert_eq!(l.embryonic.len(), sources as usize);
            assert_eq!(l.per_peer.len(), sources as usize);
        }
        // The SYN-ACKs are sent again, unanswered, until the timeout.
        fcx.spawn(move |fcx| async move {
            while fcx.recv(&mut raw).await.is_ok() {}
            Ok(())
        });
        fcx.sleep(TIMEOUT + Duration::from_secs(5)).await?;
        let st = server.shared.lock();
        let l = &st.listeners[&80];
        assert!(l.embryonic.is_empty() && l.ready.is_empty());
        assert!(l.per_peer.is_empty(), "{} peers kept", l.per_peer.len());
        assert!(
            st.sockets.conns().next().is_none(),
            "{} connections kept",
            st.sockets.conns().count()
        );
        assert!(st.by_tuple.is_empty());
        assert!(st.sockets.len() <= 1, "{} sockets kept", st.sockets.len());
        drop(st);
        fcx.cancel();
        Ok(())
    }))
    .unwrap();
}

/// Handshakes wait in the order their SYNs came, and each is dropped
/// [`Settings::handshake_timeout`] after its own SYN; the next one due is the
/// endpoint's next timer. Housekeeping looks only at those a segment
/// reached: one completed among many waiting is accepted, and nothing
/// is left for it to look at once the turn is over.
#[test]
fn handshakes_wait_and_expire_in_the_order_they_came() {
    block_on(lab(Seed::from_u64(1), |fcx| async move {
        let (mut raw, side) = pair();
        let server = endpoint(&fcx, side, "10.0.0.1".parse().unwrap());
        let mut listener = server.listen(80)?;
        let to: SocketAddr = "10.0.0.1:80".parse().unwrap();
        let from = |n: u32| SocketAddr::new(std::net::Ipv4Addr::from(0x0b00_0000 + n).into(), 4000);
        let start = fcx.now();
        // Two batches of SYNs, ten seconds apart, each answered.
        let mut isn = HashMap::new();
        for batch in 0..2u32 {
            for n in 0..100 {
                raw.send(segment(from(batch * 100 + n), to, 7, 0, 0x02));
            }
            while isn.len() < (batch as usize + 1) * 100 {
                let p = fcx.recv(&mut raw).await?;
                let ip = Header::parse_whole(&p[..]).unwrap();
                let t = ip.payload(&p[..]);
                if t[13] == 0x12 {
                    isn.insert(ip.dst, u32::from_be_bytes([t[4], t[5], t[6], t[7]]));
                }
            }
            if batch == 0 {
                fcx.sleep(Duration::from_secs(10)).await?;
            }
        }
        let due = |st: &TcpLayer| {
            let l = &st.listeners[&80];
            let first = l.embryonic.first().unwrap();
            (l.embryonic.len(), first.0, st.touched.len())
        };
        {
            let st = server.shared.lock();
            let (waiting, next, touched) = due(&st);
            assert_eq!(waiting, 200);
            assert_eq!(touched, 0, "nothing left to look at");
            assert_eq!(st.next_expiry(), Some(next));
        }
        // One of the second batch completes, among 199 waiting.
        let late = from(150);
        raw.send(segment(late, to, 8, isn[&late.ip()].wrapping_add(1), 0x10));
        let conn = listener.accept(&fcx).await?;
        assert_eq!(conn.peer_addr(), late);
        fcx.spawn(move |fcx| async move {
            while fcx.recv(&mut raw).await.is_ok() {}
            Ok(())
        });
        // Each batch expires at the configured handshake deadline, the second
        // ten seconds later.
        fcx.sleep_until(start + Settings::default().handshake_timeout + Duration::from_secs(5))
            .await?;
        {
            let st = server.shared.lock();
            let (waiting, _, touched) = due(&st);
            assert_eq!(waiting, 99);
            assert_eq!(touched, 0);
        }
        fcx.sleep_until(start + Settings::default().handshake_timeout + Duration::from_secs(15))
            .await?;
        let st = server.shared.lock();
        assert!(st.listeners[&80].embryonic.is_empty());
        assert_eq!(st.next_expiry(), None);
        drop(st);
        drop(conn);
        fcx.cancel();
        Ok(())
    }))
    .unwrap();
}

/// A SYN from an address that cannot be one host's (unspecified,
/// multicast or the limited broadcast) gets nothing back, whether the
/// listener would refuse it or the backlog is full and it would get a
/// SYN cookie.
#[test]
fn syns_from_no_host_s_address_get_nothing() {
    block_on(lab(Seed::from_u64(1), |fcx| async move {
        let (mut raw, side) = pair();
        let server = endpoint_with(
            &fcx,
            side,
            "10.0.0.1".parse().unwrap(),
            Options::default().backlog(1),
        );
        let mut refusing = server.listen(80)?;
        refusing.answer(Box::new(|_: &Syn<'_>| SynAnswer::Refuse(Vec::new())));
        let _cookies = server.listen(81)?;
        let martians = ["0.0.0.0", "224.0.0.1", "239.1.2.3", "255.255.255.255"];
        // The backlog of port 81 is full.
        raw.send(segment(
            "10.0.0.9:4000".parse().unwrap(),
            "10.0.0.1:81".parse().unwrap(),
            7,
            0,
            0x02,
        ));
        let p = fcx.recv(&mut raw).await?;
        assert_eq!(
            Header::parse_whole(&p[..]).unwrap().payload(&p[..])[13],
            0x12
        );
        for port in [80, 81] {
            let to = SocketAddr::new("10.0.0.1".parse().unwrap(), port);
            for (n, src) in martians.iter().enumerate() {
                let from = SocketAddr::new(src.parse().unwrap(), 4000 + n as u16);
                raw.send(segment(from, to, 7, 0, 0x02));
            }
        }
        // Shorter than the second before the first SYN-ACK is sent again.
        let quiet = fcx
            .race(
                Some(fcx.now() + Duration::from_millis(500)),
                fcx.recv(&mut raw),
            )
            .await;
        assert!(quiet.is_err(), "an answer: {quiet:?}");
        // A host's address gets the RST and the SYN cookie.
        for port in [80, 81] {
            let to = SocketAddr::new("10.0.0.1".parse().unwrap(), port);
            raw.send(segment("10.0.0.8:4000".parse().unwrap(), to, 7, 0, 0x02));
            let p = fcx.recv(&mut raw).await?;
            let flags = Header::parse_whole(&p[..]).unwrap().payload(&p[..])[13];
            assert_eq!(flags, if port == 80 { 0x14 } else { 0x12 });
        }
        fcx.cancel();
        Ok(())
    }))
    .unwrap();
}

/// After many connections come and go, a second crowd as large takes the
/// slots the first one left: neither endpoint's slab grows past the
/// first crowd, a connection that stayed open keeps its id throughout,
/// and it keeps working.
#[test]
fn a_second_crowd_reuses_the_slots_of_the_first() {
    let result = block_on(lab(Seed::from_u64(1), |fcx| async move {
        let (a, b) = pair();
        // Exercise reclamation with a short configured segment lifetime.
        let settings = Settings {
            socket: SocketSettings {
                time_wait: smoltcp::time::Duration::from_secs(10),
                ..SocketSettings::default()
            },
            ..Settings::default()
        };
        let options = Options::default().settings(settings);
        let server = endpoint_with(&fcx, a, "10.0.0.1".parse().unwrap(), options);
        let client = endpoint_with(&fcx, b, "10.0.0.2".parse().unwrap(), options);
        let mut listener = server.listen(80)?;
        let mut keep_c = client.connect(&fcx, "10.0.0.1:80".parse().unwrap()).await?;
        let mut keep_s = listener.accept(&fcx).await?;
        let kept = [
            (&server, server.shared.lock().socket_of(keep_s.id)),
            (&client, client.shared.lock().socket_of(keep_c.id)),
        ];
        let mut peak = Vec::new();
        for round in 0..2 {
            let mut crowd = Vec::new();
            for _ in 0..400 {
                let c = client.connect(&fcx, "10.0.0.1:80".parse().unwrap()).await?;
                let s = listener.accept(&fcx).await?;
                crowd.push((c, s));
            }
            for (i, e) in [&server, &client].into_iter().enumerate() {
                let st = e.shared.lock();
                assert!(st.sockets.len() >= 401);
                if round == 0 {
                    peak.push(st.sockets.slots.len());
                } else {
                    assert!(
                        st.sockets.slots.len() <= peak[i],
                        "{} slots after the second crowd, {} after the first",
                        st.sockets.slots.len(),
                        peak[i]
                    );
                }
            }
            drop(crowd);
            let deadline = fcx.now() + Duration::from_secs(11);
            while ![&server, &client]
                .iter()
                .all(|e| e.shared.lock().sockets.len() <= 3)
            {
                assert!(
                    fcx.now() < deadline,
                    "closed connections kept their sockets"
                );
                fcx.sleep(Duration::from_millis(5)).await?;
            }
            for (e, id) in kept {
                let st = e.shared.lock();
                assert!(st.sockets.contains(id), "the kept connection keeps its id");
                assert_eq!(st.sockets.set.iter().count(), st.sockets.len());
            }
        }
        let size = rounds(1 << 20);
        let data = pattern(size, 9);
        let writer = {
            let data = data.clone();
            fcx.spawn(move |fcx| async move {
                fcx.until_cancelled(keep_s.write_all(&data)).await?;
                Ok(())
            })
        };
        let mut got = vec![0u8; size];
        let mut at = 0;
        while at < got.len() {
            at += fcx.until_cancelled(keep_c.read(&mut got[at..])).await?;
        }
        writer.join(&fcx).await?;
        assert!(got == data, "the connection that stayed open still works");
        Err::<(), fictionet::Error>(fictionet::Error::msg("done"))
    }));
    assert_eq!(result.unwrap_err().to_string(), "done");
}

/// Dropping a connection applies the configured orphan timeout.
#[test]
fn a_dropped_connection_uses_the_orphan_timeout() {
    let result = block_on(run(fictionet::Seed::random(), |fcx| async move {
        let (a, b) = pair();
        let server = endpoint(&fcx, a, "10.0.0.1".parse().unwrap());
        let client = endpoint(&fcx, b, "10.0.0.2".parse().unwrap());
        let mut listener = server.listen(80)?;
        let _c = client.connect(&fcx, "10.0.0.1:80".parse().unwrap()).await?;
        let s = listener.accept(&fcx).await?;
        let h = server.shared.lock().socket_of(s.id);
        assert_eq!(server.shared.lock().get(h).timeout(), Some(TIMEOUT.into()));
        drop(s);
        fcx.sleep(Duration::from_millis(50)).await?;
        let st = server.shared.lock();
        assert_eq!(
            st.get(h).state(),
            TcpState::FinWait2,
            "the client never closes its side"
        );
        assert_eq!(st.get(h).timeout(), Some(st.settings.orphan_timeout.into()));
        drop(st);
        Err::<(), fictionet::Error>(fictionet::Error::msg("done"))
    }));
    assert_eq!(result.unwrap_err().to_string(), "done");
}

/// A dropped connection whose peer acknowledged its FIN expires at the
/// configured deadline even if the peer keeps sending ACKs.
#[test]
fn an_orphan_in_fin_wait_2_expires_despite_peer_acks() {
    let result = block_on(lab(Seed::from_u64(1), |fcx| async move {
        let (mut raw, side) = pair();
        let server = endpoint(&fcx, side, "10.0.0.1".parse().unwrap());
        let mut listener = server.listen(80)?;
        let to: SocketAddr = "10.0.0.1:80".parse().unwrap();
        let peer: SocketAddr = "10.0.0.2:3000".parse().unwrap();
        raw.send(segment(peer, to, 7, 0, 0x02));
        let isn = syn_ack_isn(&mut raw, &fcx, 3000).await;
        raw.send(segment(peer, to, 8, isn.wrapping_add(1), 0x10));
        let conn = listener.accept(&fcx).await?;
        drop(conn);
        loop {
            let p = fcx.recv(&mut raw).await?;
            let t = Header::parse_whole(&p[..])
                .unwrap()
                .payload(&p[..])
                .to_vec();
            if t[13] & 0x01 != 0 {
                break;
            }
        }
        let acked = isn.wrapping_add(2);
        raw.send(segment(peer, to, 8, acked, 0x10));
        fcx.sleep(Duration::from_millis(10)).await?;
        let open = |server: &Endpoint| {
            let st = server.shared.lock();
            st.sockets.conns().any(|(_, c)| c.remote == peer)
        };
        assert!(open(&server), "FIN-WAIT-2 for now");
        // A bare ACK every 50 seconds, for two and a half minutes.
        for _ in 0..3 {
            fcx.sleep(Duration::from_secs(50)).await?;
            raw.send(segment(peer, to, 8, acked, 0x10));
        }
        fcx.sleep(Duration::from_millis(10)).await?;
        assert!(!open(&server), "forgotten at the orphan deadline");
        // Data now gets a RST: there is no connection.
        raw.send(data_segment(peer, to, 8, acked, 0x18, b"x"));
        let p = fcx.recv(&mut raw).await?;
        let t = Header::parse_whole(&p[..])
            .unwrap()
            .payload(&p[..])
            .to_vec();
        assert_eq!(t[13] & 0x04, 0x04, "a RST");
        Err::<(), fictionet::Error>(fictionet::Error::msg("done"))
    }));
    assert_eq!(result.unwrap_err().to_string(), "done");
}

/// The SYN-ACK a peer gets for one connection does not depend on what
/// other connections were opened before it, so the numbers a peer sees
/// on its own connections tell it nothing about another's. It depends
/// on the endpoints, the clock and the endpoint's secret.
#[test]
fn initial_sequence_numbers_tell_nothing_of_other_connections() {
    let to: SocketAddr = "10.0.0.1:80".parse().unwrap();
    let isn_of = |seed: u64, before: u16, at_secs: u64, peer: SocketAddr| {
        let seen = Arc::new(Mutex::new(None));
        let out = seen.clone();
        let result = block_on(lab(Seed::from_u64(seed), move |fcx| async move {
            let (mut raw, side) = pair();
            let server = endpoint(&fcx, side, to.ip());
            let _listener = server.listen(80)?;
            for port in 0..before {
                let other = SocketAddr::new(peer.ip(), 40_000 + port);
                raw.send(segment(other, to, 7, 0, 0x02));
                syn_ack_isn(&mut raw, &fcx, other.port()).await;
            }
            fcx.sleep_until(Instant::from_since_start(Duration::from_secs(at_secs)))
                .await?;
            raw.send(segment(peer, to, 7, 0, 0x02));
            *seen.lock() = Some(syn_ack_isn(&mut raw, &fcx, peer.port()).await);
            Err::<(), fictionet::Error>(fictionet::Error::msg("done"))
        }));
        assert_eq!(result.unwrap_err().to_string(), "done");
        out.lock().expect("a SYN-ACK")
    };
    let peer: SocketAddr = "10.0.0.2:3000".parse().unwrap();
    let alone = isn_of(1, 0, 5, peer);
    assert_eq!(isn_of(1, 3, 5, peer), alone, "others' SYNs change nothing");
    // The clock adds one every 4 microseconds.
    assert_eq!(isn_of(1, 0, 6, peer), alone.wrapping_add(250_000));
    // Another address, port or secret gets an unrelated number.
    let other = "10.0.0.3:3000".parse().unwrap();
    assert_ne!(isn_of(1, 0, 5, other), alone);
    assert_ne!(isn_of(1, 0, 5, "10.0.0.2:3001".parse().unwrap()), alone);
    assert_ne!(isn_of(2, 0, 5, peer), alone);
}

#[test]
fn options_set_the_buffers_of_every_connection() {
    assert_eq!(Options::default().buffer(1).buffer, MIN_BUFFER);
    assert_eq!(Options::default().buffer(usize::MAX).buffer, MAX_BUFFER);
    for size in [MIN_BUFFER, 1 << 20] {
        let result = block_on(run(fictionet::Seed::random(), move |fcx| async move {
            let (a, b) = pair();
            let options = Options::default().buffer(size);
            let server = endpoint_with(&fcx, a, "10.0.0.1".parse().unwrap(), options);
            let client = endpoint_with(&fcx, b, "10.0.0.2".parse().unwrap(), options);
            let mut listener = server.listen(80)?;
            let mut c = client.connect(&fcx, "10.0.0.1:80".parse().unwrap()).await?;
            let mut s = listener.accept(&fcx).await?;
            for (ep, id) in [(&server, s.id), (&client, c.id)] {
                let st = ep.shared.lock();
                let h = st.socket_of(id);
                assert_eq!(st.get(h).recv_capacity(), size);
                assert_eq!(st.get(h).send_capacity(), size);
            }
            // 3 MiB arrive unchanged, through buffers smaller and larger
            // than the default.
            let data = pattern(3 << 20, 7);
            let sent = data.clone();
            let writer =
                fcx.spawn(
                    move |fcx| async move { Ok(fcx.until_cancelled(s.write_all(&sent)).await?) },
                );
            let mut got = vec![0u8; data.len()];
            let mut at = 0;
            while at < got.len() {
                at += fcx.until_cancelled(c.read(&mut got[at..])).await?;
            }
            assert!(
                got == data,
                "the data came through unchanged with {size}-byte buffers"
            );
            writer.join(&fcx).await?;
            Err::<(), fictionet::Error>(fictionet::Error::msg("done"))
        }));
        assert_eq!(result.unwrap_err().to_string(), "done");
    }
}

/// What a relay between a client and a server saw of the client's TCP
/// segments that carry data, and what the server read.
struct Relayed {
    /// Data segments that arrived marked verified by the client's stack.
    verified: usize,
    /// Data segments that arrived with no mark.
    unmarked: usize,
    /// Data segments the server's stack got still marked, after the edit.
    passed_on_verified: usize,
    /// What the server read.
    read: Vec<u8>,
}

/// Sends `data` from a client to a server through a relay that applies
/// `edit` to the first client segment carrying data, and counts the marks.
fn relayed(data: Vec<u8>, edit: fn(&mut Packet, &Budget)) -> Relayed {
    let counts = Arc::new(Mutex::new((0, 0, 0)));
    let seen = counts.clone();
    let slot = Arc::new(Mutex::new(Vec::new()));
    let read = slot.clone();
    let result = block_on(lab(Seed::from_u64(3), move |fcx| async move {
        let (a, to_server) = pair();
        let (to_client, b) = pair();
        let server = endpoint(&fcx, a, "10.0.0.1".parse().unwrap());
        let client = endpoint(&fcx, b, "10.0.0.2".parse().unwrap());
        let budget = Budget::unlimited();
        let relay = fcx.spawn(move |fcx| async move {
            let mut edited = false;
            // Port 0 is the client's link, port 1 the server's.
            let mut ports = Ports::new(vec![to_client, to_server]);
            loop {
                let Ok(event) = ports.next(&fcx, None, |_| Poll::Pending).await else {
                    return Ok(());
                };
                match event {
                    Event::Packet(0, mut packet) => {
                        let data = Header::parse_whole(&packet).is_some_and(|ip| {
                            let t = ip.payload(&packet);
                            ip.protocol == TCP && t.len() > usize::from(t[12] >> 4) * 4
                        });
                        if data {
                            let mut seen = seen.lock();
                            if packet.checksums().transport {
                                seen.0 += 1;
                            } else {
                                seen.1 += 1;
                            }
                            if !edited {
                                edit(&mut packet, &budget);
                                edited = true;
                            }
                            seen.2 += usize::from(packet.checksums().transport);
                        }
                        ports.send(1, packet);
                    }
                    Event::Packet(_, packet) => ports.send(0, packet),
                    Event::Closed(_) | Event::Extra => return Ok(()),
                    Event::Timer => {}
                }
            }
        });
        let mut listener = server.listen(80)?;
        let mut c = client.connect(&fcx, "10.0.0.1:80".parse().unwrap()).await?;
        let mut s = listener.accept(&fcx).await?;
        fcx.until_cancelled(c.write_all(&data)).await?;
        let mut got = vec![0u8; data.len()];
        let mut at = 0;
        while at < got.len() {
            at += fcx.until_cancelled(s.read(&mut got[at..])).await?;
        }
        *read.lock() = got;
        drop((c, s, relay));
        // Err ends the run, and with it the endpoints' drivers.
        Err::<(), fictionet::Error>(fictionet::Error::msg("done"))
    }));
    assert_eq!(result.unwrap_err().to_string(), "done");
    let (verified, unmarked, passed_on_verified) = *counts.lock();
    let read = std::mem::take(&mut *slot.lock());
    Relayed {
        verified,
        unmarked,
        passed_on_verified,
        read,
    }
}

/// The client's stack computed every data segment's sums, so each leaves
/// it marked verified and the server's stack need not check them again.
#[test]
fn segments_a_stack_wrote_arrive_marked_verified() {
    let data = pattern(64 * 1024, 1);
    let got = relayed(data.clone(), |_, _| {});
    assert!(got.verified > 0);
    assert_eq!(got.unmarked, 0);
    assert_eq!(got.passed_on_verified, got.verified);
    assert!(got.read == data);
}

/// A link that changes a payload byte through `make_mut` clears the mark,
/// so the server's stack checks the sum, drops the segment, and the bytes
/// it reads are the ones sent, once the client sends them again.
#[test]
fn a_byte_a_link_changes_is_caught_by_the_sum() {
    let data = pattern(64 * 1024, 2);
    let got = relayed(data.clone(), |packet, budget| {
        let bytes = packet.make_mut(budget).unwrap();
        let last = bytes.len() - 1;
        bytes[last] ^= 0xff;
        assert_eq!(packet.checksums(), Checksums::default());
    });
    assert!(got.verified > 0);
    assert_eq!(got.passed_on_verified, got.verified - 1);
    assert!(
        got.read == data,
        "the changed byte never reached the reader"
    );
}

/// A router lowering the TTL changes the IP header only: the transport mark
/// stays, and the segment is taken with no second check of its sum.
#[test]
fn a_ttl_change_keeps_the_transport_mark() {
    let data = pattern(64 * 1024, 3);
    let got = relayed(data.clone(), |packet, budget| {
        let hop = packet
            .header_mut(budget)
            .map(fictionet::stdlib::network::ip::hop);
        assert_eq!(hop, Some(fictionet::stdlib::network::ip::Hop::Forward));
        assert!(packet.checksums().transport);
    });
    assert_eq!(got.passed_on_verified, got.verified);
    assert!(got.read == data);
}

/// A segment marked verified by a stack in this process is taken without
/// checking its sum again; the same bytes unmarked are checked and, with a
/// wrong sum, dropped.
#[test]
fn only_a_verified_mark_skips_the_sum() {
    block_on(run(Seed::from_u64(1), |fcx| async move {
        let (_raw, side) = pair();
        let local: SocketAddr = "10.0.0.1:80".parse()?;
        let peer: SocketAddr = "10.0.0.2:1234".parse()?;
        let ep = endpoint(&fcx, side, local.ip());
        let _listener = ep.listen(local.port())?;
        let mut st = ep.shared.lock();
        let now = smol_now(&fcx);
        let (h, ack) = established(&mut st, now, local, peer);
        let payload = vec![5; 200];
        let mut bytes = data_segment(peer, local, 101, ack, 16, &payload).into_vec();
        let tcp_at = Header::parse_whole(&bytes).unwrap().payload.start;
        bytes[tcp_at + 16] ^= 0xff;
        st.ingress(&fcx, &Budget::unlimited(), now, Packet::new(bytes.clone()));
        assert_eq!(
            st.get(h).recv_queue(),
            0,
            "an unmarked wrong sum is dropped"
        );
        let marked = Checksums {
            ip_header: true,
            transport: true,
        };
        let verified = Packet::verified(Chunk::unpaid(bytes), marked);
        st.ingress(&fcx, &Budget::unlimited(), now, verified);
        assert_eq!(
            st.get(h).recv_queue(),
            payload.len(),
            "a marked one is taken"
        );
        drop(st);
        fcx.cancel();
        Ok(())
    }))
    .unwrap();
}

#[test]
fn quiet_connections_hold_no_buffers() {
    let result = block_on(lab(Seed::from_u64(1), |fcx| async move {
        let (a, b) = pair();
        let server = endpoint(&fcx, a, "10.0.0.1".parse().unwrap());
        let client = endpoint(&fcx, b, "10.0.0.2".parse().unwrap());
        let mut listener = server.listen(80)?;
        let mut c = client.connect(&fcx, "10.0.0.1:80".parse().unwrap()).await?;
        let mut s = listener.accept(&fcx).await?;
        // A fresh connection retains nothing.
        assert_eq!(held(&server), 0);
        assert_eq!(held(&client), 0);

        let size = rounds(1 << 20);
        for round in 0..2u8 {
            // Transfers in both directions fill the 256 KiB buffers.
            let down = pattern(size, round);
            let up = pattern(size, round + 100);
            let slot = Arc::new(Mutex::new(None));
            let writer = {
                let (down, slot) = (down.clone(), slot.clone());
                fcx.spawn(move |fcx| async move {
                    fcx.until_cancelled(s.write_all(&down)).await?;
                    let mut got = vec![0u8; size];
                    let mut at = 0;
                    while at < got.len() {
                        at += fcx.until_cancelled(s.read(&mut got[at..])).await?;
                    }
                    *slot.lock() = Some((s, got));
                    Ok(())
                })
            };
            let mut got = vec![0u8; size];
            let mut at = 0;
            while at < got.len() {
                at += fcx.until_cancelled(c.read(&mut got[at..])).await?;
            }
            assert!(
                got == down,
                "the download came through unchanged in round {round}"
            );
            fcx.until_cancelled(c.write_all(&up)).await?;
            writer.join(&fcx).await?;
            let (back, got_up) = slot.lock().take().unwrap();
            s = back;
            assert!(
                got_up == up,
                "the upload came through unchanged in round {round}"
            );
            // Once the peer has acknowledged what was sent and what came is
            // read, the connection holds nothing, while it stays open.
            let deadline = fcx.now() + Duration::from_secs(1);
            while held(&server) != 0 || held(&client) != 0 {
                assert!(
                    fcx.now() < deadline,
                    "quiet connections kept chunks: server {}, client {}",
                    held(&server),
                    held(&client)
                );
                fcx.sleep(Duration::from_millis(10)).await?;
            }
        }
        drop((c, s));
        // Err ends the run, and with it the endpoints' drivers.
        Err::<(), fictionet::Error>(fictionet::Error::msg("done"))
    }));
    assert_eq!(result.unwrap_err().to_string(), "done");
}

async fn syn_ack_isn(raw: &mut fictionet::End, fcx: &Cx, port: u16) -> u32 {
    loop {
        let p = fcx.recv(raw).await.unwrap();
        let t = Header::parse_whole(&p[..])
            .unwrap()
            .payload(&p[..])
            .to_vec();
        if t[13] == 0x12 && u16::from_be_bytes([t[2], t[3]]) == port {
            return u32::from_be_bytes([t[4], t[5], t[6], t[7]]);
        }
    }
}

#[test]
fn retransmitted_syn_reuses_the_existing_socket() {
    let result = block_on(lab(Seed::from_u64(1), |fcx| async move {
        let (mut raw, side) = pair();
        let server = endpoint(&fcx, side, "10.0.0.1".parse().unwrap());
        let _listener = server.listen(80)?;
        let to: SocketAddr = "10.0.0.1:80".parse().unwrap();
        let p1: SocketAddr = "10.0.0.2:1000".parse().unwrap();
        let p2: SocketAddr = "10.0.0.2:2000".parse().unwrap();
        raw.send(segment(p1, to, 7, 0, 0x02));
        let isn1 = syn_ack_isn(&mut raw, &fcx, 1000).await;
        raw.send(segment(p2, to, 7, 0, 0x02));
        let _isn2 = syn_ack_isn(&mut raw, &fcx, 2000).await;
        // Reset the first handshake: its socket goes back to LISTEN and
        // becomes the spare.
        raw.send(segment(p1, to, 8, isn1.wrapping_add(1), 0x04));
        fcx.sleep(Duration::from_millis(100)).await?;
        // The peer retransmits its SYN for p2.
        raw.send(segment(p2, to, 7, 0, 0x02));
        fcx.sleep(Duration::from_millis(100)).await?;
        let st = server.shared.lock();
        let for_p2 = st.sockets.conns().filter(|(_, c)| c.remote == p2).count();
        drop(st);
        assert_eq!(for_p2, 1, "one socket per tuple");
        Err::<(), fictionet::Error>(fictionet::Error::msg("done"))
    }));
    assert_eq!(result.unwrap_err().to_string(), "done");
}

#[test]
fn out_of_window_rst_keeps_the_connection_open() {
    let result = block_on(lab(Seed::from_u64(1), |fcx| async move {
        let (mut raw, side) = pair();
        let server = endpoint(&fcx, side, "10.0.0.1".parse().unwrap());
        let mut listener = server.listen(80)?;
        let to: SocketAddr = "10.0.0.1:80".parse().unwrap();
        let peer: SocketAddr = "10.0.0.2:3000".parse().unwrap();
        raw.send(segment(peer, to, 7, 0, 0x02));
        let isn = syn_ack_isn(&mut raw, &fcx, 3000).await;
        raw.send(segment(peer, to, 8, isn.wrapping_add(1), 0x10));
        let conn = listener.accept(&fcx).await?;
        // A RST far outside the receive window.
        raw.send(segment(peer, to, 8u32.wrapping_add(0x4000_0000), 0, 0x04));
        fcx.sleep(Duration::from_millis(50)).await?;
        let gone = std::future::poll_fn(|cx| {
            Poll::Ready(fcx.poll_with(cx, |env| conn.poll_gone(env)).is_ready())
        })
        .await;
        let state = {
            let st = server.shared.lock();
            st.get(st.socket_of(conn.id)).state()
        };
        assert_eq!(state, TcpState::Established);
        assert!(!gone, "an out-of-window RST was taken as a reset");
        Err::<(), fictionet::Error>(fictionet::Error::msg("done"))
    }));
    assert_eq!(result.unwrap_err().to_string(), "done");
}
#[test]
fn rejected_fin_does_not_mark_the_receive_side_closed() {
    let result = block_on(lab(Seed::from_u64(1), |fcx| async move {
        let (mut raw, side) = pair();
        let server = endpoint(&fcx, side, "10.0.0.1".parse()?);
        let mut listener = server.listen(80)?;
        let to: SocketAddr = "10.0.0.1:80".parse()?;
        let peer: SocketAddr = "10.0.0.2:3000".parse()?;
        raw.send(segment(peer, to, 7, 0, 0x02));
        let isn = syn_ack_isn(&mut raw, &fcx, 3000).await;
        raw.send(segment(peer, to, 8, isn.wrapping_add(1), 0x10));
        let conn = listener.accept(&fcx).await?;
        raw.send(segment(
            peer,
            to,
            8u32.wrapping_add(0x4000_0000),
            isn.wrapping_add(1),
            0x11,
        ));
        fcx.sleep(Duration::from_millis(50)).await?;
        let (state, fin) = {
            let st = server.shared.lock();
            let h = st.socket_of(conn.id);
            let state = st.get(h).state();
            let c = &st.conn(h);
            (state, c.fin)
        };
        assert_eq!(state, TcpState::Established);
        assert!(!fin);
        Err::<(), fictionet::Error>(fictionet::Error::msg("done"))
    }));
    assert_eq!(result.unwrap_err().to_string(), "done");
}

/// The SYN-ACK `local` sent to `peer`, by its sequence number.
fn syn_ack_to(packets: &[Vec<u8>], peer: SocketAddr) -> u32 {
    packets
        .iter()
        .find_map(|p| {
            let ip = Header::parse_whole(p).unwrap();
            let t = ip.payload(p);
            let to = SocketAddr::new(ip.dst, u16::from_be_bytes([t[2], t[3]]));
            (to == peer && t[13] == 0x12).then(|| u32::from_be_bytes(t[4..8].try_into().unwrap()))
        })
        .expect("a SYN-ACK to the peer")
}

#[test]
fn a_handshake_reset_in_one_batch_does_not_lend_its_socket_to_another_peer() {
    block_on(lab(Seed::from_u64(1), |fcx| async move {
        let (_raw, side) = pair();
        let local: SocketAddr = "10.0.0.1:80".parse()?;
        let first: SocketAddr = "10.0.0.2:1000".parse()?;
        let second: SocketAddr = "10.0.0.3:2000".parse()?;
        let ep = endpoint(&fcx, side, local.ip());
        let _listener = ep.listen(local.port())?;
        let now = smol_now(&fcx);
        let mut st = ep.shared.lock();
        // One batch: housekeeping runs only after all three packets.
        st.ingress(
            &fcx,
            &Budget::unlimited(),
            now,
            Packet::new(segment(first, local, 100, 0, 0x02).into_vec()),
        );
        st.ingress(
            &fcx,
            &Budget::unlimited(),
            now,
            Packet::new(segment(first, local, 101, 0, 0x04).into_vec()),
        );
        st.ingress(
            &fcx,
            &Budget::unlimited(),
            now,
            Packet::new(segment(second, local, 500, 0, 0x02).into_vec()),
        );
        let isn = syn_ack_to(&egress(&mut st, now), second);
        // The second peer's handshake is under way until its ACK, and
        // counts against that peer, not the first.
        let l = &st.listeners[&80];
        assert_eq!(l.per_peer.get(&second.ip()), Some(&1));
        assert_eq!(l.per_peer.get(&first.ip()), None);
        st.ingress(
            &fcx,
            &Budget::unlimited(),
            now,
            Packet::new(segment(second, local, 501, isn.wrapping_add(1), 0x10).into_vec()),
        );
        st.housekeeping();
        for (h, c) in st.sockets.conns() {
            if let Some(remote) = st.get(h).remote_endpoint() {
                assert_eq!(
                    c.remote,
                    SocketAddr::from(remote),
                    "the peer its socket talks to"
                );
            }
        }
        let l = &st.listeners[&80];
        let h = *l
            .ready
            .front()
            .expect("the second peer's connection is ready");
        assert_eq!(st.conn(h).remote, second);
        assert_eq!(st.by_tuple.get(&(local, second)), Some(&h));
        // Done with its handshake, it waits for accept and counts against
        // no peer.
        assert!(l.per_peer.is_empty());
        drop(st);
        fcx.cancel();
        Ok(())
    }))
    .unwrap();
}

#[test]
fn a_handshake_restarted_in_one_batch_is_not_reported_reset() {
    block_on(lab(Seed::from_u64(1), |fcx| async move {
        let (_raw, side) = pair();
        let local: SocketAddr = "10.0.0.1:80".parse()?;
        let peer: SocketAddr = "10.0.0.2:1000".parse()?;
        let ep = endpoint(&fcx, side, local.ip());
        let _listener = ep.listen(local.port())?;
        let now = smol_now(&fcx);
        let mut st = ep.shared.lock();
        // The peer resets its handshake and starts again, in one batch.
        st.ingress(
            &fcx,
            &Budget::unlimited(),
            now,
            Packet::new(segment(peer, local, 100, 0, 0x02).into_vec()),
        );
        st.ingress(
            &fcx,
            &Budget::unlimited(),
            now,
            Packet::new(segment(peer, local, 101, 0, 0x04).into_vec()),
        );
        st.ingress(
            &fcx,
            &Budget::unlimited(),
            now,
            Packet::new(segment(peer, local, 300, 0, 0x02).into_vec()),
        );
        let isn = syn_ack_to(&egress(&mut st, now), peer);
        st.ingress(
            &fcx,
            &Budget::unlimited(),
            now,
            Packet::new(segment(peer, local, 301, isn.wrapping_add(1), 0x10).into_vec()),
        );
        st.housekeeping();
        let h = *st.listeners[&80]
            .ready
            .front()
            .expect("the new handshake finished");
        assert_eq!(st.get(h).state(), TcpState::Established);
        let l = st.listeners.get_mut(&80).unwrap();
        l.ready.pop_front();
        l.left(peer.ip());
        let id = st.adopt(h);
        drop(st);
        let watch = GoneWatch {
            shared: ep.shared.clone(),
            id,
        };
        assert!(
            watch
                .poll_gone(&mut Context::from_waker(Waker::noop()))
                .is_pending(),
            "an established connection is not gone"
        );
        fcx.cancel();
        Ok(())
    }))
    .unwrap();
}

#[test]
fn bytes_after_the_peers_fin_are_not_read() {
    block_on(lab(Seed::from_u64(1), |fcx| async move {
        let (_raw, side) = pair();
        let local: SocketAddr = "10.0.0.1:80".parse()?;
        let peer: SocketAddr = "10.0.0.2:1234".parse()?;
        let ep = endpoint(&fcx, side, local.ip());
        let _listener = ep.listen(local.port())?;
        let now = smol_now(&fcx);
        let mut st = ep.shared.lock();
        let (h, ack) = established(&mut st, now, local, peer);
        st.ingress(
            &fcx,
            &Budget::unlimited(),
            now,
            Packet::new(segment(peer, local, 101, ack, 0x11).into_vec()),
        );
        assert_eq!(st.get(h).state(), TcpState::CloseWait);
        egress(&mut st, now);
        let mut buf = [0; 8];
        assert_eq!(
            st.sock(h).recv_slice(&mut buf),
            Err(stcp::RecvError::Finished)
        );
        // The peer sends more after its FIN, next in sequence.
        let mut late = segment(peer, local, 102, ack, 0x18).into_vec();
        late.extend_from_slice(b"late");
        fix_lengths(&mut late, 20, peer.ip(), local.ip());
        st.ingress(&fcx, &Budget::unlimited(), now, Packet::new(late));
        assert_eq!(
            st.get(h).recv_queue(),
            0,
            "bytes after the FIN entered the stream"
        );
        assert_eq!(
            st.sock(h).recv_slice(&mut buf),
            Err(stcp::RecvError::Finished)
        );
        drop(st);
        fcx.cancel();
        Ok(())
    }))
    .unwrap();
}

#[test]
fn closing_in_syn_received_waits_for_the_fin_to_be_acknowledged() {
    block_on(lab(Seed::from_u64(1), |fcx| async move {
        let (_raw, side) = pair();
        let local: SocketAddr = "10.0.0.1:49152".parse()?;
        let peer: SocketAddr = "10.0.0.2:80".parse()?;
        let ep = endpoint(&fcx, side, local.ip());
        let now = smol_now(&fcx);
        let mut st = ep.shared.lock();
        let mut s = new_socket(MIN_BUFFER, &Budget::unlimited(), &pool());
        s.connect(&mut st.context, peer, local).unwrap();
        let h = st.add_socket(&fcx, s);
        st.sockets
            .insert_conn(h, Conn::new(local, peer, Side::Client));
        st.by_tuple.insert((local, peer), h);
        egress(&mut st, now);
        let iss = st.conn(h).iss.unwrap();
        // Simultaneous open: the peer's own SYN crosses ours.
        st.ingress(
            &fcx,
            &Budget::unlimited(),
            now,
            Packet::new(segment(peer, local, 7, 0, 0x02).into_vec()),
        );
        assert_eq!(st.get(h).state(), TcpState::SynReceived);
        egress(&mut st, now);
        // The connect is abandoned, which drops its connection.
        st.orphan(h, false);
        assert_eq!(st.get(h).state(), TcpState::FinWait1);
        assert!(
            egress(&mut st, now)
                .iter()
                .all(|p| { Header::parse_whole(p).unwrap().payload(p)[13] & 1 == 0 })
        );
        // The peer acknowledges our SYN, not a FIN it never saw.
        st.ingress(
            &fcx,
            &Budget::unlimited(),
            now,
            Packet::new(segment(peer, local, 8, iss.wrapping_add(1), 0x10).into_vec()),
        );
        assert_eq!(
            st.get(h).state(),
            TcpState::FinWait1,
            "only our SYN was acknowledged"
        );
        let sent = egress(&mut st, now);
        assert!(
            sent.iter().any(|p| {
                let t = Header::parse_whole(p).unwrap().payload(p);
                t[13] & 1 != 0
                    && u32::from_be_bytes(t[4..8].try_into().unwrap()) == iss.wrapping_add(1)
            }),
            "the FIN follows the SYN"
        );
        drop(st);
        fcx.cancel();
        Ok(())
    }))
    .unwrap();
}

#[test]
fn a_reused_listening_socket_forgets_the_previous_peers_mss() {
    block_on(lab(Seed::from_u64(1), |fcx| async move {
        let (_raw, side) = pair();
        let local: SocketAddr = "10.0.0.1:80".parse()?;
        let first: SocketAddr = "10.0.0.2:1000".parse()?;
        let second: SocketAddr = "10.0.0.3:2000".parse()?;
        let ep = endpoint(&fcx, side, local.ip());
        let _listener = ep.listen(local.port())?;
        let now = smol_now(&fcx);
        let mut st = ep.shared.lock();
        // The first peer offers a 1460-byte MSS, then resets its handshake.
        let mut syn = segment(first, local, 100, 0, 0x02).into_vec();
        syn[32] = 6 << 4;
        syn.extend_from_slice(&[2, 4, 0x05, 0xb4]);
        fix_lengths(&mut syn, 20, first.ip(), local.ip());
        st.ingress(&fcx, &Budget::unlimited(), now, Packet::new(syn));
        egress(&mut st, now);
        st.ingress(
            &fcx,
            &Budget::unlimited(),
            now,
            Packet::new(segment(first, local, 101, 0, 0x04).into_vec()),
        );
        st.housekeeping();
        let spare = st.listeners[&80].idle.clone();
        assert_eq!(spare.len(), 1, "the reset socket is the spare");
        // The second peer sends no MSS option: RFC 9293 says 536 then.
        st.ingress(
            &fcx,
            &Budget::unlimited(),
            now,
            Packet::new(segment(second, local, 500, 0, 0x02).into_vec()),
        );
        let isn = syn_ack_to(&egress(&mut st, now), second);
        st.ingress(
            &fcx,
            &Budget::unlimited(),
            now,
            Packet::new(segment(second, local, 501, isn.wrapping_add(1), 0x10).into_vec()),
        );
        st.housekeeping();
        let h = *st.listeners[&80]
            .ready
            .front()
            .expect("the second connection");
        assert_eq!(h, spare[0], "the spare socket served the second peer");
        assert_eq!(st.sock(h).send_slice(&[0x5a; 2000]).unwrap(), 2000);
        let sent = egress(&mut st, now);
        let largest = sent
            .iter()
            .map(|p| {
                let t = Header::parse_whole(p).unwrap().payload(p);
                t.len() - ((t[12] >> 4) as usize) * 4
            })
            .max()
            .unwrap();
        assert!(largest > 0);
        assert!(
            largest <= 536,
            "sent a {largest}-byte segment to a peer that offered no MSS"
        );
        drop(st);
        fcx.cancel();
        Ok(())
    }))
    .unwrap();
}

// ---------------------------------------------------------------------------
// The layer on its own, driven with no runtime

mod layer {
    use super::*;
    use fictionet::stdlib::layer::{Chain, Datagram, MuxOp, PacketEvent};
    use fictionet::stdlib::network::packet::{Ingress, IpLayer, NetworkInput, Origin, Scopes};
    use fictionet::{Seed, SeededEntropy};

    /// One machine: the IP layer, then TCP, run by a driver.
    type Stack = Driver<Chain<IpLayer, TcpLayer>>;
    type Up = MuxEvent<ByteStream, Messages<TcpNotice, TcpControl>, TcpOpening>;

    const SERVER: &str = "10.9.0.1";
    const CLIENT: &str = "10.9.0.2";

    fn stack(addr: &str, seed: u64, budget: Budget) -> Stack {
        let entropy: Arc<dyn Entropy> = Arc::new(SeededEntropy::new(Seed::from_u64(seed)));
        let options = Options::default().buffer(MIN_BUFFER);
        let tcp = TcpLayer::new(
            &ScopeSource::default(),
            addr.parse().unwrap(),
            options,
            &*entropy,
            Instant::ZERO,
        );
        Driver::new(
            Chain::new(IpLayer::host(), tcp),
            entropy,
            budget,
            Instant::ZERO,
        )
    }

    fn control(stack: &mut Stack, control: TcpControl) {
        let command = MuxCommand::control(MessageCommand::Send(control));
        assert!(matches!(stack.command(command), Ok(Admit::Taken)));
    }

    /// Everything `stack` says to the layer above.
    fn events(stack: &mut Stack) -> Vec<Up> {
        let mut seen = Vec::new();
        stack.send_above(|event| {
            seen.push(event);
            Admit::Taken
        });
        seen
    }

    /// The packets `stack` sends.
    fn sent(stack: &mut Stack) -> Vec<Vec<u8>> {
        stack.run().unwrap();
        let mut out = Vec::new();
        stack.send_below(|command| {
            if let PacketCommand::Send(packet) = command {
                out.push(packet.to_vec());
            }
            Admit::Taken
        });
        out
    }

    /// Hands `packets` to `stack`, a packet at a time.
    fn receive(stack: &mut Stack, packets: Vec<Vec<u8>>) {
        for packet in packets {
            let mut raw = PacketEvent::Packet(Packet::new(packet));
            loop {
                match stack.deliver(raw) {
                    Ok(Admit::Blocked(back)) => raw = back,
                    Ok(_) => break,
                    Err(never) => match never {},
                }
                stack.run().unwrap();
            }
            stack.run().unwrap();
        }
    }

    /// Carries packets between the two stacks until neither sends any,
    /// passing each through `keep` first, and collects what each says.
    /// Delayed acknowledgments are let go by moving the clock up to 100 ms;
    /// a retransmission timeout is a second or more, so none fires here.
    fn exchange(
        a: &mut Stack,
        b: &mut Stack,
        mut keep: impl FnMut(&[u8]) -> bool,
    ) -> (Vec<Up>, Vec<Up>) {
        let horizon = a.now().max(b.now()) + Duration::from_millis(100);
        let (mut seen_a, mut seen_b) = (Vec::new(), Vec::new());
        for _ in 0..1000 {
            let to_b: Vec<_> = sent(a).into_iter().filter(|p| keep(p)).collect();
            let to_a: Vec<_> = sent(b).into_iter().filter(|p| keep(p)).collect();
            let quiet = to_a.is_empty() && to_b.is_empty();
            receive(b, to_b);
            receive(a, to_a);
            seen_a.extend(events(a));
            seen_b.extend(events(b));
            if quiet {
                let next = [a.deadline(), b.deadline()].into_iter().flatten().min();
                match next {
                    Some(at) if at <= horizon => {
                        a.set_now(at);
                        b.set_now(at);
                    }
                    _ => break,
                }
            }
        }
        (seen_a, seen_b)
    }

    fn opened(seen: &mut Vec<Up>) -> (Child, TcpOpening) {
        let at = seen
            .iter()
            .position(|e| matches!(e, MuxEvent::Opened(..)))
            .expect("a child opened");
        let MuxEvent::Opened(child, opening, _) = seen.remove(at) else {
            unreachable!()
        };
        (child, opening)
    }

    fn data(seen: &[Up], id: ChildId) -> Vec<u8> {
        seen.iter()
            .filter_map(|e| match e {
                MuxEvent::Child(child, StreamEvent::Data(bytes)) if *child == id => {
                    Some(bytes.to_vec())
                }
                _ => None,
            })
            .flatten()
            .collect()
    }

    fn credit(seen: &[Up], id: ChildId) -> u64 {
        seen.iter()
            .filter_map(|e| match e {
                MuxEvent::Credit(child, n) if *child == id => Some(*n),
                _ => None,
            })
            .sum()
    }

    fn tcp_flags(packet: &[u8]) -> Option<u8> {
        let ip = Header::parse_whole(packet)?;
        (ip.protocol == TCP).then(|| ip.payload(packet)[13])
    }

    /// A server listening on port 80 that accepts one connection, a
    /// client connected to it, and both children.
    #[allow(clippy::type_complexity)]
    fn connected() -> (Stack, Stack, (Child, TcpOpening), (Child, TcpOpening)) {
        let mut server = stack(SERVER, 1, Budget::unlimited());
        let mut client = stack(CLIENT, 2, Budget::unlimited());
        control(
            &mut server,
            TcpControl::Listen {
                port: 80,
                backlog: None,
                answer: None,
            },
        );
        assert!(events(&mut server).iter().any(|e| matches!(
            e,
            MuxEvent::Control(MessageEvent::Message(TcpNotice::Listening { port: 80 }))
        )));
        control(&mut server, TcpControl::Accept { port: 80, count: 1 });
        let remote: SocketAddr = format!("{SERVER}:80").parse().unwrap();
        control(
            &mut client,
            TcpControl::Connect {
                request: Request(7),
                remote,
            },
        );
        let mut at_client = events(&mut client);
        let (mut from_server, more) = exchange(&mut server, &mut client, |_| true);
        at_client.extend(more);
        let accepted = opened(&mut from_server);
        let connecting = opened(&mut at_client);
        assert!(
            credit(&at_client, connecting.0.id()) > 0,
            "the client may write"
        );
        assert!(
            credit(&from_server, accepted.0.id()) > 0,
            "the server may write"
        );
        (server, client, accepted, connecting)
    }

    /// What smoltcp sends goes out in a block of the engine's pool, paid
    /// for whole, and a block whose last holder dropped it is the one the
    /// engine sends in next.
    #[test]
    fn the_engine_sends_in_blocks_that_come_back_to_its_pool() {
        let mut client = stack(CLIENT, 2, Budget::unlimited());
        let remote: SocketAddr = format!("{SERVER}:80").parse().unwrap();
        let mut first = None;
        for request in [7, 8] {
            control(
                &mut client,
                TcpControl::Connect {
                    request: Request(request),
                    remote,
                },
            );
            client.run().unwrap();
            let mut syns = Vec::new();
            client.send_below(|command| {
                if let PacketCommand::Send(packet) = command {
                    syns.push(packet);
                }
                Admit::Taken
            });
            let [syn] = <[Packet; 1]>::try_from(syns).expect("one SYN for each connection");
            assert_eq!(tcp_flags(&syn), Some(0x02));
            assert_eq!(
                (syn.chunk().charged(), syn.chunk().capacity()),
                (PACKET_SLOT, PACKET_SLOT)
            );
            let at = syn.as_ptr();
            if let Some(before) = first {
                assert_eq!(at, before, "the block came back and went out again");
            }
            first = Some(at);
            drop(syn);
        }
    }

    #[test]
    fn two_layers_carry_a_stream_each_way_with_no_runtime() {
        let (mut server, mut client, (s, accepted), (c, connecting)) = connected();
        assert_eq!(connecting.origin, TcpOrigin::Connected(Request(7)));
        assert_eq!(accepted.local, connecting.remote);
        assert_eq!(accepted.remote, connecting.local);
        assert!(matches!(&accepted.origin, TcpOrigin::Accepted(h) if h.syn.is_some()));

        let request = pattern(3000, 1);
        let write: Command = c.send(StreamCommand::Write(Chunk::unpaid(request.clone())));
        assert!(matches!(client.command(write), Ok(Admit::Taken)));
        let written = events(&mut client);
        assert!(written.iter().any(|e| matches!(
            e,
            MuxEvent::Child(id, StreamEvent::Written(n)) if *id == c.id() && *n == 3000
        )));
        let end: Command = c.send(StreamCommand::End);
        assert!(matches!(client.command(end), Ok(Admit::Taken)));
        let (mut at_server, _) = exchange(&mut server, &mut client, |_| true);
        // Nothing comes up before the server asks for it.
        assert!(data(&at_server, s.id()).is_empty());
        let grant: Command = s.grant(10_000);
        assert!(matches!(server.command(grant), Ok(Admit::Taken)));
        at_server.extend(events(&mut server));
        assert_eq!(data(&at_server, s.id()), request);
        let ended = at_server
            .iter()
            .position(|e| matches!(e, MuxEvent::Child(id, StreamEvent::Ended) if *id == s.id()))
            .expect("the client's FIN ends the stream");
        let last_data = at_server
            .iter()
            .rposition(|e| matches!(e, MuxEvent::Child(_, StreamEvent::Data(_))))
            .unwrap();
        assert!(last_data < ended, "the end comes after the bytes");

        let reply = pattern(500, 2);
        let write: Command = s.send(StreamCommand::Write(Chunk::unpaid(reply.clone())));
        assert!(matches!(server.command(write), Ok(Admit::Taken)));
        let grant: Command = c.grant(10_000);
        assert!(matches!(client.command(grant), Ok(Admit::Taken)));
        let (_, at_client) = exchange(&mut server, &mut client, |_| true);
        assert_eq!(data(&at_client, c.id()), reply);
    }

    #[test]
    fn checked_packets_and_owned_inputs_reach_tcp() {
        let child_scopes = ScopeSource::default();
        let tunnel = Scopes::default().tunnel();
        let client: SocketAddr = format!("{CLIENT}:40000").parse().unwrap();
        let server: SocketAddr = format!("{SERVER}:80").parse().unwrap();
        let syn = segment(client, server, 1000, 0, 0x02).into_vec();
        let listen = || {
            MuxCommand::control(MessageCommand::Send(TcpControl::Listen {
                port: 80,
                backlog: None,
                answer: None,
            }))
        };
        let syn_acks = |sent: &[Vec<u8>]| {
            sent.iter()
                .filter(|p| {
                    tcp_flags(p) == Some(0x12) && Header::parse_whole(p).unwrap().dst == client.ip()
                })
                .count()
        };
        let entropy: Arc<dyn Entropy> = Arc::new(SeededEntropy::new(Seed::from_u64(3)));
        let options = Options::default().buffer(MIN_BUFFER);
        let tcp = TcpLayer::new(
            &child_scopes,
            SERVER.parse().unwrap(),
            options,
            &*entropy,
            Instant::ZERO,
        );
        let mut alone = Driver::new(tcp, entropy, Budget::unlimited(), Instant::ZERO);
        assert!(matches!(alone.command(listen()), Ok(Admit::Taken)));
        let packet = CheckedIpPacket::checked(Chunk::unpaid(syn.clone()), Origin::Arrived).unwrap();
        assert!(matches!(
            alone.deliver(PacketEvent::Packet(packet)),
            Ok(Admit::Taken)
        ));
        alone.run().unwrap();
        let mut sent_packets = Vec::new();
        alone.send_below(|command| {
            if let PacketCommand::Send(packet) = command {
                sent_packets.push(packet.to_vec());
            }
            Admit::Taken
        });
        assert_eq!(syn_acks(&sent_packets), 1);

        let entropy: Arc<dyn Entropy> = Arc::new(SeededEntropy::new(Seed::from_u64(4)));
        let tcp = TcpLayer::new(
            &child_scopes,
            SERVER.parse().unwrap(),
            options,
            &*entropy,
            Instant::ZERO,
        );
        let mut stack = Driver::new(
            Chain::new(IpLayer::host(), tcp),
            entropy,
            Budget::unlimited(),
            Instant::ZERO,
        );
        assert!(matches!(stack.command(listen()), Ok(Admit::Taken)));
        let mut malformed = syn.clone();
        malformed[10] ^= 1;
        assert!(matches!(
            stack.deliver(PacketEvent::Packet(Packet::new(malformed))),
            Ok(Admit::Taken)
        ));
        assert_eq!(syn_acks(&sent(&mut stack)), 0);
        let input = NetworkInput::new(tunnel);
        let mut answers = Vec::new();
        let mut rejected = 0;
        for ingress in [
            Ingress::default(),
            Ingress {
                scope: tunnel,
                ..Ingress::default()
            },
        ] {
            match input.accept(Datagram::new(Chunk::unpaid(syn.clone()), ingress)) {
                Ok(raw) => assert!(matches!(
                    stack.deliver(PacketEvent::Packet(raw)),
                    Ok(Admit::Taken)
                )),
                Err(_) => rejected += 1,
            }
            answers.push(syn_acks(&sent(&mut stack)));
        }
        assert_eq!(rejected, 1);
        assert_eq!(answers, [0, 1]);
    }

    #[test]
    fn a_lost_segment_is_sent_again_when_its_deadline_comes() {
        let (mut server, mut client, (s, _), (c, _)) = connected();
        let bytes = pattern(1000, 3);
        let write: Command = c.send(StreamCommand::Write(Chunk::unpaid(bytes.clone())));
        assert!(matches!(client.command(write), Ok(Admit::Taken)));
        let grant: Command = s.grant(10_000);
        assert!(matches!(server.command(grant), Ok(Admit::Taken)));
        let mut dropped = 0;
        let (mut at_server, _) = exchange(&mut server, &mut client, |p| {
            let carries_data = Header::parse_whole(p).is_some_and(|ip| {
                ip.payload(p).len() > 20 + ((ip.payload(p)[12] >> 4) as usize - 5) * 4
            });
            if carries_data && dropped == 0 {
                dropped += 1;
                return false;
            }
            true
        });
        assert_eq!(dropped, 1);
        assert!(data(&at_server, s.id()).is_empty());
        // Only time brings the segment back.
        let due = client.deadline().expect("the client waits to send again");
        assert!(due > client.now());
        server.set_now(due);
        client.set_now(due);
        let (more, _) = exchange(&mut server, &mut client, |_| true);
        at_server.extend(more);
        assert_eq!(data(&at_server, s.id()), bytes);
    }

    /// How a connection closes says why: one the receiver never took is
    /// reset, with no FIN, and the peer sees the reset; one it took and is
    /// done with, or that failed, ends with a FIN and no reset.
    #[test]
    fn a_child_closed_unaccepted_is_reset_and_one_taken_ends_with_a_fin() {
        for (why, refused) in [
            (Closing::Prohibited, true),
            (Closing::ResourceShortage, true),
            (Closing::Done, false),
            (Closing::Failed, false),
        ] {
            let (mut server, mut client, (s, _), (c, _)) = connected();
            let close: Command = s.close(why);
            assert!(matches!(server.command(close), Ok(Admit::Taken)));
            let (mut fins, mut resets) = (0, 0);
            let (_, at_client) = exchange(&mut server, &mut client, |p| {
                if let Some(flags) = tcp_flags(p) {
                    fins += usize::from(flags & 0x01 != 0);
                    resets += usize::from(flags & 0x04 != 0);
                }
                true
            });
            let reset_seen = at_client
                .iter()
                .any(|e| matches!(e, MuxEvent::Child(id, StreamEvent::Reset) if *id == c.id()));
            if refused {
                assert!(resets >= 1 && fins == 0, "{why:?}: reset, no FIN");
                assert!(reset_seen, "{why:?}: the client sees the reset");
            } else {
                assert!(fins >= 1 && resets == 0, "{why:?}: FIN, no reset");
                assert!(!reset_seen, "{why:?}: the client sees no reset");
            }
        }
    }

    #[test]
    fn closing_a_child_closes_the_connection_and_says_it_is_gone() {
        let (mut server, mut client, (s, _), (c, _)) = connected();
        let s_id = s.id();
        let close: Command = s.close(Closing::Done);
        assert!(matches!(server.command(close), Ok(Admit::Taken)));
        let mut fins = 0;
        let (_, at_client) = exchange(&mut server, &mut client, |p| {
            fins += usize::from(tcp_flags(p).is_some_and(|f| f & 1 != 0));
            true
        });
        assert!(fins >= 1, "closing sends a FIN");
        assert!(
            at_client
                .iter()
                .any(|e| matches!(e, MuxEvent::Child(id, StreamEvent::Ended) if *id == c.id())),
            "the client sees the end of the stream"
        );
        let close: Command = c.close(Closing::Done);
        assert!(matches!(client.command(close), Ok(Admit::Taken)));
        let (at_server, _) = exchange(&mut server, &mut client, |_| true);
        assert!(
            at_server.iter().any(|e| matches!(
                e,
                MuxEvent::Control(MessageEvent::Message(TcpNotice::Gone(id))) if *id == s_id
            )),
            "the server's connection retires into TIME-WAIT"
        );
        // A closed child takes no more commands.
        let late: Command = MuxCommand::control(MessageCommand::Send(TcpControl::Abort(s_id)));
        assert!(matches!(server.command(late), Ok(Admit::Taken)));
        assert!(
            sent(&mut server).is_empty(),
            "a retired connection is not reset"
        );
    }

    #[test]
    fn accepted_connections_resume_after_events_drain() {
        let entropy = SeededEntropy::new(Seed::from_u64(1));
        let budget = Budget::unlimited();
        let local: SocketAddr = "10.0.0.1:80".parse().unwrap();
        let mut tcp = TcpLayer::new(
            &ScopeSource::default(),
            local.ip(),
            Options::default(),
            &entropy,
            Instant::ZERO,
        );
        let mut observed = fictionet::stdlib::layer::Observations::new(0);
        let mut timers: Timetable<()> = Timetable::new();
        let mut env = Env::new(Instant::ZERO, &entropy, &budget, &mut observed, &mut timers);
        assert!(tcp.reserve_storage(&budget));
        tcp.control(
            &env,
            TcpControl::Listen {
                port: 80,
                backlog: Some(64),
                answer: None,
            },
        );
        while tcp.take_event().is_some() {}
        tcp.control(
            &env,
            TcpControl::Accept {
                port: 80,
                count: 33,
            },
        );
        let now = smol(Instant::ZERO);
        let mut acknowledgments = Vec::new();
        for port in 1000..1033 {
            let peer = SocketAddr::new("10.0.0.2".parse().unwrap(), port);
            tcp.ingress(
                &entropy,
                &budget,
                now,
                Packet::new(segment(peer, local, 100, 0, 0x02).into_vec()),
            );
            let iss = syn_ack_to(&egress(&mut tcp, now), peer);
            acknowledgments.push(Packet::new(
                segment(peer, local, 101, iss.wrapping_add(1), 0x10).into_vec(),
            ));
        }
        for packet in acknowledgments {
            tcp.ingress(&entropy, &budget, now, packet);
        }
        tcp.step(&mut env);
        let mut opened = Vec::new();
        loop {
            while let Some(event) = tcp.take_event() {
                if let MuxEvent::Opened(child, opening, _) = event {
                    opened.push((child, opening));
                }
            }
            if !tcp.advance(&mut env).unwrap() {
                break;
            }
        }
        assert_eq!(opened.len(), 33);
        assert!(tcp.listeners[&80].ready.is_empty());
    }

    #[test]
    fn a_connection_waits_in_the_backlog_until_it_is_accepted() {
        let mut server = stack(SERVER, 1, Budget::unlimited());
        let mut client = stack(CLIENT, 2, Budget::unlimited());
        control(
            &mut server,
            TcpControl::Listen {
                port: 80,
                backlog: Some(1),
                answer: None,
            },
        );
        let remote: SocketAddr = format!("{SERVER}:80").parse().unwrap();
        for request in [1, 2] {
            control(
                &mut client,
                TcpControl::Connect {
                    request: Request(request),
                    remote,
                },
            );
        }
        let mut syn_acks = 0;
        let (at_server, _) = exchange(&mut server, &mut client, |p| {
            syn_acks += usize::from(tcp_flags(p) == Some(0x12));
            true
        });
        assert!(at_server.iter().all(|e| !matches!(e, MuxEvent::Opened(..))));
        assert_eq!(syn_acks, 1, "a full backlog drops the second SYN");
        control(&mut server, TcpControl::Accept { port: 80, count: 5 });
        let mut seen = events(&mut server);
        let (_, opening) = opened(&mut seen);
        assert!(matches!(opening.origin, TcpOrigin::Accepted(_)));
        assert_eq!(opening.local, remote);
    }

    #[test]
    fn buffers_that_do_not_fit_the_budget_are_refused_before_a_socket() {
        let remote: SocketAddr = format!("{SERVER}:80").parse().unwrap();
        let fixed = TcpLayer::storage_bytes(STORAGE_FLOOR).unwrap() + engine_reserve();
        // Engine storage fits, but two socket buffers do not.
        let mut client = stack(CLIENT, 2, Budget::new(fixed + MIN_BUFFER));
        control(
            &mut client,
            TcpControl::Connect {
                request: Request(3),
                remote,
            },
        );
        let seen = events(&mut client);
        assert!(seen.iter().any(|e| matches!(
            e,
            MuxEvent::Control(MessageEvent::Message(TcpNotice::ConnectFailed {
                request: Request(3),
                error: ConnError::Refused,
            }))
        )));
        assert!(sent(&mut client).is_empty(), "no SYN goes out");
        assert_eq!(client.budget().used(), fixed);

        let mut server = stack(SERVER, 1, Budget::new(fixed + MIN_BUFFER));
        let mut client = stack(CLIENT, 2, Budget::unlimited());
        control(
            &mut server,
            TcpControl::Listen {
                port: 80,
                backlog: None,
                answer: None,
            },
        );
        control(
            &mut client,
            TcpControl::Connect {
                request: Request(4),
                remote,
            },
        );
        let mut answered = 0;
        let _ = exchange(&mut server, &mut client, |p| {
            let from_server = Header::parse_whole(p).is_some_and(|ip| ip.src.to_string() == SERVER);
            answered += usize::from(from_server);
            true
        });
        assert_eq!(answered, 0, "a SYN whose buffers do not fit gets nothing");
        assert_eq!(server.budget().used(), fixed);
    }

    #[test]
    fn a_syn_for_a_closed_port_is_reset_and_reported() {
        let mut server = stack(SERVER, 1, Budget::unlimited());
        let mut client = stack(CLIENT, 2, Budget::unlimited());
        let remote: SocketAddr = format!("{SERVER}:81").parse().unwrap();
        control(
            &mut client,
            TcpControl::Connect {
                request: Request(5),
                remote,
            },
        );
        let opened_at_client = events(&mut client);
        let (at_server, at_client) = exchange(&mut server, &mut client, |_| true);
        assert!(at_server.iter().any(|e| matches!(
            e,
            MuxEvent::Control(MessageEvent::Message(TcpNotice::Refused { local, .. })) if *local == remote
        )));
        let MuxEvent::Opened(child, ..) = &opened_at_client[0] else {
            panic!("the connect opened its child at once");
        };
        let id = child.id();
        assert!(at_client.iter().any(|e| matches!(
            e,
            MuxEvent::Control(MessageEvent::Message(TcpNotice::ConnectFailed {
                request: Request(5),
                error: ConnError::Refused,
            }))
        )));
        assert!(
            at_client
                .iter()
                .any(|e| matches!(e, MuxEvent::Closed(closed) if *closed == id))
        );
        assert!(
            client.layer().upper().sockets.conns().next().is_none(),
            "the refused attempt leaves nothing behind"
        );
    }

    /// A server that accepts a connection and resets it at once can have
    /// its SYN-ACK and its RST reach the client in one batch. The
    /// handshake finished, so the connect is not refused: the client's
    /// connection opens and is then reset, as a socket's is.
    #[test]
    fn a_connect_reset_in_the_batch_that_finished_it_is_connected_then_reset() {
        let mut server = stack(SERVER, 1, Budget::unlimited());
        let mut client = stack(CLIENT, 2, Budget::unlimited());
        control(
            &mut server,
            TcpControl::Listen {
                port: 80,
                backlog: None,
                answer: None,
            },
        );
        let remote: SocketAddr = format!("{SERVER}:80").parse().unwrap();
        control(
            &mut client,
            TcpControl::Connect {
                request: Request(6),
                remote,
            },
        );
        let mut seen = events(&mut client);
        let (child, _) = opened(&mut seen);
        let id = child.id();
        receive(&mut server, sent(&mut client));
        let syn_ack = sent(&mut server)
            .into_iter()
            .find(|p| tcp_flags(p) == Some(0x12))
            .expect("the server answers the SYN");
        let ip = Header::parse_whole(&syn_ack).unwrap();
        let t = ip.payload(&syn_ack);
        let local = SocketAddr::new(ip.dst, u16::from_be_bytes([t[2], t[3]]));
        let seq = u32::from_be_bytes([t[4], t[5], t[6], t[7]]);
        let ack = u32::from_be_bytes([t[8], t[9], t[10], t[11]]);
        let rst = segment(remote, local, seq.wrapping_add(1), ack, 0x14);
        // Both reach the client's TCP before it next brings its children
        // up to date.
        let entropy = SeededEntropy::new(Seed::from_u64(3));
        let now = smoltcp::time::Instant::from_millis(0);
        let budget = client.budget().clone();
        let tcp = client.layer_mut().upper_mut();
        for packet in [Packet::new(syn_ack), rst] {
            // Neither carries data.
            assert!(!tcp.ingress(&entropy, &budget, now, packet));
        }
        client.run().unwrap();
        seen.extend(events(&mut client));
        assert!(
            !seen.iter().any(|e| matches!(
                e,
                MuxEvent::Control(MessageEvent::Message(TcpNotice::ConnectFailed { .. }))
            )),
            "the connect finished its handshake, so it did not fail"
        );
        assert!(
            seen.iter()
                .any(|e| matches!(e, MuxEvent::Child(c, StreamEvent::Reset) if *c == id)),
            "the connection is reset"
        );
    }

    #[test]
    fn a_write_past_the_credit_is_handed_back() {
        let (_server, mut client, _, (c, _)) = connected();
        let write: Command = c.send(StreamCommand::Write(Chunk::unpaid(vec![0; MIN_BUFFER + 1])));
        let back = client.command(write);
        assert!(
            matches!(&back, Ok(Admit::Blocked(command)) if matches!(command.op(), MuxOp::Child(id, StreamCommand::Write(bytes)) if *id == c.id() && bytes.len() == MIN_BUFFER + 1)),
            "the whole write comes back"
        );
    }

    /// A step hands its packets on and keeps the emptied vector they were
    /// sent into, so the next step that sends allocates none.
    #[test]
    fn a_step_keeps_the_vector_it_sent_into() {
        let (mut server, _client, (s, _), _) = connected();
        let write: Command = s.send(StreamCommand::Write(Chunk::unpaid(pattern(3000, 1))));
        assert!(matches!(server.command(write), Ok(Admit::Taken)));
        assert!(!sent(&mut server).is_empty());
        let tx = &server.layer().upper().output.tx;
        assert!(tx.is_empty());
        assert!(tx.capacity() > 0, "the vector went with the packets");
    }

    /// Hands the server's layer a token to keep until the connection of
    /// `id` is gone, as a limit that counts connections does.
    fn hold(stack: &mut Stack, id: ChildId) -> Arc<()> {
        let token = Arc::new(());
        control(
            stack,
            TcpControl::Hold {
                child: id,
                item: Box::new(token.clone()),
            },
        );
        token
    }

    fn said_gone(seen: &[Up], id: ChildId) -> bool {
        seen.iter().any(|e| {
            matches!(
                e,
                MuxEvent::Control(MessageEvent::Message(TcpNotice::Gone(gone))) if *gone == id
            )
        })
    }

    /// Steps `stack` alone, from timer to timer, until `until`, and
    /// collects what it says.
    fn alone_until(stack: &mut Stack, until: Instant) -> Vec<Up> {
        let mut seen = Vec::new();
        loop {
            let _ = sent(stack);
            seen.extend(events(stack));
            match stack.deadline() {
                Some(at) if at <= until => stack.set_now(at),
                _ => return seen,
            }
        }
    }

    /// A connection whose peer falls silent times out while the layer
    /// above still holds its child. The transport has let it go, so it is
    /// gone, and what a limit kept for it is released without waiting for
    /// the child to close.
    #[test]
    fn a_connection_that_times_out_is_gone_with_its_child_open() {
        let (mut server, _client, (s, _), _) = connected();
        let token = hold(&mut server, s.id());
        let write: Command = s.send(StreamCommand::Write(Chunk::unpaid(pattern(100, 4))));
        assert!(matches!(server.command(write), Ok(Admit::Taken)));
        let until = server.now() + TIMEOUT + Duration::from_secs(120);
        let seen = alone_until(&mut server, until);
        assert!(
            seen.iter()
                .any(|e| matches!(e, MuxEvent::Child(id, StreamEvent::Reset) if *id == s.id())),
            "the connection timed out"
        );
        assert!(said_gone(&seen, s.id()), "a timed-out connection is gone");
        assert_eq!(Arc::strong_count(&token), 1, "what it held is let go");
    }

    /// A connection that reaches TIME-WAIT while the layer above still
    /// holds its child is gone, as one whose child was closed is.
    #[test]
    fn an_open_child_in_time_wait_lets_go_of_what_it_held() {
        let (mut server, mut client, (s, _), (c, _)) = connected();
        let token = hold(&mut server, s.id());
        let end: Command = s.send(StreamCommand::End);
        assert!(matches!(server.command(end), Ok(Admit::Taken)));
        let _ = exchange(&mut server, &mut client, |_| true);
        let close: Command = c.close(Closing::Done);
        assert!(matches!(client.command(close), Ok(Admit::Taken)));
        let (at_server, _) = exchange(&mut server, &mut client, |_| true);
        let h = server.layer().upper().socket_of(s.id());
        assert_eq!(server.layer().upper().get(h).state(), TcpState::TimeWait);
        assert!(said_gone(&at_server, s.id()), "TIME-WAIT is gone");
        assert_eq!(Arc::strong_count(&token), 1, "what it held is let go");
    }

    /// Something handed to a connection the peer already reset is let go
    /// at once, as for any connection that is gone, while the child is
    /// still open.
    #[test]
    fn a_hold_after_the_peers_reset_is_let_go_at_once() {
        let (mut server, mut client, (s, _), (c, _)) = connected();
        let reset: Command = c.send(StreamCommand::Reset);
        assert!(matches!(client.command(reset), Ok(Admit::Taken)));
        let (at_server, _) = exchange(&mut server, &mut client, |_| true);
        assert!(said_gone(&at_server, s.id()), "the peer's reset is gone");
        let token = hold(&mut server, s.id());
        assert_eq!(
            Arc::strong_count(&token),
            1,
            "a gone connection keeps nothing"
        );
    }

    /// The end of the layer below stops the endpoint and resets every
    /// connection. What open children held is released, and each is gone.
    #[test]
    fn a_stop_lets_go_of_what_open_children_held() {
        let (mut server, _client, (s, _), _) = connected();
        let token = hold(&mut server, s.id());
        assert!(matches!(
            server.deliver(PacketEvent::Ended),
            Ok(Admit::Taken)
        ));
        let _ = sent(&mut server);
        let seen = events(&mut server);
        assert!(
            said_gone(&seen, s.id()),
            "a stopped endpoint's connection is gone"
        );
        assert_eq!(Arc::strong_count(&token), 1, "what it held is let go");
    }

    /// Resetting a child whose connection is already gone into TIME-WAIT
    /// does nothing, as the command's contract says: no RST goes out.
    #[test]
    fn an_abort_after_time_wait_sends_nothing() {
        let (mut server, mut client, (s, _), (c, _)) = connected();
        let end: Command = s.send(StreamCommand::End);
        assert!(matches!(server.command(end), Ok(Admit::Taken)));
        let _ = exchange(&mut server, &mut client, |_| true);
        let close: Command = c.close(Closing::Done);
        assert!(matches!(client.command(close), Ok(Admit::Taken)));
        let _ = exchange(&mut server, &mut client, |_| true);
        let h = server.layer().upper().socket_of(s.id());
        assert_eq!(server.layer().upper().get(h).state(), TcpState::TimeWait);
        control(&mut server, TcpControl::Abort(s.id()));
        let resets = sent(&mut server)
            .iter()
            .filter(|p| tcp_flags(p).is_some_and(|f| f & 4 != 0))
            .count();
        assert_eq!(resets, 0, "a connection in TIME-WAIT is not reset");
        assert_eq!(server.layer().upper().get(h).state(), TcpState::TimeWait);
    }

    /// Resetting a connection from above makes it gone at once, so what a
    /// limit kept for it is let go then, though the child is still open.
    #[test]
    fn an_abort_lets_go_of_what_the_connection_held() {
        let (mut server, _client, (s, _), _) = connected();
        let token = hold(&mut server, s.id());
        control(&mut server, TcpControl::Abort(s.id()));
        let seen = events(&mut server);
        assert!(said_gone(&seen, s.id()), "an aborted connection is gone");
        assert_eq!(Arc::strong_count(&token), 1, "what it held is let go");
    }

    /// Closing a child does not let go of what a limit kept for its
    /// connection while the connection is still closing: it counts until
    /// the transport retires it into TIME-WAIT.
    #[test]
    fn a_closed_childs_connection_counts_until_it_retires() {
        let (mut server, mut client, (s, _), (c, _)) = connected();
        let id = s.id();
        let token = hold(&mut server, id);
        let close: Command = s.close(Closing::Done);
        assert!(matches!(server.command(close), Ok(Admit::Taken)));
        let (at_server, _) = exchange(&mut server, &mut client, |_| true);
        let h = server.layer().upper().socket_of(id);
        assert_eq!(server.layer().upper().get(h).state(), TcpState::FinWait2);
        assert!(
            !said_gone(&at_server, id),
            "a closing connection is not gone"
        );
        assert_eq!(
            Arc::strong_count(&token),
            2,
            "a closing connection still counts"
        );
        let close: Command = c.close(Closing::Done);
        assert!(matches!(client.command(close), Ok(Admit::Taken)));
        let (at_server, _) = exchange(&mut server, &mut client, |_| true);
        assert!(said_gone(&at_server, id), "TIME-WAIT is gone");
        assert_eq!(Arc::strong_count(&token), 1, "what it held is let go");
    }

    /// A connection the peer resets while it waits in the backlog still
    /// opens a child when it is accepted, and that child is told at once
    /// that its connection is gone, not only once it is closed.
    #[test]
    fn a_connection_reset_before_it_is_accepted_opens_gone() {
        let mut server = stack(SERVER, 1, Budget::unlimited());
        let mut client = stack(CLIENT, 2, Budget::unlimited());
        control(
            &mut server,
            TcpControl::Listen {
                port: 80,
                backlog: None,
                answer: None,
            },
        );
        let remote: SocketAddr = format!("{SERVER}:80").parse().unwrap();
        control(
            &mut client,
            TcpControl::Connect {
                request: Request(1),
                remote,
            },
        );
        let mut at_client = events(&mut client);
        let (at_server, more) = exchange(&mut server, &mut client, |_| true);
        at_client.extend(more);
        assert!(at_server.iter().all(|e| !matches!(e, MuxEvent::Opened(..))));
        let (c, _) = opened(&mut at_client);
        let reset: Command = c.send(StreamCommand::Reset);
        assert!(matches!(client.command(reset), Ok(Admit::Taken)));
        let mut resets = 0;
        let _ = exchange(&mut server, &mut client, |p| {
            resets += usize::from(tcp_flags(p).is_some_and(|f| f & 4 != 0));
            true
        });
        assert!(resets >= 1, "the client's RST reached the server");
        control(&mut server, TcpControl::Accept { port: 80, count: 1 });
        let _ = sent(&mut server);
        let mut seen = events(&mut server);
        let (s, _) = opened(&mut seen);
        assert!(
            said_gone(&seen, s.id()),
            "a connection reset before accept is gone when its child opens"
        );
    }
}
