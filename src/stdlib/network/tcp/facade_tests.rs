use super::super::{Handshake, MAX_BUFFER, MIN_BUFFER, TcpLayer, Transport};
use super::*;
use fictionet::Checksums;
use fictionet::stdlib::network::ip::{Header, protocol::TCP, transport_checksum};
use fictionet::stdlib::network::{Connection, ConnectionExt};
use fictionet::stdlib::test_support::rounds;
use fictionet::time::{Duration, Instant};
use fictionet::{Budget, Packet, Seed, block_on, lab, pair, run};
use std::task::{Context, Waker};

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
            let mut ports = [to_client, to_server];
            let mut cursor = 0;
            loop {
                let Ok(event) = std::future::poll_fn(|cx| {
                    for _ in 0..ports.len() {
                        let index = cursor;
                        cursor = (cursor + 1) % ports.len();
                        if let Poll::Ready(packet) = fcx.poll_recv(&mut ports[index], cx) {
                            return Poll::Ready(packet.map(|packet| (index, packet)));
                        }
                    }
                    Poll::Pending
                })
                .await
                else {
                    return Ok(());
                };
                match event {
                    (0, mut packet) => {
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
                        ports[1].send(packet);
                    }
                    (_, packet) => {
                        ports[0].send(packet);
                    }
                }
            }
        });
        let mut listener = server.listen(80)?;
        let mut c = fcx
            .run(client.connect(&fcx, "10.0.0.1:80".parse().unwrap()))
            .await?;
        let mut s = fcx.run(listener.accept(&fcx)).await?;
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

#[test]
fn closed_port_observations_follow_validation_and_release_the_lock() {
    block_on(lab(Seed::from_u64(1), |fcx| async move {
        let (mut raw, side) = pair();
        let local: SocketAddr = "10.0.0.1:80".parse()?;
        let peer: SocketAddr = "10.0.0.2:1234".parse()?;
        let endpoint = endpoint(&fcx, side, local.ip());
        let shared = endpoint.machine.downgrade();
        let observed = Arc::new(std::sync::atomic::AtomicUsize::new(0));
        let count = observed.clone();
        endpoint.on_refused(Arc::new(move |_, _| {
            assert!(!shared.upgrade().unwrap().is_reserved(Protocol::Tcp, 80));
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

#[test]
fn stopping_releases_native_factories_without_polling_applications() {
    use std::sync::atomic::{AtomicBool, Ordering};
    struct Capture(Arc<Mutex<Listening>>, Arc<AtomicBool>);
    impl Drop for Capture {
        fn drop(&mut self) {
            assert!(self.0.try_lock().is_some());
            self.1.store(true, Ordering::SeqCst);
        }
    }
    block_on(lab(Seed::from_u64(1), |cx| async move {
        let (_raw, side) = pair();
        let (endpoint, driver) =
            prepare_endpoint(&cx, side, "10.0.0.1".parse()?, Options::default());
        let released = Arc::new(AtomicBool::new(false));
        let mut listener = endpoint.listen(80)?;
        let capture = Capture(listener.state.clone(), released.clone());
        listener.attach(Application {
            make: Arc::new(move |_, _, _| {
                let _ = &capture;
                panic!("no incoming connection");
            }),
            budget: Arc::new(|_, _| Budget::unlimited()),
            region: cx.job_region(),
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

struct WakeLog(u16, Arc<Mutex<Vec<u16>>>);
impl std::task::Wake for WakeLog {
    fn wake(self: Arc<Self>) {
        self.1.lock().push(self.0);
    }
}

#[test]
fn stop_wakes_listeners_in_port_order() {
    let log = Arc::new(Mutex::new(Vec::new()));
    let inside = log.clone();
    let kept = Arc::new(Mutex::new(Vec::new()));
    let listeners = kept.clone();
    block_on(run(Seed::from_u64(1), |fcx| async move {
        let (_raw, side) = pair();
        let ep = endpoint(&fcx, side, "10.0.0.1".parse()?);
        for port in [9000, 80, 443, 22, 8080] {
            let listener = ep.listen(port)?;
            *listener.ready.lock() = Some(Waker::from(Arc::new(WakeLog(port, inside.clone()))));
            listeners.lock().push(listener);
        }
        fcx.cancel();
        Ok(())
    }))
    .unwrap();
    assert_eq!(*log.lock(), [22, 80, 443, 8080, 9000]);
}

#[test]
fn local_reset_wakes_watches_before_rst_egress() {
    for reset in 0..3 {
        block_on(lab(Seed::from_u64(1), move |fcx| async move {
            let (a, b) = pair();
            let server = endpoint(&fcx, a, "10.0.0.1".parse().unwrap());
            let client = endpoint(&fcx, b, "10.0.0.2".parse().unwrap());
            let mut listener = server.listen(80)?;
            let _client = fcx
                .run(client.connect(&fcx, "10.0.0.1:80".parse().unwrap()))
                .await?;
            let conn = fcx.run(listener.accept(&fcx)).await?;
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
            fcx.cancel();
            Ok(())
        }))
        .unwrap();
    }
}

#[test]
fn an_explicit_reset_survives_the_last_frontend_handle() {
    for consuming in [false, true] {
        block_on(lab(Seed::from_u64(19), move |fcx| async move {
            let (mut wire, listener, conn, _, _) = raw_connection(&fcx).await;
            let watch = conn.gone_watch();
            drop(listener);
            if consuming {
                conn.reset();
            } else {
                drop(conn);
                watch.reset();
            }
            let packet = fcx.recv(&mut wire).await?;
            let header = Header::parse_whole(&packet).expect("the connection emitted IP");
            let tcp = &packet[header.payload];
            assert_ne!(tcp[13] & 4, 0, "the explicit reset reaches the peer");
            assert_eq!(
                tcp[13] & 1,
                0,
                "dropping the stream did not emit a FIN first"
            );
            assert!(
                watch
                    .poll_gone(&mut Context::from_waker(Waker::noop()))
                    .is_ready()
            );
            Ok(())
        }))
        .unwrap();
    }
}

#[test]
fn wakers_run_once_the_endpoint_is_unlocked() {
    use std::sync::atomic::{AtomicUsize, Ordering::SeqCst};
    struct Probe {
        shared: std::sync::Weak<Mutex<Listening>>,
        machine: WeakMachine,
        watch: super::super::GoneWatch,
        woken: AtomicUsize,
        while_locked: AtomicUsize,
    }
    impl std::task::Wake for Probe {
        fn wake(self: Arc<Self>) {
            self.wake_by_ref();
        }
        fn wake_by_ref(self: &Arc<Self>) {
            self.woken.fetch_add(1, SeqCst);
            assert!(
                self.machine
                    .upgrade()
                    .unwrap()
                    .is_reserved(Protocol::Tcp, 80)
            );
            let _ = self
                .watch
                .poll_gone(&mut Context::from_waker(Waker::noop()));
            if let Some(shared) = self.shared.upgrade()
                && shared.try_lock().is_none()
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
        let mut c = fcx
            .run(client.connect(&fcx, "10.0.0.1:80".parse().unwrap()))
            .await?;
        let mut s = fcx.run(listener.accept(&fcx)).await?;
        let probe = Arc::new(Probe {
            shared: Arc::downgrade(&listener.state),
            machine: server.machine.downgrade(),
            watch: s.gone_watch(),
            woken: AtomicUsize::new(0),
            while_locked: AtomicUsize::new(0),
        });
        let waker = Waker::from(probe.clone());
        let mut buf = [0u8; 4];
        // The read waits on the probe, not the task's waker, so the test sees
        // whether the endpoint wakes it while it holds its lock.
        let read = fcx.poll_unless_cancelled(&mut Context::from_waker(&waker), |env| {
            s.poll_read(env, &mut buf)
        });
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

#[derive(Clone)]
struct Snapshot {
    held: usize,
    recv: usize,
    send: usize,
    state: smoltcp::socket::tcp::State,
    timeout: Option<smoltcp::time::Duration>,
    waiting: Option<(smoltcp::socket::tcp::State, Waker)>,
}
type Observations = Arc<Mutex<std::collections::BTreeMap<SocketAddr, Snapshot>>>;
struct Observed {
    tcp: TcpLayer,
    peer: SocketAddr,
    observations: Observations,
}
impl Observed {
    fn observe(&self) {
        let socket = &self.tcp.socket;
        let wake = {
            let mut observations = self.observations.lock();
            let mut waiting = observations
                .get_mut(&self.peer)
                .and_then(|old| old.waiting.take());
            let wake = if waiting
                .as_ref()
                .is_some_and(|(state, _)| *state == socket.state())
            {
                waiting.take().map(|(_, waker)| waker)
            } else {
                None
            };
            observations.insert(
                self.peer,
                Snapshot {
                    held: socket.held(),
                    recv: socket.recv_capacity(),
                    send: socket.send_capacity(),
                    state: socket.state(),
                    timeout: socket.timeout(),
                    waiting,
                },
            );
            wake
        };
        if let Some(waker) = wake {
            waker.wake();
        }
    }
}
impl Drop for Observed {
    fn drop(&mut self) {
        self.observations.lock().remove(&self.peer);
    }
}
impl fictionet_buf::Audit for Observed {
    fn audit(&self, held: &mut fictionet::stdlib::layer::Held) {
        self.tcp.audit(held);
    }
}
impl Transport for Observed {
    fn keep_alive(&mut self, duration: Option<Duration>) {
        self.tcp.keep_alive(duration);
    }
    fn state(&self) -> smoltcp::socket::tcp::State {
        self.tcp.state()
    }
    fn failure(&self) -> Option<ConnError> {
        self.tcp.failure()
    }
    fn handshake(&self) -> Option<&Handshake> {
        self.tcp.handshake()
    }
}
use fictionet::stdlib::layer::{Admit, CommandOf, Env as LayerEnv, EventOf, Layer};
impl Layer for Observed {
    type Lower = <TcpLayer as Layer>::Lower;
    type Upper = <TcpLayer as Layer>::Upper;
    type Report = <TcpLayer as Layer>::Report;
    type Timer = <TcpLayer as Layer>::Timer;
    type Work = <TcpLayer as Layer>::Work;
    type Done = <TcpLayer as Layer>::Done;
    type Error = <TcpLayer as Layer>::Error;
    fn on_event(
        &mut self,
        env: &mut LayerEnv<'_, ()>,
        value: EventOf<Self::Lower>,
    ) -> Result<Admit<EventOf<Self::Lower>>, Self::Error> {
        let result = self.tcp.on_event(env, value);
        self.observe();
        result
    }
    fn on_command(
        &mut self,
        env: &mut LayerEnv<'_, ()>,
        value: CommandOf<Self::Upper>,
    ) -> Result<Admit<CommandOf<Self::Upper>>, Self::Error> {
        let result = self.tcp.on_command(env, value);
        self.observe();
        result
    }
    fn on_timer(&mut self, env: &mut LayerEnv<'_, ()>, timer: ()) -> Result<(), Self::Error> {
        let result = self.tcp.on_timer(env, timer);
        self.observe();
        result
    }
    fn on_done(
        &mut self,
        env: &mut LayerEnv<'_, ()>,
        value: Self::Done,
    ) -> Result<(), Self::Error> {
        let result = self.tcp.on_done(env, value);
        self.observe();
        result
    }
    fn advance(&mut self, env: &mut LayerEnv<'_, ()>) -> Result<bool, Self::Error> {
        let result = self.tcp.advance(env);
        self.observe();
        result
    }
    fn take_command(&mut self, env: &mut LayerEnv<'_, ()>) -> Option<CommandOf<Self::Lower>> {
        let result = self.tcp.take_command(env);
        self.observe();
        result
    }
    fn take_event(&mut self, env: &mut LayerEnv<'_, ()>) -> Option<EventOf<Self::Upper>> {
        let result = self.tcp.take_event(env);
        self.observe();
        result
    }
    fn take_urgent(&mut self, env: &mut LayerEnv<'_, ()>) -> Option<EventOf<Self::Upper>> {
        let result = self.tcp.take_urgent(env);
        self.observe();
        result
    }
    fn take_work(&mut self, env: &mut LayerEnv<'_, ()>) -> Option<Self::Work> {
        self.tcp.take_work(env)
    }
    fn is_terminal(&self) -> bool {
        self.tcp.is_terminal()
    }
}
fn observed(fcx: &Cx, end: End, addr: IpAddr, options: Options) -> (Endpoint, Observations) {
    let observations = Observations::default();
    let out = observations.clone();
    let machine = MachineHandle::new(fcx, addr);
    let factory = Factory::new(move |opening| {
        let layer = Observed {
            tcp: opening.tcp,
            peer: opening.flow.remote,
            observations: out.clone(),
        };
        layer.observe();
        layer
    });
    let endpoint = Endpoint::staged(fcx, machine.clone(), options, &factory);
    Prepared {
        machine,
        inner: Some(end),
    }
    .start(fcx);
    (endpoint, observations)
}
fn held(observations: &Observations) -> usize {
    observations.lock().values().map(|socket| socket.held).sum()
}
#[test]
fn options_set_the_buffers_of_every_connection() {
    assert_eq!(Options::default().buffer(1).buffer, MIN_BUFFER);
    assert_eq!(Options::default().buffer(usize::MAX).buffer, MAX_BUFFER);
    for size in [MIN_BUFFER, 1 << 20] {
        let result = block_on(run(fictionet::Seed::random(), move |fcx| async move {
            let (a, b) = pair();
            let options = Options::default().buffer(size);
            let (server, server_sockets) = observed(&fcx, a, "10.0.0.1".parse().unwrap(), options);
            let (client, client_sockets) = observed(&fcx, b, "10.0.0.2".parse().unwrap(), options);
            let mut listener = server.listen(80)?;
            let mut c = fcx
                .run(client.connect(&fcx, "10.0.0.1:80".parse().unwrap()))
                .await?;
            let mut s = fcx.run(listener.accept(&fcx)).await?;
            for sockets in [&server_sockets, &client_sockets] {
                let sockets = sockets.lock();
                assert_eq!(sockets.len(), 1);
                let socket = sockets.values().next().unwrap();
                assert_eq!(socket.recv, size);
                assert_eq!(socket.send, size);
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

#[test]
fn quiet_connections_hold_no_buffers() {
    let result = block_on(lab(Seed::from_u64(1), |fcx| async move {
        let (a, b) = pair();
        let (server, server_sockets) =
            observed(&fcx, a, "10.0.0.1".parse().unwrap(), Options::default());
        let (client, client_sockets) =
            observed(&fcx, b, "10.0.0.2".parse().unwrap(), Options::default());
        let mut listener = server.listen(80)?;
        let mut c = fcx
            .run(client.connect(&fcx, "10.0.0.1:80".parse().unwrap()))
            .await?;
        let mut s = fcx.run(listener.accept(&fcx)).await?;
        // A fresh connection retains nothing.
        assert_eq!(held(&server_sockets), 0);
        assert_eq!(held(&client_sockets), 0);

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
            while held(&server_sockets) != 0 || held(&client_sockets) != 0 {
                assert!(
                    fcx.now() < deadline,
                    "quiet connections kept chunks: server {}, client {}",
                    held(&server_sockets),
                    held(&client_sockets)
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

/// Dropping a connection applies the configured orphan timeout.
#[test]
fn a_dropped_connection_uses_the_orphan_timeout() {
    let result = block_on(run(fictionet::Seed::random(), |fcx| async move {
        let (a, b) = pair();
        let (server, sockets) = observed(&fcx, a, "10.0.0.1".parse().unwrap(), Options::default());
        let client = endpoint(&fcx, b, "10.0.0.2".parse().unwrap());
        let mut listener = server.listen(80)?;
        let _c = fcx
            .run(client.connect(&fcx, "10.0.0.1:80".parse().unwrap()))
            .await?;
        let s = fcx.run(listener.accept(&fcx)).await?;
        let peer = s.peer_addr();
        assert_eq!(
            sockets.lock()[&peer].timeout,
            Some(super::super::TIMEOUT.into())
        );
        drop(s);
        fcx.sleep(Duration::from_millis(50)).await?;
        let st = sockets.lock();
        assert_eq!(
            st[&peer].state,
            smoltcp::socket::tcp::State::FinWait2,
            "the client never closes its side"
        );
        assert_eq!(
            st[&peer].timeout,
            Some(super::super::Settings::default().orphan_timeout.into())
        );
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
        let (server, sockets) =
            observed(&fcx, side, "10.0.0.1".parse().unwrap(), Options::default());
        let mut listener = server.listen(80)?;
        let to: SocketAddr = "10.0.0.1:80".parse().unwrap();
        let peer: SocketAddr = "10.0.0.2:3000".parse().unwrap();
        raw.send(segment(peer, to, 7, 0, 0x02));
        let isn = syn_ack_isn(&mut raw, &fcx, 3000).await;
        raw.send(segment(peer, to, 8, isn.wrapping_add(1), 0x10));
        let conn = fcx.run(listener.accept(&fcx)).await?;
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
        let open = || sockets.lock().contains_key(&peer);
        assert!(open(), "FIN-WAIT-2 for now");
        // A bare ACK every 50 seconds, for two and a half minutes.
        for _ in 0..3 {
            fcx.sleep(Duration::from_secs(50)).await?;
            raw.send(segment(peer, to, 8, acked, 0x10));
        }
        fcx.sleep(Duration::from_millis(10)).await?;
        assert!(!open(), "forgotten at the orphan deadline");
        // Data now gets a RST: there is no connection.
        raw.send(data_segment(peer, to, 8, acked, 0x18, b"x"));
        let p = fcx.recv(&mut raw).await?;
        let t = Header::parse_whole(&p[..])
            .unwrap()
            .payload(&p[..])
            .to_vec();
        assert_eq!(t[13] & 0x04, 0x04, "a RST, received {t:02x?}");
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
fn stop_wakes_watches_with_retained_connection() {
    block_on(lab(Seed::from_u64(1), |fcx| async move {
        let (mut raw, side) = pair();
        let server = endpoint(&fcx, side, "10.0.0.1".parse()?);
        let mut listener = server.listen(80)?;
        let local: SocketAddr = "10.0.0.1:80".parse()?;
        let peer: SocketAddr = "10.0.0.2:3000".parse()?;
        raw.send(segment(peer, local, 7, 0, 2));
        let sequence = syn_ack_isn(&mut raw, &fcx, peer.port()).await;
        raw.send(segment(peer, local, 8, sequence.wrapping_add(1), 16));
        let mut conn = fcx.run(listener.accept(&fcx)).await?;
        let watches = [conn.gone_watch(), conn.gone_watch()];
        let log = Arc::new(Mutex::new(Vec::new()));
        for (index, watch) in watches.iter().enumerate() {
            let waker = Waker::from(Arc::new(WakeLog(index as u16, log.clone())));
            assert!(
                watch
                    .poll_gone(&mut Context::from_waker(&waker))
                    .is_pending()
            );
        }
        drop(raw);
        std::future::poll_fn(|cx| conn.gone_watch().poll_gone(cx)).await;
        assert_eq!(*log.lock(), [0, 1]);
        let cx = &mut Context::from_waker(Waker::noop());
        for watch in watches {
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
        fcx.cancel();
        Ok(())
    }))
    .unwrap();
}

#[test]
fn abort_peers_wakes_connections_in_socket_order() {
    block_on(lab(Seed::from_u64(1), |fcx| async move {
        let (mut raw, side) = pair();
        let ep = endpoint(&fcx, side, "10.0.0.1".parse()?);
        let mut listener = ep.listen(80)?;
        let local: SocketAddr = "10.0.0.1:80".parse()?;
        let log = Arc::new(Mutex::new(Vec::new()));
        let mut connections = Vec::new();
        for port in [9000, 80, 443, 22, 8080] {
            let peer = SocketAddr::new("10.0.0.2".parse()?, port);
            raw.send(segment(peer, local, 7, 0, 2));
            let sequence = syn_ack_isn(&mut raw, &fcx, port).await;
            raw.send(segment(peer, local, 8, sequence.wrapping_add(1), 16));
            let conn = fcx.run(listener.accept(&fcx)).await?;
            let waker = Waker::from(Arc::new(WakeLog(port, log.clone())));
            assert!(
                conn.gone_watch()
                    .poll_gone(&mut Context::from_waker(&waker))
                    .is_pending()
            );
            connections.push(conn);
        }
        ep.abort_peers(|peer| peer == "10.0.0.2".parse::<IpAddr>().unwrap());
        assert_eq!(*log.lock(), [9000, 80, 443, 22, 8080]);
        fcx.cancel();
        Ok(())
    }))
    .unwrap();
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
/// waves run beside the connections that survived; then every
/// connection still open is aborted. Returns what it saw.
fn churn(seed: u64) -> Seen {
    let seen = Arc::new(Mutex::new(Seen::default()));
    let log = seen.clone();
    block_on(lab(Seed::from_u64(seed), move |fcx| async move {
        let (a, b) = pair();
        let (server, server_sockets) = observed(
            &fcx,
            tap(&fcx, a, true, log.clone()),
            "10.0.0.1".parse().unwrap(),
            Options::default(),
        );
        let (client, client_sockets) = observed(
            &fcx,
            tap(&fcx, b, false, log.clone()),
            "10.0.0.2".parse().unwrap(),
            Options::default(),
        );
        let mut listener = server.listen(80)?;
        let mut kept = Vec::new();
        let mut opened = 0;
        for wave in 0..4 {
            let mut tasks = Vec::new();
            for k in 0..12 {
                let mut c = fcx
                    .run(client.connect(&fcx, "10.0.0.1:80".parse().unwrap()))
                    .await?;
                let mut s = fcx.run(listener.accept(&fcx)).await?;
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
        let live = fcx.run.state(|state| state.transport_connections.len());
        assert!(
            live < 2 * opened,
            "{live} live transports after {opened} pairs: closed connections must retire"
        );
        assert_eq!(
            held(&server_sockets),
            0,
            "finished transfers release their buffers"
        );
        assert_eq!(
            held(&client_sockets),
            0,
            "finished transfers release their buffers"
        );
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

/// Repeated native allocations and retirements preserve the same packet
/// and application event order when replaying the same world.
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

async fn socket_state(
    sockets: &Observations,
    peer: SocketAddr,
    state: smoltcp::socket::tcp::State,
) {
    std::future::poll_fn(|cx| {
        let mut sockets = sockets.lock();
        let socket = sockets.get_mut(&peer).expect("the transport remains live");
        if socket.state == state {
            Poll::Ready(())
        } else {
            socket.waiting = Some((state, cx.waker().clone()));
            Poll::Pending
        }
    })
    .await
}

async fn raw_connection(fcx: &Cx) -> (End, Listener, TcpConnection, Observations, u32) {
    let (mut raw, side) = pair();
    let local: SocketAddr = "10.0.0.1:80".parse().unwrap();
    let peer: SocketAddr = "10.0.0.2:3000".parse().unwrap();
    let (server, sockets) = observed(fcx, side, local.ip(), Options::default());
    let mut listener = server.listen(80).unwrap();
    raw.send(segment(peer, local, 7, 0, 2));
    let sequence = syn_ack_isn(&mut raw, fcx, peer.port()).await;
    raw.send(segment(peer, local, 8, sequence.wrapping_add(1), 16));
    let connection = fcx.run(listener.accept(fcx)).await.unwrap();
    (raw, listener, connection, sockets, sequence)
}

async fn next_fin(fcx: &Cx, raw: &mut End) {
    loop {
        let packet = fcx.recv(raw).await.unwrap();
        if Header::parse_whole(&packet).unwrap().payload(&packet)[13] & 1 != 0 {
            return;
        }
    }
}

#[test]
fn a_connection_that_times_out_is_gone_with_its_handle_open() {
    block_on(lab(Seed::from_u64(1), |fcx| async move {
        let (_raw, _listener, mut conn, _sockets, _) = raw_connection(&fcx).await;
        let token = Arc::new(());
        conn.hold_until_gone(Box::new(token.clone()));
        fcx.until_cancelled(conn.write_all(&pattern(100, 4)))
            .await?;
        std::future::poll_fn(|cx| conn.gone_watch().poll_gone(cx)).await;
        assert!(
            fcx.until_cancelled(conn.read(&mut [0])).await.is_err(),
            "the timed-out connection is reset"
        );
        assert_eq!(Arc::strong_count(&token), 1, "what it held is let go");
        fcx.cancel();
        Ok(())
    }))
    .unwrap();
}

#[test]
fn an_open_handle_in_time_wait_lets_go_of_what_it_held() {
    block_on(lab(Seed::from_u64(1), |fcx| async move {
        let (mut raw, _listener, mut conn, sockets, sequence) = raw_connection(&fcx).await;
        let token = Arc::new(());
        conn.hold_until_gone(Box::new(token.clone()));
        fcx.until_cancelled(conn.shutdown()).await?;
        next_fin(&fcx, &mut raw).await;
        raw.send(segment(
            conn.peer_addr(),
            conn.local_addr(),
            8,
            sequence.wrapping_add(2),
            17,
        ));
        std::future::poll_fn(|cx| conn.gone_watch().poll_gone(cx)).await;
        assert_eq!(
            sockets.lock()[&conn.peer_addr()].state,
            smoltcp::socket::tcp::State::TimeWait
        );
        assert_eq!(Arc::strong_count(&token), 1, "what it held is let go");
        fcx.cancel();
        Ok(())
    }))
    .unwrap();
}

#[test]
fn a_hold_after_the_peers_reset_is_let_go_at_once() {
    block_on(lab(Seed::from_u64(1), |fcx| async move {
        let (mut raw, _listener, conn, _sockets, sequence) = raw_connection(&fcx).await;
        raw.send(segment(
            conn.peer_addr(),
            conn.local_addr(),
            8,
            sequence.wrapping_add(1),
            20,
        ));
        std::future::poll_fn(|cx| conn.gone_watch().poll_gone(cx)).await;
        let token = Arc::new(());
        conn.hold_until_gone(Box::new(token.clone()));
        assert_eq!(
            Arc::strong_count(&token),
            1,
            "a gone connection keeps nothing"
        );
        fcx.cancel();
        Ok(())
    }))
    .unwrap();
}

#[test]
fn a_stop_lets_go_of_what_open_handles_held() {
    block_on(lab(Seed::from_u64(1), |fcx| async move {
        let (raw, _listener, conn, _sockets, _) = raw_connection(&fcx).await;
        let token = Arc::new(());
        conn.hold_until_gone(Box::new(token.clone()));
        drop(raw);
        std::future::poll_fn(|cx| conn.gone_watch().poll_gone(cx)).await;
        assert_eq!(Arc::strong_count(&token), 1, "what it held is let go");
        fcx.cancel();
        Ok(())
    }))
    .unwrap();
}

#[test]
fn an_abort_lets_go_of_what_the_connection_held() {
    block_on(lab(Seed::from_u64(1), |fcx| async move {
        let (_raw, _listener, conn, _sockets, _) = raw_connection(&fcx).await;
        let token = Arc::new(());
        conn.hold_until_gone(Box::new(token.clone()));
        let watch = conn.gone_watch();
        watch.reset();
        assert!(
            watch
                .poll_gone(&mut Context::from_waker(Waker::noop()))
                .is_ready()
        );
        assert_eq!(Arc::strong_count(&token), 1, "what it held is let go");
        fcx.cancel();
        Ok(())
    }))
    .unwrap();
}

#[test]
fn a_closed_handles_connection_counts_until_it_retires() {
    block_on(lab(Seed::from_u64(1), |fcx| async move {
        let (mut raw, _listener, conn, sockets, sequence) = raw_connection(&fcx).await;
        let local = conn.local_addr();
        let peer = conn.peer_addr();
        let token = Arc::new(());
        conn.hold_until_gone(Box::new(token.clone()));
        let watch = conn.gone_watch();
        drop(conn);
        next_fin(&fcx, &mut raw).await;
        raw.send(segment(peer, local, 8, sequence.wrapping_add(2), 16));
        socket_state(&sockets, peer, smoltcp::socket::tcp::State::FinWait2).await;
        assert!(
            watch
                .poll_gone(&mut Context::from_waker(Waker::noop()))
                .is_pending(),
            "a closing connection is not gone"
        );
        assert_eq!(
            Arc::strong_count(&token),
            2,
            "a closing connection still counts"
        );
        raw.send(segment(peer, local, 8, sequence.wrapping_add(2), 17));
        std::future::poll_fn(|cx| watch.poll_gone(cx)).await;
        assert_eq!(Arc::strong_count(&token), 1, "what it held is let go");
        fcx.cancel();
        Ok(())
    }))
    .unwrap();
}

#[test]
fn an_abort_after_time_wait_sends_nothing() {
    block_on(lab(Seed::from_u64(1), |fcx| async move {
        let (mut raw, _listener, mut conn, sockets, sequence) = raw_connection(&fcx).await;
        fcx.until_cancelled(conn.shutdown()).await?;
        next_fin(&fcx, &mut raw).await;
        raw.send(segment(
            conn.peer_addr(),
            conn.local_addr(),
            8,
            sequence.wrapping_add(2),
            17,
        ));
        std::future::poll_fn(|cx| conn.gone_watch().poll_gone(cx)).await;
        assert_eq!(
            sockets.lock()[&conn.peer_addr()].state,
            smoltcp::socket::tcp::State::TimeWait
        );
        conn.gone_watch().reset();
        // A SYN to a closed port gives a reply after any queued reset.
        let barrier = SocketAddr::new(conn.local_addr().ip(), 81);
        raw.send(segment(conn.peer_addr(), barrier, 31, 0, 2));
        loop {
            let packet = fcx.recv(&mut raw).await?;
            let tcp = Header::parse_whole(&packet).unwrap().payload(&packet);
            let port = u16::from_be_bytes([tcp[0], tcp[1]]);
            if port == 81 {
                break;
            }
            assert_eq!(tcp[13] & 4, 0, "a connection in TIME-WAIT is not reset");
        }
        assert_eq!(
            sockets.lock()[&conn.peer_addr()].state,
            smoltcp::socket::tcp::State::TimeWait
        );
        fcx.cancel();
        Ok(())
    }))
    .unwrap();
}

#[test]
fn a_connection_reset_before_it_is_accepted_opens_gone() {
    block_on(lab(Seed::from_u64(1), |fcx| async move {
        let (mut raw, side) = pair();
        let local: SocketAddr = "10.0.0.1:80".parse()?;
        let peer: SocketAddr = "10.0.0.2:3000".parse()?;
        let server = endpoint(&fcx, side, local.ip());
        let mut listener = server.listen(80)?;
        raw.send(segment(peer, local, 7, 0, 2));
        let sequence = syn_ack_isn(&mut raw, &fcx, peer.port()).await;
        raw.send(segment(peer, local, 8, sequence.wrapping_add(1), 16));
        raw.send(segment(peer, local, 8, sequence.wrapping_add(1), 20));
        let pending = server
            .records
            .lock()
            .iter()
            .find_map(WeakRecord::upgrade)
            .expect("the SYN made a connection");
        let pending = super::super::GoneWatch { record: pending };
        std::future::poll_fn(|cx| pending.poll_gone(cx)).await;
        let connection = fcx.run(listener.accept(&fcx)).await?;
        assert!(
            connection
                .gone_watch()
                .poll_gone(&mut Context::from_waker(Waker::noop()))
                .is_ready(),
            "a reset backlog entry opens gone"
        );
        fcx.cancel();
        Ok(())
    }))
    .unwrap();
}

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
fn a_syn_for_a_reset_connection_still_held_is_not_taken_by_a_listener() {
    block_on(lab(Seed::from_u64(1), |fcx| async move {
        let (mut raw, _listener, connection, sockets, sequence) = raw_connection(&fcx).await;
        let local = connection.local_addr();
        let peer = connection.peer_addr();
        raw.send(segment(peer, local, 8, sequence.wrapping_add(1), 20));
        std::future::poll_fn(|cx| connection.gone_watch().poll_gone(cx)).await;
        assert_eq!(
            sockets.lock()[&peer].state,
            smoltcp::socket::tcp::State::Closed
        );
        let held = fcx.run.state(|state| state.transport_connections.len());
        assert_eq!(held, 1, "the held connection still owns its tuple");
        raw.send(segment(peer, local, 9000, 0, 2));
        // This reply follows processing the SYN for the held tuple.
        raw.send(segment(peer, SocketAddr::new(local.ip(), 81), 31, 0, 2));
        loop {
            let packet = fcx.recv(&mut raw).await?;
            let tcp = Header::parse_whole(&packet).unwrap().payload(&packet);
            if u16::from_be_bytes([tcp[0], tcp[1]]) == 81 {
                break;
            }
            assert_ne!(tcp[13] & 0x12, 0x12, "no listener answers a held tuple");
        }
        assert_eq!(
            sockets.lock().len(),
            1,
            "no replacement transport was constructed"
        );
        assert_eq!(
            sockets.lock()[&peer].state,
            smoltcp::socket::tcp::State::Closed
        );
        assert_eq!(
            fcx.run.state(|state| state.transport_connections.len()),
            held
        );
        fcx.cancel();
        Ok(())
    }))
    .unwrap();
}
