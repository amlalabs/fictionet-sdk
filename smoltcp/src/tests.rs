use std::vec::Vec;

use crate::iface::{Config, Context, InitialSeq, SocketSet};
use crate::socket::tcp::{DispatchMode, HEADROOM, Socket, State};
use crate::time::Instant;
use crate::wire::{IpAddress, IpEndpoint, IpRepr, TcpRepr};
use fictionet_buf::Stream;
use fictionet_core::{Buffer, Heap, Mem, Packet, Size};

type TestResult<T = ()> = Result<T, &'static str>;

fn sequence(_: IpEndpoint, _: IpEndpoint, _: Instant, stream: &mut Stream) -> u32 {
    stream.random_u64() as u32
}

fn context(address: IpAddress) -> TestResult<Context> {
    Context::new(
        Config {
            ip_addr: address,
            initial_seq: sequence as InitialSeq,
        },
        1500,
        Instant::ZERO,
    )
    .ok_or("context")
}

fn buffer(mem: &mut Mem<Heap>, bytes: &[u8]) -> TestResult<Buffer> {
    let mut buffer = mem.grant(mem.root(), Size::Large).ok_or("buffer")?;
    if !mem.leave_front(&mut buffer, HEADROOM) || mem.append(&mut buffer, bytes) != bytes.len() {
        mem.free(buffer);
        return Err("payload did not fit");
    }
    Ok(buffer)
}

#[derive(Debug, PartialEq, Eq)]
struct Emission {
    ip: IpRepr,
    header: TcpRepr<'static>,
    options: Vec<u8>,
    payload: Vec<u8>,
}

fn transfer(
    source: &mut Socket,
    destination: &mut Socket,
    cx: &mut Context,
    mem: &mut Mem<Heap>,
    stream: &mut Stream,
    trace: &mut Vec<Emission>,
) -> TestResult {
    let mut reply: Option<(IpRepr, TcpRepr<'static>)> = None;
    source.dispatch(cx, DispatchMode::All, mem, |cx, mem, (ip, repr, piece)| {
        let payload = match piece {
            Some(piece) => piece.share(mem, mem.root()).ok_or("share")?,
            None => buffer(mem, repr.payload)?,
        };
        trace.push(Emission {
            ip: ip.clone(),
            header: repr.with_parts(&[], &[]),
            options: repr.extra.to_vec(),
            payload: mem.bytes(&payload).to_vec(),
        });
        let mut packet = Packet::new((), mem.root());
        if let Err(payload) = packet.push_back(mem, payload) {
            mem.free(payload);
            packet.free(mem);
            return Err("chain storage");
        }
        reply = destination.process(cx, &ip, &repr, repr.extra, &packet, mem, stream);
        packet.free(mem);
        Ok(())
    })?;
    if let Some((ip, repr)) = reply {
        trace.push(Emission {
            ip: ip.clone(),
            header: repr.with_parts(&[], &[]),
            options: repr.extra.to_vec(),
            payload: repr.payload.to_vec(),
        });
        let payload = buffer(mem, repr.payload)?;
        let mut packet = Packet::new((), mem.root());
        if let Err(payload) = packet.push_back(mem, payload) {
            mem.free(payload);
            packet.free(mem);
            return Err("chain storage");
        }
        source.process(cx, &ip, &repr, repr.extra, &packet, mem, stream);
        packet.free(mem);
    }
    mem.audit().map_err(|_| "accounting")
}

fn exchange(stream: &mut Stream) -> TestResult<Vec<Emission>> {
    let mut mem = Mem::heap(1 << 20);
    let root = mem.root();
    let account = mem.open(root, 1 << 19).ok_or("account")?;
    let local = IpEndpoint::new(core::net::Ipv4Addr::new(192, 0, 2, 1).into(), 1234);
    let remote = IpEndpoint::new(core::net::Ipv4Addr::new(192, 0, 2, 2).into(), 80);
    let mut cx = context(local.addr)?;
    let mut client = Socket::new(8192, 8192, account, &mut mem).ok_or("client")?;
    let mut server = Socket::new(8192, 8192, account, &mut mem).ok_or("server")?;
    server.set_ack_delay(None);
    client.set_nagle_enabled(false);
    server.listen(remote, &mut mem).map_err(|_| "listen")?;
    client
        .connect(&mut cx, remote, local, &mut mem, stream)
        .map_err(|_| "connect")?;
    let mut trace = Vec::new();
    transfer(
        &mut client,
        &mut server,
        &mut cx,
        &mut mem,
        stream,
        &mut trace,
    )?;
    transfer(
        &mut server,
        &mut client,
        &mut cx,
        &mut mem,
        stream,
        &mut trace,
    )?;
    transfer(
        &mut client,
        &mut server,
        &mut cx,
        &mut mem,
        stream,
        &mut trace,
    )?;
    assert_eq!(client.state(), State::Established);
    assert_eq!(server.state(), State::Established);

    let first = [17; 512];
    let second = [93; 512];
    let payload = buffer(&mut mem, &first)?;
    client.push(payload, &mut mem).map_err(|_| "send")?;
    let payload = buffer(&mut mem, &second)?;
    client.push(payload, &mut mem).map_err(|_| "send")?;
    let retained = client.held(&mem);
    let (mut copied_mem, copied_client) = mem.fork(&client);
    assert!(
        client
            .stored()
            .zip(copied_client.stored())
            .all(|(original, copied)| {
                original == copied && mem.bytes(original) == copied_mem.bytes(copied)
            })
    );
    copied_client.dispose(&mut copied_mem);
    assert!(client.held(&mem) == retained && copied_mem.audit().is_ok());
    transfer(
        &mut client,
        &mut server,
        &mut cx,
        &mut mem,
        stream,
        &mut trace,
    )?;
    transfer(
        &mut client,
        &mut server,
        &mut cx,
        &mut mem,
        stream,
        &mut trace,
    )?;
    transfer(
        &mut server,
        &mut client,
        &mut cx,
        &mut mem,
        stream,
        &mut trace,
    )?;
    assert!(client.held(&mem) < retained);
    let mut received = Vec::new();
    while let Some(payload) = server.pop(73, &mut mem).map_err(|_| "receive")? {
        received.extend_from_slice(mem.bytes(&payload));
        mem.free(payload);
    }
    assert!(received.iter().copied().eq(first.into_iter().chain(second)));
    assert!(client.send_queue() == 0 && server.recv_queue() == 0);
    client.close();
    transfer(
        &mut client,
        &mut server,
        &mut cx,
        &mut mem,
        stream,
        &mut trace,
    )?;
    transfer(
        &mut server,
        &mut client,
        &mut cx,
        &mut mem,
        stream,
        &mut trace,
    )?;
    assert_eq!(server.state(), State::CloseWait);
    client.dispose(&mut mem);
    server.dispose(&mut mem);
    assert_eq!(mem.used(account), 0);
    assert!(mem.audit().is_ok());
    Ok(trace)
}

#[test]
fn replaying_a_stream_replays_the_exchange() -> TestResult {
    let stream = Stream::new([37; 32]);
    let mut first = stream.clone();
    let mut second = stream.clone();
    let first_output = exchange(&mut first)?;
    let second_output = exchange(&mut second)?;
    assert_eq!(first_output, second_output);
    assert_eq!(first.random_u64(), second.random_u64());
    Ok(())
}

#[test]
fn shared_and_stale_buffers_refuse_writes() -> TestResult {
    let mut mem = Mem::heap(16384);
    let account = mem.open(mem.root(), 4096).ok_or("account")?;
    let mut original = buffer(&mut mem, b"shared payload")?;
    assert!(mem.adopt(&original, account));
    assert!(mem.bytes_mut(&original).is_some());
    let shared = mem.share(&original, mem.root()).ok_or("share")?;
    assert!(mem.bytes_mut(&original).is_none());
    assert!(mem.bytes_mut(&shared).is_none());
    mem.free(shared);
    original.skip(original.len());
    assert!(mem.bytes_mut(&original).is_some());
    let account = mem.holder(&original).ok_or("holder")?;
    mem.close(account);
    assert!(mem.bytes_mut(&original).is_none());
    mem.free(original);
    assert!(mem.audit().is_ok());
    Ok(())
}

#[test]
fn socket_slots_release_their_account() -> TestResult {
    let mut mem = Mem::heap(1 << 20);
    let account = mem.open(mem.root(), 1 << 19).ok_or("account")?;
    let mut set: SocketSet = SocketSet::new(account);
    let socket = Socket::new(4096, 4096, account, &mut mem).ok_or("socket")?;
    let handle = set.add(socket, &mut mem).map_err(|_| "slot")?;
    assert!(set.get(handle).is_some());
    assert!(set.changed().any(|changed| changed == handle));
    set.acknowledge_changed(handle);
    assert!(!set.changed().any(|changed| changed == handle));
    let (mut copy, copied) = mem.fork(&set);
    copied.dispose(&mut copy);
    assert_eq!(copy.used(account), 0);
    assert!(mem.used(account) > copy.used(account));
    set.dispose(&mut mem);
    assert_eq!(mem.used(account), 0);
    assert!(mem.audit().is_ok() && copy.audit().is_ok());
    Ok(())
}

#[test]
fn a_full_account_returns_the_uninserted_socket() -> TestResult {
    let mut mem = Mem::heap(1 << 20);
    let charge = core::mem::size_of::<Socket>();
    let account = mem.open(mem.root(), charge).ok_or("account")?;
    let mut set: SocketSet = SocketSet::new(account);
    let socket = Socket::new(4096, 4096, account, &mut mem).ok_or("socket")?;
    let before = mem.used(account);
    let socket = match set.add(socket, &mut mem) {
        Ok(_) => return Err("full account accepted a slot"),
        Err(socket) => socket,
    };
    assert!(set.iter().next().is_none());
    assert_eq!(mem.used(account), before);
    socket.dispose(&mut mem);
    set.dispose(&mut mem);
    assert_eq!(mem.used(account), 0);
    assert!(mem.audit().is_ok());
    Ok(())
}
