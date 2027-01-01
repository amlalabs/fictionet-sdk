//! The Rust network as the C calls see it, whichever memory it is on.
//!
//! `fnet_new` and `fnet_create` make networks of different types. A call
//! reaches either through [`Network`], so a program links the code of the
//! ones it makes and no other.
#![expect(
    clippy::result_large_err,
    reason = "a refused close hands the listener back to its record"
)]

use core::time::Duration;
use fictionet_core::{Address, Cidr, Endpoint, Time};
use fictionet_net::memory::{IpMemory, LinkMemory, TcpMemory, UdpMemory};
use fictionet_net::socket::tcp::{TcpBuffers, TcpOptions, TcpStatus};
use fictionet_net::socket::udp::{UdpBuffers, UdpError, UdpOptions, UdpStatus};
use fictionet_net::socket::{ListenEndpoint, LocalEndpoint};
use fictionet_net::{
    BootstrapSocket, BoundUdp, Net, PollResult, Route, RouteList, SocketError, TcpListener,
    TcpStream, UdpSocket,
};

use crate::args::Buffer;
use crate::device::Device;
use crate::error::Code;

/// Defines [`Network`]: each function once, with what it does on `$net`.
macro_rules! network {
    ($(fn $name:ident($net:ident $(, $arg:ident: $ty:ty)*) -> $out:ty { $value:expr })*) => {
        /// What a C call asks of the Rust network.
        pub trait Network {
            $(fn $name(&mut self $(, $arg: $ty)*) -> $out;)*
        }

        impl<TM, UM, LM, IM> Network for Net<TM, UM, LM, IM>
        where
            TM: TcpMemory + 'static,
            UM: UdpMemory + 'static,
            LM: LinkMemory + 'static,
            IM: IpMemory + 'static,
        {
            $(fn $name(&mut self $(, $arg: $ty)*) -> $out {
                let $net = self;
                $value
            })*
        }
    };
}

network! {
    fn poll(net, now: Time, device: &mut Device) -> PollResult { net.poll(now, device) }
    fn poll_delay(net, now: Time) -> Option<Duration> { Net::poll_delay(net, now) }
    fn set_addresses(net, list: &[Cidr]) -> Result<(), Code> {
        net.set_ip_addrs(list).map_err(|_| Code::Address)
    }
    fn route_list(net) -> RouteList { net.routes() }
    fn set_routes(net, list: &[Route]) -> Result<(), Code> {
        net.set_routes(list).map_err(|_| Code::RouteTableFull)
    }
    fn join(net, group: Address) -> bool { net.join_multicast_group(group).is_ok() }
    fn leave(net, group: Address) -> bool { net.leave_multicast_group(group).is_ok() }

    fn listen(
        net, local: ListenEndpoint, backlog: usize, buffers: TcpBuffers, options: TcpOptions
    ) -> Result<TcpListener, Code> {
        Ok(net.listen(local, backlog, buffers, options)?)
    }
    fn accept(net, listener: &mut TcpListener) -> Result<Option<TcpStream>, Code> {
        Ok(net.accept(listener)?)
    }
    fn is_listening(net, listener: &TcpListener) -> Result<bool, Code> {
        Ok(net.listener(listener).is_listening()?)
    }
    fn close_listener(net, listener: TcpListener) -> Result<(), (TcpListener, Code)> {
        net.close(listener).map_err(back)
    }

    fn connect(
        net, remote: Endpoint, local: LocalEndpoint, buffers: TcpBuffers, options: TcpOptions
    ) -> Result<TcpStream, Code> {
        Ok(net.connect(remote, local, buffers, options)?)
    }
    fn tcp_send(net, stream: &TcpStream, data: &[u8]) -> Result<usize, Code> {
        Ok(net.tcp_mut(stream).send(data)?)
    }
    fn tcp_recv(net, stream: &TcpStream, buf: Buffer) -> Result<usize, Code> {{
        // Refused as a look is, before the buffer is written.
        net.tcp(stream).peek(0)?;
        let mut buf = buf;
        Ok(net.tcp_mut(stream).recv(buf.open())?)
    }}
    fn tcp_peek_slice(net, stream: &TcpStream, buf: Buffer) -> Result<usize, Code> {{
        net.tcp(stream).peek(0)?;
        let mut buf = buf;
        Ok(net.tcp_mut(stream).peek_slice(buf.open())?)
    }}
    fn tcp_status(net, stream: &TcpStream) -> Result<TcpStatus, Code> {
        Ok(net.tcp(stream).status()?)
    }
    fn tcp_options(net, stream: &TcpStream) -> Result<TcpOptions, Code> {
        Ok(net.tcp(stream).options()?)
    }
    fn set_tcp_options(net, stream: &TcpStream, options: TcpOptions) -> Result<(), Code> {
        Ok(net.tcp_mut(stream).set_options(options)?)
    }
    fn tcp_shutdown(net, stream: &TcpStream) -> Result<(), Code> {
        Ok(net.tcp_mut(stream).shutdown()?)
    }
    fn tcp_close(net, stream: TcpStream) -> Result<(), (TcpStream, Code)> {
        net.close(stream).map_err(back)
    }
    fn tcp_abort(net, stream: TcpStream) -> Result<(), (TcpStream, Code)> {
        net.abort(stream).map_err(back)
    }
    fn tcp_reserve(net, stream: &TcpStream) -> Result<(*mut u8, usize), Code> {{
        let mut view = net.tcp_mut(stream);
        let room = view.reserve()?;
        Ok((room.as_mut_ptr(), room.len()))
    }}
    fn tcp_commit(net, stream: &TcpStream, n: usize) -> Result<(), Code> {
        Ok(net.tcp_mut(stream).commit(n)?)
    }
    fn tcp_peek(net, stream: &TcpStream, max: usize) -> Result<(*const u8, usize), Code> {{
        let view = net.tcp(stream);
        let ready = view.peek(max)?;
        Ok((ready.as_ptr(), ready.len()))
    }}
    fn tcp_consume(net, stream: &TcpStream, n: usize) -> Result<(), Code> {
        Ok(net.tcp_mut(stream).consume(n)?)
    }

    fn bind_udp(
        net, local: LocalEndpoint, buffers: UdpBuffers, options: UdpOptions
    ) -> Result<UdpSocket, Code> {
        Ok(net.bind_udp(local, buffers, options)?)
    }
    fn udp_send_to(net, socket: &UdpSocket, data: &[u8], to: Endpoint) -> Result<(), Code> {
        send_to(net, socket, data, to)
    }
    fn udp_recv_from(net, socket: &UdpSocket, buf: Buffer) -> Result<(usize, Endpoint), Code> {
        recv_from(net, socket, buf)
    }
    fn udp_status(net, socket: &UdpSocket) -> Result<UdpStatus, Code> {
        Ok(net.udp(socket).status()?)
    }
    fn udp_options(net, socket: &UdpSocket) -> Result<UdpOptions, Code> {
        Ok(net.udp(socket).options()?)
    }
    fn set_udp_options(net, socket: &UdpSocket, options: UdpOptions) -> Result<(), Code> {
        Ok(net.udp_mut(socket).set_options(options)?)
    }
    fn udp_take_error(net, socket: &UdpSocket) -> Result<Option<UdpError>, Code> {
        Ok(net.udp_mut(socket).take_error()?)
    }
    fn udp_close(net, socket: UdpSocket) -> Result<(), (UdpSocket, Code)> {
        net.close(socket).map_err(back)
    }
    fn udp_reserve(net, socket: &UdpSocket, len: usize, to: Endpoint) -> Result<*mut u8, Code> {
        Ok(net.udp_mut(socket).reserve(len, to)?.as_mut_ptr())
    }
    fn udp_cancel(net, socket: &UdpSocket) -> Result<(), Code> {
        Ok(net.udp_mut(socket).cancel()?)
    }
    fn udp_commit(net, socket: &UdpSocket) -> Result<(), Code> {
        Ok(net.udp_mut(socket).commit()?)
    }
    fn udp_peek(net, socket: &UdpSocket) -> Result<(*const u8, usize, Endpoint), Code> {{
        let view = net.udp(socket);
        let (datagram, meta) = view.peek()?;
        Ok((datagram.as_ptr(), datagram.len(), meta.endpoint()))
    }}
    fn udp_peek_options(net, socket: &UdpSocket, buf: Buffer) -> Result<usize, Code> {{
        let view = net.udp(socket);
        let options = view.peek_options()?;
        if options.len() > buf.len() {
            return Err(Code::Truncated);
        }
        let mut buf = buf;
        buf.open()[..options.len()].copy_from_slice(options);
        Ok(options.len())
    }}
    fn udp_consume(net, socket: &UdpSocket) -> Result<(), Code> {
        Ok(net.udp_mut(socket).recv_from_with(|_, _| ())?)
    }

    fn start_bootstrap(net, socket: UdpSocket) -> Result<BootstrapSocket, (UdpSocket, Code)> {
        net.start_bootstrap(socket).map_err(back)
    }
    fn end_bootstrap(net, socket: BootstrapSocket) -> Result<UdpSocket, (BootstrapSocket, Code)> {
        net.end_bootstrap(socket).map_err(back)
    }
    fn bootstrap_send_broadcast(
        net, socket: &BootstrapSocket, port: u16, data: &[u8]
    ) -> Result<(), Code> {
        Ok(net.send_broadcast(socket, port, data)?)
    }
    fn bootstrap_send_to(
        net, socket: &BootstrapSocket, data: &[u8], to: Endpoint
    ) -> Result<(), Code> {
        send_to(net, socket, data, to)
    }
    fn bootstrap_recv_from(
        net, socket: &BootstrapSocket, buf: Buffer
    ) -> Result<(usize, Endpoint), Code> {
        recv_from(net, socket, buf)
    }
    fn bootstrap_close(net, socket: BootstrapSocket) -> Result<(), (BootstrapSocket, Code)> {
        net.close(socket).map_err(back)
    }
}

/// The socket a refused call gives back, and why.
fn back<S, E: Copy>(e: SocketError<S, E>) -> (S, Code)
where
    Code: From<E>,
{
    let code = e.error().into();
    (e.into_socket(), code)
}

/// Queues `data` as one datagram to `to`.
fn send_to<TM: TcpMemory, UM: UdpMemory, LM: LinkMemory, IM: IpMemory>(
    net: &mut Net<TM, UM, LM, IM>,
    socket: &impl BoundUdp,
    data: &[u8],
    to: Endpoint,
) -> Result<(), Code> {
    Ok(net.udp_mut(socket).send_to(data, to)?)
}

/// Copies the oldest datagram into `buf` and takes it: its length and
/// sender. Refused, it leaves `buf` as it was.
fn recv_from<TM: TcpMemory, UM: UdpMemory, LM: LinkMemory, IM: IpMemory>(
    net: &mut Net<TM, UM, LM, IM>,
    socket: &impl BoundUdp,
    buf: Buffer,
) -> Result<(usize, Endpoint), Code> {
    if net.udp(socket).peek()?.0.len() > buf.len() {
        return Err(Code::Truncated);
    }
    let mut buf = buf;
    let (n, meta) = net.udp_mut(socket).recv_from(buf.open())?;
    Ok((n, meta.endpoint()))
}
