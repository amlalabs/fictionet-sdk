use super::*;
use fictionet_codec::Fed;
use smoltcp::{
    socket::tcp::{SocketBuffer, SynMss},
    wire::{IpRepr, TcpPacket, TcpRepr},
};

pub(super) fn decode<B: AsRef<[u8]>>(segment: &Segment<B>) -> Option<(IpRepr, Header, u8)> {
    let bytes = segment.bytes.as_ref();
    let ip = IpRepr::parse(bytes).ok()?;
    let (protocol, ttl) = match ip {
        IpRepr::Ipv4(_) => (*bytes.get(9)?, *bytes.get(8)?),
        IpRepr::Ipv6(_) => (*bytes.get(6)?, *bytes.get(7)?),
    };
    if protocol != 6 || ttl == 0 {
        return None;
    }
    let tcp = bytes.get(ip.header_len()..ip.buffer_len())?;
    let packet = TcpPacket::new_checked(tcp).ok()?;
    TcpRepr::parse(&packet, &ip.src_addr(), &ip.dst_addr()).ok()?;
    let mut parser = Header::parser();
    parser.step(Time(0), &mut Piece::new(tcp));
    match parser.next() {
        Some(Ok(Fed::Last(header))) => Some((ip, header, ttl)),
        _ => None,
    }
}

pub(super) fn encode<B: AsRef<[u8]> + From<Vec<u8>>>(
    ip: IpRepr,
    tcp: TcpRepr<'_>,
) -> Option<Segment<B>> {
    let length = ip.buffer_len();
    if length > 65535 {
        return None;
    }
    let mut bytes = vec![0; length];
    ip.emit(&mut bytes);
    tcp.emit(
        &mut TcpPacket::new_unchecked(bytes.get_mut(ip.header_len()..)?),
        &ip.src_addr(),
        &ip.dst_addr(),
    );
    Some(Segment {
        bytes: Piece::new(B::from(bytes)),
    })
}

impl TcpSocket for SmolSocket<'static> {
    fn new(settings: Settings) -> Option<Self> {
        if settings.receive_buffer == 0
            || settings.receive_buffer > (1 << 30)
            || settings.send_buffer == 0
            || settings.send_buffer > (1 << 30)
            || settings.ttl == 0
            || settings.mss == 0
        {
            return None;
        }
        let mut socket = SmolSocket::new(
            SocketBuffer::new(vec![0; settings.receive_buffer]),
            SocketBuffer::new(vec![0; settings.send_buffer]),
        );
        socket.set_settings(settings.transport);
        socket.set_syn_mss(SynMss::Fixed(settings.mss));
        socket.set_hop_limit(Some(settings.ttl));
        socket.set_timeout(Some(settings.timeout));
        Some(socket)
    }

    fn listen(&mut self, local: Endpoint) -> bool {
        SmolSocket::listen(self, local).is_ok()
    }
    fn connect(&mut self, context: &mut Context, remote: Endpoint, local: Endpoint) -> bool {
        SmolSocket::connect(self, context, remote, local).is_ok()
    }
    fn state(&self) -> State {
        SmolSocket::state(self)
    }
    fn process<B: AsRef<[u8]> + From<Vec<u8>>>(
        &mut self,
        context: &mut Context,
        segment: &Segment<B>,
    ) -> Option<Segment<B>> {
        let (ip, _, _) = decode(segment)?;
        let bytes = segment
            .bytes
            .as_ref()
            .get(ip.header_len()..ip.buffer_len())?;
        let packet = TcpPacket::new_checked(bytes).ok()?;
        let tcp = TcpRepr::parse(&packet, &ip.src_addr(), &ip.dst_addr()).ok()?;
        let (ip, tcp) = SmolSocket::process(self, context, &ip, &tcp, packet.options())?;
        encode(ip, tcp)
    }
    fn dispatch<B: AsRef<[u8]> + From<Vec<u8>>>(
        &mut self,
        context: &mut Context,
    ) -> Option<Segment<B>> {
        let mut out = None;
        let _ = SmolSocket::dispatch(self, context, |_, (ip, tcp)| {
            out = encode(ip, tcp);
            if out.is_some() { Ok(()) } else { Err(()) }
        });
        out
    }
    fn rst_reply<B: AsRef<[u8]> + From<Vec<u8>>>(segment: &Segment<B>) -> Option<Segment<B>> {
        let (ip, header, _) = decode(segment)?;
        if header.flags & flags::RST != 0 {
            return None;
        }
        let bytes = segment
            .bytes
            .as_ref()
            .get(ip.header_len()..ip.buffer_len())?;
        let packet = TcpPacket::new_checked(bytes).ok()?;
        let tcp = TcpRepr::parse(&packet, &ip.src_addr(), &ip.dst_addr()).ok()?;
        let (ip, tcp) = SmolSocket::<smoltcp::socket::tcp::NoSegments>::rst_reply(&ip, &tcp);
        encode(ip, tcp)
    }
    fn poll_at(&mut self, context: &mut Context) -> PollAt {
        SmolSocket::poll_at(self, context)
    }
    fn send_capacity(&self) -> usize {
        SmolSocket::send_capacity(self)
    }
    fn send_queue(&self) -> usize {
        SmolSocket::send_queue(self)
    }
    fn recv_queue(&self) -> usize {
        SmolSocket::recv_queue(self)
    }
    fn write(&mut self, bytes: &[u8]) -> Option<usize> {
        SmolSocket::send_slice(self, bytes).ok()
    }
    fn read(&mut self, bytes: &mut [u8]) -> Option<usize> {
        SmolSocket::recv_slice(self, bytes).ok()
    }
    fn finished(&mut self) -> bool {
        matches!(
            SmolSocket::peek(self, 1),
            Err(smoltcp::socket::tcp::RecvError::Finished)
        )
    }
    fn close(&mut self) {
        SmolSocket::close(self);
    }
    fn abort(&mut self) {
        SmolSocket::abort(self);
    }
    fn forget(&mut self) {
        SmolSocket::forget(self);
    }
}

fn hear<B: AsRef<[u8]>>(segment: &Segment<B>) -> Option<Syn> {
    let (ip, header, ttl) = decode(segment)?;
    let transport = segment
        .bytes
        .as_ref()
        .get(ip.header_len()..ip.buffer_len())?;
    let packet = TcpPacket::new_checked(transport).ok()?;
    let summary = packet.options_summary().ok()?;
    let bytes = header.options.of(transport)?;
    let mut options = [0; 40];
    options.get_mut(..bytes.len())?.copy_from_slice(bytes);
    Some(Syn {
        local: Endpoint::new(ip.dst_addr().into(), header.destination),
        remote: Endpoint::new(ip.src_addr().into(), header.source),
        header,
        ttl,
        mss: summary.max_segment_size,
        options,
        options_len: bytes.len(),
    })
}
impl<B: AsRef<[u8]> + From<Vec<u8>>, R: Source<u64>, S: TcpSocket> Takes<Segment<B>>
    for Tcp<B, R, S>
{
    fn room(&self) -> bool {
        self.reply.is_none()
    }
    fn take(&mut self, now: Time, segment: Segment<B>) {
        let syn = hear(&segment);
        Takes::take(self, now, Heard { segment, syn });
    }
}
impl<B: AsRef<[u8]> + From<Vec<u8>>, R: Source<u64>, S: TcpSocket> SM<Segment<B>> for Tcp<B, R, S> {
    fn step<I: Source<Segment<B>>>(&mut self, now: Time, inputs: &mut I) -> Option<Time> {
        drive(self, now, inputs)
    }
}
