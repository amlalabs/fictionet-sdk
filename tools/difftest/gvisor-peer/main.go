// Command gvisor-peer is gVisor's netstack (gvisor.dev/gvisor, the version
// go.mod pins) as one in-process host of difftest: one process per host,
// driven over its standard input and output by difftest/src/gvisor.rs.
//
// The host is one stack with one Ethernet NIC (a link/channel endpoint
// under link/ethernet), IPv4 with ARP and IPv6 with NDP, TCP and UDP. Its
// frames go out and in through the harness as bytes. Time is the
// harness's: the stack runs on a tcpip.Clock (clock.go) that moves only
// when the harness polls, and its secrets come from the host's seed, so a
// run repeats exactly.
//
// gVisor processes segments and timer expiries on its own goroutines. The
// program runs on one P (GOMAXPROCS 1) and, after everything it asks of
// the stack, yields until no goroutine is runnable (settle), so a request
// returns only once the stack has finished all it does in response.
//
// Requests are one octet of operation, a little-endian u32 length and that
// many octets; every request gets a u32 length and that many octets back.
package main

import (
	"bufio"
	"bytes"
	"encoding/binary"
	"fmt"
	"io"
	"math/rand"
	"os"
	"runtime"
	"runtime/debug"
	"sort"
	"sync"
	"time"

	"gvisor.dev/gvisor/pkg/buffer"
	"gvisor.dev/gvisor/pkg/tcpip"
	"gvisor.dev/gvisor/pkg/tcpip/header"
	"gvisor.dev/gvisor/pkg/tcpip/link/channel"
	"gvisor.dev/gvisor/pkg/tcpip/link/ethernet"
	"gvisor.dev/gvisor/pkg/tcpip/network/arp"
	"gvisor.dev/gvisor/pkg/tcpip/network/ipv4"
	"gvisor.dev/gvisor/pkg/tcpip/network/ipv6"
	"gvisor.dev/gvisor/pkg/tcpip/stack"
	"gvisor.dev/gvisor/pkg/tcpip/transport/tcp"
	"gvisor.dev/gvisor/pkg/tcpip/transport/udp"
	"gvisor.dev/gvisor/pkg/waiter"

	"fictionet.dev/difftest/gvisor-peer/simclock"
)

// Operations; the numbers are difftest/src/gvisor.rs's.
const (
	opHost       = 1
	opPoll       = 2
	opPollAt     = 3
	opTCPSocket  = 4
	opTCPListen  = 5
	opTCPConnect = 6
	opTCPSend    = 7
	opTCPRecv    = 8
	opTCPClose   = 9
	opTCPAbort   = 10
	opTCPSet     = 11
	opTCPState   = 12
	opTCPSendQ   = 13
	opUDPSocket  = 14
	opUDPSend    = 15
	opUDPRecv    = 16
	opStats      = 17
)

// States as difftest's TcpState, in its order.
const (
	stClosed = iota
	stListen
	stSynSent
	stSynReceived
	stEstablished
	stFinWait1
	stFinWait2
	stCloseWait
	stClosing
	stLastAck
	stTimeWait
)

const nicID = 1

// peer is what the program keeps for its whole run and gives each host it
// makes.
type peer struct {
	// settler waits for the stack's goroutines to finish what a call set
	// off.
	settler *simclock.Settler
	// applyOnAccept: set the socket's options again on an accepted
	// endpoint (tests turn it off to tell the netstack's behavior from the
	// program's).
	applyOnAccept bool
}

// tcpOptions is difftest's TcpOptions.
type tcpOptions struct {
	rx, tx     int
	timestamps bool
	nagle      bool
	keepAlive  int64 // ms, -1 none
	timeout    int64 // ms, -1 none
	ackDelay   int64 // -1 the stack's default, 0 off, else ms
	cubic      bool
	hopLimit   int // -1 the stack's default
}

// tcpSocket is one of difftest's TCP sockets. A listening socket has no
// endpoint of its own until a connection is accepted for it: the port's
// listener (listeners) hands connections to its waiting sockets in the
// order they listened, as smoltcp's sockets each take one connection.
type tcpSocket struct {
	opts   tcpOptions
	ep     *tcp.Endpoint
	listen uint16 // the port it waits on, while it waits
	// closed: the application closed or aborted the socket; a waiting
	// socket closed before a connection came is CLOSED.
	closed bool
	// readDone: a read saw the end of the stream or an error.
	finished bool
}

type listener struct {
	ep      *tcp.Endpoint
	waiting []int
}

type udpSocket struct {
	ep tcpip.Endpoint
}

type host struct {
	clock *simclock.Clock
	// settler and applyOnAccept are the peer's.
	settler       *simclock.Settler
	applyOnAccept bool
	s             *stack.Stack
	link          *channel.Endpoint
	tcp           []*tcpSocket
	udp           []*udpSocket
	ports         map[uint16]*listener
}

// lockedSource is a rand.Source safe for the stack's goroutines.
type lockedSource struct {
	mu  sync.Mutex
	src rand.Source64
}

func (l *lockedSource) Int63() int64 {
	l.mu.Lock()
	defer l.mu.Unlock()
	return l.src.Int63()
}
func (l *lockedSource) Uint64() uint64 {
	l.mu.Lock()
	defer l.mu.Unlock()
	return l.src.Uint64()
}
func (l *lockedSource) Seed(seed int64) {
	l.mu.Lock()
	defer l.mu.Unlock()
	l.src.Seed(seed)
}

// seededReader is the stack's "secure" random source, from the seed.
type seededReader struct {
	mu sync.Mutex
	r  *rand.Rand
}

func (s *seededReader) Read(p []byte) (int, error) {
	s.mu.Lock()
	defer s.mu.Unlock()
	return s.r.Read(p)
}

// settle waits until the stack has finished what the last call set off.
// settle waits until the stack has done everything the last call set off.
func (h *host) settle() { h.settler.Settle() }

func must(err tcpip.Error) {
	if err != nil {
		panic(err.String())
	}
}

func newHost(p *peer, mac []byte, seed uint64, mtu uint32, addrs []tcpip.ProtocolAddress, router4 *tcpip.Address) *host {
	clock := simclock.NewClock(p.settler)
	src := &lockedSource{src: rand.NewSource(int64(seed)).(rand.Source64)}
	secure := &seededReader{r: rand.New(rand.NewSource(int64(seed ^ 0x5ec2e7)))}
	s := stack.New(stack.Options{
		NetworkProtocols: []stack.NetworkProtocolFactory{
			ipv4.NewProtocol,
			arp.NewProtocol,
			ipv6.NewProtocolWithOptions(ipv6.Options{
				// No duplicate address detection, router
				// solicitations or MLD: the harness's hosts use their
				// addresses at once, as the other stacks do.
				DADConfigs: stack.DADConfigurations{DupAddrDetectTransmits: 0},
			}),
		},
		TransportProtocols: []stack.TransportProtocolFactory{tcp.NewProtocol, udp.NewProtocol},
		Clock:              clock,
		RandSource:         src,
		SecureRNG:          secure,
	})
	// The channel holds every frame of a poll; the NIC has no offloads, so
	// every checksum is written and checked.
	ch := channel.New(1<<16, mtu+header.EthernetMinimumSize, tcpip.LinkAddress(mac))
	must(s.CreateNIC(nicID, ethernet.New(ch)))
	var routes []tcpip.Route
	for _, a := range addrs {
		must(s.AddProtocolAddress(nicID, a, stack.AddressProperties{}))
		routes = append(routes, tcpip.Route{Destination: a.AddressWithPrefix.Subnet(), NIC: nicID})
	}
	if router4 != nil {
		routes = append(routes, tcpip.Route{Destination: header.IPv4EmptySubnet, Gateway: *router4, NIC: nicID})
	}
	s.SetRouteTable(routes)
	return &host{clock: clock, settler: p.settler, applyOnAccept: p.applyOnAccept, s: s, link: ch, ports: map[uint16]*listener{}}
}

// advance runs every timer due by `to` (ns).
func (h *host) advance(to int64) { h.clock.Advance(to) }

func (h *host) inject(frame []byte) {
	pkt := stack.NewPacketBuffer(stack.PacketBufferOptions{Payload: buffer.MakeWithData(frame)})
	h.link.InjectInbound(0, pkt)
	pkt.DecRef()
	h.settle()
}

func (h *host) drain() [][]byte {
	var out [][]byte
	for {
		p := h.link.Read()
		if p == nil {
			return out
		}
		v := p.ToView()
		out = append(out, append([]byte(nil), v.AsSlice()...))
		v.Release()
		p.DecRef()
	}
}

func (h *host) newEndpoint(v6 bool) *tcp.Endpoint {
	var wq waiter.Queue
	proto := ipv4.ProtocolNumber
	if v6 {
		proto = ipv6.ProtocolNumber
	}
	ep, err := h.s.NewEndpoint(tcp.ProtocolNumber, proto, &wq)
	must(err)
	t := ep.(*tcp.Endpoint)
	if v6 {
		t.SocketOptions().SetV6Only(false)
	}
	return t
}

// apply sets a socket's options on an endpoint (a new one, or one just
// accepted, which takes only some of its listener's).
func apply(ep *tcp.Endpoint, o tcpOptions) {
	ops := ep.SocketOptions()
	ops.SetReceiveBufferSize(int64(o.rx), true)
	ops.SetSendBufferSize(int64(o.tx), true)
	ops.SetDelayOption(o.nagle)
	ops.SetReuseAddress(true)
	setKeepAlive(ep, o.keepAlive)
	setTimeout(ep, o.timeout)
	if o.cubic {
		cc := tcpip.CongestionControlOption("cubic")
		must(ep.SetSockOpt(&cc))
	}
	if o.hopLimit >= 0 {
		must(ep.SetSockOptInt(tcpip.IPv4TTLOption, o.hopLimit))
		must(ep.SetSockOptInt(tcpip.IPv6HopLimitOption, o.hopLimit))
	}
}

func setKeepAlive(ep *tcp.Endpoint, ms int64) {
	if ms < 0 {
		ep.SocketOptions().SetKeepAlive(false)
		return
	}
	d := time.Duration(ms) * time.Millisecond
	idle := tcpip.KeepaliveIdleOption(d)
	interval := tcpip.KeepaliveIntervalOption(d)
	must(ep.SetSockOpt(&idle))
	must(ep.SetSockOpt(&interval))
	ep.SocketOptions().SetKeepAlive(true)
}

func setTimeout(ep *tcp.Endpoint, ms int64) {
	var d time.Duration
	if ms > 0 {
		d = time.Duration(ms) * time.Millisecond
	}
	t := tcpip.TCPUserTimeoutOption(d)
	must(ep.SetSockOpt(&t))
}

// accept gives every port's queued connections to its waiting sockets,
// and closes a port's listener once nothing waits on it.
func (h *host) accept() {
	ports := make([]int, 0, len(h.ports))
	for p := range h.ports {
		ports = append(ports, int(p))
	}
	sort.Ints(ports)
	for _, p := range ports {
		l := h.ports[uint16(p)]
		for len(l.waiting) > 0 {
			ep, _, err := l.ep.Accept(nil)
			if err != nil {
				break
			}
			sock := h.tcp[l.waiting[0]]
			l.waiting = l.waiting[1:]
			sock.ep = ep.(*tcp.Endpoint)
			sock.listen = 0
			if h.applyOnAccept {
				apply(sock.ep, sock.opts)
			}
			h.settle()
		}
		if len(l.waiting) == 0 {
			l.ep.Close()
			delete(h.ports, uint16(p))
			h.settle()
		}
	}
}

func (h *host) listen(i int, port uint16) string {
	sock := h.tcp[i]
	if sock.ep != nil || sock.listen != 0 || sock.closed {
		return "the socket is not new"
	}
	l, ok := h.ports[port]
	if !ok {
		ep := h.newEndpoint(true)
		apply(ep, sock.opts)
		if err := ep.Bind(tcpip.FullAddress{Port: port}); err != nil {
			ep.Close()
			return err.String()
		}
		// Backlog: one more than the sockets waiting, since the
		// netstack answers with a SYN cookie (no window scale, no SACK)
		// once its backlog less one are pending, as Linux's listen(2)
		// with that argument does.
		if err := ep.Listen(2); err != nil {
			ep.Close()
			return err.String()
		}
		l = &listener{ep: ep}
		h.ports[port] = l
	}
	l.waiting = append(l.waiting, i)
	must(l.ep.Listen(len(l.waiting) + 1))
	sock.listen = port
	h.settle()
	return ""
}

func (h *host) connect(i int, v6 bool, addr tcpip.Address, port, local uint16) string {
	sock := h.tcp[i]
	if sock.ep != nil || sock.listen != 0 || sock.closed {
		return "the socket is not new"
	}
	ep := h.newEndpoint(v6)
	apply(ep, sock.opts)
	if err := ep.Bind(tcpip.FullAddress{Port: local}); err != nil {
		ep.Close()
		return err.String()
	}
	sock.ep = ep
	err := ep.Connect(tcpip.FullAddress{Addr: addr, Port: port})
	h.settle()
	if err != nil {
		if _, started := err.(*tcpip.ErrConnectStarted); !started {
			return err.String()
		}
	}
	return ""
}

func (h *host) state(i int) int {
	sock := h.tcp[i]
	if sock.ep == nil {
		if sock.listen != 0 {
			return stListen
		}
		return stClosed
	}
	switch sock.ep.EndpointState() {
	case tcp.StateEstablished:
		return stEstablished
	case tcp.StateSynSent, tcp.StateConnecting:
		return stSynSent
	case tcp.StateSynRecv:
		return stSynReceived
	case tcp.StateFinWait1:
		return stFinWait1
	case tcp.StateFinWait2:
		return stFinWait2
	case tcp.StateTimeWait:
		return stTimeWait
	case tcp.StateCloseWait:
		return stCloseWait
	case tcp.StateLastAck:
		return stLastAck
	case tcp.StateClosing:
		return stClosing
	case tcp.StateListen:
		return stListen
	default:
		return stClosed
	}
}

func (h *host) unlisten(i int) {
	sock := h.tcp[i]
	port := sock.listen
	l := h.ports[port]
	sock.listen = 0
	if l == nil {
		return
	}
	for k, w := range l.waiting {
		if w == i {
			l.waiting = append(l.waiting[:k], l.waiting[k+1:]...)
			break
		}
	}
	if len(l.waiting) == 0 {
		l.ep.Close()
		delete(h.ports, port)
	}
	h.settle()
}

func (h *host) close(i int, abort bool) {
	sock := h.tcp[i]
	if sock.closed {
		return
	}
	sock.closed = true
	if sock.ep == nil {
		if sock.listen != 0 {
			h.unlisten(i)
		}
		return
	}
	if abort {
		// SO_LINGER with a zero timeout, then close: a RST, as the
		// guest's close=rst does on Linux.
		sock.ep.SocketOptions().SetLinger(tcpip.LingerOption{Enabled: true, Timeout: 0})
		sock.ep.Close()
	} else if st := sock.ep.EndpointState(); st == tcp.StateEstablished || st == tcp.StateCloseWait || st == tcp.StateSynRecv {
		// CLOSE is a half-close: the application still reads, as the
		// guest's shutdown(SHUT_WR) on Linux. close(2) with unread data
		// would send a RST instead (RFC 2525 2.17).
		_ = sock.ep.Shutdown(tcpip.ShutdownWrite)
	} else {
		sock.ep.Close()
	}
	h.settle()
}

// --- the wire format ---

type reader struct{ b []byte }

func (r *reader) u8() uint8   { v := r.b[0]; r.b = r.b[1:]; return v }
func (r *reader) u16() uint16 { v := binary.LittleEndian.Uint16(r.b); r.b = r.b[2:]; return v }
func (r *reader) u32() uint32 { v := binary.LittleEndian.Uint32(r.b); r.b = r.b[4:]; return v }
func (r *reader) u64() uint64 { v := binary.LittleEndian.Uint64(r.b); r.b = r.b[8:]; return v }
func (r *reader) i64() int64  { return int64(r.u64()) }
func (r *reader) bytes(n int) []byte {
	v := r.b[:n]
	r.b = r.b[n:]
	return v
}

// addr reads a family octet (0 IPv4, 1 IPv6) and 16 octets.
func (r *reader) addr() (bool, tcpip.Address) {
	v6 := r.u8() != 0
	b := r.bytes(16)
	if v6 {
		return true, tcpip.AddrFrom16Slice(b)
	}
	return false, tcpip.AddrFrom4Slice(b[:4])
}

type writer struct{ bytes.Buffer }

func (w *writer) u8(v uint8) { w.WriteByte(v) }
func (w *writer) u16(v uint16) {
	var b [2]byte
	binary.LittleEndian.PutUint16(b[:], v)
	w.Write(b[:])
}
func (w *writer) u32(v uint32) {
	var b [4]byte
	binary.LittleEndian.PutUint32(b[:], v)
	w.Write(b[:])
}
func (w *writer) u64(v uint64) {
	var b [8]byte
	binary.LittleEndian.PutUint64(b[:], v)
	w.Write(b[:])
}
func (w *writer) str(s string) { w.u32(uint32(len(s))); w.WriteString(s) }
func (w *writer) addr(a tcpip.Address) {
	var b [16]byte
	if a.Len() == 16 {
		w.u8(1)
		s := a.As16()
		copy(b[:], s[:])
	} else {
		w.u8(0)
		s := a.As4()
		copy(b[:], s[:])
	}
	w.Write(b[:])
}

func (h *host) handle(op uint8, r *reader, w *writer) {
	switch op {
	case opPoll:
		now := r.i64() * 1000
		n := int(r.u32())
		for k := 0; k < n; k++ {
			h.inject(r.bytes(int(r.u32())))
		}
		h.advance(now)
		h.accept()
		frames := h.drain()
		w.u32(uint32(len(frames)))
		for _, f := range frames {
			w.u32(uint32(len(f)))
			w.Write(f)
		}
	case opPollAt:
		now := r.i64()
		if h.link.NumQueued() > 0 {
			w.u64(uint64(now))
			return
		}
		next, ok := h.clock.Next()
		if !ok {
			w.u64(^uint64(0))
			return
		}
		us := (next + 999) / 1000
		if us < now {
			us = now
		}
		w.u64(uint64(us))
	case opTCPSocket:
		o := tcpOptions{
			rx: int(r.u32()), tx: int(r.u32()),
			timestamps: r.u8() != 0, nagle: r.u8() != 0,
			keepAlive: r.i64(), timeout: r.i64(), ackDelay: r.i64(),
			cubic: r.u8() != 0, hopLimit: int(int16(r.u16())),
		}
		h.tcp = append(h.tcp, &tcpSocket{opts: o})
		w.u32(uint32(len(h.tcp) - 1))
	case opTCPListen:
		i := int(r.u32())
		w.str(h.listen(i, r.u16()))
	case opTCPConnect:
		i := int(r.u32())
		v6, a := r.addr()
		port := r.u16()
		w.str(h.connect(i, v6, a, port, r.u16()))
	case opTCPSend:
		sock := h.tcp[int(r.u32())]
		data := r.b
		if sock.ep == nil || sock.closed {
			w.u64(0)
			return
		}
		var rd bytes.Reader
		rd.Reset(data)
		n, err := sock.ep.Write(&rd, tcpip.WriteOptions{})
		if err != nil {
			n = 0
		}
		h.settle()
		w.u64(uint64(n))
	case opTCPRecv:
		sock := h.tcp[int(r.u32())]
		max := int(r.u32())
		if sock.ep == nil {
			w.u8(3)
			return
		}
		var buf bytes.Buffer
		lw := &tcpip.LimitedWriter{W: &buf, N: int64(max)}
		res, err := sock.ep.Read(lw, tcpip.ReadOptions{})
		h.settle()
		switch err.(type) {
		case nil:
			if res.Count == 0 {
				w.u8(1)
				return
			}
			w.u8(0)
			w.Write(buf.Bytes())
		case *tcpip.ErrWouldBlock:
			w.u8(1)
		case *tcpip.ErrClosedForReceive:
			// The end of the stream, unless a RST or a timeout ended
			// the connection (its state is then the error state).
			if sock.ep.EndpointState() == tcp.StateError {
				w.u8(3)
			} else {
				w.u8(2)
			}
		default:
			w.u8(3)
		}
	case opTCPClose:
		h.close(int(r.u32()), false)
	case opTCPAbort:
		h.close(int(r.u32()), true)
	case opTCPSet:
		w.u8(h.set(int(r.u32()), r.u8(), r.i64()))
	case opTCPState:
		w.u8(uint8(h.state(int(r.u32()))))
	case opTCPSendQ:
		sock := h.tcp[int(r.u32())]
		if sock.ep == nil {
			w.u64(0)
			return
		}
		w.u64(uint64(sendQueue(sock.ep)))
	case opUDPSocket:
		port := r.u16()
		var wq waiter.Queue
		ep, err := h.s.NewEndpoint(udp.ProtocolNumber, ipv6.ProtocolNumber, &wq)
		must(err)
		ep.SocketOptions().SetV6Only(false)
		ep.SocketOptions().SetReceiveBufferSize(1<<20, true)
		ep.SocketOptions().SetSendBufferSize(1<<20, true)
		must(ep.Bind(tcpip.FullAddress{Port: port}))
		h.udp = append(h.udp, &udpSocket{ep: ep})
		w.u32(uint32(len(h.udp) - 1))
	case opUDPSend:
		sock := h.udp[int(r.u32())]
		_, a := r.addr()
		port := r.u16()
		var rd bytes.Reader
		rd.Reset(r.b)
		_, err := sock.ep.Write(&rd, tcpip.WriteOptions{To: &tcpip.FullAddress{Addr: a, Port: port}})
		h.settle()
		if err != nil {
			w.str(err.String())
		} else {
			w.str("")
		}
	case opUDPRecv:
		sock := h.udp[int(r.u32())]
		var buf bytes.Buffer
		res, err := sock.ep.Read(&buf, tcpip.ReadOptions{NeedRemoteAddr: true})
		h.settle()
		if err != nil {
			w.u8(0)
			return
		}
		w.u8(1)
		from := res.RemoteAddr.Addr
		if from.Len() == 16 && header.IsV4MappedAddress(from) {
			b := from.As16()
			from = tcpip.AddrFrom4Slice(b[12:])
		}
		w.addr(from)
		w.u16(res.RemoteAddr.Port)
		w.Write(buf.Bytes())
	case opStats:
		t := h.s.Stats().TCP
		fmt.Fprintf(w, "segments sent %d received %d, timeouts %d, retransmits %d, fast retransmits %d, resets sent %d, checksum errors %d, invalid %d",
			t.SegmentsSent.Value(), t.ValidSegmentsReceived.Value(), t.Timeouts.Value(), t.Retransmits.Value(),
			t.FastRetransmit.Value(), t.ResetsSent.Value(), t.ChecksumErrors.Value(), t.InvalidSegmentsReceived.Value())
	default:
		panic(fmt.Sprintf("unknown operation %d", op))
	}
}

// sendQueue is the octets queued and not yet acknowledged.
func sendQueue(ep *tcp.Endpoint) int {
	v, err := ep.GetSockOptInt(tcpip.SendQueueSizeOption)
	if err != nil {
		return 0
	}
	return v
}

// set changes a setting (kinds as difftest's TcpSetting, in its order);
// gives 1 when the stack has it per socket.
func (h *host) set(i int, kind uint8, v int64) uint8 {
	sock := h.tcp[i]
	o := &sock.opts
	switch kind {
	case 0: // Nagle
		o.nagle = v != 0
	case 1: // keep-alive interval, -1 none
		o.keepAlive = v
	case 2: // user timeout, -1 none
		o.timeout = v
	case 3: // delayed ACK: the netstack has no per-socket setting
		return 0
	case 4: // hop limit, -1 the default
		o.hopLimit = int(v)
		if v < 0 {
			o.hopLimit = 64
		}
	case 5: // congestion: 0 Reno, 1 CUBIC
		o.cubic = v != 0
	case 6: // timestamps: the netstack always offers them on a SYN
		return 0
	default:
		return 0
	}
	if sock.ep != nil {
		switch kind {
		case 0:
			sock.ep.SocketOptions().SetDelayOption(o.nagle)
		case 1:
			setKeepAlive(sock.ep, o.keepAlive)
		case 2:
			setTimeout(sock.ep, o.timeout)
		case 4:
			_ = sock.ep.SetSockOptInt(tcpip.IPv4TTLOption, o.hopLimit)
			_ = sock.ep.SetSockOptInt(tcpip.IPv6HopLimitOption, o.hopLimit)
		case 5:
			cc := tcpip.CongestionControlOption("reno")
			if o.cubic {
				cc = "cubic"
			}
			_ = sock.ep.SetSockOpt(&cc)
		}
		h.settle()
	}
	return 1
}

func readHost(p *peer, r *reader) *host {
	mac := append([]byte(nil), r.bytes(6)...)
	seed := r.u64()
	mtu := r.u32()
	var addrs []tcpip.ProtocolAddress
	for n := int(r.u8()); n > 0; n-- {
		v6, a := r.addr()
		prefix := int(r.u8())
		proto := ipv4.ProtocolNumber
		if v6 {
			proto = ipv6.ProtocolNumber
		}
		addrs = append(addrs, tcpip.ProtocolAddress{Protocol: proto, AddressWithPrefix: tcpip.AddressWithPrefix{Address: a, PrefixLen: prefix}})
	}
	var router *tcpip.Address
	if r.u8() != 0 {
		_, a := r.addr()
		router = &a
	}
	return newHost(p, mac, seed, mtu, addrs, router)
}

func main() {
	runtime.GOMAXPROCS(1)
	// Collections less often than the default; settle waits for the
	// collector's goroutines like any other.
	debug.SetGCPercent(400)
	in := bufio.NewReaderSize(os.Stdin, 1<<20)
	out := bufio.NewWriterSize(os.Stdout, 1<<20)
	p := &peer{settler: simclock.NewSettler(), applyOnAccept: true}
	var h *host
	var head [5]byte
	var resp writer
	for {
		if _, err := io.ReadFull(in, head[:]); err != nil {
			return
		}
		op := head[0]
		n := binary.LittleEndian.Uint32(head[1:])
		body := make([]byte, n)
		if _, err := io.ReadFull(in, body); err != nil {
			return
		}
		r := &reader{b: body}
		resp.Reset()
		if op == opHost {
			h = readHost(p, r)
			h.settle()
		} else {
			h.handle(op, r, &resp)
		}
		var l [4]byte
		binary.LittleEndian.PutUint32(l[:], uint32(resp.Len()))
		out.Write(l[:])
		out.Write(resp.Bytes())
		if err := out.Flush(); err != nil {
			return
		}
	}
}
