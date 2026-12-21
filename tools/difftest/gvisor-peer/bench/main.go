// Command bench runs the rows of tools/bench/net/benches/workloads.rs and
// tools/bench/net/benches/against.rs on gVisor's netstack, for counters taken around
// the whole process (perf stat), the way the Rust benches' FICTIONET_LOOP
// mode is measured:
//
//	bench <row> <calls>
//
// Rows: bulk (1460 octets client to server on an Ethernet link), stream
// (64 KiB client to server), rpc (128 octets each way), lifecycle
// (handshake, 256 octets, both closes), many16 and many256 (64 octets on
// the next of 16 or 256 open connections). Two stacks, 10.0.0.1/24 and
// 10.0.0.2/24, joined by a link the program carries by hand (MTU 1500, or
// 1514 with the Ethernet header), every checksum written and checked, TCP
// buffers 65535, on the simulated clock of ../simclock: each call moves it
// 1 ms, as the Rust worlds do. The bytes delivered are checked on every
// call. GOMAXPROCS is 1; the netstack runs segments on its own goroutines,
// and the program waits for them (a simclock.Settler) before it looks at the
// result, so its count includes the scheduler's work and the waits.
package main

import (
	"bytes"
	"fmt"
	"os"
	"runtime"
	"strconv"
	"time"

	"gvisor.dev/gvisor/pkg/buffer"
	"gvisor.dev/gvisor/pkg/tcpip"
	"gvisor.dev/gvisor/pkg/tcpip/link/channel"
	"gvisor.dev/gvisor/pkg/tcpip/link/ethernet"
	"gvisor.dev/gvisor/pkg/tcpip/network/arp"
	"gvisor.dev/gvisor/pkg/tcpip/network/ipv4"
	"gvisor.dev/gvisor/pkg/tcpip/stack"
	"gvisor.dev/gvisor/pkg/tcpip/transport/tcp"
	"gvisor.dev/gvisor/pkg/waiter"

	"fictionet.dev/difftest/gvisor-peer/simclock"
)

const (
	tcpBuffer = 65535
	nicID     = 1
	port      = 80
)

func must(err tcpip.Error) {
	if err != nil {
		panic(err.String())
	}
}

type world struct {
	clock   *simclock.Clock
	settler *simclock.Settler
	a, b    *stack.Stack
	ca, cb  *channel.Endpoint
	now     int64 // ms

	listener *tcp.Endpoint
	clients  []*tcp.Endpoint
	servers  []*tcp.Endpoint
	next     int
	port     uint16

	tx, reply, rx []byte
}

func address(last byte) tcpip.Address { return tcpip.AddrFrom4([4]byte{10, 0, 0, last}) }

func newStack(clock tcpip.Clock, eth bool) *stack.Stack {
	nets := []stack.NetworkProtocolFactory{ipv4.NewProtocol}
	if eth {
		nets = append(nets, arp.NewProtocol)
	}
	s := stack.New(stack.Options{
		NetworkProtocols:   nets,
		TransportProtocols: []stack.TransportProtocolFactory{tcp.NewProtocol},
		Clock:              clock,
	})
	// The buffers stay 65535: no receive-buffer moderation.
	moderate := tcpip.TCPModerateReceiveBufferOption(false)
	must(s.SetTransportProtocolOption(tcp.ProtocolNumber, &moderate))
	return s
}

func attach(s *stack.Stack, eth bool, last byte) *channel.Endpoint {
	var mtu uint32 = 1500
	var mac tcpip.LinkAddress
	if eth {
		mtu = 1514
		mac = tcpip.LinkAddress([]byte{2, 0, 0, 0, 0, last})
	}
	ch := channel.New(4096, mtu, mac)
	var link stack.LinkEndpoint = ch
	if eth {
		link = ethernet.New(ch)
	}
	must(s.CreateNIC(nicID, link))
	prefix := tcpip.AddressWithPrefix{Address: address(last), PrefixLen: 24}
	must(s.AddProtocolAddress(nicID, tcpip.ProtocolAddress{Protocol: ipv4.ProtocolNumber, AddressWithPrefix: prefix}, stack.AddressProperties{}))
	s.SetRouteTable([]tcpip.Route{{Destination: prefix.Subnet(), NIC: nicID}})
	return ch
}

func endpoint(s *stack.Stack) *tcp.Endpoint {
	var wq waiter.Queue
	ep, err := s.NewEndpoint(tcp.ProtocolNumber, ipv4.ProtocolNumber, &wq)
	must(err)
	t := ep.(*tcp.Endpoint)
	setBuffers(t)
	return t
}

func setBuffers(t *tcp.Endpoint) {
	t.SocketOptions().SetSendBufferSize(tcpBuffer, true)
	t.SocketOptions().SetReceiveBufferSize(tcpBuffer, true)
}

func pattern(n int, seed byte) []byte {
	out := make([]byte, n)
	for i := range out {
		out[i] = seed + byte((i*31)^(i>>3))
	}
	return out
}

func newWorld(eth bool, backlog int) *world {
	settler := simclock.NewSettler()
	clock := simclock.NewClock(settler)
	w := &world{clock: clock, settler: settler, a: newStack(clock, eth), b: newStack(clock, eth), port: 10000,
		tx: pattern(65536, 0x5a), reply: pattern(256, 0xa5), rx: make([]byte, 65536)}
	w.ca = attach(w.a, eth, 1)
	w.cb = attach(w.b, eth, 2)
	w.listener = endpoint(w.b)
	w.listener.SocketOptions().SetReuseAddress(true)
	must(w.listener.Bind(tcpip.FullAddress{Port: port}))
	// One more than the connections waiting at once: the netstack answers
	// with a SYN cookie (no window scale, no SACK) once backlog less one
	// are pending.
	must(w.listener.Listen(backlog + 1))
	w.settler.Settle()
	return w
}

// carry moves every frame on the link to the other side, both ways, until
// the link is empty.
func (w *world) carry() {
	for {
		moved := false
		for _, d := range [2][2]*channel.Endpoint{{w.ca, w.cb}, {w.cb, w.ca}} {
			for {
				p := d[0].Read()
				if p == nil {
					break
				}
				v := p.ToView()
				p.DecRef()
				if os.Getenv("BENCH_TRACE") != "" {
					fmt.Fprintf(os.Stderr, "%d: % x\n", len(v.AsSlice()), v.AsSlice()[:min(40, len(v.AsSlice()))])
				}
				q := stack.NewPacketBuffer(stack.PacketBufferOptions{Payload: buffer.MakeWithView(v)})
				d[1].InjectInbound(ipv4.ProtocolNumber, q)
				q.DecRef()
				moved = true
			}
		}
		// Timers due now (the netstack arms some with no delay, such as
		// its first ARP request) run here.
		w.clock.Advance(w.now * int64(time.Millisecond))
		if !moved && w.ca.NumQueued() == 0 && w.cb.NumQueued() == 0 {
			return
		}
	}
}

func (w *world) tick() {
	w.now++
	w.clock.Advance(w.now * int64(time.Millisecond))
}

// connect opens a connection from local port p and accepts it.
func (w *world) connect(p uint16) (*tcp.Endpoint, *tcp.Endpoint) {
	c := endpoint(w.a)
	must(c.Bind(tcpip.FullAddress{Port: p}))
	if err := c.Connect(tcpip.FullAddress{Addr: address(2), Port: port}); err != nil {
		if _, started := err.(*tcpip.ErrConnectStarted); !started {
			panic(err.String())
		}
	}
	for i := 0; ; i++ {
		w.settler.Settle()
		w.carry()
		ep, _, err := w.listener.Accept(nil)
		if err == nil && c.EndpointState() == tcp.StateEstablished {
			s := ep.(*tcp.Endpoint)
			setBuffers(s)
			return c, s
		}
		if i > 100 {
			panic(fmt.Sprintf("connection from %d not made: client %v", p, c.EndpointState()))
		}
	}
}

func (w *world) open(n int) {
	for i := 0; i < n; i++ {
		c, s := w.connect(uint16(10000 + i))
		w.clients = append(w.clients, c)
		w.servers = append(w.servers, s)
	}
	for i := 0; i < 4; i++ {
		w.carry()
	}
}

func write(ep *tcp.Endpoint, data []byte) int {
	var r bytes.Reader
	r.Reset(data)
	n, err := ep.Write(&r, tcpip.WriteOptions{})
	if err != nil {
		if _, block := err.(*tcpip.ErrWouldBlock); block {
			return 0
		}
		panic(err.String())
	}
	return int(n)
}

func read(ep *tcp.Endpoint, into []byte) int {
	sw := tcpip.SliceWriter(into)
	r, err := ep.Read(&sw, tcpip.ReadOptions{})
	if err != nil {
		if _, block := err.(*tcpip.ErrWouldBlock); block {
			return 0
		}
		panic(err.String())
	}
	return r.Count
}

// stream sends total octets client to server on connection 0.
func (w *world) stream(total int) {
	w.tick()
	c, s := w.clients[0], w.servers[0]
	sent, got := 0, 0
	for got < total {
		if sent < total {
			sent += write(c, w.tx[sent:total])
		}
		w.settler.Settle()
		w.carry()
		for {
			n := read(s, w.rx[got:total])
			if n == 0 {
				break
			}
			got += n
		}
	}
	w.carry()
	if !bytes.Equal(w.rx[:total], w.tx[:total]) {
		panic("stream: the octets differ")
	}
}

func (w *world) readAll(ep *tcp.Endpoint, want int) {
	got := 0
	for got < want {
		w.settler.Settle()
		w.carry()
		for {
			n := read(ep, w.rx[got:want])
			if n == 0 {
				break
			}
			got += n
		}
	}
}

func (w *world) rpc(n int) {
	w.tick()
	c, s := w.clients[0], w.servers[0]
	if write(c, w.tx[:n]) != n {
		panic("rpc: request not taken")
	}
	w.readAll(s, n)
	if !bytes.Equal(w.rx[:n], w.tx[:n]) {
		panic("rpc: request differs")
	}
	if write(s, w.reply[:n]) != n {
		panic("rpc: reply not taken")
	}
	w.readAll(c, n)
	w.carry()
	if !bytes.Equal(w.rx[:n], w.reply[:n]) {
		panic("rpc: reply differs")
	}
}

// lifecycle: a new connection, n octets client to server, the client's
// close then the server's; the client ends in TIME-WAIT and is aborted at
// the next call's start, as the Rust world aborts its socket.
func (w *world) lifecycle(n int) {
	w.tick()
	if len(w.clients) > 0 {
		w.clients[0].Abort()
		w.clients = w.clients[:0]
		w.servers = w.servers[:0]
		w.carry()
	}
	p := w.port
	if w.port == 60000 {
		w.port = 10000
	} else {
		w.port++
	}
	c, s := w.connect(p)
	if write(c, w.tx[:n]) != n {
		panic("lifecycle: data not taken")
	}
	w.readAll(s, n)
	if !bytes.Equal(w.rx[:n], w.tx[:n]) {
		panic("lifecycle: data differs")
	}
	c.Close()
	w.carry()
	s.Close()
	w.carry()
	if st := c.EndpointState(); st != tcp.StateTimeWait {
		panic(fmt.Sprintf("lifecycle: client in %v, not TIME-WAIT", st))
	}
	w.clients = append(w.clients, c)
	w.servers = append(w.servers, s)
}

// segment writes 64 octets on the next connection and reads them.
func (w *world) segment(n int) {
	w.tick()
	i := w.next
	w.next = (w.next + 1) % len(w.clients)
	if write(w.clients[i], w.tx[:n]) != n {
		panic("segment: write not taken")
	}
	w.readAll(w.servers[i], n)
	w.carry()
}

func main() {
	runtime.GOMAXPROCS(1)
	if len(os.Args) != 3 {
		fmt.Fprintln(os.Stderr, "usage: bench <row> <calls>")
		os.Exit(2)
	}
	row := os.Args[1]
	calls, err := strconv.Atoi(os.Args[2])
	if err != nil {
		panic(err)
	}
	var call func()
	switch row {
	case "bulk":
		w := newWorld(true, 1)
		w.open(1)
		call = func() { w.stream(1460) }
	case "stream":
		w := newWorld(false, 1)
		w.open(1)
		call = func() { w.stream(64 * 1024) }
	case "rpc":
		w := newWorld(false, 1)
		w.open(1)
		call = func() { w.rpc(128) }
	case "lifecycle":
		w := newWorld(false, 1)
		call = func() { w.lifecycle(256) }
	case "many16", "many256":
		n := 16
		if row == "many256" {
			n = 256
		}
		w := newWorld(false, n)
		w.open(n)
		call = func() { w.segment(64) }
	default:
		fmt.Fprintf(os.Stderr, "no row %s\n", row)
		os.Exit(2)
	}
	for i := 0; i < calls; i++ {
		call()
	}
}
