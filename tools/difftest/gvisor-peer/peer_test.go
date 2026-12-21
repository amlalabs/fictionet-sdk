package main

// Behaviors of the netstack the difftest runs showed, each on two hosts of
// this program joined directly (no harness).

import (
	"bytes"
	"fmt"
	"os"
	"runtime"
	"strings"
	"testing"

	"gvisor.dev/gvisor/pkg/tcpip"
	"gvisor.dev/gvisor/pkg/tcpip/header"
	"gvisor.dev/gvisor/pkg/tcpip/network/ipv4"
	"gvisor.dev/gvisor/pkg/tcpip/transport/tcp"

	"fictionet.dev/difftest/gvisor-peer/simclock"
)

// TestMain runs the tests on one P, as main does: settle relies on it.
func TestMain(m *testing.M) {
	runtime.GOMAXPROCS(1)
	os.Exit(m.Run())
}

// testPeer is a peer as the program makes it.
func testPeer() *peer {
	return &peer{settler: simclock.NewSettler(), applyOnAccept: true}
}

func pair(t *testing.T, p *peer) (*host, *host) {
	t.Helper()
	mk := func(last byte, seed uint64) *host {
		a := tcpip.AddrFrom4([4]byte{10, 0, 0, last})
		return newHost(p, []byte{2, 0, 0, 0, 0, last}, seed, 1500,
			[]tcpip.ProtocolAddress{{Protocol: ipv4.ProtocolNumber, AddressWithPrefix: tcpip.AddressWithPrefix{Address: a, PrefixLen: 24}}}, nil)
	}
	return mk(1, 1), mk(2, 2)
}

// run carries frames between the two hosts until the link is quiet, moving
// the clock to `now` ms.
func run(a, b *host, now int64) { runAcc(a, b, now, true) }

func runAcc(a, b *host, now int64, acc bool) {
	for i := 0; i < 1000; i++ {
		fa := a.drain()
		fb := b.drain()
		if testing.Verbose() {
			println("iter", i, len(fa), len(fb), a.link.NumQueued(), b.link.NumQueued())
		}
		for _, f := range fa {
			if testing.Verbose() && len(f) > 47 {
				println("  a->b len", len(f), "flags", f[47], "dport", int(f[36])<<8|int(f[37]))
			}
			b.inject(f)
		}
		for _, f := range fb {
			if testing.Verbose() && len(f) > 47 {
				println("  b->a len", len(f), "flags", f[47], "dport", int(f[36])<<8|int(f[37]))
			}
		}
		for _, f := range fb {
			a.inject(f)
		}
		// The link takes 100 us.
		at := now*1e6 + int64(i)*1e5
		a.advance(at)
		b.advance(at)
		if acc {
			a.accept()
			b.accept()
		}
		if testing.Verbose() {
			n, ok := a.clock.Next()
			println("  after", a.link.NumQueued(), b.link.NumQueued(), a.clock.NowNanos(), n, ok, a.state(0))
		}
		if len(fa) == 0 && len(fb) == 0 && a.link.NumQueued() == 0 && b.link.NumQueued() == 0 {
			return
		}
	}
}

func opts(rx int) tcpOptions {
	return tcpOptions{rx: rx, tx: 65535, nagle: true, keepAlive: -1, timeout: -1, ackDelay: -1, hopLimit: -1}
}

// An endpoint whose application reads everything must offer a window again.
// Here the server endpoint's receive buffer is set below what it holds
// (as an application's SO_RCVBUF after accept would) and the application
// reads all of it.
func TestReceiveBufferShrunkWithDataQueued(t *testing.T) {
	a, b := pair(t, testPeer())
	srv := len(b.tcp)
	b.tcp = append(b.tcp, &tcpSocket{opts: opts(65535)})
	if e := b.listen(srv, 80); e != "" {
		t.Fatal(e)
	}
	cli := len(a.tcp)
	a.tcp = append(a.tcp, &tcpSocket{opts: opts(65535)})
	if e := a.connect(cli, false, tcpip.AddrFrom4([4]byte{10, 0, 0, 2}), 80, 5000); e != "" {
		t.Fatal(e)
	}
	run(a, b, 1)
	var w1, w2 writer
	a.handle(opStats, &reader{}, &w1)
	b.handle(opStats, &reader{}, &w2)
	t.Logf("a: %s\nb: %s", w1.String(), w2.String())
	s := b.tcp[srv].ep
	if s == nil {
		t.Fatal("not accepted")
	}
	data := bytes.Repeat([]byte{1}, 3000)
	var r bytes.Reader
	r.Reset(data)
	if _, err := a.tcp[cli].ep.Write(&r, tcpip.WriteOptions{}); err != nil {
		t.Fatal(err)
	}
	a.settle()
	run(a, b, 2)
	s.SocketOptions().SetReceiveBufferSize(1774, true)
	a.settle()
	var buf bytes.Buffer
	n, err := s.Read(&buf, tcpip.ReadOptions{})
	a.settle()
	t.Logf("read %d (%v), state %v", n.Count, err, s.EndpointState())
	run(a, b, 3)
	// A zero-window probe from the client is answered with the window.
	r.Reset(data[:1])
	a.tcp[cli].ep.Write(&r, tcpip.WriteOptions{})
	a.settle()
	run(a, b, 400)
	run(a, b, 2000)
	q := sendQueue(a.tcp[cli].ep)
	t.Logf("client octets unacknowledged 2 s after the read: %d", q)
	if q != 0 {
		t.Errorf("the server read everything, yet its window stays shut: %d octets never taken", q)
	}
	_ = tcp.StateEstablished
}

// The same with the data in before the application accepts the connection
// (seed 4000014: the client's first data rides on the handshake's ACK).
func TestDataQueuedBeforeAccept(t *testing.T) {
	a, b := pair(t, testPeer())
	srv := len(b.tcp)
	b.tcp = append(b.tcp, &tcpSocket{opts: opts(1774)})
	if e := b.listen(srv, 80); e != "" {
		t.Fatal(e)
	}
	cli := len(a.tcp)
	a.tcp = append(a.tcp, &tcpSocket{opts: opts(65535)})
	if e := a.connect(cli, false, tcpip.AddrFrom4([4]byte{10, 0, 0, 2}), 80, 5000); e != "" {
		t.Fatal(e)
	}
	runAcc(a, b, 1, false)
	data := bytes.Repeat([]byte{1}, 2590)
	var r bytes.Reader
	r.Reset(data)
	n, _ := a.tcp[cli].ep.Write(&r, tcpip.WriteOptions{})
	a.settle()
	runAcc(a, b, 2, false)
	b.accept()
	s := b.tcp[srv].ep
	if s == nil {
		t.Fatal("not accepted")
	}
	b.close(srv, false)
	got := 0
	for i := 0; i < 50; i++ {
		var buf bytes.Buffer
		res, err := s.Read(&buf, tcpip.ReadOptions{})
		a.settle()
		if err == nil {
			got += res.Count
		}
		runAcc(a, b, int64(10+i*100), false)
	}
	t.Logf("wrote %d, server read %d, client unacked %d", n, got, sendQueue(a.tcp[cli].ep))
	if got != int(n) {
		t.Errorf("server read %d of %d", got, n)
	}
}

// udpFrame is an Ethernet frame with an IPv4 UDP datagram from 10.0.0.9:9
// to 10.0.0.2:port whose checksum computes to zero, so it is sent as
// all ones (RFC 768: "If the computed checksum is zero, it is
// transmitted as all ones").
func udpFrame(port uint16) []byte {
	payload := []byte{0, 0, 1, 2, 3, 4}
	src := tcpip.AddrFrom4([4]byte{10, 0, 0, 9})
	dst := tcpip.AddrFrom4([4]byte{10, 0, 0, 2})
	build := func() []byte {
		f := make([]byte, header.EthernetMinimumSize+header.IPv4MinimumSize+header.UDPMinimumSize+len(payload))
		eth := header.Ethernet(f)
		eth.Encode(&header.EthernetFields{SrcAddr: "\x02\x00\x00\x00\x00\x09", DstAddr: "\x02\x00\x00\x00\x00\x02", Type: header.IPv4ProtocolNumber})
		ip := header.IPv4(f[header.EthernetMinimumSize:])
		ip.Encode(&header.IPv4Fields{TotalLength: uint16(len(f) - header.EthernetMinimumSize), TTL: 64, Protocol: uint8(header.UDPProtocolNumber), SrcAddr: src, DstAddr: dst})
		ip.SetChecksum(^ip.CalculateChecksum())
		u := header.UDP(ip.Payload())
		u.Encode(&header.UDPFields{SrcPort: 9, DstPort: port, Length: uint16(header.UDPMinimumSize + len(payload))})
		copy(u.Payload(), payload)
		return f
	}
	// Choose the first payload word so the checksum computes to zero.
	f := build()
	ip := header.IPv4(f[header.EthernetMinimumSize:])
	u := header.UDP(ip.Payload())
	sum := onesSum(header.PseudoHeaderChecksum(header.UDPProtocolNumber, src, dst, u.Length()), u)
	// sum covers the datagram with the word at 0 and checksum 0; the word
	// that brings it to 0xffff makes the computed checksum zero.
	w := ^sum
	payload[0], payload[1] = byte(w>>8), byte(w)
	f = build()
	ip = header.IPv4(f[header.EthernetMinimumSize:])
	u = header.UDP(ip.Payload())
	if c := ^onesSum(header.PseudoHeaderChecksum(header.UDPProtocolNumber, src, dst, u.Length()), u); c != 0 {
		panic(fmt.Sprintf("computed checksum %#x, not zero", c))
	}
	u.SetChecksum(0xffff)
	return f
}

// onesSum is the one's complement sum of b, started at initial.
func onesSum(initial uint16, b []byte) uint16 {
	v := uint32(initial)
	for i := 0; i+1 < len(b); i += 2 {
		v += uint32(b[i])<<8 | uint32(b[i+1])
	}
	if len(b)%2 == 1 {
		v += uint32(b[len(b)-1]) << 8
	}
	for v > 0xffff {
		v = v&0xffff + v>>16
	}
	return uint16(v)
}

func oneHost(t *testing.T) *host {
	a := tcpip.AddrFrom4([4]byte{10, 0, 0, 2})
	return newHost(testPeer(), []byte{2, 0, 0, 0, 0, 2}, 2, 1500,
		[]tcpip.ProtocolAddress{{Protocol: ipv4.ProtocolNumber, AddressWithPrefix: tcpip.AddressWithPrefix{Address: a, PrefixLen: 24}}}, nil)
}

// Seed 4004979 (gvisor as the stack under test, no ICMP port unreachable
// for udp item 1, checksum OnesForZero): a datagram whose checksum field
// is all ones because the sum computed to zero is a valid datagram.
func TestUDPChecksumAllOnes(t *testing.T) {
	h := oneHost(t)
	var w writer
	h.handle(opUDPSocket, &reader{b: []byte{0x39, 0x30}}, &w) // port 12345
	h.inject(udpFrame(12345))
	var got writer
	h.handle(opUDPRecv, &reader{b: []byte{0, 0, 0, 0}}, &got)
	if got.Len() == 0 || got.Bytes()[0] == 0 {
		t.Errorf("a datagram with checksum 0xffff (computed zero) to an open port was not delivered")
	}
	// To a closed port: ICMP port unreachable.
	h.drain()
	h.inject(udpFrame(4000))
	h.advance(1e6)
	out := h.drain()
	if len(out) == 0 {
		t.Errorf("no ICMP port unreachable for such a datagram to a closed port")
	}
}

// withData gives an Ethernet/IPv4/TCP frame with n octets of text added
// to its segment, lengths and checksums made right.
func withData(frame []byte, n int) []byte {
	f := append(append([]byte(nil), frame...), bytes.Repeat([]byte{0x5a}, n)...)
	ip := header.IPv4(f[header.EthernetMinimumSize:])
	ip.SetTotalLength(uint16(len(f) - header.EthernetMinimumSize))
	ip.SetChecksum(0)
	ip.SetChecksum(^ip.CalculateChecksum())
	tcpb := header.TCP(ip.Payload())
	tcpb.SetChecksum(0)
	ps := header.PseudoHeaderChecksum(header.TCPProtocolNumber, ip.SourceAddress(), ip.DestinationAddress(), uint16(len(tcpb)))
	tcpb.SetChecksum(^onesSum(ps, tcpb))
	return f
}

// segs describes the TCP segments of frames: flags, ack, window, length.
func segs(frames [][]byte) []string {
	var out []string
	for _, f := range frames {
		if len(f) < header.EthernetMinimumSize+header.IPv4MinimumSize+header.TCPMinimumSize || header.Ethernet(f).Type() != header.IPv4ProtocolNumber {
			continue
		}
		ip := header.IPv4(f[header.EthernetMinimumSize:])
		tc := header.TCP(ip.Payload())
		out = append(out, fmt.Sprintf("[%v] ack=%d win=%d len=%d", tc.Flags(), tc.AckNumber(), tc.WindowSize(), len(tc.Payload())))
	}
	return out
}

// Seeds 4000014 and 4000143 (default draw, ours>gvisor): our client's
// first text rides on the ACK that completes the handshake. Here the
// client's handshake ACK is given n octets of text on its way to the
// listener, whose socket has a small receive buffer.
func TestTextOnTheHandshakeAck(t *testing.T) {
	p := testPeer()
	if os.Getenv("NO_APPLY") != "" {
		p.applyOnAccept = false
	}
	// No 509-octet buffer: gVisor counts segment bookkeeping against it and drops the text.
	for _, rx := range []int{1774, 65535} {
		a, b := pair(t, p)
		srv := len(b.tcp)
		b.tcp = append(b.tcp, &tcpSocket{opts: opts(rx)})
		if e := b.listen(srv, 80); e != "" {
			t.Fatal(e)
		}
		cli := len(a.tcp)
		a.tcp = append(a.tcp, &tcpSocket{opts: opts(65535)})
		if e := a.connect(cli, false, tcpip.AddrFrom4([4]byte{10, 0, 0, 2}), 80, 5000); e != "" {
			t.Fatal(e)
		}
		now := int64(1e6)
		var handshakeAck []byte
		for i := 0; i < 20 && handshakeAck == nil; i++ {
			for _, f := range a.drain() {
				if len(f) > 47 && f[47] == 0x10 && handshakeAck == nil {
					handshakeAck = f // the bare ACK after the SYN,ACK
					continue
				}
				b.inject(f)
			}
			for _, f := range b.drain() {
				a.inject(f)
			}
			now += 1e5
			a.advance(now)
			b.advance(now)
		}
		if handshakeAck == nil {
			t.Fatal("no handshake ACK")
		}
		n := 23
		if rx == 1774 {
			n = 768
		}
		b.inject(withData(handshakeAck, n))
		b.advance(now + 1e5)
		b.accept()
		answer := segs(b.drain())
		got := 0
		if s := b.tcp[srv].ep; s != nil {
			var buf bytes.Buffer
			r, err := s.Read(&buf, tcpip.ReadOptions{})
			a.settle()
			if err == nil {
				got = r.Count
			}
		}
		b.advance(now + 2e5)
		after := segs(b.drain())
		t.Logf("rx %d: answer to the ACK with text %v; read %d; then %v", rx, answer, got, after)
		if got != n {
			t.Errorf("rx %d: the listener's new connection read %d of the %d octets on the handshake ACK", rx, got, n)
		}
		if len(answer) == 0 {
			t.Errorf("rx %d: the %d octets on the handshake ACK drew no acknowledgment", rx, n)
		}
		if len(answer) > 0 && strings.Contains(answer[len(answer)-1], "win=0 ") && len(after) == 0 {
			t.Errorf("rx %d: the window shut on the handshake ACK's text, the application read it all, and no window update followed", rx)
		}
	}
}
