import TcpProtoSpec.WireRoundTrip

/-!
# SYN cookies (RFC 4987 §3.6)

A host may answer a <SYN> for a port whose listener is busy without keeping
any record of it: the sequence number of its <SYN,ACK> carries what it needs
(the cookie), and the <ACK> that completes the handshake gives it back. Then
the host rebuilds the <SYN> and <SYN,ACK> it would have logged, from that
<ACK>, and the connection goes on as if it had kept them.

* `mssTable`, `bucket`: the four peer MSS values a cookie can carry, and
  which one a <SYN> gets (the largest not above its MSS; none below the
  first).
* `Tag`, `token`: this side's keyed tag of a pair, the peer's ISN, a 60 s
  epoch and a bucket; the sequence number is its low 30 bits above the two
  bucket bits.
* `SynAckOk`: the <SYN,ACK> that answers a <SYN> without a record.
* `confirms`: the peer MSS and ISN an <ACK> confirms at a time, if it
  confirms one: its SEG.SEQ is the ISN + 1 (an <ACK>) or the ISN (a window
  probe).
* `rebuiltSyn`, `rebuiltSynAck`: the handshake a record rebuilds from a
  confirming <ACK> and the ISN it confirms.

The host rules that use these (when a cookie may be sent, when a confirming
<ACK> is held, how a record opens from one) are in the TCP host form
(`HostForm.EvOk`, `HostForm.CookieOpensOk`).
-/

/- RFC 4987 §3.6, verbatim:

   SYN cookies go a step further and allocate no state at all for
   connections in SYN-RECEIVED.  Instead, they encode most of the state
   (and all of the strictly required) state that they would normally
   keep into the sequence number transmitted on the SYN-ACK.  If the SYN
   was not spoofed, then the acknowledgement number (along with several
   other fields) in the ACK that completes the handshake can be used to
   reconstruct the state to be put into the TCB.
-/

/- RFC 4987 §3.6, verbatim:

   The exact mechanism for encoding state into the SYN-ACK sequence
   number can be implementation dependent.
-/

/- RFC 4987 §3.6, verbatim:

   For example, an encoding of the Maximum
   Segment Size (MSS) advertised on the SYN has been accommodated by
   using 2 sequence number bits to represent 4 predefined common MSS
   values.
-/

/- RFC 4987 §3.6, verbatim:

   Similarly to SYN caches, SYN cookies do not handle application data
   piggybacked on the SYN segment.
-/

/- RFC 4987 §3.6, verbatim:

   Another problem with SYN cookies is for applications where the first
   application data is sent by the passive host.  If this host is
   handling a large number of connections, then packet loss may be
   likely.  When a handshake-completing ACK from the initiator is lost,
   the passive side's application layer never is notified of the
   connection's existence and never sends data, even though the
   initiator thinks that the connection has been successfully
   established.
-/

namespace TcpProtoSpec.Cookie

open TcpProtoSpec

/-- The four peer MSS values a cookie can carry, in increasing order. -/
def mssTable : IpVersion → List Nat
  | .v4 => [536, 1300, 1440, 1460]
  | .v6 => [1220, 1420, 1440, 8940]

/-- The index of the largest table value not above the peer's MSS; none
below the first. A cookie never offers back a larger MSS than the peer
gave. -/
def bucket (v : IpVersion) (peerMss : Nat) : Option (Fin 4) :=
  if (mssTable v).getD 3 0 ≤ peerMss then some 3
  else if (mssTable v).getD 2 0 ≤ peerMss then some 2
  else if (mssTable v).getD 1 0 ≤ peerMss then some 1
  else if (mssTable v).getD 0 0 ≤ peerMss then some 0
  else none

/-- A cookie's epoch is 60 seconds long. -/
def epochMs : Nat := 60000

/-- The epoch of time `t` (ms). -/
def epoch (t : Nat) : Nat := t / epochMs

/-- The keyed tag of a pair (the IP layer with both addresses, the local
and remote ports), the peer's ISN, an epoch and a bucket. Which function
and which key are this side's choice ("The exact mechanism for encoding
state into the SYN-ACK sequence number can be implementation dependent",
RFC 4987 §3.6). -/
abbrev Tag := Network → (localPort remotePort : UInt16) → (peerIsn : UInt32) →
  (epoch : Nat) → Fin 4 → UInt32

/-- What a host that answers with SYN cookies uses: its keyed tag, its
MMS_R (`LocalConfig.mmsR`), which bounds the MSS it offers on a cookie
<SYN,ACK> as on every SYN it sends, and the Diffserv field of a connection
whose program set none (`EndpointConfig.diffserv`). -/
structure Keyed where
  tag : Tag
  mmsR : Nat
  diffserv : Nat

/-- The sequence number: the tag's low 30 bits above the two bucket bits. -/
def token (tag : Tag) (net : Network) (lp rp : UInt16) (peerIsn : UInt32) (e : Nat) (b : Fin 4) :
    UInt32 :=
  (tag net lp rp peerIsn e b <<< 2) ||| UInt32.ofNat b.val

/-- The peer's MSS on a <SYN>: its first MSS option, or the default when it
has none (RFC 9293 §3.7.1, MUST-15; `SendMss`). -/
def peerMss (net : Network) (syn : Segment) : Nat :=
  syn.mssValues.headD (defaultSendMss net.version)

/-- The control bits of a <SYN,ACK>: SYN and ACK, nothing else. -/
def synAckOnly : Flags :=
  { cwr := false, ece := false, urg := false, ack := true, psh := false, rst := false,
    syn := true, fin := false }

/-- The control bits of a <SYN>: SYN, nothing else. -/
def synOnly : Flags :=
  { cwr := false, ece := false, urg := false, ack := false, psh := false, rst := false,
    syn := true, fin := false }

/-- The <SYN,ACK> `reply` that answers the <SYN> `syn` at time `t` without a
record: a bare <SYN> is answered with `<SEQ=cookie><ACK=SEG.SEQ+1><CTL=SYN,ACK>`
from the ports it came to, window 0, and only an MSS option, whose value is
bounded as every MSS this side sends on a SYN is (`SendRules`:
`∀ v ∈ s.mssValues, f.syn = true ∧ v + 20 ≤ cfg.mmsR`); the cookie is the
token of the pair, the peer's ISN, this epoch and the bucket of the peer's
MSS, and a peer MSS with no bucket gets no cookie. No text. -/
structure SynAckOk (tag : Tag) (net : Network) (mmsR : Nat) (t : Nat) (syn reply : Segment) :
    Prop where
  bare_syn : syn.header.flags.syn = true ∧ syn.header.flags.ack = false ∧
    syn.header.flags.rst = false ∧ syn.header.flags.fin = false
  seq : ∃ b, bucket net.version (peerMss net syn) = some b ∧
    reply.header.seq =
      token tag net reply.header.srcPort reply.header.dstPort syn.header.seq (epoch t) b
  ack : reply.header.ack = syn.header.seq + 1
  flags : reply.header.flags = synAckOnly
  ports : reply.header.srcPort = syn.header.dstPort ∧ reply.header.dstPort = syn.header.srcPort
  window : reply.header.window = 0
  options : ∃ mss : UInt16, 0 < mss.toNat ∧ mss.toNat + 20 ≤ mmsR ∧ reply.options = [.mss mss]
  no_data : reply.data = []

/-- Whether `c` is the token of the pair the <ACK> `x` came for, the
peer's ISN `isn`, the epoch `e` and the bucket in `c`'s low two bits. -/
def tokenOf (tag : Tag) (net : Network) (x : Segment) (isn : UInt32) (e : Nat) (c : UInt32) :
    Bool :=
  c == token tag net x.header.dstPort x.header.srcPort isn e
    ⟨c.toNat % 4, Nat.mod_lt _ (by decide)⟩

/-- Whether `c` is the token of the pair the <ACK> `x` came for and the
peer's ISN `isn`, for the epoch of time `t` or the one before (a cookie
lives 60 to 120 s). -/
def tokenAt (tag : Tag) (net : Network) (t : Nat) (x : Segment) (isn : UInt32) (c : UInt32) :
    Bool :=
  tokenOf tag net x isn (epoch t) c || (0 < epoch t && tokenOf tag net x isn (epoch t - 1) c)

/-- The peer MSS and ISN an <ACK> confirms at time `t`: an ACK without SYN
or RST whose SEG.ACK-1 is the token of its pair and an ISN at this epoch or
the one before, the MSS read as the table value of the bucket in its low two
bits. The ISN is SEG.SEQ-1, the <ACK> of the handshake; failing that,
SEG.SEQ, a window probe: the cookie <SYN,ACK> offers window 0, and a peer
probes a closed window with no octet at SND.UNA-1, its ISN (Linux
`tcp_xmit_probe_skb`; `cookie_v4_check` reads the cookie from SEG.ACK-1
alone). None when it confirms nothing. -/
def confirms (tag : Tag) (net : Network) (t : Nat) (x : Segment) : Option (Nat × UInt32) :=
  let f := x.header.flags
  let c := x.header.ack - 1
  let mss := (mssTable net.version).getD (c.toNat % 4) 0
  if f.ack && !f.syn && !f.rst then
    if tokenAt tag net t x (x.header.seq - 1) c then some (mss, x.header.seq - 1)
    else if tokenAt tag net t x x.header.seq c then some (mss, x.header.seq)
    else none
  else none

/-- The <SYN> a record rebuilds from a confirming <ACK> `x` and the ISN
`isn` it confirms: `<SEQ=isn><CTL=SYN>` from the <ACK>'s ports, its window,
the confirmed MSS as its only option, no text; framed over `net` as a
segment that arrived. -/
def rebuiltSyn (net : Network) (x : Segment) (isn : UInt32) (peerMss : Nat) : Segment :=
  WireRoundTrip.sent net
    { header := { x.header with seq := isn, ack := 0, flags := synOnly, urgent := 0 },
      options := [.mss (UInt16.ofNat peerMss)], data := [] }

/-- The <SYN,ACK> a record rebuilds from a confirming <ACK> `x` and the ISN
`isn` it confirms: `<SEQ=SEG.ACK-1><ACK=isn+1><CTL=SYN,ACK>` to the <ACK>'s
source, window 0, this side's MSS as its only option, no text; framed over
`net`. -/
def rebuiltSynAck (net : Network) (x : Segment) (isn : UInt32) (localMss : Nat) : Segment :=
  WireRoundTrip.sent net
    { header := { x.header with
        srcPort := x.header.dstPort, dstPort := x.header.srcPort,
        seq := x.header.ack - 1, ack := isn + 1, flags := synAckOnly, window := 0,
        urgent := 0 },
      options := [.mss (UInt16.ofNat localMss)], data := [] }

end TcpProtoSpec.Cookie
