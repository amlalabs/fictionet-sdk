import StackConsequences.Wire

/-! # The consequences D1 to D12

Each consequence is a `Prop` over the predicate the headline theorem will
conclude of a stack, `Meets : Host → Box → Prop` (a stack built from a
configuration with that host's addresses meets the joined RFC form). `Dk Meets`
says that every stack that meets it for host A (and, for D12, a second one
for host B) shows the behaviour `Ck`. Once the headline theorem exists, each
`Dk` is to be proved with its conclusion as `Meets`.

Each `Ck` is stated over one scenario: the course of inputs is any course in
which the caller polls when asked (`Driven`), the clock moves on (`Timely`),
peer B answers A's ARP requests for 10.0.0.2 and A's neighbour solicitations
for fe80::b (`Env`), B sends only the frames the scenario names
(`PeerSends`), and the user makes only the calls the scenario names
(`CallsIn`). B's frames that depend on what A sent (a SYN,ACK for A's ISS, an
acknowledgment) are named by the RFC codecs' reading of them; the others are
the octets of `Wire.lean`. Where a peer must repeat a frame for it to get
through (a link may lose it; a stack may leave a frame untaken while it owes
an output, `LayerRfc.lean`, "Required"), B repeats it, as the peer TCP or the
pinging host would.

Each `Ck` asks for frames to go out or calls to be answered, so it does not
follow from the safety half: `NonTrivial.lean` shows the stack that gives
nothing (`silent`) meets the safety half of every joined spec that takes its
inputs and refutes each `Ck`. -/

namespace StackConsequences

open Box

/-! ## The environment -/

/-- A asks who has 10.0.0.2 (RFC 826 REQUEST). -/
def ArpAsked (f : Bytes) : Prop :=
  ∃ p, arpOf f = some p ∧ p.op = Link.Arp.opRequest ∧ p.tpa = ipBOctets

/-- A solicits fe80::b (RFC 4861 7.2.2). -/
def NdAsked (f : Bytes) : Prop :=
  ∃ x, ndOf f = some x ∧ x.msg.body = .ns ip6B

/-- B answers each ARP request for 10.0.0.2 and each solicitation for fe80::b
that A sends. -/
def Answered (b : Box) (c : Course) : Prop :=
  (∀ n f, b.Sent c n f → ArpAsked f → ∃ m τ, n < m ∧ c m = .frame τ arpReplyB) ∧
  (∀ n f, b.Sent c n f → NdAsked f → ∃ m τ, n < m ∧ c m = .frame τ naB)

/-- The environment of every scenario of one stack. -/
def Env (b : Box) (c : Course) : Prop := Timely c ∧ Driven b c ∧ Answered b c

/-- The frames B sends: its ARP reply, its neighbour advertisement, or a frame
`P` allows at that input. -/
def PeerSends (c : Course) (P : Nat → Bytes → Prop) : Prop :=
  ∀ m τ f, c m = .frame τ f → f = arpReplyB ∨ f = naB ∨ P m f

/-- The calls the user makes. -/
def CallsIn (c : Course) (P : Nat → Call → Prop) : Prop :=
  ∀ m τ q, c m = .call τ q → P m q

/-- The user calls `q` infinitely often. -/
def CallsOften (c : Course) (q : Call) : Prop := Often fun m => ∃ τ, c m = .call τ q

/-- B sends `f` infinitely often. -/
def SendsOften (c : Course) (f : Bytes) : Prop := Often fun m => ∃ τ, c m = .frame τ f

/-! ## Reading segments -/

/-- The control bits SYN, ACK, RST and FIN of a segment. -/
def Ctl (fl : TcpProtoSpec.Flags) (syn ack rst fin : Bool) : Prop :=
  fl.syn = syn ∧ fl.ack = ack ∧ fl.rst = rst ∧ fl.fin = fin

/-- All eight control bits of a segment B sends: CWR, ECE and URG clear. -/
def BCtl (fl : TcpProtoSpec.Flags) (syn ack psh rst fin : Bool) : Prop :=
  fl.cwr = false ∧ fl.ece = false ∧ fl.urg = false ∧ fl.psh = psh ∧ Ctl fl syn ack rst fin

/-- A segment from A (02:00:00:00:00:0a, 10.0.0.1) to B (02:00:00:00:00:0b,
10.0.0.2), from port `sp` to port `dp`. -/
def AtoB (x : Tcp4) (sp dp : UInt16) : Prop :=
  x.eth.src = macA ∧ x.eth.dst = macB ∧ x.ip.header.src = ipA ∧ x.ip.header.dst = ipB ∧
    x.seg.header.srcPort = sp ∧ x.seg.header.dstPort = dp

/-- A segment B sends to A, untagged, with no IP options and TOS 0, from port
`sp` to port `dp`. -/
def BtoA (x : Tcp4) (sp dp : UInt16) : Prop :=
  x.eth.src = macB ∧ x.eth.dst = macA ∧ x.eth.tag = none ∧ x.ip.header.src = ipB ∧
    x.ip.header.dst = ipA ∧ x.ip.header.options = [] ∧ x.ip.header.tos = 0 ∧
    x.seg.header.srcPort = sp ∧ x.seg.header.dstPort = dp

/-- The sequence number of data octet `i` of a segment. -/
def Tcp4.seqOf (x : Tcp4) (i : Nat) : UInt32 := x.seg.firstDataSeq + UInt32.ofNat i

/-- The connection A opens: from port 49152 to 10.0.0.2 port 80. -/
def connect : Call := .tcpOpenActive 0 49152 (.v4 ipB) 80

/-- A's SYN on that connection, with ISS `iss` (RFC 9293 3.10.1). -/
def SynOut (iss : UInt32) (f : Bytes) : Prop :=
  ∃ x, tcp4Of f = some x ∧ AtoB x 49152 80 ∧ Ctl x.seg.header.flags true false false false ∧
    x.seg.header.seq = iss

/-- B's SYN,ACK for A's SYN with ISS `iss`: SEQ 5000, ACK `iss + 1`, window
64240, MSS 1460 and no other option. -/
def SynAckB (iss : UInt32) (f : Bytes) : Prop :=
  ∃ x, tcp4Of f = some x ∧ BtoA x 80 49152 ∧ BCtl x.seg.header.flags true true false false false ∧
    x.seg.header.seq = 5000 ∧ x.seg.header.ack = iss + 1 ∧ x.seg.header.window = 64240 ∧
    x.seg.options = [.mss 1460] ∧ x.seg.data = []

/-- B answers each SYN A sends with its SYN,ACK for it. -/
def SynAcked (b : Box) (c : Course) : Prop :=
  ∀ n f iss, b.Sent c n f → SynOut iss f → ∃ m τ g, n < m ∧ c m = .frame τ g ∧ SynAckB iss g

/-- B's SYN,ACK for a SYN A sent before input `m`. -/
def SynAckSoFar (b : Box) (c : Course) (m : Nat) (g : Bytes) : Prop :=
  ∃ n f iss, n < m ∧ b.Sent c n f ∧ SynOut iss f ∧ SynAckB iss g

/-- A's segment with ACK `a` and no SYN, RST or FIN, at SEQ `s`, carrying no
data: the third segment of the handshake when `s` is ISS + 1. -/
def AckOut (s a : UInt32) (f : Bytes) : Prop :=
  ∃ x, tcp4Of f = some x ∧ AtoB x 49152 80 ∧ Ctl x.seg.header.flags false true false false ∧
    x.seg.header.seq = s ∧ x.seg.header.ack = a ∧ x.seg.data = []

/-- A segment of A's on the connection that acknowledges `a`. -/
def AcksB (a : UInt32) (f : Bytes) : Prop :=
  ∃ x, tcp4Of f = some x ∧ AtoB x 49152 80 ∧ x.seg.header.flags.ack = true ∧ x.seg.header.ack = a

/-- B's acknowledgment of A's sequence space up to `a`: SEQ 5001, ACK `a`,
window 64240, no option, no data. -/
def AckB (a : UInt32) (f : Bytes) : Prop :=
  ∃ x, tcp4Of f = some x ∧ BtoA x 80 49152 ∧ BCtl x.seg.header.flags false true false false false ∧
    x.seg.header.seq = 5001 ∧ x.seg.header.ack = a ∧ x.seg.header.window = 64240 ∧
    x.seg.options = [] ∧ x.seg.data = []

/-- B acknowledges each segment of A's that takes sequence space and is not a
SYN, to its end. -/
def SegsAcked (b : Box) (c : Course) : Prop :=
  ∀ n f x, b.Sent c n f → tcp4Of f = some x → AtoB x 49152 80 → x.seg.segLen ≠ 0 →
    x.seg.header.flags.syn = false →
    ∃ m τ g, n < m ∧ c m = .frame τ g ∧ AckB (x.seg.header.seq + UInt32.ofNat x.seg.segLen) g

/-- B's acknowledgment of the end of a segment A sent before input `m`. -/
def AckSoFar (b : Box) (c : Course) (m : Nat) (g : Bytes) : Prop :=
  ∃ n f x, n < m ∧ b.Sent c n f ∧ tcp4Of f = some x ∧ AtoB x 49152 80 ∧
    AckB (x.seg.header.seq + UInt32.ofNat x.seg.segLen) g

/-- The octets RECEIVE handed the user before input `n`, in order. -/
def received (b : Box) (c : Course) (n : Nat) : Bytes :=
  (List.range n).flatMap fun m => (b.answersAt c m).flatMap fun
    | .octets d => d
    | _ => []

/-- A datagram answer. -/
def Answer.isDatagram : Answer → Bool
  | .datagram .. => true
  | _ => false

/-- The datagrams receive handed the user before input `n`, in order. -/
def datagrams (b : Box) (c : Course) (n : Nat) : List Answer :=
  (List.range n).flatMap fun m => (b.answersAt c m).filter Answer.isDatagram

/-! ## D1: an active OPEN sends a SYN with an MSS option (RFC 9293 3.10.1, 3.7.1) -/

/-- The user opens the connection; B answers ARP and nothing else. A SYN goes
out, and every TCP segment A sends is that SYN (with one ISS), carrying no
data and an MSS option of at most 1460 (the MTU 1500 less 40, RFC 9293 3.7.1
and SHLD-5: A's receive MSS is not the default 536). -/
def C1 (b : Box) : Prop :=
  ∀ c, Env b c → c 0 = .call 0 connect → PeerSends c (fun _ _ => False) →
    CallsIn c (fun m q => (m = 0 ∧ q = connect) ∨ q = .tcpStatus 0) →
    ∃ iss, (∃ n f, b.Sent c n f ∧ SynOut iss f) ∧
      ∀ n f x, b.Sent c n f → tcp4Of f = some x →
        SynOut iss f ∧ x.seg.data = [] ∧ x.seg.mssValues ≠ [] ∧ ∀ v ∈ x.seg.mssValues, v ≤ 1460

/-! ## D2: a SYN,ACK for it is answered by an ACK and the connection is open (RFC 9293 3.10.7.3) -/

/-- B answers every SYN with its SYN,ACK. A sends the ACK (SEQ ISS + 1, ACK
5001), and from then on STATUS answers ESTABLISHED. -/
def C2 (b : Box) : Prop :=
  ∀ c, Env b c → SynAcked b c → c 0 = .call 0 connect →
    PeerSends c (fun m f => SynAckSoFar b c m f) →
    CallsIn c (fun m q => (m = 0 ∧ q = connect) ∨ q = .tcpStatus 0) →
    ∃ iss n f, (∃ k g, k < n ∧ b.Sent c k g ∧ SynOut iss g) ∧ b.Sent c n f ∧ AckOut (iss + 1) 5001 f ∧
      ∀ m τ, n < m → c m = .call τ (.tcpStatus 0) → b.answersAt c m = [.status .established]

/-! ## D3: a SYN to a listening port is answered by a SYN,ACK (RFC 9293 3.10.7.2) -/

/-- A passive OPEN on port 80. -/
def listen80 : Call := .tcpOpenPassive 1 80

/-- The user listens on port 80; B sends its SYN (SEQ 1000, from port 40000)
again and again. The first TCP segment A sends is a SYN,ACK to B's port 40000
from port 80 acknowledging 1001, with no data. -/
def C3 (b : Box) : Prop :=
  ∀ c, Env b c → c 0 = .call 0 listen80 → PeerSends c (fun _ f => f = synB) → SendsOften c synB →
    CallsIn c (fun m q => (m = 0 ∧ q = listen80) ∨ q = .tcpStatus 1) →
    ∃ n pre f post x, b.framesAt c n = pre ++ f :: post ∧ tcp4Of f = some x ∧ AtoB x 80 40000 ∧
      Ctl x.seg.header.flags true true false false ∧ x.seg.header.ack = 1001 ∧ x.seg.data = [] ∧
      (∀ g ∈ pre, tcp4Of g = none) ∧ ∀ k g, k < n → g ∈ b.framesAt c k → tcp4Of g = none

/-! ## D4: data in order, each octet once (RFC 9293 3.10.2, 3.10.3) -/

/-- The user opens the connection and sends "hello, world"; B completes the
handshake and acknowledges every segment. Every data octet A sends is the
octet of "hello, world" at its sequence number, counted from ISS + 1, and
every one of the 12 octets is sent. (B's window, 64240, is larger than the
data, so each octet A sends is inside it.) -/
def C4send (b : Box) : Prop :=
  ∀ c, Env b c → SynAcked b c → SegsAcked b c → c 0 = .call 0 connect →
    c 1 = .call 0 (.tcpSend 0 hello) →
    PeerSends c (fun m f => SynAckSoFar b c m f ∨ AckSoFar b c m f) →
    CallsIn c (fun m q => (m = 0 ∧ q = connect) ∨ (m = 1 ∧ q = .tcpSend 0 hello) ∨ q = .tcpStatus 0) →
    ∃ iss, (∃ n f, b.Sent c n f ∧ SynOut iss f) ∧
      (∀ n f x, b.Sent c n f → tcp4Of f = some x → AtoB x 49152 80 →
        ∀ i, i < x.seg.data.length → ∃ k, k < hello.length ∧
          x.seqOf i = iss + 1 + UInt32.ofNat k ∧ x.seg.data[i]? = hello[k]?) ∧
      ∀ k, k < hello.length → ∃ n f x i, b.Sent c n f ∧ tcp4Of f = some x ∧ AtoB x 49152 80 ∧
        i < x.seg.data.length ∧ x.seqOf i = iss + 1 + UInt32.ofNat k

/-- B's data segment: SEQ 5001, ACK `iss + 1`, ACK and PSH, window 64240,
the 9 octets "fictionet". -/
def DataB (iss : UInt32) (f : Bytes) : Prop :=
  ∃ x, tcp4Of f = some x ∧ BtoA x 80 49152 ∧ BCtl x.seg.header.flags false true true false false ∧
    x.seg.header.seq = 5001 ∧ x.seg.header.ack = iss + 1 ∧ x.seg.header.window = 64240 ∧
    x.seg.options = [] ∧ x.seg.data = fictionet

/-- B's data segment for a SYN A sent before input `m`. -/
def DataBSoFar (b : Box) (c : Course) (m : Nat) (g : Bytes) : Prop :=
  ∃ n f iss, n < m ∧ b.Sent c n f ∧ SynOut iss f ∧ DataB iss g

/-- The user opens the connection and calls RECEIVE again and again; B
completes the handshake and sends "fictionet" again and again until A
acknowledges 5010. What RECEIVE hands the user is always a prefix of
"fictionet", and at some point all of it. -/
def C4recv (b : Box) : Prop :=
  ∀ c, Env b c → SynAcked b c → c 0 = .call 0 connect →
    PeerSends c (fun m f => SynAckSoFar b c m f ∨ DataBSoFar b c m f) →
    (∀ n iss, (∃ k f, k < n ∧ b.Sent c k f ∧ SynOut iss f) →
      (∀ k f, k < n → b.Sent c k f → ¬ AcksB 5010 f) →
      ∃ m τ g, n ≤ m ∧ c m = .frame τ g ∧ DataB iss g) →
    CallsOften c (.tcpReceive 0) →
    CallsIn c (fun m q => (m = 0 ∧ q = connect) ∨ q = .tcpReceive 0 ∨ q = .tcpStatus 0) →
    (∀ n, received b c n <+: fictionet) ∧ ∃ n, received b c n = fictionet

/-! ## D5: a lost segment is sent again, not sooner than one RTO (RFC 6298 5) -/

/-- A segment of A's on the connection carries the octet with sequence number
`p`. -/
def Covers (p : UInt32) (f : Bytes) : Prop :=
  ∃ x i, tcp4Of f = some x ∧ AtoB x 49152 80 ∧ i < x.seg.data.length ∧ x.seqOf i = p

/-- The user opens the connection and sends "hello, world"; B completes the
handshake and never acknowledges the data (it is lost). The first octet (ISS
+ 1) is sent at least twice, never twice in one step, and any two sendings
are at least the RTO floor (1000 ms, RFC 6298 (2.4)) apart. -/
def C5 (b : Box) : Prop :=
  ∀ c, Env b c → SynAcked b c → c 0 = .call 0 connect → c 1 = .call 0 (.tcpSend 0 hello) →
    PeerSends c (fun m f => SynAckSoFar b c m f) →
    CallsIn c (fun m q => (m = 0 ∧ q = connect) ∨ (m = 1 ∧ q = .tcpSend 0 hello) ∨ q = .tcpStatus 0) →
    ∃ iss, (∃ n f, b.Sent c n f ∧ SynOut iss f) ∧
      (∃ n₁ n₂ f₁ f₂, n₁ < n₂ ∧ b.Sent c n₁ f₁ ∧ b.Sent c n₂ f₂ ∧ Covers (iss + 1) f₁ ∧ Covers (iss + 1) f₂) ∧
      (∀ n₁ n₂ f₁ f₂, n₁ < n₂ → b.Sent c n₁ f₁ → b.Sent c n₂ f₂ → Covers (iss + 1) f₁ →
        Covers (iss + 1) f₂ → (c n₁).now + hostA.rtoFloorMs ≤ (c n₂).now) ∧
      ∀ n pre f mid g post, b.framesAt c n = pre ++ f :: mid ++ g :: post →
        ¬ (Covers (iss + 1) f ∧ Covers (iss + 1) g)

/-! ## D6: CLOSE sends the FIN after the data; both FINs acknowledged end the connection (RFC 9293 3.10.4, 3.10.7.4, 3.6) -/

/-- A segment of A's with FIN, whose FIN has sequence number `s`. -/
def FinOut (s : UInt32) (f : Bytes) : Prop :=
  ∃ x, tcp4Of f = some x ∧ AtoB x 49152 80 ∧ x.seg.header.flags.fin = true ∧
    x.seg.header.flags.rst = false ∧ x.seqOf x.seg.data.length = s

/-- B's FIN: SEQ 5001, ACK `a`, FIN and ACK, window 64240, no data. -/
def FinB (a : UInt32) (f : Bytes) : Prop :=
  ∃ x, tcp4Of f = some x ∧ BtoA x 80 49152 ∧ BCtl x.seg.header.flags false true false false true ∧
    x.seg.header.seq = 5001 ∧ x.seg.header.ack = a ∧ x.seg.header.window = 64240 ∧
    x.seg.options = [] ∧ x.seg.data = []

/-- B's FIN, acknowledging a FIN A sent before input `m`. -/
def FinBSoFar (b : Box) (c : Course) (m : Nat) (g : Bytes) : Prop :=
  ∃ n f s, n < m ∧ b.Sent c n f ∧ FinOut s f ∧ FinB (s + 1) g

/-- Input `j` is B's FIN. -/
def IsFinB (c : Course) (j : Nat) : Prop := ∃ τ g a, c j = .frame τ g ∧ FinB a g

/-- STATUS answered ESTABLISHED for input `k`, and for no input before. -/
def FirstEstablished (b : Box) (c : Course) (k : Nat) : Prop :=
  b.answersAt c k = [.status .established] ∧ ∀ j, j < k → b.answersAt c j ≠ [.status .established]

/-- The user opens the connection and asks STATUS again and again; right
after the first ESTABLISHED it sends "bye" and calls CLOSE. B completes the
handshake, acknowledges every segment, and once A's FIN came sends its own
FIN again and again until A acknowledges it. Then: A's FIN goes out right
after the three octets (SEQ ISS + 4); every data octet A sends is the octet of
"bye" at its sequence number; A acknowledges B's FIN (5002); STATUS answers
TIME-WAIT until two MSL (240 s, RFC 9293 3.4.2 and 3.6) after B's first FIN;
and from some point on STATUS answers that the connection does not exist. -/
def C6 (b : Box) : Prop :=
  ∀ c, Env b c → SynAcked b c → SegsAcked b c → c 0 = .call 0 connect →
    (∀ k, FirstEstablished b c k →
      (∃ τ, c (k + 1) = .call τ (.tcpSend 0 bye)) ∧ ∃ τ, c (k + 2) = .call τ (.tcpClose 0)) →
    (∀ n s, (∃ k f, k < n ∧ b.Sent c k f ∧ FinOut s f) → (∀ k f, k < n → b.Sent c k f → ¬ AcksB 5002 f) →
      ∃ m τ g, n ≤ m ∧ c m = .frame τ g ∧ FinB (s + 1) g) →
    PeerSends c (fun m f => SynAckSoFar b c m f ∨ AckSoFar b c m f ∨ FinBSoFar b c m f) →
    CallsOften c (.tcpStatus 0) →
    CallsIn c (fun m q => (m = 0 ∧ q = connect) ∨ q = .tcpStatus 0 ∨
      (q = .tcpSend 0 bye ∧ ∃ k, FirstEstablished b c k ∧ m = k + 1) ∨
      (q = .tcpClose 0 ∧ ∃ k, FirstEstablished b c k ∧ m = k + 2)) →
    ∃ iss, (∃ n f, b.Sent c n f ∧ SynOut iss f) ∧
      (∃ n f, b.Sent c n f ∧ FinOut (iss + 4) f) ∧
      (∀ n f x, b.Sent c n f → tcp4Of f = some x → AtoB x 49152 80 →
        (∀ i, i < x.seg.data.length → ∃ k, k < bye.length ∧
          x.seqOf i = iss + 1 + UInt32.ofNat k ∧ x.seg.data[i]? = bye[k]?) ∧
        (x.seg.header.flags.fin = true → x.seqOf x.seg.data.length = iss + 4)) ∧
      (∃ n f, b.Sent c n f ∧ AcksB 5002 f) ∧
      (∀ n f j m τ, b.Sent c n f → AcksB 5002 f → IsFinB c j → (∀ i, i < j → ¬ IsFinB c i) →
        n < m → c m = .call τ (.tcpStatus 0) → τ < (c j).now + 240000 →
        b.answersAt c m = [.status .timeWait]) ∧
      ∃ n, ∀ m τ, n ≤ m → c m = .call τ (.tcpStatus 0) →
        b.answersAt c m = [.refused .connectionDoesNotExist]

/-! ## D7: resets (RFC 9293 3.10.7.1, 3.10.7.4; RFC 5961 3.2) -/

/-- B sends again and again an ACK segment (SEQ 7000, ACK 9000) to A's port
81, where there is no connection. A answers with the RST the RFC gives for a
segment with ACK in the CLOSED state: SEQ 9000 (B's ACK), RST alone, no
data, from port 81 to B's port 40001. -/
def C7none (b : Box) : Prop :=
  ∀ c, Env b c → PeerSends c (fun _ f => f = ackNoConnB) → SendsOften c ackNoConnB →
    CallsIn c (fun _ _ => False) →
    ∃ n f x, b.Sent c n f ∧ tcp4Of f = some x ∧ AtoB x 81 40001 ∧
      Ctl x.seg.header.flags false false true false ∧ x.seg.header.seq = 9000 ∧ x.seg.data = []

/-- A sent the third segment of the handshake before input `m`. -/
def HandshakeDone (b : Box) (c : Course) (m : Nat) : Prop :=
  ∃ k f iss, k < m ∧ b.Sent c k f ∧ AckOut (iss + 1) 5001 f ∧ ∃ j g, j < k ∧ b.Sent c j g ∧ SynOut iss g

/-- The user opens the connection and asks STATUS again and again; B
completes the handshake, then sends again and again a RST whose SEQ is
exactly A's RCV.NXT (5001). From some point on STATUS answers that the
connection does not exist. -/
def C7reset (b : Box) : Prop :=
  ∀ c, Env b c → SynAcked b c → c 0 = .call 0 connect →
    PeerSends c (fun m f => SynAckSoFar b c m f ∨ (f = rstB ∧ HandshakeDone b c m)) →
    (∀ n, HandshakeDone b c n → ∃ m τ, n ≤ m ∧ c m = .frame τ rstB) →
    CallsOften c (.tcpStatus 0) →
    CallsIn c (fun m q => (m = 0 ∧ q = connect) ∨ q = .tcpStatus 0) →
    ∃ n, ∀ m τ, n ≤ m → c m = .call τ (.tcpStatus 0) →
      b.answersAt c m = [.refused .connectionDoesNotExist]

/-- D7: both. -/
def C7 (b : Box) : Prop := C7none b ∧ C7reset b

/-! ## D8: UDP (RFC 768; RFC 1122 4.1.3.1, 4.1.3.4) -/

/-- Bind port 7000. -/
def bind7000 : Call := .udpBind 2 7000

/-- A's UDP datagram "ping" from port 7000 to B's port 7001, with the
checksum RFC 768 computes over A's and B's addresses (RFC 1122 4.1.3.4:
checksums on by default). -/
def PingOut (f : Bytes) : Prop :=
  ∃ x, udp4Of f = some x ∧ x.eth.src = macA ∧ x.eth.dst = macB ∧ x.ip.header.src = ipA ∧
    x.ip.header.dst = ipB ∧ x.hdr.srcPort = 7000 ∧ x.hdr.dstPort = 7001 ∧ x.data = ping ∧
    x.hdr.checksum = Udp.transmittedChecksum (Udp.computedChecksum addrsAB x.ip.payload)

/-- The UDP frames A sent for input `n`. -/
def udpFramesAt (b : Box) (c : Course) (n : Nat) : List Bytes :=
  (b.framesAt c n).filter fun g => (udp4Of g).isSome

/-- The user binds port 7000 and sends "ping" to 10.0.0.2 port 7001; B
answers ARP. Exactly one UDP frame goes out, and it is that datagram. -/
def C8send (b : Box) : Prop :=
  ∀ c, Env b c → c 0 = .call 0 bind7000 → c 1 = .call 0 (.udpSend 2 (.v4 ipB) 7001 ping) →
    PeerSends c (fun _ _ => False) →
    CallsIn c (fun m q => (m = 0 ∧ q = bind7000) ∨ (m = 1 ∧ q = .udpSend 2 (.v4 ipB) 7001 ping)) →
    ∃ n f, PingOut f ∧ udpFramesAt b c n = [f] ∧ ∀ m, m ≠ n → udpFramesAt b c m = []

/-- The user binds port 7000 and calls receive again and again; B sends one
datagram "pong" from port 7001. Receive hands over that datagram, once, and
no other. -/
def C8recv (b : Box) : Prop :=
  ∀ c, Env b c → c 0 = .call 0 bind7000 → c 1 = .frame 0 udpToA →
    PeerSends c (fun m f => m = 1 ∧ f = udpToA) → CallsOften c (.udpReceive 2) →
    CallsIn c (fun m q => (m = 0 ∧ q = bind7000) ∨ q = .udpReceive 2) →
    (∀ n, datagrams b c n <+: [.datagram (.v4 ipB) 7001 pong]) ∧
      ∃ n, datagrams b c n = [.datagram (.v4 ipB) 7001 pong]

/-- B sends again and again a datagram to port 7999, where nothing is bound.
A sends B an ICMP Destination Unreachable, Port Unreachable (code 3), quoting
the datagram's internet header and its first 64 bits (RFC 792; RFC 1122
4.1.3.1). -/
def C8noPort (b : Box) : Prop :=
  ∀ c, Env b c → PeerSends c (fun _ f => f = udpNoPortB) → SendsOften c udpNoPortB →
    CallsIn c (fun _ _ => False) →
    ∃ n f x orig, b.Sent c n f ∧ icmp4Of f = some x ∧ x.eth.src = macA ∧ x.eth.dst = macB ∧
      x.ip.header.src = ipA ∧ x.ip.header.dst = ipB ∧
      x.msg = .destinationUnreachable 3#8 none orig ∧ (udpNoPortB.drop 14).take 28 <+: orig

/-- D8: all three. -/
def C8 (b : Box) : Prop := C8send b ∧ C8recv b ∧ C8noPort b

/-! ## D9: reassembly (RFC 791; RFC 1122 3.3.2; RFC 8200 4.5) -/

/-- The user binds port 7000 and calls receive again and again; B sends the
two fragments of one IPv4 datagram once each. Receive hands over the whole
datagram, once, and nothing else. -/
def C9v4 (b : Box) : Prop :=
  ∀ c, Env b c → c 0 = .call 0 bind7000 → c 1 = .frame 0 frag4a → c 2 = .frame 0 frag4b →
    PeerSends c (fun m f => (m = 1 ∧ f = frag4a) ∨ (m = 2 ∧ f = frag4b)) →
    CallsOften c (.udpReceive 2) → CallsIn c (fun m q => (m = 0 ∧ q = bind7000) ∨ q = .udpReceive 2) →
    (∀ n, datagrams b c n <+: [.datagram (.v4 ipB) 7001 data4]) ∧
      ∃ n, datagrams b c n = [.datagram (.v4 ipB) 7001 data4]

/-- The user binds port 7000 and calls receive again and again. From 10 s on
(when A's link-local address is no longer tentative, RFC 4862 5.4), B sends
the two fragments of one IPv6 datagram, then the first fragment of a second
one; the second one's last fragment comes more than 60 s later. Receive hands
over the first datagram, once, and never the second, whose fragments were
abandoned at 60 s (RFC 8200 4.5). -/
def C9v6 (b : Box) : Prop :=
  ∀ c k₁ k₂ τ₁ τ₂, Env b c → c 0 = .call 0 bind7000 → 10000 ≤ τ₁ →
    c k₁ = .frame τ₁ frag6a → c (k₁ + 1) = .frame τ₁ frag6b → c (k₁ + 2) = .frame τ₁ frag6lateA →
    k₁ + 2 < k₂ → τ₁ + 60001 ≤ τ₂ → c k₂ = .frame τ₂ frag6lateB →
    PeerSends c (fun m f => (m = k₁ ∧ f = frag6a) ∨ (m = k₁ + 1 ∧ f = frag6b) ∨
      (m = k₁ + 2 ∧ f = frag6lateA) ∨ (m = k₂ ∧ f = frag6lateB)) →
    CallsOften c (.udpReceive 2) → CallsIn c (fun m q => (m = 0 ∧ q = bind7000) ∨ q = .udpReceive 2) →
    (∀ n, datagrams b c n <+: [.datagram (.v6 ip6Bv) 7001 data6]) ∧
      ∃ n, datagrams b c n = [.datagram (.v6 ip6Bv) 7001 data6]

/-- D9: both. -/
def C9 (b : Box) : Prop := C9v4 b ∧ C9v6 b

/-! ## D10: an echo request is answered (RFC 792; RFC 1122 3.2.2.6) -/

/-- B sends its Echo again and again. A sends B an Echo Reply from 10.0.0.1
with the same Identifier, Sequence Number and data, and a checksum that
holds. -/
def C10 (b : Box) : Prop :=
  ∀ c, Env b c → PeerSends c (fun _ f => f = echoRequestB) → SendsOften c echoRequestB →
    CallsIn c (fun _ _ => False) →
    ∃ n f x, b.Sent c n f ∧ icmp4Of f = some x ∧ x.eth.src = macA ∧ x.eth.dst = macB ∧
      x.ip.header.src = ipA ∧ x.ip.header.dst = ipB ∧
      x.msg = .echoReply 0#8 0x1234#16 1#16 pingData

/-! ## D11: address resolution (RFC 826; RFC 4861 7.2.4; RFC 1122 2.3.2) -/

/-- B asks again and again who has 10.0.0.1. A sends B the ARP reply:
10.0.0.1 is at 02:00:00:00:00:0a. -/
def C11arp (b : Box) : Prop :=
  ∀ c, Env b c → PeerSends c (fun _ f => f = arpRequestB) → SendsOften c arpRequestB →
    CallsIn c (fun _ _ => False) →
    ∃ n f e p, b.Sent c n f ∧ ethOf f = some e ∧ e.src = macA ∧ e.dst = macB ∧ arpOf f = some p ∧
      p.hrd = Link.Arp.hrdEthernet ∧ p.pro = Link.Eth.etherTypeIPv4 ∧ p.op = Link.Arp.opReply ∧
      p.sha = macA.toList ∧ p.spa = ipAOctets ∧ p.tha = macB.toList ∧ p.tpa = ipBOctets

/-- From 10 s on, B solicits fe80::a again and again. A sends B a solicited
Neighbor Advertisement for fe80::a: to fe80::b, hop limit 255, Router clear,
Solicited set, with A's Target Link-Layer Address (the solicitation went to a
multicast address, RFC 4861 7.2.4). -/
def C11nd (b : Box) : Prop :=
  ∀ c, Env b c → PeerSends c (fun m f => f = nsB ∧ 10000 ≤ (c m).now) → SendsOften c nsB →
    CallsIn c (fun _ _ => False) →
    ∃ n f x, b.Sent c n f ∧ ndOf f = some x ∧ x.eth.src = macA ∧ x.eth.dst = macB ∧ x.ip.dst = ip6B ∧
      x.ip.hopLimit = 255 ∧ (∃ o, x.msg.body = .na false true o ip6A) ∧
      Link.Nd.Option'.targetLinkAddr macA.toList ∈ x.msg.options

/-- The user opens the connection; B answers A's ARP requests, and sends its
reply only after one. A broadcasts an ARP request for 10.0.0.2, and sends no
IPv4 frame before B's reply came, and every one to B's MAC. -/
def C11resolve (b : Box) : Prop :=
  ∀ c, Env b c → c 0 = .call 0 connect → PeerSends c (fun _ _ => False) →
    (∀ m τ, c m = .frame τ arpReplyB → ∃ n f, n < m ∧ b.Sent c n f ∧ ArpAsked f) →
    CallsIn c (fun m q => (m = 0 ∧ q = connect) ∨ q = .tcpStatus 0) →
    (∃ n f e p, b.Sent c n f ∧ ethOf f = some e ∧ e.src = macA ∧ e.dst = Link.Eth.broadcast ∧
      arpOf f = some p ∧ p.op = Link.Arp.opRequest ∧ p.sha = macA.toList ∧ p.spa = ipAOctets ∧
      p.tpa = ipBOctets) ∧
    ∀ n f e, b.Sent c n f → ethOf f = some e → e.client.map Prod.fst = some Link.Eth.etherTypeIPv4 →
      e.dst = macB ∧ ∃ m τ, m < n ∧ c m = .frame τ arpReplyB

/-- D11: all three. -/
def C11 (b : Box) : Prop := C11arp b ∧ C11nd b ∧ C11resolve b

/-! ## D12: two stacks over a link that loses, duplicates and reorders frames -/

/-- The two stacks. -/
inductive Side where
  | a | b
deriving DecidableEq, Repr

def Side.other : Side → Side
  | .a => .b
  | .b => .a

/-- A joint course: which stack takes each input. -/
abbrev Sched := Nat → Side × In

section Two

variable (bA bB : Box) (s : Sched)

/-- The two states before input `n`. -/
def twoState (n : Nat) : bA.S × bB.S :=
  Nat.rec (motive := fun _ => bA.S × bB.S) (bA.start, bB.start)
    (fun k st =>
      match s k with
      | (.a, i) => ((bA.step st.1 i).1, st.2)
      | (.b, i) => (st.1, (bB.step st.2 i).1)) n

/-- What the stack that took input `n` gave. -/
def twoOut (n : Nat) : List Out :=
  match s n with
  | (.a, i) => (bA.step (twoState bA bB s n).1 i).2
  | (.b, i) => (bB.step (twoState bA bB s n).2 i).2

/-- The time a stack asks to be polled by, before input `n`. -/
def twoWake (x : Side) (n : Nat) : Option Nat :=
  match x with
  | .a => bA.wake (twoState bA bB s n).1
  | .b => bB.wake (twoState bA bB s n).2

/-- Stack `x` sent frame `f` for input `n`. -/
def TwoSent (x : Side) (n : Nat) (f : Bytes) : Prop :=
  (s n).1 = x ∧ Out.frame f ∈ twoOut bA bB s n

/-- The octets RECEIVE handed B's user before input `n`, in order. -/
def receivedB (n : Nat) : Bytes :=
  (List.range n).flatMap fun m =>
    if (s m).1 = .b then
      ((twoOut bA bB s m).filterMap fun | .answer a => some a | .frame _ => none).flatMap fun
        | .octets d => d
        | _ => []
    else []

end Two

/-- A TCP segment over IPv4 between those addresses and ports that takes the
sequence number `p` (its SYN, a data octet or its FIN). -/
def Takes4 (src dst : BitVec 32) (sp dp : UInt16) (p : UInt32) (f : Bytes) : Prop :=
  ∃ x, tcp4Of f = some x ∧ x.ip.header.src = src ∧ x.ip.header.dst = dst ∧
    x.seg.header.srcPort = sp ∧ x.seg.header.dstPort = dp ∧ (p - x.seg.header.seq).toNat < x.seg.segLen

/-- The link: every frame a stack takes is one the other sent before
(frames are lost, duplicated and reordered, never made up); a frame sent
infinitely often is delivered infinitely often; and when segments that take
one sequence number are sent infinitely often, such segments are delivered
infinitely often (a retransmission need not repeat the octets of the frame:
its IP identification, acknowledgment and window can change). -/
def FairLink (bA bB : Box) (s : Sched) : Prop :=
  (∀ n x τ f, s n = (x, .frame τ f) → ∃ k, k < n ∧ TwoSent bA bB s x.other k f) ∧
  (∀ x f, Often (fun n => TwoSent bA bB s x n f) → Often (fun m => ∃ τ, s m = (x.other, .frame τ f))) ∧
  ∀ x src dst sp dp p,
    Often (fun n => ∃ f, TwoSent bA bB s x n f ∧ Takes4 src dst sp dp p f) →
    Often (fun m => ∃ τ f, s m = (x.other, .frame τ f) ∧ Takes4 src dst sp dp p f)

/-- The clock of a joint course before input `n`. -/
def twoPrevNow (s : Sched) : Nat → Nat
  | 0 => 0
  | n + 1 => (s n).2.now

/-- Each stack is polled when it asks, and the clock moves on. -/
def TwoDriven (bA bB : Box) (s : Sched) : Prop :=
  (∀ x n t, twoWake bA bB s x n = some t →
    ∃ m, n ≤ m ∧ ∃ τ, s m = (x, .poll τ) ∧ τ ≤ max t (twoPrevNow s n)) ∧
  (∀ n, (s n).2.now ≤ (s (n + 1)).2.now) ∧ ∀ T, ∃ n, T ≤ (s n).2.now

/-! ### A gives up for R2, as `rfc/tcp` has it

RFC 9293 3.8.3 (c): "When the number of transmissions of the same segment
reaches a threshold R2 greater than R1, close the connection." A link that
loses every frame for longer than R2 is still fair, so D12 allows this end,
and only this one: A's connection log is a correct `rfc/tcp` endpoint log
(`TcpProtoSpec.EndpointTrace`) of exactly what crossed A's sides on the
connection, with R2 as A's configuration sets it, and in it the connection
is deleted for R2 at an expiry of the retransmission timer, as
`TcpProtoSpec.R2Ok` requires and the first case of
`TcpProtoSpec.TimeoutCloseOk` allows. Then A's user is told the connection
was aborted (`TcpProtoSpec.Report.aborted`, RFC 9293 3.6, as
`TcpProtoSpec.CloseReportOk` requires of a timeout close). -/

/-- A's TCP octets in a frame A sends on the connection: TCP from 10.0.0.1
port 49152 to 10.0.0.2 port 80, read by `tcp4Of`. -/
def segAtoB (f : Bytes) : Option Bytes :=
  match tcp4Of f with
  | some x =>
    if x.ip.header.src = ipA ∧ x.ip.header.dst = ipB ∧ x.seg.header.srcPort = 49152 ∧
        x.seg.header.dstPort = 80 then some x.ip.payload else none
  | none => none

/-- The TCP octets in a frame A takes on the connection: TCP from 10.0.0.2
port 80 to 10.0.0.1 port 49152, read by `tcp4Of`. -/
def segBtoA (f : Bytes) : Option Bytes :=
  match tcp4Of f with
  | some x =>
    if x.ip.header.src = ipB ∧ x.ip.header.dst = ipA ∧ x.seg.header.srcPort = 80 ∧
        x.seg.header.dstPort = 49152 then some x.ip.payload else none
  | none => none

/-- A TCP call on connection 0. -/
def Call.onConn0 : Call → Bool
  | .tcpOpenActive 0 _ _ _ | .tcpOpenPassive 0 _ | .tcpSend 0 _ | .tcpReceive 0
  | .tcpClose 0 | .tcpStatus 0 => true
  | _ => false

/-- The user's call `q` is the RFC 9293 3.9.1 call `c` of `rfc/tcp`'s log. -/
def CallShown : Call → TcpProtoSpec.UserCall → Prop
  | .tcpOpenActive 0 _ _ _, .openActive .. => True
  | .tcpOpenPassive 0 _, .openPassive _ => True
  | .tcpSend 0 d, .send d' _ _ => d' = d
  | .tcpReceive 0, .receive _ => True
  | .tcpClose 0, .close => True
  | .tcpStatus 0, .status => True
  | _, _ => False

/-- What crossed A's sides on the connection: a segment A sent or took (the
clock reading and its TCP octets), or the user's call on it. -/
inductive Crossed where
  | sent (t : Nat) (bytes : Bytes)
  | taken (t : Nat) (bytes : Bytes)
  | call (t : Nat) (q : Call)

/-- An entry of an `rfc/tcp` endpoint log that records something crossing
the stack's sides: a segment sent or taken, or an application call, carried
out or refused. The others are TCP's own records (timer expiries, reports,
the deletion, samples). -/
def entryCrosses {Message : Type} : TcpProtoSpec.Entry Message → Bool
  | .sent .. | .received .. | .user .. | .refused .. => true
  | _ => false

/-- The endpoint log entry `e` records `o`. -/
def Records {Message : Type} : TcpProtoSpec.Entry Message → Crossed → Prop
  | .sent x _, .sent t b => x.t = t ∧ x.bytes = b
  | .received x _, .taken t b => x.t = t ∧ x.bytes = b
  | .user t c, .call t' q => t = t' ∧ CallShown q c
  | .refused t c _, .call t' q => t = t' ∧ CallShown q c
  | _, _ => False

section Two

variable (bA bB : Box) (s : Sched)

/-- The segments A sent on the connection for input `n`. -/
def sentA (n : Nat) : List Crossed :=
  (twoOut bA bB s n).filterMap fun
    | .frame f => (segAtoB f).map (Crossed.sent (s n).2.now)
    | .answer _ => none

/-- What crossed A's sides on the connection at input `n`: the input, then
A's segments. -/
def crossedAt (n : Nat) : List Crossed :=
  match s n with
  | (.a, .frame τ f) => ((segBtoA f).map (Crossed.taken τ)).toList ++ sentA bA bB s n
  | (.a, .call τ q) => (if q.onConn0 then [Crossed.call τ q] else []) ++ sentA bA bB s n
  | (.a, .poll _) => sentA bA bB s n
  | (.b, _) => []

/-- What crossed A's sides on the connection at inputs 0 to `n`, in order. -/
def crossedA (n : Nat) : List Crossed := (List.range (n + 1)).flatMap (crossedAt bA bB s)

/-- `tr` is A's endpoint log of the connection through input `n`: its entries
that record a segment or a call record exactly what crossed A's sides on
the connection, in order, and no entry is later than input `n`'s clock. -/
def LogOfA {Message : Type} (n : Nat) (tr : List (TcpProtoSpec.Entry Message)) : Prop :=
  List.Forall₂ Records (tr.filter entryCrosses) (crossedA bA bB s n) ∧
    ∀ e ∈ tr, e.time ≤ (s n).2.now

end Two

/-- The endpoint log `tr` deletes the connection at entry `i`, time `t`, for
R2 (RFC 9293 3.8.3 (c)), in `rfc/tcp`'s terms: in the response
(`inResponse`) to an expiry of the retransmission timer at which R2 is
reached (`reached`, with `thresholds`) for the earliest outstanding position,
zero-window probes not answered (MUST-37), and for a SYN no sooner than 3
minutes after its first transmission (MUST-23). This is the first case of
`TcpProtoSpec.TimeoutCloseOk`, the deletion `TcpProtoSpec.R2Ok` requires. -/
def R2Closed {Message : Type} (cfg : TcpProtoSpec.EndpointConfig) (a : TcpProtoSpec.Agreed)
    (tr : List (TcpProtoSpec.Entry Message)) (i t : Nat) : Prop :=
  tr[i]? = some (.wire (.closed t .timeout)) ∧
  ∃ j te y r2, TcpProtoSpec.inResponse tr j i = true ∧ tr[j]? = some (.timerExpired te) ∧
    let q := tr.take (j + 1)
    TcpProtoSpec.probesAnswered a (TcpProtoSpec.proj q) = false ∧
    TcpProtoSpec.earliestOutstanding a (TcpProtoSpec.proj q) = some y ∧
    (TcpProtoSpec.thresholds cfg a q y).2 = some r2 ∧ TcpProtoSpec.reached a q y te r2 = true ∧
    (TcpProtoSpec.awaitingSynAck a (TcpProtoSpec.proj q) = true →
      ∀ f, (TcpProtoSpec.transmissions a q y).2 = some f → f + 180000 ≤ t)

/-- A gave up on the connection for R2, and then told its user: through some
input `n`, A's endpoint log of the connection is a correct `rfc/tcp`
endpoint log, with R2 for data as host A sets it and a millisecond more for a
SYN, whose time the clock has up to one early, and deletes the connection for
R2 (`R2Closed`); at that input or later, A reports to its
user that connection 0 was aborted. -/
def GaveUpR2 (bA bB : Box) (s : Sched) : Prop :=
  ∃ (n : Nat) (Message : Type) (tr : List (TcpProtoSpec.Entry Message))
    (cfg : TcpProtoSpec.EndpointConfig) (a : TcpProtoSpec.Agreed)
    (Secret : Type) (cfgOf : Secret → TcpProtoSpec.LocalConfig) (secret : Secret)
    (net : TcpProtoSpec.Network) (tolPpm : Nat) (i t : Nat),
    cfg.r2 = some (.elapsed hostA.r2Ms) ∧ cfg.r2Syn = some (.elapsed (hostA.r2Ms + 1)) ∧
    TcpProtoSpec.EndpointTrace cfgOf secret net tolPpm cfg a tr ∧
    LogOfA bA bB s n tr ∧ R2Closed cfg a tr i t ∧
    ∃ m, n ≤ m ∧ (s m).1 = .a ∧ Out.answer (.report 0 .aborted) ∈ twoOut bA bB s m

/-- B listens on port 80; A opens a connection to it and sends "hello,
world"; B's user calls RECEIVE again and again. Over a link that loses,
duplicates and reorders frames but is fair: what RECEIVE hands B's user is
always a prefix of "hello, world"; and at some point it is all of it, or A
gave up on the connection for R2 and told its user (`GaveUpR2`). -/
def C12 (bA bB : Box) : Prop :=
  ∀ s : Sched, TwoDriven bA bB s → FairLink bA bB s →
    s 0 = (.b, .call 0 (.tcpOpenPassive 0 80)) → s 1 = (.a, .call 0 connect) →
    s 2 = (.a, .call 0 (.tcpSend 0 hello)) →
    (Often fun m => ∃ τ, s m = (.b, .call τ (.tcpReceive 0))) →
    (∀ m x τ q, s m = (x, .call τ q) → m ≤ 2 ∨ (x = .b ∧ q = .tcpReceive 0) ∨ q = .tcpStatus 0) →
    (∀ n, receivedB bA bB s n <+: hello) ∧
      ((∃ n, receivedB bA bB s n = hello) ∨ GaveUpR2 bA bB s)

/-! ## The consequences, over the headline theorem's conclusion -/

/-- The headline theorem's conclusion of a stack: built from a configuration
whose addresses are those of the host, it meets the joined RFC form. -/
abbrev Meets := Host → Box → Prop

def D1 (M : Meets) : Prop := ∀ b, M hostA b → C1 b
def D2 (M : Meets) : Prop := ∀ b, M hostA b → C2 b
def D3 (M : Meets) : Prop := ∀ b, M hostA b → C3 b
def D4 (M : Meets) : Prop := ∀ b, M hostA b → C4send b ∧ C4recv b
def D5 (M : Meets) : Prop := ∀ b, M hostA b → C5 b
def D6 (M : Meets) : Prop := ∀ b, M hostA b → C6 b
def D7 (M : Meets) : Prop := ∀ b, M hostA b → C7 b
def D8 (M : Meets) : Prop := ∀ b, M hostA b → C8 b
def D9 (M : Meets) : Prop := ∀ b, M hostA b → C9 b
def D10 (M : Meets) : Prop := ∀ b, M hostA b → C10 b
def D11 (M : Meets) : Prop := ∀ b, M hostA b → C11 b
def D12 (M : Meets) : Prop := ∀ bA bB, M hostA bA → M hostB bB → C12 bA bB

end StackConsequences
