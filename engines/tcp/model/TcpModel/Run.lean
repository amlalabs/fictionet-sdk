import TcpModel.Host

/-! # The model runs

Two hosts joined by a wire that hands each one's IP requests to the other
as datagrams: a handshake, a data transfer, and a close, evaluated. -/

namespace TcpModel.Run

open TcpProtoSpec Aeneas.Std

/-- RFC 6298's recommended values: alpha 1/8, beta 1/4, a 1 ms clock, an
initial RTO and floor of one second, a 60 second maximum. -/
def profile : RtoProfile :=
  { alpha := 1 / 8, beta := 1 / 4, granularity := 1, initial := 1000, floor := 1000, cap := some 60000 }

def config : Config :=
  { rto := profile, isnClock := fun t => t * 250, isnOffset := fun _ _ _ => 0,
    mmsR := 1480, mmsS := 1480, r1 := 3, r2 := 8, r2Syn := 6 }


def hostA : Host := Host.init ⟨config, fun _ => v4 10 0 0 1⟩
def hostB : Host := Host.init ⟨config, fun _ => v4 10 0 0 2⟩

def noChanges : Changes :=
  { timeout_ms := none, diffserv := none, nagle := none, r2 := none, keep_alive := none,
    reports := none, ttl := none, r2_syn := none, ack_delay := none }

def noMptcp : fictionet_engine_tcp.types.Mptcp :=
  { octets := Aeneas.Std.Array.from (List.replicate 40 (u8 0)) (by simp), len := u8 0 }

def endpoint (addr : Option Address) (port : Nat) (remote : Option Socket) : Endpoint :=
  { address := addr, port := u16 port, remote, route := none, remote_broadcast := false,
    local_foreign := false, options := { changes := noChanges, mptcp := noMptcp } }

def params : SendParams := { urgent := false, push := true, timeout_ms := none, mptcp := noMptcp }

/-- An IPv4 header with these addresses (only the fields the model reads). -/
def ipHeader (src dst : Address) : Octets :=
  [0x45, 0, 0, 0, 0, 0, 0x40, 0, 64, 6, 0, 0] ++
    (addrOctets src).map UInt8.ofNat ++ (addrOctets dst).map UInt8.ofNat

/-- The wire: a SEND from one host arrives at the other as a datagram. -/
def carry : IpRequest → Option IpUp
  | .Send x =>
    let hdr := ipHeader x.source x.destination
    let p := hdr ++ x.payload
    some (.Upward (.Transport (u8 6)
      { packet := p, start := u32 hdr.length, «end» := u32 p.length, specific := .Destination,
        link := .Unicast, reply_allowed := true, directed_broadcast := false,
        source_directed_broadcast := false, from_outside := false, source_anycast := false }))
  | _ => none

/-- Run the wire both ways until neither host has anything for IP. -/
def settle (now : Nat) : Nat → Host × Host → Host × Host
  | 0, p => p
  | fuel + 1, (a, b) =>
    if a.down.isEmpty && b.down.isEmpty then (a, b)
    else
      let toB := a.down.filterMap carry
      let toA := b.down.filterMap carry
      let a := { a with down := [] }
      let b := { b with down := [] }
      let b := toB.foldl (fun s x => Host.fromIp s now x) b
      let a := toA.foldl (fun s x => Host.fromIp s now x) a
      settle now fuel (a, b)

def Event.describe : Event → String
  | .Named h => s!"named {h.val}"
  | .Refused _ _ => "refused"
  | .Opened h _ => s!"opened {h.val}"
  | .Stream h (.Readable n) => s!"readable {h.val} {n.val}"
  | .Stream h (.Report _) => s!"report {h.val}"
  | .Stream h (.Refused _) => s!"call refused {h.val}"
  | .Closed h _ _ => s!"closed {h.val}"
  | .Status h _ => s!"status {h.val}"
  | .Writable h n => s!"writable {h.val} {n.val}"

def phaseOf (s : Host) (h : Nat) : String :=
  match s.find (usize h) with
  | some r => reprStr r.tcb.phase
  | none => "none"

def buffer : Buffer := List.replicate 4096 0

/-- B listens on port 80; A opens a connection to it. -/
def opened : Host × Host :=
  let b := Host.fromApp hostB 0 (.opening (.Listen (endpoint none 80 none) buffer buffer))
  let a := Host.fromApp hostA 0
    (.opening (.Open (endpoint (some (v4 10 0 0 1)) 4000 (some { address := v4 10 0 0 2, port := u16 80 }))
      buffer buffer))
  settle 1 10 (a, b)

-- The handshake: both ends ESTABLISHED, each told `opened`.
#guard phaseOf opened.1 1 = "TcpModel.Phase.established"
#guard phaseOf opened.2 1 = "TcpModel.Phase.established"
#eval (opened.1.up.map Event.describe, opened.2.up.map Event.describe)

/-- A writes "hello" in place and SENDs it; B reads it in place and
RECEIVEs it. -/
def transferred : Host × Host :=
  let (a, b) := opened
  let a := { a with up := [] }
  let b := { b with up := [] }
  let a := a.write (usize 1) "hello".toUTF8.toList
  let a := Host.fromApp a 2 (.command (.Stream (usize 1) (.Send (u64 5) params)))
  settle 3 10 (a, b)

#guard transferred.2.readable (usize 1) = "hello".toUTF8.toList
#eval (transferred.1.up.map Event.describe, transferred.2.up.map Event.describe)
#eval String.fromUTF8! (ByteArray.mk (transferred.2.readable (usize 1)).toArray)

/-- B takes the octets; A closes, then B closes; A waits out TIME-WAIT. -/
def closed : Host × Host :=
  let (a, b) := transferred
  let a := { a with up := [] }
  let b := { b with up := [] }
  let b := Host.fromApp b 4 (.command (.Stream (usize 1) (.Receive (u64 5))))
  let a := Host.fromApp a 5 (.command (.Stream (usize 1) .Close))
  let (a, b) := settle 6 10 (a, b)
  let b := Host.fromApp b 7 (.command (.Stream (usize 1) .Close))
  let (a, b) := settle 8 10 (a, b)
  (a.tick (8 + 2 * 120000), b)

#guard closed.2.readable (usize 1) = []
#guard phaseOf closed.1 1 = "none"
#guard phaseOf closed.2 1 = "none"
#eval (closed.1.up.map Event.describe, closed.2.up.map Event.describe)

/-- What an RFC log entry is, in a word. -/
def entryName : Entry Message → String
  | .sent x _ => s!"sent {x.seg.header.seq.toNat}+{x.seg.data.length}"
  | .received x _ => s!"received {x.seg.header.seq.toNat}+{x.seg.data.length} {reprStr x.d.action}"
  | .user _ c => s!"user {reprStr c}"
  | .report _ r => s!"report {reprStr r}"
  | .rtt _ r => s!"rtt {r}"
  | .congestion _ c => s!"congestion {c.cwnd}"
  | .wire (.closed _ c) => s!"closed {reprStr c}"
  | .refused _ c _ => s!"refused {reprStr c}"
  | _ => "other"

-- B's log, ended by its deletion: the passive OPEN, the handshake, the
-- octets received and returned by RECEIVE, the FIN handshake, the deletion
-- and its report.
#eval closed.2.finished.map (·.map entryName)
#guard closed.2.finished.any fun l => l.any fun e =>
  match e with
  | .user _ (.receive d) => d == "hello".toUTF8.toList
  | _ => false

/-- A segment for no connection is answered with a reset (§3.10.7.1). -/
def unmatched : Host :=
  let (_, b) := closed
  match opened.1.find (usize 1) with
  | none => b
  | some r =>
    let seg := r.tcb.segment 7 9 (Tcb.flags true false false false false) [] []
    match carry (sendOf (v4 10 0 0 1) (v4 10 0 0 2) seg 0 none) with
    | some x => Host.fromIp { b with down := [] } 9 x
    | none => b

#guard unmatched.down.length = 1

end TcpModel.Run
