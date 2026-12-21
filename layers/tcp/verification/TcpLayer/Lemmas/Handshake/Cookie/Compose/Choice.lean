import TcpLayer.Lemmas.Data.General.Go.Adv.React.ProcOutOfAdv
import TcpLayer.Lemmas.Handshake.Cookie.Host2.React

/-!
# The record's entries of a seated cookie confirmation

RFC 4987 §3.6: one `take_general` seats the connection a cookie <ACK>
confirms and takes the <ACK> on it. The record of the LISTEN row logs the
rebuilt <SYN>, the rebuilt <SYN,ACK>, the <ACK> and the <ACK>'s reactions.
This file names those entries, as the composed step chooses them:

* `synRx`: the rebuilt <SYN> (`Cookie.rebuiltSyn` of the <ACK>'s segment
  with the cookie's MSS) as the record takes it in LISTEN: processed and
  accepted, nothing queued, no Timestamp, from the active side (not a
  reopen), its octets the segment framed over the pair's network; it arrives
  as the <ACK> did (`ackArrival` with the rebuilt segment), and IP passed
  it with the <ACK>'s RecvMore;
* `synAckTx`: the rebuilt <SYN,ACK> (`Cookie.rebuiltSynAck`), window 0,
  sent with no IP options and nothing held;
* `ackRx`: the <ACK> as the seated SYN-RECEIVED row takes it (`openRx`),
  with what IP handed up with its octets (`ackArrival`), no CE honored (the
  connection agreed no ECN) and no RTT sample;
* `seatAgreed`: the cookie connection's agreement: the cookie's MSS, no
  window scale, no Timestamps;
* `seatSm`: what TCP hands IP with the rebuilt <SYN,ACK>: the pair's local
  address, no source route, the TTL and DiffServ settings of the listener's
  log;
* `cookieRest`: the <ACK>'s reactions as calls-log events: the urgent report,
  if any, and the first congestion record (`advRest` with no RTT sample and
  no window cut).
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv TcpLayerTopDataHostBurst
open TcpLayerTopDataGeneralRx
open TcpLayerTopDataProcBurst (optEntry)

set_option autoImplicit false

namespace TcpLayerCookieCompose

/-- The rebuilt <SYN> before framing: `Cookie.rebuiltSyn` frames it. -/
def synPre (x : Segment) (isn : UInt32) (peerMss : Nat) : Segment :=
  { header := { x.header with seq := isn, ack := 0, flags := Cookie.synOnly, urgent := 0 },
    options := [.mss (UInt16.ofNat peerMss)], data := [] }

theorem rebuiltSyn_eq (net : Network) (x : Segment) (isn : UInt32) (peerMss : Nat) :
    Cookie.rebuiltSyn net x isn peerMss = WireRoundTrip.sent net (synPre x isn peerMss) := rfl

/-- The rebuilt <SYN,ACK> before framing: `Cookie.rebuiltSynAck` frames it. -/
def synAckPre (x : Segment) (isn : UInt32) (localMss : Nat) : Segment :=
  { header := { x.header with
      srcPort := x.header.dstPort, dstPort := x.header.srcPort,
      seq := x.header.ack - 1, ack := isn + 1, flags := Cookie.synAckOnly, window := 0,
      urgent := 0 },
    options := [.mss (UInt16.ofNat localMss)], data := [] }

theorem rebuiltSynAck_eq (net : Network) (x : Segment) (isn : UInt32) (localMss : Nat) :
    Cookie.rebuiltSynAck net x isn localMss = WireRoundTrip.sent net (synAckPre x isn localMss) := rfl

/-- What IP handed up with the <ACK>'s octets, the octets read as `x`. -/
def ackArrival (x : Segment) (si : SegmentIn) : Arrival :=
  { segment := x
    broadcastDestination := si.facts.broadcastDestination
    sourceValid := si.facts.sourceValid
    more := si.facts.more
    ce := si.facts.ce
    returnRoute := si.facts.returnRoute
    sourceUnspecified := si.facts.sourceUnspecified }

/-- The rebuilt <SYN> as the record takes it in LISTEN at `t`: it arrives as
the <ACK> `x` did (`si`), with the rebuilt segment. -/
def synRx (t : Nat) (net : Network) (si : SegmentIn) (x : Segment) (isn : UInt32) (peerMss : Nat) : Rx :=
  { t := t
    bytes := WireRoundTrip.encode net (synPre x isn peerMss)
    arrival := { ackArrival x si with segment := Cookie.rebuiltSyn net x isn peerMss }
    d := { rcvNxt := 0, rcvWnd := 0, inWindow := true, tsVal := none, invalidate := false,
           verdict := .accept, action := .process, ceHonored := false } }

/-- The rebuilt <SYN,ACK> at `t`: window 0, no IP options, nothing held. -/
def synAckTx (t : Nat) (net : Network) (x : Segment) (isn : UInt32) (localMss : Nat) : Tx :=
  { t := t
    bytes := WireRoundTrip.encode net (synAckPre x isn localMss)
    seg := Cookie.rebuiltSynAck net x isn localMss
    ect := false
    loc := { rcvWnd := 0, ipOptionSize := 0, sndUp := none, held := fun _ => false } }

/-- The <ACK> as the seated row `c` takes it at `t`: processed, no CE
honored, the positions `q` queued, no RTT sample. -/
def ackRx {B E : Type} (c : conn.Conn B E) (t : Nat) (si : SegmentIn) (x : Segment)
    (q : List UInt32) : Rx :=
  openRx c t si.bytes (ackArrival x si) .process false q none

theorem ackRx_input {B E : Type} (c : conn.Conn B E) (t : Nat) (si : SegmentIn) (x : Segment)
    (q : List UInt32) : (ackRx c t si x q).input si.ip = si := rfl

theorem ackRx_seg {B E : Type} (c : conn.Conn B E) (t : Nat) (si : SegmentIn) (x : Segment)
    (q : List UInt32) : (ackRx c t si x q).seg = x := rfl

/-- The cookie connection's agreement: the cookie's MSS (at least
`minSendMss`, `flooredMss`), no window scale, no Timestamps. -/
def seatAgreed (peerMss : Nat) : Agreed :=
  { sendMss := flooredMss peerMss, rcvShift := 0, sndShift := 0, tsOk := false,
    pawsEnabled := true }

/-- What TCP hands IP with the rebuilt <SYN,ACK>: the settings of the
listener's log `tr`, no source route, the pair's local address. -/
def seatSm (net : Network) (tr : List (Entry Msg)) : SendMore :=
  { diffserv := diffservNow tcpEndpointConfig tr, ttl := ttlNow tcpEndpointConfig tr,
    sourceRoute := none, localAddress := net.localAddress }

/-- The <ACK>'s reactions as calls-log events of record `nm` at `t`: the
urgent report, if any, and the first congestion record. -/
def cookieRest (nm t : Nat) (optUrg : Option Nat) (cv : CongestionVars) : List (CallsEv Msg) :=
  TcpLayerTopDataGeneralGoAdvReact.advRest nm t none optUrg (some cv) false []

theorem cookieRest_eq (nm t : Nat) (optUrg : Option Nat) (cv : CongestionVars) :
    cookieRest nm t optUrg cv =
      (match optUrg with
       | none => []
       | some n => [.queueReport nm t (.urgent n)]) ++
        [TcpLayerTopDataGeneralGoReact.reactCall nm (Entry.congestion t cv)] := by
  cases optUrg <;> rfl

theorem toHostLog_cookieRest (nm t : Nat) (optUrg : Option Nat) (cv : CongestionVars) :
    toHostLog (cookieRest nm t optUrg cv) =
      (TcpLayerCookieHost2.cookieEs t optUrg cv).map fun e =>
        HostEv.conn nm (TcpLayerTopDataGeneralGoReads.reactTag e) := by
  unfold cookieRest
  rw [TcpLayerTopDataGeneralGoAdvReact.toHostLog_advRest]
  cases optUrg <;> rfl

theorem cookieRest_internal (nm t : Nat) (optUrg : Option Nat) (cv : CongestionVars) :
    ∀ e ∈ cookieRest nm t optUrg cv, IsInternalConnEv nm t e := by
  intro e he
  rw [cookieRest_eq] at he
  rcases List.mem_append.mp he with he | he
  · cases optUrg with
    | none => cases he
    | some n =>
      rw [List.mem_singleton] at he
      exact Or.inr (Or.inl ⟨_, he⟩)
  · rw [List.mem_singleton] at he
    subst he
    exact Or.inl ⟨_, rfl, rfl, Or.inr (Or.inl ⟨t, cv, rfl⟩)⟩

theorem cookieRest_no_report (nm t : Nat) (cv : CongestionVars) :
    ∀ e ∈ cookieRest nm t none cv, ∀ r, e ≠ .queueReport nm t r := by
  intro e he r
  rw [cookieRest_eq] at he
  simp only [List.nil_append, List.mem_singleton] at he
  subst he
  intro h
  cases h

theorem cookieRest_urgent (nm t : Nat) (cv : CongestionVars) (n : Nat) :
    (cookieRest nm t (some n) cv).filter (fun e => match e with | .queueReport .. => true | _ => false) =
      [.queueReport nm t (.urgent n)] := by
  rw [cookieRest_eq]
  rfl

end TcpLayerCookieCompose
