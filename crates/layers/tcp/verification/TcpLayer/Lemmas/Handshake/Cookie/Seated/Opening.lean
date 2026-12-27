import TcpLayer.Inv.TopInv.FirstValues
import TcpLayer.Lemmas.Handshake.Cookie.Seated.Accepted
import TcpLayer.Lemmas.Handshake.Cookie.Seated.Proto
import TcpLayer.Lemmas.Handshake.Cookie.Shape
import TcpLayer.Lemmas.Handshake.Listen.SynTrace.EndpointTraceUntimedAndNoPendingSnocListenSyn
import TcpLayer.Lemmas.Calls.MatchesRowOk

/-!
# The record's side of a seated cookie confirmation

RFC 4987 §3.6: the record `nm` in LISTEN (its last log `inc`, matched by the
row `row` in LISTEN) takes the confirming <ACK> `y` by logging the rebuilt
<SYN> `r` and the rebuilt <SYN,ACK> `s` (`HostForm.CookieOpensOk`). The go
lemmas of SYN-RECEIVED read the seated row against the record's log at that
point:

* `seatInc`: the listener's log on pair `p` with agreement `a`, then the two
  rebuilt entries (`incB` of the plan: `openInc` before its <ACK>);
* `seatCalls`: the calls log `l` with the two rebuilt events
  (`rebuiltRxEv`, `rebuiltTxEv`).

`Opening` collects what the step that composes the seat knows of the record,
the confirmation and the rebuilt segments: the listener's match and clean
LISTEN log, the confirmation's fields (`SegRel`), the rebuilt segments as
`Cookie.rebuiltSyn` / `Cookie.rebuiltSynAck` of it at its time, what the
record decided on the rebuilt <SYN>, the device carrying the pair's family,
and the agreement (the cookie's MSS, no window scale, no Timestamps).
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerCookieSeatedPremises

/-- The record's log once the seat has logged the rebuilt <SYN> and <SYN,ACK>. -/
def seatInc (inc : Inc Msg) (p : Pair Address) (a : Agreed) (r : Rx) (rm : RecvMore) (s : Tx)
    (sm : SendMore) : Inc Msg :=
  { inc with
    pair := p
    agreed := a
    own := inc.own ++ [.rebuilt (.received r rm), .rebuilt (.sent s sm)] }

/-- The calls log once the seat has logged the rebuilt <SYN> and <SYN,ACK>. -/
def seatCalls (l : List (CallsEv Msg)) (nm : Nat) (p : Pair Address) (r : Rx) (rm : RecvMore)
    (s : Tx) (sm : SendMore) : List (CallsEv Msg) :=
  l ++ [TcpLayerCookieShape.rebuiltRxEv nm p r rm, TcpLayerCookieShape.rebuiltTxEv nm p s sm]

variable {M Bf Rn Rw Ow : Type}

/-- What the seat's composing step knows of the record `nm` in LISTEN (its
last log `inc`, row `row`), the confirmation `y` (native `sg`, at `eff`, for
`ends`), the rebuilt <SYN> `r` and <SYN,ACK> `s`, the pair `p` and the
agreement `a`. -/
structure Seating (deviceMtu : Aeneas.Std.U32) {mem : memory.Memory M Bf Rn Rw Ow} (laws : TcpStorageLaws mem)
    (config : memory.Config) (key : Std.Array U8 32#usize)
    (l : List (CallsEv Msg)) (nm : Nat) (row : conn.Conn Bf Rn) (inc : Inc Msg)
    (eff : U64) (sg : arrive.Seg) (ends : conn.Ends) (peerMss : U16) (peerIsn : U32)
    (net : Network) (tag : Cookie.Tag) (localMss : Nat) (p : Pair Address) (a : Agreed)
    (r : Rx) (rm : RecvMore) (s : Tx) (sm : SendMore) (y : Rx) : Prop where
  -- The record in LISTEN.
  matched : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l nm row inc
  clean : TcpLayerTopHandshakeListenSynTrace.ListenClean l nm row.bound inc
  checked : ∃ staleOffer handedOff,
    inc.Ok (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig staleOffer handedOff
  start : inc.start = .fresh ∨ inc.start = .listen
  before : ∀ e ∈ entries inc.log, e.time ≤ eff.val
  localBound : ∀ address, boundToAddr row.bound = some address → net.localAddress = address
  -- The confirmation and the rebuilt segments.
  confirms : Cookie.confirms tag net y.t y.seg = some (peerMss.val, UInt32.ofBitVec peerIsn.bv)
  ackSeg : TcpLayerTopDataGeneralRxBridge.SegRel sg y.seg
  synSeg : r.seg = Cookie.rebuiltSyn net y.seg (UInt32.ofBitVec peerIsn.bv) peerMss.val
  synAckSeg : s.seg = Cookie.rebuiltSynAck net y.seg (UInt32.ofBitVec peerIsn.bv) localMss
  ackAt : y.t = eff.val
  synAt : r.t = y.t
  synAckAt : s.t = y.t
  -- What the record decided on the rebuilt <SYN>, and the <SYN,ACK>'s send record.
  synTaken : r.d.action = .process
  synAccepted : r.d.verdict = .accept
  synQueued : r.d.queued = []
  synPassive : r.d.activeOpen = false
  synFresh : r.d.reopen = false
  synCe : r.d.ceHonored = false
  synAckEct : s.ect = false
  -- The pair and the agreement.
  pair : endsToPair ends = p
  network : HostForm.network p = some net
  /-- The confirmation came from a link of a family the device carries (the arrival
  evidence, RFC 8200 section 5). -/
  device : TcpEffect.V6Device ends.network deviceMtu
  agreedMss : a.sendMss = flooredMss peerMss.val
  agreedRcv : a.rcvShift = 0
  agreedSnd : a.sndShift = 0
  agreedTs : a.tsOk = false
  agreedPaws : a.pawsEnabled = true

/-- `Seating` for a confirming <ACK>: the cookie validated at ISN SEG.SEQ-1
(`cookie_of`'s `validated` answer), and the record processed the <ACK>. -/
structure Opening (deviceMtu : Aeneas.Std.U32) {mem : memory.Memory M Bf Rn Rw Ow} (laws : TcpStorageLaws mem)
    (config : memory.Config) (key : Std.Array U8 32#usize)
    (l : List (CallsEv Msg)) (nm : Nat) (row : conn.Conn Bf Rn) (inc : Inc Msg)
    (eff : U64) (sg : arrive.Seg) (ends : conn.Ends) (peerMss : U16) (peerIsn : U32)
    (net : Network) (tag : Cookie.Tag) (localMss : Nat) (p : Pair Address) (a : Agreed)
    (r : Rx) (rm : RecvMore) (s : Tx) (sm : SendMore) (y : Rx) : Prop
    extends Seating deviceMtu laws config key l nm row inc eff sg ends peerMss peerIsn net tag localMss p a r rm s
      sm y where
  acked : peerIsn = core.num.U32.wrapping_sub sg.seq 1#u32
  ackTaken : y.d.action = .process

section
variable {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem} {config : memory.Config}
  {key : Std.Array U8 32#usize} {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn}
  {inc : Inc Msg} {eff : U64} {sg : arrive.Seg} {ends : conn.Ends} {peerMss : U16} {peerIsn : U32} {net : Network}
  {tag : Cookie.Tag} {localMss : Nat} {p : Pair Address} {a : Agreed} {r : Rx} {rm : RecvMore}
  {s : Tx} {sm : SendMore} {y : Rx}

/-- The segments' shape (P4's `Shape`). -/
theorem Seating.shape
    (op : Seating deviceMtu laws config key l nm row inc eff sg ends peerMss peerIsn net tag localMss p a r rm s sm y) :
    TcpLayerCookieTrace.Shape r s y :=
  TcpLayerCookieTrace.shape_of op.confirms op.synSeg op.synAckSeg op.synTaken

/-- The <SYN,ACK> announced window 0. -/
theorem Seating.synAckWindow
    (op : Seating deviceMtu laws config key l nm row inc eff sg ends peerMss peerIsn net tag localMss p a r rm s sm y) :
    s.seg.header.window = 0 := by
  rw [op.synAckSeg]; rfl

/-- The agreement has the rebuilt <SYN>'s one MSS; it has no Window Scale and no Timestamps. -/
theorem Seating.firstOf
    (op : Seating deviceMtu laws config key l nm row inc eff sg ends peerMss peerIsn net tag localMss p a r rm s sm y) :
    TcpLayerTopInv.FirstOf a r.seg := by
  rw [op.synSeg]
  refine ⟨fun m value => ?_, fun _ value => (by cases value), fun on => (by rw [op.agreedTs] at on; cases on)⟩
  have same : (UInt16.ofNat peerMss.val).toNat = m := Option.some.inj value
  rw [op.agreedMss, ← same, UInt16.toNat_ofNat_of_lt' peerMss.hBounds]

/-- The seated log's entries: the LISTEN log, then the two rebuilt entries. -/
theorem seatInc_entries (inc : Inc Msg) (p : Pair Address) (a : Agreed) (r : Rx) (rm : RecvMore)
    (s : Tx) (sm : SendMore) :
    entries (seatInc inc p a r rm s sm).log = entries inc.log ++ [.received r rm, .sent s sm] := by
  show entries (inc.carried ++ (inc.own ++ [Ev.rebuilt (.received r rm), Ev.rebuilt (.sent s sm)])) = _
  rw [← List.append_assoc, HostCalls.Uniq.entries_append]
  rfl

/-- The seated log's protocol events: the rebuilt <SYN> and <SYN,ACK>. -/
theorem Seating.proto
    (op : Seating deviceMtu laws config key l nm row inc eff sg ends peerMss peerIsn net tag localMss p a r rm s sm y) :
    (seatInc inc p a r rm s sm).proto = [.received r, .sent s] := by
  show proj (entries (seatInc inc p a r rm s sm).log) = _
  rw [seatInc_entries, TcpLayerCookieTrace.proj_append']
  have h0 : proj (entries inc.log) = [] := op.clean.1
  rw [h0]
  rfl

end

end TcpLayerCookieSeatedPremises
