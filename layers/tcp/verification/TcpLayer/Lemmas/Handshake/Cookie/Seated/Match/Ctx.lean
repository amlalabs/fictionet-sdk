import TcpLayer.Lemmas.Handshake.Cookie.Seated.Opening
import TcpLayer.Lemmas.Frame.Fields

/-!
# The seated row against the seated log: the shared facts

`Seat` bundles what the field proofs of the seated row's match read: the
accepted row's facts (`Accepted`), the record's side (`Seating`) and the
seat's sequence numbers (`start` = SEG.ACK-1 lifted by one cycle, `sent` one
past it). The lemmas here relate the row's lifted sequence numbers to the
rebuilt segments' 32-bit ones (RFC 4987 §3.6: ISS = SEG.ACK-1 of the <ACK>,
IRS = peerIsn):

* `iss_u32`: ISS read on 32 bits is SEG.SEQ of the rebuilt <SYN,ACK>;
* `sent_u32`: SND.MAX = ISS+1 read on 32 bits;
* `irs_u32`, `rnext_u32`: IRS is SEG.SEQ of the rebuilt <SYN>, RCV.NXT one past it;
* `synAck_ack`: the rebuilt <SYN,ACK> acknowledges RCV.NXT.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerCookieSeatedPremises

variable {M Bf Rn Rw Ow : Type}

/-- What the seated row's match reads: the accepted row, the record's side,
and the seat at `start` with the <SYN,ACK> sent to `sent`. -/
structure Seat {mem : memory.Memory M Bf Rn Rw Ow} (laws : TcpStorageLaws mem)
    (config : memory.Config) (key : Std.Array U8 32#usize)
    (l : List (CallsEv Msg)) (nm : Nat) (row accepted : conn.Conn Bf Rn) (inc : Inc Msg)
    (eff : U64) (sg : arrive.Seg) (ends : conn.Ends) (peerMss : U16) (peerIsn : U32)
    (deviceMtu : Aeneas.Std.U32) (net : Network) (tag : Cookie.Tag) (localMss : Nat)
    (p : Pair Address) (a : Agreed) (r : Rx) (rm : RecvMore) (s : Tx) (sm : SendMore)
    (y : Rx) (start sent : U64) : Prop where
  acc : Accepted laws config row accepted eff sg ends peerMss peerIsn deviceMtu
  listening : row.state = .Listen
  ecnOff : accepted.agreed.ecn = .Off
  cold : accepted.send_cold = conn.SendCold.EMPTY
  /-- The confirmation came to the listener's port (`find_for` named the row). -/
  localPort : ends.local_port = row.ends.local_port
  op : Seating deviceMtu laws config key l nm row inc eff sg ends peerMss peerIsn net tag localMss p a r rm s sm y
  startVal : start.val = seq.CYCLE.val + (sg.ack.val + 4294967296 - 1) % 4294967296
  sentVal : sent.val = start.val + 1

section
variable {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem} {config : memory.Config}
  {key : Std.Array U8 32#usize} {l : List (CallsEv Msg)} {nm : Nat} {row accepted : conn.Conn Bf Rn}
  {inc : Inc Msg} {eff : U64} {sg : arrive.Seg} {ends : conn.Ends} {peerMss : U16} {peerIsn : U32}
  {net : Network} {tag : Cookie.Tag} {localMss : Nat} {p : Pair Address} {a : Agreed}
  {r : Rx} {rm : RecvMore} {s : Tx} {sm : SendMore} {y : Rx} {start sent : U64} {ackOwed : Bool}

theorem u32_lift (k : Nat) (hk : k < 4294967296) (v : UInt32) (hv : v = UInt32.ofNat k) :
    UInt32.ofNat (seq.CYCLE.val + (k + 4294967296 - 1) % 4294967296) = v - 1 := by
  subst hv
  have hcyc : seq.CYCLE.val = 4294967296 := seq.CYCLE_val
  rw [hcyc]
  apply UInt32.toNat.inj
  simp only [UInt32.toNat_ofNat', UInt32.toNat_sub, UInt32.toNat_one]
  have hp : (2:Nat) ^ 32 = 4294967296 := rfl
  rw [hp]
  omega

theorem u32_lift_succ (k : Nat) (hk : k < 4294967296) (v : UInt32) (hv : v = UInt32.ofNat k) :
    UInt32.ofNat (seq.CYCLE.val + (k + 4294967296 - 1) % 4294967296 + 1) = v := by
  subst hv
  have hcyc : seq.CYCLE.val = 4294967296 := seq.CYCLE_val
  rw [hcyc]
  apply UInt32.toNat.inj
  simp only [UInt32.toNat_ofNat']
  have hp : (2:Nat) ^ 32 = 4294967296 := rfl
  rw [hp]
  omega

theorem u32_lift_isn (k : U32) :
    UInt32.ofNat (seq.CYCLE.val + k.val) = { toBitVec := k.bv } := by
  have hb : k.val < 4294967296 := k.hBounds
  have hcyc : seq.CYCLE.val = 4294967296 := seq.CYCLE_val
  apply UInt32.toNat_inj.mp
  change (UInt32.ofNat (seq.CYCLE.val + k.val)).toNat = k.bv.toNat
  rw [UInt32.toNat_ofNat', hcyc]
  change (4294967296 + k.val) % 2 ^ 32 = k.val
  omega

theorem u32_lift_isn_succ (k : U32) :
    UInt32.ofNat (seq.CYCLE.val + k.val + 1) = { toBitVec := k.bv } + 1 := by
  rw [UInt32.ofNat_add, UInt32.ofNat_one, u32_lift_isn]

theorem rebuiltSyn_seq' (x : Segment) (isn : UInt32) (mss : Nat) :
    (Cookie.rebuiltSyn net x isn mss).header.seq = isn :=
  TcpLayerCookieTrace.rebuiltSyn_seq net x mss

theorem rebuiltSynAck_ack' (x : Segment) (isn : UInt32) (mss : Nat) :
    (Cookie.rebuiltSynAck net x isn mss).header.ack = isn + 1 :=
  TcpLayerCookieTrace.rebuiltSynAck_ack net x mss

/-- ISS on 32 bits is SEG.SEQ of the rebuilt <SYN,ACK>. -/
theorem Seat.iss_u32
    (h : Seat laws config key l nm row accepted inc eff sg ends peerMss peerIsn deviceMtu net tag localMss p a r rm s sm y
      start sent) :
    UInt32.ofNat start.val = s.seg.header.seq := by
  rw [h.op.shape.s_seq, h.startVal, h.op.ackSeg.ack]
  exact u32_lift _ sg.ack.hBounds _ rfl

/-- SND.MAX = ISS+1 on 32 bits. -/
theorem Seat.sent_u32
    (h : Seat laws config key l nm row accepted inc eff sg ends peerMss peerIsn deviceMtu net tag localMss p a r rm s sm y
      start sent) :
    UInt32.ofNat sent.val = s.seg.header.seq + 1 := by
  rw [h.op.shape.s_seq, h.sentVal, h.startVal, h.op.ackSeg.ack, u32_lift_succ _ sg.ack.hBounds _ rfl]
  simp

/-- IRS on 32 bits is SEG.SEQ of the rebuilt <SYN>. -/
theorem Seat.irs_u32
    (h : Seat laws config key l nm row accepted inc eff sg ends peerMss peerIsn deviceMtu net tag localMss p a r rm s sm y
      start sent) :
    UInt32.ofNat accepted.recv.irs.val = r.seg.header.seq := by
  rw [h.acc.irs, h.op.synSeg, rebuiltSyn_seq', u32_lift_isn]

/-- RCV.NXT on 32 bits is SEG.SEQ+1 of the rebuilt <SYN>. -/
theorem Seat.rnext_u32
    (h : Seat laws config key l nm row accepted inc eff sg ends peerMss peerIsn deviceMtu net tag localMss p a r rm s sm y
      start sent) :
    UInt32.ofNat accepted.recv.next.val = r.seg.header.seq + 1 := by
  rw [h.acc.rnext, h.acc.irs, h.op.synSeg, rebuiltSyn_seq', u32_lift_isn_succ]

/-- The rebuilt <SYN,ACK> acknowledges RCV.NXT. -/
theorem Seat.synAck_ack
    (h : Seat laws config key l nm row accepted inc eff sg ends peerMss peerIsn deviceMtu net tag localMss p a r rm s sm y
      start sent) :
    s.seg.header.ack = r.seg.header.seq + 1 := by
  rw [h.op.synAckSeg, rebuiltSynAck_ack', h.op.synSeg, rebuiltSyn_seq']

/-- The seated row's state. -/
theorem seatRow_state_accepted : (seatRow accepted ackOwed start sent eff).state = accepted.state := rfl

/-- The seated row is SYN-RECEIVED. -/
theorem Seat.state
    (h : Seat laws config key l nm row accepted inc eff sg ends peerMss peerIsn deviceMtu net tag localMss p a r rm s sm y
      start sent) :
    (seatRow accepted ackOwed start sent eff).state = .SynReceived :=
  h.acc.facts.state

/-- The listener's log started fresh or from LISTEN: not reopened. -/
theorem Seat.notReopened
    (h : Seat laws config key l nm row accepted inc eff sg ends peerMss peerIsn deviceMtu net tag localMss p a r rm s sm y
      start sent) :
    (seatInc inc p a r rm s sm).start.isReopened = false := by
  show inc.start.isReopened = false
  rcases h.op.start with e | e <;> rw [e] <;> rfl

end

/-- Field `f` of the seated row's match against the seated log. -/
abbrev SeatFld (deviceMtu : Aeneas.Std.U32) {mem : memory.Memory M Bf Rn Rw Ow} (laws : TcpStorageLaws mem)
    (l : List (CallsEv Msg)) (nm : Nat) (accepted : conn.Conn Bf Rn) (ackOwed : Bool)
    (start sent eff : U64) (inc : Inc Msg) (p : Pair Address) (a : Agreed) (r : Rx) (rm : RecvMore)
    (s : Tx) (sm : SendMore) (f : TcpLayerTopFrame.Fld) : Prop :=
  f.holds deviceMtu (bufLaw laws) (runsLaw laws) (seatCalls l nm p r rm s sm) nm
    (seatRow accepted ackOwed start sent eff) (seatInc inc p a r rm s sm)

end TcpLayerCookieSeatedPremises
