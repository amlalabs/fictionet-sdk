import TcpLayer.Inv.TopInv.RowDefs.RowMatchesInc
import TcpLayer.Lemmas.Data.General.OpenBranch.GoReply

/-! # The pacing time of the log across a processed arrival

A processed segment without text or FIN that lies outside the window is a paced
reply of `LocalConfig.invalidAckPaceMs`: it moves the log's time
(`TcpProtoSpec.invalidAckAt`) unless the pacing withheld it. The row's time
after the run is `goReplyStamp`, so `invalid_ack_sync` carries over. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopDataGeneralRx TcpLayerGoReply

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32} {B E : Type}

namespace TcpLayerPacedLog

/-- A processed arrival is eligible for the pacing exactly when it lies outside
the window without text and FIN. -/
theorem eligible_process {cfg : LocalConfig} {a : Agreed} {p : List Event} {x : Rx}
    (opened : phase a p = .synReceived ∨ phase a p = .synchronized)
    (processed : x.d.action = .process) :
    invalidAckPaceEligible cfg a p x = zeroWindowEmptyAck x := by
  unfold invalidAckPaceEligible
  have open_ : (!(phase a p == .synReceived || phase a p == .synchronized)) = false := by
    rcases opened with h | h <;> rw [h] <;> rfl
  simp only [open_, processed, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]

/-- A processed arrival is the bare segment outside the window the pacing reads. -/
theorem zeroWindowEmptyAck_process {c : conn.Conn B E} {x : Rx}
    (processed : x.d.action = .process) (verdict : x.d.verdict = rxVerd c x.seg)
    (paws : rxPawsRej c x.seg = false) : zeroWindowEmptyAck x = emptyOutside c x.seg := by
  unfold zeroWindowEmptyAck emptyOutside
  rw [processed, verdict, rxVerd_outside paws]
  simp [Bool.and_assoc]

/-- The row's pacing time matches the log's after a processed arrival and events
that receive nothing, when the run left `goReplyStamp`. -/
theorem invalid_ack_sync_process {c c' : conn.Conn B E} {inc : Inc Msg} {x : Rx} {es : List Event}
    (matched : HasFourTuple c.state → ∀ (rb : Usize) (key : Std.Array U8 32#usize),
      match invalidAckAt (tcpLocalConfigOf rb deviceMtu key) inc.agreed inc.proto with
      | none => c.incarnation.recv_cold.invalid_ack_at = seq.FAR
      | some u => c.incarnation.recv_cold.invalid_ack_at.val = u)
    (four : HasFourTuple c.state)
    (opened : phase inc.agreed inc.proto = .synReceived ∨ phase inc.agreed inc.proto = .synchronized)
    (clock : c.now.val < seq.FAR.val) (time : x.t = c.now.val)
    (processed : x.d.action = .process) (verdict : x.d.verdict = rxVerd c x.seg)
    (paws : rxPawsRej c x.seg = false)
    (stamped : c'.incarnation.recv_cold.invalid_ack_at = goReplyStamp c x.seg)
    (quiet : ∀ e ∈ es, ∀ y, e ≠ .received y) :
    ∀ (rb : Usize) (key : Std.Array U8 32#usize),
      match invalidAckAt (tcpLocalConfigOf rb deviceMtu key) inc.agreed
          (inc.proto ++ [.received x] ++ es) with
      | none => c'.incarnation.recv_cold.invalid_ack_at = seq.FAR
      | some u => c'.incarnation.recv_cold.invalid_ack_at.val = u := by
  intro rb key
  rw [invalidAckAt_append_nonReceived _ _ _ es quiet]
  refine invalidAckSync_snoc_received_proto matched four clock time (fun rb' key' => ?_) rb key
  rw [eligible_process opened processed, zeroWindowEmptyAck_process processed verdict paws, stamped]
  rfl

/-- The processed arrival says of the pacing what `ActionOk` asks of it. -/
theorem throttled_process {c : conn.Conn B E} {a : Agreed} {p : List Event}
    {t : Nat} {bts : Bytes} {arv : Arrival} {ceHon : Bool} {q : List UInt32}
    {samp : Option UInt32}
    (matched : ∀ (rb : Usize) (key : Std.Array U8 32#usize),
      match invalidAckAt (tcpLocalConfigOf rb deviceMtu key) a p with
      | none => c.incarnation.recv_cold.invalid_ack_at = seq.FAR
      | some u => c.incarnation.recv_cold.invalid_ack_at.val = u)
    (clock : c.now.val < seq.FAR.val) (time : t = c.now.val)
    (rb : Usize) (key : Std.Array U8 32#usize) :
    let x := openRx c t bts arv .process ceHon q samp
    zeroWindowEmptyAck x = true →
      x.d.throttled = invalidAckPaced (tcpLocalConfigOf rb deviceMtu key) a p x.t := by
  intro x empty
  rw [← invalidAckWithinPace_eq_paced_raw matched clock rb key (t := x.t) time]
  have parts : ((true && (rxVerd c arv.segment == .outsideWindow)) && arv.segment.data.isEmpty &&
      !arv.segment.header.flags.fin) = true := empty
  show (true && (rxVerd c arv.segment == .outsideWindow) && arv.segment.data.isEmpty &&
    !arv.segment.header.flags.fin && TcpEffect.invalidAckWithinPace c) = _
  rw [parts, Bool.true_and]

end TcpLayerPacedLog
