import TcpLayer.Effect.Arrive.AcceptAckTail
import TcpLayer.Effect.Arrive.DuplicateRun
import TcpLayer.Effect.Arrive.IngestSackBlocks
import TcpLayer.Lemmas.Arrive.AdvanceUnaColdAckStorage

/-! # What an accepted ACK runs

`accept_ack` outside TIME-WAIT, for an ACK that moves SND.UNA and for one that does not. Both read the
run as its stages: the SACK step, the ECN echo, the ACK itself, the entry into recovery, the fields of
`TailStep`, and `after_ack`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpEffect

set_option autoImplicit false

namespace TcpLayerArrive

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
  {row next : conn.Conn B E} {seg : arrive.Seg}
  {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {len : U8} {ack : U64} {out : arrive.Step}

/-- The SACK step and the ECN echo keep SND.UNA, SND.MAX and ISS. -/
private theorem echoed_send {sacked echoed : conn.Conn B E} {offered : U64} {new ece : Bool}
    (sackStep : AcceptAckSack iR iM eR eM row sack len ack offered sacked new)
    (eceStep : AcceptAckEce iR iM eR eM sacked seg echoed ece) :
    echoed.send.una = row.send.una ∧ echoed.send.max = row.send.max ∧ echoed.send.iss = row.send.iss := by
  have sent : echoed.send = sacked.send := by
    cases eceStep with
    | ece _ _ run => exact (handle_ece_frame iR iM eR eM _ _ run).2.2
    | plain => rfl
  rw [sent]
  cases sackStep with
  | ingest _ _ run =>
    obtain ⟨_, _, _, -, refresh⟩ := ingest_sack_blocks_shape run
    obtain ⟨_, masked⟩ := TcpLayerTier1.refresh_cold_mask_eq iR iM eR eM _
    cases Library.ok_inj (masked.symm.trans refresh)
    exact ⟨rfl, rfl, rfl⟩
  | skip => exact ⟨rfl, rfl, rfl⟩

/-- An ACK that moves SND.UNA runs `advance_una_inner`. -/
theorem accept_ack_advanced
    (run : arrive.Conn.accept_ack iR iM eR eM row seg sack len ack = ok (out, next))
    (active : row.state ≠ .TimeWait) (advances : row.send.una.val < ack.val) (within : ack.val ≤ row.send.max.val) :
    ∃ offered new ece sacked echoed advanced entered last,
      AcceptAckSack iR iM eR eM row sack len ack offered sacked new ∧
      AcceptAckEce iR iM eR eM sacked seg echoed ece ∧
      arrive.Conn.advance_una_inner iR iM eR eM echoed ack seg.stamps ece = ok advanced ∧
      (entered = startEceHold sacked.ecn ece advanced ∨
        arrive.Conn.enter_sack_recovery iR iM eR eM (startEceHold sacked.ecn ece advanced) ece true new =
          ok entered) ∧
      TailStep entered last ∧ arrive.Conn.after_ack iR iM eR eM last = ok (out, next) := by
  cases (accept_ack_effect iR iM eR eM row seg sack len ack _).mp run with
  | time_wait _ waits => exact absurd waits active
  | @active offered new ece sacked echoed acked entered _ _ last _ _ _ sackStep eceStep ackStep entryStep
      windowStep zwpStep idleStep after =>
    obtain ⟨una, max, -⟩ := echoed_send sackStep eceStep
    have above : echoed.incarnation.send.una < ack := by
      change echoed.send.una.val < ack.val
      rwa [una]
    have below : ack ≤ echoed.incarnation.send.max := by
      change ack.val ≤ echoed.send.max.val
      rwa [max]
    cases ackStep with
    | advance _ _ ran =>
      refine ⟨offered, new, ece, sacked, echoed, _, entered, last, sackStep, eceStep, ran, ?_,
        .of_steps windowStep zwpStep idleStep, after⟩
      cases entryStep with
      | enter _ _ _ _ enters => exact .inr (by rwa [decide_eq_true above] at enters)
      | keep => exact .inl rfl
    | duplicate same => exact absurd above (same ▸ Nat.lt_irrefl _)
    | keep outside => exact outside.elim (absurd above ∘ Nat.not_lt.mpr) (absurd below ∘ Nat.not_le.mpr)

/-- An ACK that does not move SND.UNA goes through the duplicate stage. -/
theorem accept_ack_unadvanced
    (run : arrive.Conn.accept_ack iR iM eR eM row seg sack len ack = ok (out, next))
    (active : row.state ≠ .TimeWait) (stays : ack.val ≤ row.send.una.val) :
    ∃ offered new ece sacked echoed acked entered last,
      AcceptAckSack iR iM eR eM row sack len ack offered sacked new ∧
      AcceptAckEce iR iM eR eM sacked seg echoed ece ∧
      DuplicateStage iR iM eR eM row echoed acked seg ack ece new ∧
      (entered = acked ∨
        (ack = row.send.una ∧ row.agreed.sack = .On ∧
          arrive.Conn.enter_sack_recovery iR iM eR eM acked ece false new = ok entered)) ∧
      TailStep entered last ∧ arrive.Conn.after_ack iR iM eR eM last = ok (out, next) := by
  cases (accept_ack_effect iR iM eR eM row seg sack len ack _).mp run with
  | time_wait _ waits => exact absurd waits active
  | @active offered new ece sacked echoed acked entered _ _ last _ _ _ sackStep eceStep ackStep entryStep
      windowStep zwpStep idleStep after =>
    obtain ⟨una, max, iss⟩ := echoed_send sackStep eceStep
    have notAbove : ¬ echoed.incarnation.send.una < ack := by
      change ¬ echoed.send.una.val < ack.val
      rw [una]
      exact Nat.not_lt.mpr stays
    have flight : AckOfFlight echoed ack ↔ AckOfFlight row ack := by
      change (_ = echoed.send.una ∧ echoed.send.una.val < echoed.send.max.val ∧
        echoed.send.iss.val < echoed.send.una.val) ↔ _
      rw [una, max, iss]
      rfl
    refine ⟨offered, new, ece, sacked, echoed, acked, entered, last, sackStep, eceStep, ?_, ?_,
      .of_steps windowStep zwpStep idleStep, after⟩
    · cases ackStep with
      | advance above => exact absurd above notAbove
      | duplicate same _ sent issued ran => exact .ran (flight.mp ⟨same, sent, issued⟩) ran
      | keep _ not_dup =>
        refine .kept rfl fun at_una plain => ?_
        obtain ⟨same, sent, issued⟩ := flight.mpr at_una
        rcases not_dup with other | silent | empty | unsynchronized
        · exact other same
        · exact silent (.inr plain)
        · exact Nat.not_le.mpr sent empty
        · exact Nat.not_le.mpr issued unsynchronized
    · cases entryStep with
      | enter _ on least _ enters =>
        rw [decide_eq_false notAbove] at enters
        change echoed.send.una.val ≤ ack.val at least
        rw [una] at least
        exact .inr ⟨UScalar.eq_of_val_eq (Nat.le_antisymm stays least), on, enters⟩
      | keep => exact .inl rfl

end TcpLayerArrive
