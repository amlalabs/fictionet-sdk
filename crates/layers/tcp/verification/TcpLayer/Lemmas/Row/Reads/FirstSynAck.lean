import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import FictionetLayerTcp
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Row.Reads.ClosingNoTextOfNotClosing
import TcpLayer.Lemmas.Row.Reads.FinAckOwedOfMono
import TcpLayer.Lemmas.Scoreboard

/-! # `RowReads.first_syn_ack` across a step (`TcpLayerTopRowReadsFirstSynAck`)

`FirstSynAckOwed row inc` (`TcpLayerTopRowReads`) ties `send_cold.first_syn_ack` to the
<SYN,ACK> the log owes for a crossing SYN. The lemmas here carry it across the steps that read
it: a step that keeps the state, the send sequence, the field and the transmitted SYN,ACK history; and a row whose SYN has not gone or has been acknowledged
with the field `Gone`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerTopRowReads

variable {Bf Rn : Type}

/-- A step that keeps the state, the send sequence, the first-send marker and the wire SYN,ACK history. -/
theorem firstSynAck_of_step {row row' : conn.Conn Bf Rn} {inc inc' : Inc Msg}
    (old : FirstSynAckOwed row inc) (state : row'.state = row.state)
    (una : row'.send.una = row.send.una) (iss : row'.send.iss = row.send.iss)
    (max : row'.send.max = row.send.max)
    (fsa : row'.send_cold.first_syn_ack = row.send_cold.first_syn_ack)
    (syns : (ourSyns inc'.proto).any (·.isSynAck) = (ourSyns inc.proto).any (·.isSynAck)) :
    FirstSynAckOwed row' inc' := by
  intro four
  obtain ⟨hA, hB⟩ := old (state ▸ four)
  refine ⟨fun sus hu hlt => ?_, fun ho => ?_⟩
  · rw [fsa, syns]
    exact hA (state ▸ sus) (by rw [← una, ← iss]; exact hu) (by rw [← iss, ← max]; exact hlt)
  · rw [fsa] at ho
    obtain ⟨h1, h2⟩ := hB ho
    refine ⟨by rw [state]; exact h1, fun sus hu => ?_⟩
    rw [syns]
    exact h2 (state ▸ sus) (by rw [← una, ← iss]; exact hu)

/-- Committing the first wire SYN,ACK clears the marker. An emission that keeps
the marker also keeps the earlier SYN,ACK history. -/
theorem firstSynAck_of_sent {row row' : conn.Conn Bf Rn} {inc inc' : Inc Msg} (wire : Bool)
    (old : FirstSynAckOwed row inc)
    (four : HasFourTuple row'.state → HasFourTuple row.state)
    (synSent : row'.state = .SynSent → row.state = .SynSent)
    (before : SynUnackedState row'.state → row'.send.una = row'.send.iss →
      SynUnackedState row.state ∧ row.send.una = row.send.iss)
    (bound : row.send.iss.val ≤ row.send.max.val)
    (first : SynUnackedState row.state → row.send.max = row.send.iss →
      row'.send.iss.val < row'.send.max.val → wire = true)
    (marker : row'.send_cold.first_syn_ack = if wire then .Gone else row.send_cold.first_syn_ack)
    (history : (ourSyns inc'.proto).any (·.isSynAck) =
      ((ourSyns inc.proto).any (·.isSynAck) || wire)) : FirstSynAckOwed row' inc' := by
  intro ft
  obtain ⟨marked, unmarked⟩ := old (four ft)
  cases sent : wire
  · simp only [sent, Bool.false_eq_true, ↓reduceIte, Bool.or_false] at marker history
    refine ⟨fun st hu past => ?_, fun owed => ?_⟩
    · obtain ⟨st0, hu0⟩ := before st hu
      have past0 : row.send.iss.val < row.send.max.val := by
        by_contra! upper
        exact Bool.noConfusion (sent.symm.trans (first st0 (UScalar.eq_of_val_eq (Nat.le_antisymm upper bound)) past))
      rw [marker, history]
      exact marked st0 hu0 past0
    · obtain ⟨st, prior⟩ := unmarked (marker.symm.trans owed)
      exact ⟨fun s => st (synSent s), fun s hu => history.trans (prior (before s hu).1 (before s hu).2)⟩
  · simp [sent] at marker history
    exact ⟨fun _ _ _ => by simp [marker, history], fun owed => conn.FirstSynAck.noConfusion (marker.symm.trans owed)⟩

/-- At the unacknowledged SYN, the native retransmission guard identifies an
earlier committed SYN,ACK, including a timer resend with no queued reply. -/
theorem FirstSynAckOwed.retry_iff {row : conn.Conn Bf Rn} {inc : Inc Msg} (old : FirstSynAckOwed row inc)
    (four : HasFourTuple row.state) (st : SynUnackedState row.state) (una : row.send.una = row.send.iss)
    (bound : row.send.iss.val ≤ row.send.max.val)
    (unsent : row.send.max.val = row.send.iss.val → ourSyns inc.proto = []) :
    (row.send.iss < row.send.max ∧ row.send_cold.first_syn_ack ≠ .Owed) ↔
      (ourSyns inc.proto).any (·.isSynAck) = true := by
  constructor
  · rintro ⟨past, marker⟩
    cases prior : (ourSyns inc.proto).any (·.isSynAck)
    · have read := (old four).1 st una past
      simp [prior] at read
      exact (marker read).elim
    · rfl
  · intro prior
    refine ⟨?_, fun marker => Bool.noConfusion (prior.symm.trans (((old four).2 marker).2 st una))⟩
    change row.send.iss.val < row.send.max.val
    by_contra! hi
    simp [unsent (Nat.le_antisymm hi bound)] at prior

/-- The native committed send guard and the reduction recorded in the valid
wire trace identify the same outstanding SYN,ACK. -/
theorem FirstSynAckOwed.wire_retry_iff {row : conn.Conn Bf Rn} {inc : Inc Msg} {seqNo : U64}
    {net : Network} {cfg : LocalConfig} {tx : Tx} (old : FirstSynAckOwed row inc)
    (four : HasFourTuple row.state) (bound : row.send.iss.val ≤ row.send.max.val)
    (unsent : row.send.max.val = row.send.iss.val → ourSyns inc.proto = [])
    (acked : row.send.iss.val < row.send.max.val → (sndState inc.agreed inc.proto).synAcked =
      decide (row.send.iss.val < row.send.una.val))
    (cursor : tx.seg.isSynAck = true → SynUnackedState row.state ∧
      row.send.una = row.send.iss ∧ seqNo = row.send.iss)
    (history : ∀ pe ∈ withPrefix inc.proto, EventOk net cfg inc.agreed pe)
    (rules : SendRules net cfg inc.agreed inc.proto tx) :
    (tx.seg.isSynAck = true ∧ seqNo < row.send.max ∧ row.send_cold.first_syn_ack ≠ .Owed) ↔
      repeatsOutstandingSynAck inc.agreed inc.proto tx.seg = true := by
  rw [SendStream.repeatsOutstandingSynAck_iff history rules]
  constructor
  · rintro ⟨wire, below, seen⟩
    obtain ⟨st, una, rfl⟩ := cursor wire
    exact ⟨wire, by simp [acked below, una], (old.retry_iff four st una bound unsent).mp ⟨below, seen⟩⟩
  · rintro ⟨wire, _, prior⟩
    obtain ⟨st, una, rfl⟩ := cursor wire
    exact ⟨wire, (old.retry_iff four st una bound unsent).mpr prior⟩

/-- A row whose `first_syn_ack` is `Gone` and whose SYN has not gone or has been acknowledged. -/
theorem firstSynAck_of_gone_unsent {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (gone : row.send_cold.first_syn_ack = conn.FirstSynAck.Gone)
    (h : row.send.una ≠ row.send.iss ∨ row.send.max = row.send.iss) : FirstSynAckOwed row inc :=
  fun _ => ⟨fun _ hu hlt => by
      rcases h with h | h
      · exact absurd hu h
      · rw [h] at hlt; exact absurd hlt (Nat.lt_irrefl _),
    fun ho => by rw [gone] at ho; cases ho⟩

end TcpLayerTopRowReads

#print axioms TcpLayerTopRowReads.firstSynAck_of_step
#print axioms TcpLayerTopRowReads.FirstSynAckOwed.wire_retry_iff
#print axioms TcpLayerTopRowReads.FirstSynAckOwed.retry_iff
#print axioms TcpLayerTopRowReads.firstSynAck_of_sent
#print axioms TcpLayerTopRowReads.firstSynAck_of_gone_unsent
