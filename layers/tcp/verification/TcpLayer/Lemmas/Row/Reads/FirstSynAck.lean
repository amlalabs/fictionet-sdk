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
it: a step that keeps the state, the send sequence and the field, owes a <SYN,ACK> only where the
old log did and sends no <SYN,ACK>; and a row whose SYN has not gone or has been acknowledged
with the field `Gone`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerTopRowReads

variable {Bf Rn : Type}

/-- A step that keeps the state, the send sequence and `first_syn_ack`, owes a <SYN,ACK> only
where the old log did, and keeps whether a <SYN,ACK> of ours is in the log. -/
theorem firstSynAck_of_step {row row' : conn.Conn Bf Rn} {inc inc' : Inc Msg}
    (old : FirstSynAckOwed row inc) (state : row'.state = row.state)
    (una : row'.send.una = row.send.una) (iss : row'.send.iss = row.send.iss)
    (max : row'.send.max = row.send.max)
    (fsa : row'.send_cold.first_syn_ack = row.send_cold.first_syn_ack)
    (owed : Reply.synAck ∈ owedReplies inc'.agreed inc'.proto →
      Reply.synAck ∈ owedReplies inc.agreed inc.proto)
    (syns : (ourSyns inc'.proto).any (·.isSynAck) = (ourSyns inc.proto).any (·.isSynAck)) :
    FirstSynAckOwed row' inc' := by
  intro four
  obtain ⟨hA, hB⟩ := old (state ▸ four)
  refine ⟨fun sus hu hlt hm => ?_, fun ho => ?_⟩
  · rw [fsa, syns]
    exact hA (state ▸ sus) (by rw [← una, ← iss]; exact hu) (by rw [← iss, ← max]; exact hlt)
      (owed hm)
  · rw [fsa] at ho
    obtain ⟨h1, h2⟩ := hB ho
    refine ⟨by rw [state]; exact h1, fun sus hu => ?_⟩
    rw [syns]
    exact h2 (state ▸ sus) (by rw [← una, ← iss]; exact hu)

/-- A row whose `first_syn_ack` is `Gone` and whose SYN has not gone or has been acknowledged. -/
theorem firstSynAck_of_gone_unsent {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (gone : row.send_cold.first_syn_ack = conn.FirstSynAck.Gone)
    (h : row.send.una ≠ row.send.iss ∨ row.send.max = row.send.iss) : FirstSynAckOwed row inc :=
  fun _ => ⟨fun _ hu hlt _ => by
      rcases h with h | h
      · exact absurd hu h
      · rw [h] at hlt; exact absurd hlt (Nat.lt_irrefl _),
    fun ho => by rw [gone] at ho; cases ho⟩

end TcpLayerTopRowReads

#print axioms TcpLayerTopRowReads.firstSynAck_of_step
#print axioms TcpLayerTopRowReads.firstSynAck_of_gone_unsent
