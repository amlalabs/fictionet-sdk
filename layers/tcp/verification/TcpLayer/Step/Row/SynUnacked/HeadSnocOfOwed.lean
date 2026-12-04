import TcpProtoSpec.SendStream
import TcpProtoSpec.ResetProgress
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import FictionetLayerTcp
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Lemmas.Row.SynUnacked.MemAppendSynced
import TcpLayer.Lemmas.Scoreboard

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopRowSynUnacked

section Unseen

variable {Bf Rn : Type}

/-- A row without a four-tuple (CLOSED or LISTEN). -/
theorem unseen_of_not_four {row : conn.Conn Bf Rn} (h : ¬ HasFourTuple row.state) :
    SynUnackedUnseen row := fun four => absurd four h

/-- A step that sets the probe mark only on a row whose SYN is acknowledged
(the native `sent_zwp`: a probe with text). -/
theorem unseen_of_mark {row row' : conn.Conn Bf Rn} (old : SynUnackedUnseen row)
    (four : HasFourTuple row'.state → HasFourTuple row.state)
    (una : row'.send.una = row'.send.iss → row.send.una = row.send.iss)
    (probe : row'.retrans.probe_seen = true →
      row.retrans.probe_seen = true ∨ row'.send.iss.val < row'.send.una.val) :
    SynUnackedUnseen row' := by
  intro h4 hui
  cases hp : row'.retrans.probe_seen with
  | false => rfl
  | true =>
    rcases probe hp with h | h
    · have h0 := old (four h4) (una hui)
      rw [h] at h0
      cases h0
    · rw [hui] at h
      exact absurd h (Nat.lt_irrefl _)

end Unseen

section Head

/-- An arrival that resets the connection, returns it to LISTEN or reopens it
owes nothing after it (`owedStep` flushes the list). -/
theorem head_snoc_received_flush (a : Agreed) (p : List Event) (x : Rx)
    (hx : x.d.action = .reset ∨ x.d.action = .toListen ∨ x.d.action = .reopen) :
    SynAckHeadLog a (p ++ [.received x]) := by
  intro hm
  rw [ResetProgress.owedReplies_append] at hm
  unfold TcpProtoSpec.owedStep at hm
  rcases hx with h | h | h <;> simp [h] at hm

/-- An event whose owed list is the old one and which sends no FIN keeps the
reads. -/
theorem head_snoc_of_owed {a : Agreed} {p : List Event} {e : Event}
    (howed : owedReplies a (p ++ [e]) = owedReplies a p)
    (hfin : ourFinSeq p = none → ourFinSeq (p ++ [e]) = none)
    (old : SynAckHeadLog a p) : SynAckHeadLog a (p ++ [e]) := by
  intro hm
  rw [howed] at hm ⊢
  exact ⟨hfin (old hm).1, (old hm).2⟩

end Head

end TcpLayerTopRowSynUnacked

#print axioms TcpLayerTopRowSynUnacked.unseen_of_not_four
#print axioms TcpLayerTopRowSynUnacked.unseen_of_mark
#print axioms TcpLayerTopRowSynUnacked.head_snoc_received_flush
#print axioms TcpLayerTopRowSynUnacked.head_snoc_of_owed
