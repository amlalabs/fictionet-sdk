import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import AddressOctets
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Lemmas.Data.Proc.Rfc.ReceiveArrivalOpenNofin
import TcpLayer.Lemmas.Data.Proc.Rfc.ReceiveSnocProcessAfterFin
import TcpLayer.Lemmas.Data.Rfc.Rx.ValidTraceUntimedSnocReceived

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.SackRecovery
open TcpLayerTopInv TcpLayerTopDataRing
open TcpLayerTopDataRunsMem
open TcpLayerTopDataArriveRfcCore TcpLayerTopDataProcPos

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataProcRfc

open TcpLayerAcceptable (lifted ok_of_spec lift_seq_spec)
open TcpLayerArrive (ofNat32 le32_nat lt32_nat cast_usize_u64)
open TcpLayerSackInv (boardOf RunsInv)
open TcpLayerTopDataRfcRx (withPrefix_snoc)

/-- A valid receive history keeps every queued position between RCV.NXT
and the queued FIN, when present. Sends can only remove queued positions. -/
theorem receiveState_queuedInOrder (a : Agreed) (p : List Event)
    (valid : ∀ before r after, p = before ++ .received r :: after → ReceiveQueueOk a before r)
    (rs : ReceiveState) (state : receiveState a p = some rs) :
    ∀ y ∈ rs.queued, le32 rs.next y = true ∧ ∀ f, rs.fin = some f → le32 y f = true := by
  change queuedInOrder rs
  induction p using List.reverseRecOn generalizing rs with
  | nil => simp [receiveState, withPrefix, withPrefixAux] at state
  | append_singleton xs e ih =>
    have validBefore : ∀ before r after,
        xs = before ++ .received r :: after → ReceiveQueueOk a before r := by
      intro before r after eq
      apply valid before r (after ++ [e])
      rw [eq, List.append_assoc]
      rfl
    unfold receiveState at state
    rw [withPrefix_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil] at state
    change receiveStep a (receiveState a xs) (xs, e) = some rs at state
    cases e with
    | received r =>
      simp only [receiveStep, Option.map_eq_some_iff] at state
      obtain ⟨q, arrival, rfl⟩ := state
      have acceptable := valid xs r [] rfl
      unfold ReceiveQueueOk at acceptable
      rw [arrival] at acceptable
      have ordered := receiveArrival_queuedInOrder a xs (receiveState a xs) r q
        (fun before equality => ih validBefore before equality) arrival
      intro y member
      obtain ⟨front, back⟩ := ordered y (acceptable y member)
      exact ⟨front, fun f finish => back f (Option.filter_eq_some_iff.mp finish).1⟩
    | sent t =>
      simp only [receiveStep, Option.map_eq_some_iff] at state
      obtain ⟨q, before, rfl⟩ := state
      exact fun y member => ih validBefore q before y (List.mem_filter.mp member).1
    | closed _ _ => exact ih validBefore rs state
    | cwndReduced _ => exact ih validBefore rs state
    | pathMtuReduced _ _ => exact ih validBefore rs state
    | pathMtuConfirmed _ _ => exact ih validBefore rs state
    | pathProbeRequested _ _ _ => exact ih validBefore rs state
    | closeRequested _ => exact ih validBefore rs state

#print axioms receiveState_queuedInOrder

end TcpLayerTopDataProcRfc
