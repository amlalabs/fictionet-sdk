import TcpProtoSpec.SendStream
import TcpProtoSpec.ZeroWindow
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
import TcpLayer.Lemmas.Data.Proc.RetransObs.RetransObsSnocReceived
import TcpLayer.Lemmas.User.SetTimestampsPreservesUnsettledSynOffer

open TcpProtoSpec TcpProtoSpec.HostForm
open TcpLayerUser (prefixes_snoc)
open TcpLayerTopDataRfc TcpLayerTopDataRfcRx

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataProcRetransObs

variable {Message : Type}

theorem firstTransmissionIdx_lt_length (a : Agreed) (tr : List (Entry Message)) (y : UInt32) :
    ∀ idx, firstTransmissionIdx a tr y = some idx → idx < tr.length := by
  induction tr using List.reverseRecOn with
  | nil =>
    intro idx h; simp [firstTransmissionIdx, prefixes, prefixesAux] at h
  | append_singleton xs e ih =>
    intro idx h
    unfold firstTransmissionIdx at h
    rw [prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil] at h
    cases e with
    | sent x m =>
      dsimp only at h
      split at h
      · have h' : (firstTransmissionIdx a xs y).or (some xs.length) = some idx := h
        cases hprev : firstTransmissionIdx a xs y with
        | some j =>
          rw [hprev] at h'; simp only [Option.some_or, Option.some.injEq] at h'; subst h'
          have := ih j hprev; simp; omega
        | none =>
          rw [hprev] at h'; simp only [Option.none_or, Option.some.injEq] at h'; subst h'
          simp
      · have := ih idx h; simp; omega
    | _ =>
      dsimp only at h
      split at h
      · have := ih idx h; simp; omega
      · cases h

/-! ## Non-sent, non-received, non-timer entries (`.rtt`, `.wire (.cwndReduced)`, `.congestion`, `.report`, `.lossDetected`, `.negativeAdvice`) -/

theorem retrans_obs_snoc_quiet (a : Agreed) (tr : List (Entry Message)) (e : Entry Message)
    (hsnd : sndState a (proj (tr ++ [e])) = sndState a (proj tr))
    (hkind : (match e with | .sent _ _ | .received _ _ | .timerExpired _ => False | _ => True)) :
    (∀ y, transmissions a (tr ++ [e]) y =
      if outstanding (sndState a (proj tr)) y then transmissions a tr y else (0, none)) ∧
    (∀ y, stalledSince a (tr ++ [e]) y =
      if outstanding (sndState a (proj tr)) y then stalledSince a tr y else none) ∧
    (∀ y, probeTransmissions a (tr ++ [e]) y =
      if outstanding (sndState a (proj tr)) y then probeTransmissions a tr y else (0, none)) ∧
    (∀ y, firstTransmissionIdx a (tr ++ [e]) y =
      if outstanding (sndState a (proj tr)) y then firstTransmissionIdx a tr y else none) ∧
    rtoRecoveryPoint a (tr ++ [e]) = rtoRecoveryPoint a tr ∧
    resentByTimer a (tr ++ [e]) = resentByTimer a tr := by
  have htr_y : ∀ y, transmissions a (tr ++ [e]) y =
      if outstanding (sndState a (proj tr)) y then transmissions a tr y else (0, none) := fun y => by
    conv_lhs => unfold transmissions
    rw [prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
    cases e with
    | sent _ _ | received _ _ | timerExpired _ => cases hkind
    | _ => dsimp only; rw [hsnd]; rfl
  have hst_y : ∀ y, stalledSince a (tr ++ [e]) y =
      if outstanding (sndState a (proj tr)) y then stalledSince a tr y else none := fun y => by
    conv_lhs => unfold stalledSince
    rw [prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
    cases e with
    | sent _ _ | received _ _ | timerExpired _ => cases hkind
    | _ => dsimp only; rw [hsnd]; rfl
  have hpr_y : ∀ y, probeTransmissions a (tr ++ [e]) y =
      if outstanding (sndState a (proj tr)) y then probeTransmissions a tr y else (0, none) := fun y => by
    conv_lhs => unfold probeTransmissions
    rw [prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
    cases e with
    | sent _ _ | received _ _ | timerExpired _ => cases hkind
    | _ => dsimp only; rw [hsnd]; rfl
  have hft_y : ∀ y, firstTransmissionIdx a (tr ++ [e]) y =
      if outstanding (sndState a (proj tr)) y then firstTransmissionIdx a tr y else none := fun y => by
    conv_lhs => unfold firstTransmissionIdx
    rw [prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
    cases e with
    | sent _ _ | received _ _ | timerExpired _ => cases hkind
    | _ => dsimp only; rw [hsnd]; rfl
  have hrto : rtoRecoveryPoint a (tr ++ [e]) = rtoRecoveryPoint a tr := by
    conv_lhs => unfold rtoRecoveryPoint
    rw [prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
    cases e with
    | sent _ _ | received _ _ | timerExpired _ => cases hkind
    | _ => dsimp only; rfl
  have hres : resentByTimer a (tr ++ [e]) = resentByTimer a tr := by
    unfold resentByTimer
    have heo : earliestOutstanding a (proj (tr ++ [e])) = earliestOutstanding a (proj tr) := by
      unfold earliestOutstanding; rw [hsnd]
    rw [heo]
    cases he : earliestOutstanding a (proj tr) with
    | none => rfl
    | some y =>
      change (timerResentPosition a (tr ++ [e]) y).2 = (timerResentPosition a tr y).2
      unfold timerResentPosition
      rw [prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
      cases e with
      | sent _ _ | received _ _ | timerExpired _ => cases hkind
      | _ => rfl
  exact ⟨htr_y, hst_y, hpr_y, hft_y, hrto, hres⟩

/-- A received segment without SYN whose ACK field is SND.UNA leaves
`established` as it was (`established_snoc_rx_noadv`). -/
theorem established_snoc_rx_at_una (a : Agreed) (p : List Event) (x : Rx)
    (hsyn : x.seg.header.flags.syn = false) (hak : x.seg.header.ack = (sndState a p).una) :
    established a (p ++ [.received x]) = established a p :=
  established_snoc_rx_noadv a p x hsyn (by rw [hak]; exact TcpProtoSpec.SendStream.lt32_self _)

/-- RFC 6298 5.7's re-initialisation does not happen at a received segment
without SYN whose ACK field is SND.UNA. -/
theorem synRtoReinit_rx_false_of_una (p : RtoProfile) (a : Agreed) (tr : List (Entry Message))
    (x : Rx) (m : RecvMore) (hsyn : x.seg.header.flags.syn = false)
    (hak : x.seg.header.ack = (sndState a (proj tr)).una) :
    synRtoReinit p a tr (.received x m) = false := by
  have hproj : proj (tr ++ [Entry.received x m]) = proj tr ++ [.received x] := by
    simp [proj, List.filterMap_append, Entry.event?]
  unfold synRtoReinit
  rw [hproj, established_snoc_rx_at_una a (proj tr) x hsyn hak]
  cases (rtoAfter p a tr).shortSyn <;> cases established a (proj tr) <;> rfl

#print axioms firstTransmissionIdx_lt_length
#print axioms retrans_obs_snoc_quiet
end TcpLayerTopDataProcRetransObs
