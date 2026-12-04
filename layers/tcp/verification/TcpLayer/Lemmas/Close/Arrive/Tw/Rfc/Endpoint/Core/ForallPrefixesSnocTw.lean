import TcpProtoSpec.Progress
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import FictionetLayerTcp
import TcpSerialEquivalence
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.ResetProgress
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Lemmas.Close.Arrive.Tw.Rfc.State
import TcpLayer.Lemmas.Data.Rfc.RecReadsSnocLastDataUser

open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopCloseArriveRfc
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopCloseArriveTwRfc

/-! # TcpLayerTopCloseArriveTwRfc: the shared helpers and the core of EndpointTraceUntimed on tr ++ [.received x m] -/

/-! ### Shared private helpers for `EndpointTraceUntimed` on `tr ++ [.received x m]` -/

theorem forall_prefixes_snoc_tw {M : Type} {P : List (Entry M) × Entry M → Prop}
    {tr : List (Entry M)} {e : Entry M}
    (h1 : ∀ pe ∈ prefixes tr, P pe) (h2 : P (tr, e)) :
    ∀ pe ∈ prefixes (tr ++ [e]), P pe := by
  intro pe hpe
  rw [prefixes_snoc_tw, List.mem_append, List.mem_singleton] at hpe
  rcases hpe with h | rfl
  · exact h1 pe h
  · exact h2

theorem lt_of_getElem?_snoc_ne_tw {α : Type} {l : List α} {x y : α} {k : Nat}
    (h : (l ++ [x])[k]? = some y) (hne : y ≠ x) : k < l.length :=
  (TcpLayerTopDataRfc.lt_length_of_getElem?_snoc_ne h hne.symm).1

theorem getElem?_snoc_lt_tw {α : Type} {l : List α} {x : α} {k : Nat}
    (hk : k < l.length) : (l ++ [x])[k]? = l[k]? :=
  List.getElem?_append_left hk

theorem take_snoc_le_tw {α : Type} (l : List α) (x : α) {k : Nat}
    (hk : k ≤ l.length) : (l ++ [x]).take k = l.take k :=
  List.take_append_of_le_length hk

theorem inResponse_snoc_le_tw {M : Type} (tr : List (Entry M)) (e : Entry M)
    {i k : Nat} (hk : k ≤ tr.length) :
    inResponse (tr ++ [e]) i k = inResponse tr i k :=
  TcpLayerTopDataRfc.inResponse_snoc_of_le tr e i k hk

theorem reactionEnd_snoc_nonReaction_tw {M : Type} (tr : List (Entry M)) (e : Entry M)
    (hnr : e.isReaction = false) {j : Nat} (hj : j < tr.length) :
    reactionEnd (tr ++ [e]) j = reactionEnd tr j :=
  TcpLayerTopDataRfc.reactionEnd_snoc_nonReaction tr e j hj hnr

theorem maxSmssInRange_snoc_lt_tw {M : Type} (tr : List (Entry M)) (e : Entry M)
    {lo hi : Nat} (hhi : hi < tr.length) :
    maxSmssInRange (tr ++ [e]) lo hi = maxSmssInRange tr lo hi :=
  TcpLayerTopDataRfc.maxSmssInRange_snoc_of_lt tr e lo hi hhi

theorem range_filter_snoc_tw {n : Nat} {p : Nat → Bool} (hpn : p n = false) :
    (List.range (n + 1)).filter p = (List.range n).filter p := by
  rw [List.range_succ, List.filter_append]; simp [hpn]

theorem rtoAtReaction_snoc_nonReaction_tw {M : Type} (rto : RtoProfile) (a : Agreed)
    (tr : List (Entry M)) (e : Entry M) (hnr : e.isReaction = false) {j : Nat} (hj : j < tr.length) :
    rtoAtReaction rto a (tr ++ [e]) j = rtoAtReaction rto a tr j := by
  unfold rtoAtReaction
  rw [reactionEnd_snoc_nonReaction_tw tr e hnr hj]
  have hre_le := TcpLayerTopDataRfc.reactionEnd_le_length tr j hj
  rw [take_snoc_le_tw tr e hre_le]

theorem lt_of_inResponse_tw {M : Type} {tr : List (Entry M)} {j i : Nat}
    (hir : inResponse tr j i = true) : j < i := by
  unfold inResponse at hir
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hir
  exact hir.1

theorem no_closed_of_not_ended_tw {M : Type} {tr : List (Entry M)}
    (hne : ended (proj tr) = false) :
    ∀ (k : Nat) t c, tr[k]? ≠ some (Entry.wire (.closed t c)) := by
  intro k t c hk
  have hmem_tr : (Entry.wire (.closed t c) : Entry M) ∈ tr := List.mem_of_getElem? hk
  have hmem_p : Event.closed t c ∈ proj tr :=
    List.mem_filterMap.mpr ⟨.wire (.closed t c), hmem_tr, rfl⟩
  have haux : ∀ acc xs (ev : Event), ev ∈ xs → ∃ pre, (pre, ev) ∈ withPrefixAux acc xs := by
    intro acc xs ev; induction xs generalizing acc with
    | nil => intro h; cases h
    | cons u v ih =>
      intro h; simp only [List.mem_cons] at h
      rcases h with rfl | hr
      · exact ⟨acc, List.mem_cons_self ..⟩
      · obtain ⟨pre, hpre⟩ := ih (acc ++ [u]) hr
        exact ⟨pre, List.mem_cons_of_mem _ hpre⟩
  obtain ⟨pre, hpre⟩ := haux [] (proj tr) (.closed t c) hmem_p
  unfold ended at hne
  have h1 := List.any_eq_false.mp hne (pre, .closed t c) hpre
  simp at h1

theorem entry_not_sent_of_received {M : Type} (x : Rx) (m : RecvMore) (s : Tx) (ms : SendMore) :
    (Entry.received x m : Entry M) ≠ .sent s ms := fun h => by cases h

theorem entry_not_user_of_received {M : Type} (x : Rx) (m : RecvMore) (t : Nat) (c : UserCall) :
    (Entry.received x m : Entry M) ≠ .user t c := fun h => by cases h

theorem entry_not_rep_of_received {M : Type} (x : Rx) (m : RecvMore) (t : Nat) (r : Report) :
    (Entry.received x m : Entry M) ≠ .report t r := fun h => by cases h

private theorem entry_not_rtt_of_received {M : Type} (x : Rx) (m : RecvMore) (t r : Nat) :
    (Entry.received x m : Entry M) ≠ .rtt t r := fun h => by cases h

theorem entry_not_tim_of_received {M : Type} (x : Rx) (m : RecvMore) (t : Nat) :
    (Entry.received x m : Entry M) ≠ .timerExpired t := fun h => by cases h

theorem entry_not_icmp_of_received {M : Type} (x : Rx) (m : RecvMore) (t : Nat) (ic : IcmpError M) :
    (Entry.received x m : Entry M) ≠ .icmp t ic := fun h => by cases h

theorem entry_not_loss_of_received {M : Type} (x : Rx) (m : RecvMore) (t : Nat) (y : UInt32) :
    (Entry.received x m : Entry M) ≠ .lossDetected t y := fun h => by cases h

theorem entry_not_cong_of_received {M : Type} (x : Rx) (m : RecvMore) (t : Nat) (c : CongestionVars) :
    (Entry.received x m : Entry M) ≠ .congestion t c := fun h => by cases h

theorem entry_not_wire_of_received {M : Type} (x : Rx) (m : RecvMore) (ev : Event) :
    (Entry.received x m : Entry M) ≠ .wire ev := fun h => by cases h

end TcpLayerTopCloseArriveTwRfc
