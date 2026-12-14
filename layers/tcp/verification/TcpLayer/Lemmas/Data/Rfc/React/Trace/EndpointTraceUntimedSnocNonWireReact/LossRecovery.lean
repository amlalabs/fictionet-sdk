import RfcFormTcpReading
import FictionetLayerTcp
import TcpProtoSpec.SackRecovery
import Pool
import Sockets.Spec.Core
import TcpLayer.Lemmas.AckStay
import TcpLayer.Lemmas.Data.Rfc.React.RecReadsSnocLastNonWireReact
import TcpLayer.Lemmas.Data.Rfc.React.Trace.ReactionEndSnocReactionEqOrEnd
import TcpLayer.Lemmas.Data.Rfc.RecReadsSnocLastDataUser
import TcpLayer.Lemmas.User.SetTimestampsPreservesUnsettledSynOffer

open TcpProtoSpec TcpProtoSpec.HostForm
open TcpLayerUser (prefixes_snoc forall_snoc)
open TcpLayerTopDataRfc TcpLayerTopDataRfcReact

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataRfcReactTrace

variable {Message : Type}

/-! ## Helper inequality lemmas for `IsNonWireReactEntry` -/


namespace EndpointTraceUntimedSnocNonWireReactInternal

theorem nwr_ne_sent {e : Entry Message} (he : IsNonWireReactEntry e) (s : Tx) (n : SendMore) :
    e ≠ .sent s n := by rcases he with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> intro h <;> cases h

theorem nwr_ne_received {e : Entry Message} (he : IsNonWireReactEntry e) (x : Rx) (m : RecvMore) :
    e ≠ .received x m := by rcases he with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> intro h <;> cases h

theorem nwr_ne_timer {e : Entry Message} (he : IsNonWireReactEntry e) (t : Nat) :
    e ≠ .timerExpired t := by rcases he with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> intro h <;> cases h

theorem nwr_ne_wire {e : Entry Message} (he : IsNonWireReactEntry e) (ev : Event) :
    e ≠ .wire ev := by rcases he with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> intro h <;> cases h

theorem nwr_ne_icmp {e : Entry Message} (he : IsNonWireReactEntry e) (t : Nat) (ic : IcmpError Message) :
    e ≠ .icmp t ic := by rcases he with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> intro h <;> cases h

theorem nwr_ne_loss {e : Entry Message} (he : IsNonWireReactEntry e) (t : Nat) (y : UInt32) :
    e ≠ .lossDetected t y := by rcases he with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> intro h <;> cases h

theorem nwr_ne_user {e : Entry Message} (he : IsNonWireReactEntry e) (t : Nat) (c : UserCall) :
    e ≠ .user t c := by rcases he with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> intro h <;> cases h

/-! ## Master preservation lemma for `.rtt`, `.congestion`, and `.report` -/


theorem lossRecoveryOk_snoc_nonWireReact
    {a : Agreed} {tr : List (Entry Message)} {e : Entry Message} {rto : RtoProfile}
    (he : IsNonWireReactEntry e)
    (hLossRec : LossRecoveryOk a tr rto)
    (hcong_lrec4 : ∀ t c, e = .congestion t c →
      ∀ i x m, i < tr.length → tr[i]? = some (.received x m) → repairs a (tr.take i) x = true →
      reactionEnd tr i < tr.length →
      cubicOn tr = false →
      (∀ j, i < j → j < tr.length → ∀ e', tr[j]? = some e' →
        (match e' with | .lossDetected _ _ | .timerExpired _ | .idleRestart _ _ => False | _ => True)) →
      ∀ pc, congestionNow tr = some pc → c.cwnd ≤ pc.cwnd + c.smss)
    (hcong_lrec5 : ∀ t c, e = .congestion t c →
      ∀ i j s n x m, i < tr.length → tr[i]? = some (.received x m) → repairs a (tr.take i) x = true →
      ∀ i', i < i' → i' < j → j < tr.length → tr[i']? = some (.sent s n) →
      streamSend a (proj (tr.take i')) s.seg = true →
      ∀ x' m', tr[j]? = some (.received x' m') →
      reactionEnd tr j = tr.length →
      (∃ y, occupies s.seg y = true ∧ (∀ k, i' < k → k ≤ j → outstanding (sndState a (proj (tr.take k))) y = true) ∧
        lt32 y (sndState a (proj (tr.take (j + 1)))).una = true) →
      (∀ k, i < k → k < tr.length → ∀ e', tr[k]? = some e' →
        (match e' with
         | .lossDetected _ _ | .timerExpired _ | .idleRestart _ _ => False
         | .congestion _ c' =>
             reactionEnd tr i ≤ k →
             ∀ pc', congestionNow (tr.take k) = some pc' → pc'.cwnd ≤ c'.cwnd
         | _ => True)) →
      (((List.range (tr.length + 1)).filter (fun k => decide (i' < k ∧ k ≤ tr.length))).map fun k =>
        match (tr ++ [e])[k]?, congestionNow ((tr ++ [e]).take k) with
        | some (Entry.congestion _ c0), some pc => if cubicOn ((tr ++ [e]).take k) = false then c0.cwnd - pc.cwnd else 0
        | _, _ => 0).sum ≤ maxSmssInRange (tr ++ [e]) i' tr.length) :
    LossRecoveryOk a (tr ++ [e]) rto := by
  have hreact : e.isReaction = true := isNonWireReact_isReaction he
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i t y hi hre hep
    obtain ⟨hlti, hi'⟩ := lt_length_of_getElem?_snoc_ne hi (nwr_ne_loss he t y)
    obtain ⟨hre_eq, hre_lt⟩ := reactionEnd_snoc_reaction_lt hlti hreact hre
    rw [take_snoc_of_le (Nat.le_of_lt hlti)] at hep ⊢
    obtain ⟨k, t', c, hik, hkre, hk, hc⟩ := hLossRec.1 i t y hi' hre_lt hep
    exact ⟨k, t', c, hik, by rw [hre_eq]; exact hkre, by rw [getElem?_snoc_lt (by omega)]; exact hk, hc⟩
  · exact recoveryRoundOk_snoc_nonSend hLossRec.2.1 (nwr_ne_sent he)
  · intro i x m hi hrep hre
    obtain ⟨hlti, hi'⟩ := lt_length_of_getElem?_snoc_ne hi (nwr_ne_received he x m)
    obtain ⟨hre_eq, hre_lt⟩ := reactionEnd_snoc_reaction_lt hlti hreact hre
    rw [take_snoc_of_le (Nat.le_of_lt hlti)] at hrep
    obtain ⟨k, t, c, hik, hkre, hk, hc⟩ := hLossRec.2.2.1 i x m hi' hrep hre_lt
    exact ⟨k, t, c, hik, by rw [hre_eq]; exact hkre, by rw [getElem?_snoc_lt (by omega)]; exact hk, hc⟩
  · intro i x m hi hrep k t c hrek hk hcub hmid pc hpc
    by_cases hltk : k < tr.length
    · rw [getElem?_snoc_lt hltk] at hk
      have hlti : i < tr.length := by have := reactionEnd_gt (tr ++ [e]) i; omega
      rw [getElem?_snoc_lt hlti] at hi
      rw [take_snoc_of_le (Nat.le_of_lt hlti)] at hrep
      have hre_lt : reactionEnd (tr ++ [e]) i < (tr ++ [e]).length := by simp; omega
      obtain ⟨hre_eq, _⟩ := reactionEnd_snoc_reaction_lt hlti hreact hre_lt
      rw [hre_eq] at hrek
      rw [take_snoc_of_le (Nat.le_of_lt hltk)] at hcub hpc
      have hmid' : ∀ j, i < j → j < k → ∀ e', tr[j]? = some e' →
          (match e' with
           | .lossDetected _ _ | .timerExpired _ | .idleRestart _ _ => False
           | .congestion _ c' =>
               reactionEnd tr i ≤ j →
               ∀ pc', congestionNow (tr.take j) = some pc' → pc'.cwnd ≤ c'.cwnd
           | _ => True) := by
        intro j hj1 hj2 e' hj
        have hm := hmid j hj1 hj2 e' (by rw [getElem?_snoc_lt (by omega)]; exact hj)
        cases e' with
        | congestion t' c' =>
          intro hle pc' hpc'
          exact hm (by rw [hre_eq]; exact hle) pc' (by rw [take_snoc_of_le (by omega)]; exact hpc')
        | _ => exact hm
      exact hLossRec.2.2.2.1 i x m hi hrep k t c hrek hk hcub hmid' pc hpc
    · by_cases heqk : k = tr.length
      · subst heqk; simp at hk
        have hlti : i < tr.length := by have := reactionEnd_gt (tr ++ [e]) i; omega
        rw [getElem?_snoc_lt hlti] at hi
        rw [take_snoc_of_le (Nat.le_of_lt hlti)] at hrep
        rw [take_snoc_of_le (Nat.le_refl _), List.take_length] at hcub hpc
        have hre_lt : reactionEnd (tr ++ [e]) i < (tr ++ [e]).length := by simp; omega
        obtain ⟨_, hre_lt_tr⟩ := reactionEnd_snoc_reaction_lt hlti hreact hre_lt
        have hmid' : ∀ j, i < j → j < tr.length → ∀ e', tr[j]? = some e' →
            (match e' with | .lossDetected _ _ | .timerExpired _ | .idleRestart _ _ => False | _ => True) := by
          intro j hj1 hj2 e' hj
          have hm := hmid j hj1 hj2 e' (by rw [getElem?_snoc_lt hj2]; exact hj)
          cases e' <;> first | exact hm | trivial
        exact hcong_lrec4 t c hk i x m hlti hi hrep hre_lt_tr hcub hmid' pc hpc
      · have : (tr ++ [e]).length ≤ k := by simp; omega
        rw [List.getElem?_eq_none this] at hk; cases hk
  · intro i j s n x m hi hrep i' hii' hi'j hi' hss x' m' hj hocc
    dsimp only
    intro hmid
    obtain ⟨hltj, hj'⟩ := lt_length_of_getElem?_snoc_ne hj (nwr_ne_received he x' m')
    have hlti : i < tr.length := by omega
    have hlti' : i' < tr.length := by omega
    rw [getElem?_snoc_lt hlti] at hi
    rw [getElem?_snoc_lt hlti'] at hi'
    rw [take_snoc_of_le (Nat.le_of_lt hlti)] at hrep
    rw [take_snoc_of_le (Nat.le_of_lt hlti')] at hss
    rw [TcpLayerAckStay.ackStay_append hltj] at hocc
    rcases reactionEnd_snoc_reaction_eq_or_end hltj hreact with ⟨hre_lt, hre_eq⟩ | ⟨hre_end, hre_succ⟩
    · have hre_pos : 0 < reactionEnd tr j := Nat.lt_of_le_of_lt (Nat.zero_le _) (reactionEnd_gt tr j)
      have hhi_lt : reactionEnd tr j - 1 < tr.length := by omega
      rw [hre_eq] at hmid ⊢
      have hmid' : ∀ k, i < k → k ≤ reactionEnd tr j - 1 → ∀ e', tr[k]? = some e' →
          (match e' with
           | .lossDetected _ _ | .timerExpired _ | .idleRestart _ _ => False
           | .congestion _ c' =>
               reactionEnd tr i ≤ k →
               ∀ pc', congestionNow (tr.take k) = some pc' → pc'.cwnd ≤ c'.cwnd
           | _ => True) := by
        intro k hk1 hk2 e' hk
        have hm := hmid k hk1 hk2 e' (by rw [getElem?_snoc_lt (by omega)]; exact hk)
        cases e' with
        | congestion t' c' =>
          intro hle pc' hpc'
          have hre_i_eq : reactionEnd (tr ++ [e]) i = reactionEnd tr i :=
            reactionEnd_snoc_reaction_of_lt hlti (by omega)
          exact hm (by rw [hre_i_eq]; exact hle) pc' (by rw [take_snoc_of_le (by omega)]; exact hpc')
        | _ => exact hm
      rw [maxSmssInRange_snoc_of_lt tr e i' (reactionEnd tr j - 1) hhi_lt,
        List.length_append, List.length_singleton]
      have hflt : (List.range (tr.length + 1)).filter (fun k => decide (i' < k ∧ k ≤ reactionEnd tr j - 1)) =
          (List.range tr.length).filter (fun k => decide (i' < k ∧ k ≤ reactionEnd tr j - 1)) :=
        range_filter_snoc_lt tr.length _ (reactionEnd tr j - 1) hhi_lt (fun k hk => (of_decide_eq_true hk).2)
      rw [hflt]
      refine Nat.le_trans (Nat.le_of_eq ?_)
        (hLossRec.2.2.2.2.1 i j s n x m hi hrep i' hii' hi'j hi' hss x' m' hj' hocc hmid')
      congr 1
      apply List.map_congr_left
      intro k hk
      rw [List.mem_filter] at hk
      have hkle : k ≤ reactionEnd tr j - 1 := (of_decide_eq_true hk.2).2
      rw [getElem?_snoc_lt (by omega), take_snoc_of_le (by omega)]
    · rw [hre_succ] at hmid ⊢
      have hsub : tr.length + 1 - 1 = tr.length := by omega
      rw [hsub] at hmid ⊢
      have hmid_full : ∀ k, i < k → k < tr.length → ∀ e', tr[k]? = some e' →
          (match e' with
           | .lossDetected _ _ | .timerExpired _ | .idleRestart _ _ => False
           | .congestion _ c' =>
               reactionEnd tr i ≤ k →
               ∀ pc', congestionNow (tr.take k) = some pc' → pc'.cwnd ≤ c'.cwnd
           | _ => True) := by
        intro k hk1 hk2 e' hk
        have hm := hmid k hk1 (Nat.le_of_lt hk2) e' (by rw [getElem?_snoc_lt hk2]; exact hk)
        cases e' with
        | congestion t' c' =>
          intro hle pc' hpc'
          have hre_i_eq : reactionEnd (tr ++ [e]) i = reactionEnd tr i :=
            reactionEnd_snoc_reaction_of_lt hlti (by omega)
          exact hm (by rw [hre_i_eq]; exact hle) pc' (by rw [take_snoc_of_le (Nat.le_of_lt hk2)]; exact hpc')
        | _ => exact hm
      rw [List.length_append, List.length_singleton]
      rcases he with ⟨t, r, rfl⟩ | ⟨t, c, rfl⟩ | ⟨t, rep, rfl⟩
      · have hbase := hLossRec.2.2.2.2.1 i j s n x m hi hrep i' hii' hi'j hi' hss x' m' hj' hocc
          (fun k hk1 hk2 e' hk => by rw [hre_end] at hk2; exact hmid_full k hk1 (by omega) e' hk)
        rw [hre_end] at hbase
        have hmax_eq : maxSmssInRange (tr ++ [Entry.rtt t r]) i' tr.length = maxSmssInRange tr i' (tr.length - 1) := by
          unfold maxSmssInRange
          rw [List.length_append, List.length_singleton, List.range_succ, List.filter_append, List.filterMap_append]
          simp only [List.filter_cons, List.filter_nil, hlti', Nat.le_refl, and_self, decide_true,
            ↓reduceIte, List.filterMap_cons, List.filterMap_nil,
            List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero, List.append_nil]
          congr 1
          have hflt_eq : (List.range tr.length).filter (fun k => decide (i' < k ∧ k ≤ tr.length)) =
              (List.range tr.length).filter (fun k => decide (i' < k ∧ k ≤ tr.length - 1)) := by
            apply List.filter_congr; intro k hk; rw [List.mem_range] at hk
            have h1 : k ≤ tr.length := Nat.le_of_lt hk
            have h2 : k ≤ tr.length - 1 := by omega
            simp [h1, h2]
          rw [hflt_eq]
          apply List.filterMap_congr; intro k hk; rw [List.mem_filter, List.mem_range] at hk
          rw [getElem?_snoc_lt hk.1]
        rw [hmax_eq]
        refine Nat.le_trans (Nat.le_of_eq ?_) hbase
        rw [List.range_succ, List.filter_append, List.map_append, List.sum_append]
        simp only [List.filter_cons, List.filter_nil, hlti', Nat.le_refl, and_self, decide_true,
          ↓reduceIte, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
          List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero, Nat.add_zero]
        have hflt_eq : (List.range tr.length).filter (fun k => decide (i' < k ∧ k ≤ tr.length)) =
            (List.range tr.length).filter (fun k => decide (i' < k ∧ k ≤ tr.length - 1)) := by
          apply List.filter_congr; intro k hk; rw [List.mem_range] at hk
          have h1 : k ≤ tr.length := Nat.le_of_lt hk
          have h2 : k ≤ tr.length - 1 := by omega
          simp [h1, h2]
        rw [hflt_eq]; congr 1
        apply List.map_congr_left; intro k hk; rw [List.mem_filter, List.mem_range] at hk
        rw [getElem?_snoc_lt hk.1, take_snoc_of_le (Nat.le_of_lt hk.1)]
      · exact hcong_lrec5 t c rfl i j s n x m hlti hi hrep i' hii' hi'j hltj hi' hss x' m' hj' hre_end hocc hmid_full
      · have hbase := hLossRec.2.2.2.2.1 i j s n x m hi hrep i' hii' hi'j hi' hss x' m' hj' hocc
          (fun k hk1 hk2 e' hk => by rw [hre_end] at hk2; exact hmid_full k hk1 (by omega) e' hk)
        rw [hre_end] at hbase
        have hmax_eq : maxSmssInRange (tr ++ [Entry.report t rep]) i' tr.length = maxSmssInRange tr i' (tr.length - 1) := by
          unfold maxSmssInRange
          rw [List.length_append, List.length_singleton, List.range_succ, List.filter_append, List.filterMap_append]
          simp only [List.filter_cons, List.filter_nil, hlti', Nat.le_refl, and_self, decide_true,
            ↓reduceIte, List.filterMap_cons, List.filterMap_nil,
            List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero, List.append_nil]
          congr 1
          have hflt_eq : (List.range tr.length).filter (fun k => decide (i' < k ∧ k ≤ tr.length)) =
              (List.range tr.length).filter (fun k => decide (i' < k ∧ k ≤ tr.length - 1)) := by
            apply List.filter_congr; intro k hk; rw [List.mem_range] at hk
            have h1 : k ≤ tr.length := Nat.le_of_lt hk
            have h2 : k ≤ tr.length - 1 := by omega
            simp [h1, h2]
          rw [hflt_eq]
          apply List.filterMap_congr; intro k hk; rw [List.mem_filter, List.mem_range] at hk
          rw [getElem?_snoc_lt hk.1]
        rw [hmax_eq]
        refine Nat.le_trans (Nat.le_of_eq ?_) hbase
        rw [List.range_succ, List.filter_append, List.map_append, List.sum_append]
        simp only [List.filter_cons, List.filter_nil, hlti', Nat.le_refl, and_self, decide_true,
          ↓reduceIte, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
          List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero, Nat.add_zero]
        have hflt_eq : (List.range tr.length).filter (fun k => decide (i' < k ∧ k ≤ tr.length)) =
            (List.range tr.length).filter (fun k => decide (i' < k ∧ k ≤ tr.length - 1)) := by
          apply List.filter_congr; intro k hk; rw [List.mem_range] at hk
          have h1 : k ≤ tr.length := Nat.le_of_lt hk
          have h2 : k ≤ tr.length - 1 := by omega
          simp [h1, h2]
        rw [hflt_eq]; congr 1
        apply List.map_congr_left; intro k hk; rw [List.mem_filter, List.mem_range] at hk
        rw [getElem?_snoc_lt hk.1, take_snoc_of_le (Nat.le_of_lt hk.1)]
  · intro i t y hi hre
    dsimp only
    intro hcond
    obtain ⟨hlti, hi'⟩ := lt_length_of_getElem?_snoc_ne hi (nwr_ne_loss he t y)
    obtain ⟨hre_eq, hre_lt⟩ := reactionEnd_snoc_reaction_lt hlti hreact hre
    rw [take_snoc_of_le (Nat.le_of_lt hlti)] at hcond ⊢
    obtain ⟨k, t', c, pc, hik, hkre, hk, hpc, hcw, hss, hcw2, hss2⟩ := hLossRec.2.2.2.2.2.1 i t y hi' hre_lt hcond
    exact ⟨k, t', c, pc, hik, by rw [hre_eq]; exact hkre, by rw [getElem?_snoc_lt (by omega)]; exact hk,
      hpc, hcw, hss, hcw2, hss2⟩
  · intro i s n ep r hi hss hep hmin hlen7
    obtain ⟨hlti, hi'⟩ := lt_length_of_getElem?_snoc_ne hi (nwr_ne_sent he s n)
    rw [take_snoc_of_le (Nat.le_of_lt hlti)] at hss hep hmin
    refine Nat.le_trans (Nat.le_of_eq (minRttWindowCount_snoc_noStreamSend hlti ?_))
      (hLossRec.2.2.2.2.2.2 i s n ep r hi' hss hep hmin hlen7)
    intro s0 n0 h0
    exact absurd h0 (nwr_ne_sent he s0 n0)

end EndpointTraceUntimedSnocNonWireReactInternal

end TcpLayerTopDataRfcReactTrace
