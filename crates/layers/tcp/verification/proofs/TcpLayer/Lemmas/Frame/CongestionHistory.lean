import TcpLayer.Inv.TopInv.RowCongestionHistory
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Frame.Trans
import TcpLayer.Lemmas.Handshake.UserTrace.RtoAtReactionSnocUser

/-! # The congestion history across an entry that is no segment and no record

The congestion history of a row (`rowCongestionHistory`) reads the segments and the congestion
records of its log. An entry that is neither, and keeps the loss episode, keeps it. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopHandshakeUserTrace (getElem?_snoc_lt)

set_option autoImplicit false

namespace TcpLayerTopFrame

/-- An entry that is no congestion record leaves the largest SMSS recorded since `i` as it was. -/
theorem maxSmssInRange_snoc {M : Type} (tr : List (Entry M)) (e : Entry M)
    (noRecord : ∀ t c, e ≠ .congestion t c)
    (i : Nat) (hi : i < tr.length) :
    maxSmssInRange (tr ++ [e]) i ((tr ++ [e]).length - 1) =
      maxSmssInRange tr i (tr.length - 1) := by
  have hlen : (tr ++ [e]).length = tr.length + 1 := by simp
  unfold maxSmssInRange
  rw [hlen, List.range_succ, List.filter_append, List.filterMap_append]
  have hcond_last : decide (i < tr.length ∧ tr.length ≤ tr.length + 1 - 1) = true := by simp; omega
  have hget_last : (tr ++ [e])[tr.length]? = some e := by simp
  simp only [List.filter_cons, hcond_last, ↓reduceIte, List.filter_nil, List.filterMap_cons,
    List.filterMap_nil, hget_last]
  have hfeq : (List.range tr.length).filter (fun k => decide (i < k ∧ k ≤ tr.length + 1 - 1)) =
      (List.range tr.length).filter (fun k => decide (i < k ∧ k ≤ tr.length - 1)) := by
    apply List.filter_congr; intro k hk
    have hklt := List.mem_range.mp hk
    simp only [decide_eq_decide]; omega
  rw [hfeq]
  refine congrArg (List.foldl max 0) ((congrArg₂ (· ++ ·)
    (List.filterMap_congr fun k hk => ?_) (?_ : _ = [])).trans (List.append_nil _))
  · rw [getElem?_snoc_lt (List.mem_range.mp (List.mem_filter.mp hk).1)]
  · cases e with
    | congestion t c => exact absurd rfl (noRecord t c)
    | _ => rfl

/-- The congestion history across an entry that is no segment and no congestion record. -/
theorem congestion_history_snoc {B E : Type} {row : conn.Conn B E}
    (inc : Inc Msg) (e : Entry Msg)
    (sameLoss : lossEpisode inc.agreed (entries inc.log ++ [e]) = lossEpisode inc.agreed (entries inc.log))
    (noSend : ∀ x m, e ≠ .sent x m) (noArrival : ∀ x m, e ≠ .received x m)
    (noRecord : ∀ t c, e ≠ .congestion t c)
    (history : rowCongestionHistory row inc) :
    rowCongestionHistory row (TcpLayerTopFrame.Inc.appendOwn inc [.entry e]) := by
  let extended := TcpLayerTopFrame.Inc.appendOwn inc [.entry e]
  have entriesEq : entries extended.log = entries inc.log ++ [e] :=
    TcpLayerTopFrame.appendOwn_entries inc _
  change rowCongestionHistory row extended
  unfold rowCongestionHistory rowPreviousLoss rowAvoidanceHistory at history ⊢
  obtain ⟨previous, avoids, repair⟩ := history
  have repair' : rowRepairHistory row extended :=
    TcpLayerTopInv.rowRepairHistory_append [e] repair entriesEq rfl
      (Nat.le_refl _) (Nat.le_refl _) (Or.inl rfl) (Nat.le_refl _) (Nat.le_refl _) id
      (fun j x m hj => by
        cases j with
        | zero => exact absurd (Option.some.inj hj) (noArrival x m)
        | succ => simp at hj)
      (fun j t' cv pc hj => by
        cases j with
        | zero => exact absurd (Option.some.inj hj) (noRecord t' cv)
        | succ => simp at hj)
  rw [entriesEq, show extended.agreed = inc.agreed from rfl]
  refine ⟨by rw [sameLoss]; exact previous, ?_, repair'⟩
  intro tr idx s0 n0 hidx hget hss y hy1 hy2 hocc hstay caSum
  dsimp only [tr] at hidx hget hss hstay
  have hilt : idx < (entries inc.log).length :=
    TcpLayerTopHandshakeUserTrace.lt_of_getElem?_snoc_ne hget (fun same => noSend _ _ same.symm)
  rw [List.getElem?_append_left hilt] at hget
  rw [List.take_append_of_le_length (Nat.le_of_lt hilt)] at hss
  have prior := avoids idx s0 n0 hilt hget hss y hy1 hy2 hocc (stay_of_prefix (List.prefix_append _ _) hstay)
  have hca_eq : caSum =
      (((List.range (entries inc.log).length).filter
          (fun k => idx < k ∧ k ≤ (entries inc.log).length - 1)).map
        fun k => match (entries inc.log)[k]?, congestionNow ((entries inc.log).take k) with
          | some (Entry.congestion _ c), some pc =>
            if cubicOn ((entries inc.log).take k) = false ∧ pc.ssthresh ≤ pc.cwnd ∧
               caGrowth inc.agreed ((entries inc.log).take k) = true
            then c.cwnd - pc.cwnd else 0
          | _, _ => 0).sum := by
    dsimp only [caSum, tr]
    rw [List.length_append, List.length_singleton, List.range_succ, List.filter_append,
        List.map_append, List.sum_append]
    have hcond_last : decide (idx < (entries inc.log).length ∧
        (entries inc.log).length ≤ (entries inc.log).length + 1 - 1) = true := by simp; omega
    have hget_last : (entries inc.log ++ [e])[(entries inc.log).length]? =
        some (e) := by simp
    simp only [List.filter_cons, hcond_last, ↓reduceIte, List.filter_nil, List.map_cons,
      List.map_nil, hget_last, List.sum_cons, List.sum_nil, Nat.add_zero]
    have hfeq : (List.range (entries inc.log).length).filter
          (fun k => decide (idx < k ∧ k ≤ (entries inc.log).length + 1 - 1)) =
        (List.range (entries inc.log).length).filter
          (fun k => decide (idx < k ∧ k ≤ (entries inc.log).length - 1)) := by
      apply List.filter_congr; intro k hk
      have hklt := List.mem_range.mp hk
      simp only [decide_eq_decide]; omega
    rw [hfeq]
    refine (congrArg₂ (· + ·) (congrArg List.sum (List.map_congr_left fun k hk => ?_))
      (?_ : _ = 0)).trans (Nat.add_zero _)
    rotate_left
    · cases e with
      | congestion t c => exact absurd rfl (noRecord t c)
      | _ => rfl
    have hklt := List.mem_range.mp (List.mem_filter.mp hk).1
    rw [List.getElem?_append_left hklt, List.take_append_of_le_length (Nat.le_of_lt hklt)]
    cases (entries inc.log)[k]? with
    | none => rfl
    | some ek => cases ek <;> rfl
  rw [hca_eq, show maxSmssInRange tr idx (tr.length - 1) = maxSmssInRange (entries inc.log) idx ((entries inc.log).length - 1) from
    maxSmssInRange_snoc _ _ noRecord idx hilt]
  exact prior

end TcpLayerTopFrame
