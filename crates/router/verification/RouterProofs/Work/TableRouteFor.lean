import FictionetRouterCounted.table_Table_route_for
import CoreProofs.Lemmas.CountedBound
import RouterProofs.Inv.Room
import RouterProofs.Effect.Table.RouteFor
import RouterProofs.Work.RoutesMerge

/-! # Unconditional counted work bound for `Table::route_for`

Proves that `Table::route_for` runs in at most `3450 + 32 * routes.length`
steps for any table state, with no sortedness or index invariant required. -/

open Aeneas Aeneas.Std Result Counted fictionet_router RouterAccept

set_option autoImplicit false

namespace RouterProofs.Work

/-- Base constant overhead of `Table::route_for` (covers up to 129 prefix
lengths and binary-search logarithmic terms). -/
abbrev routeForBaseCost : Nat := 3550

/-- Per-route linear coefficient of `Table::route_for`. -/
abbrev routeForRoundCost : Nat := 32

def countLen (routes : List (Usize × fictionet_net.iface.types.Route)) (len : U8) : Nat :=
  routes.countP (fun p => p.2.cidr.length == len)

def bandCount (routes : List (Usize × fictionet_net.iface.types.Route))
    (mask : U64) (base : Nat) : Nat :=
  routes.countP (fun p =>
    decide (base ≤ p.2.cidr.length.val ∧ p.2.cidr.length.val < base + 64) &&
      mask.bv.getLsbD (p.2.cidr.length.val - base))

/-- Popcount of a 64-bit prefix-length bitset. -/
def bitCount (mask : U64) : Nat :=
  (List.range 64).countP (fun i => mask.bv.getLsbD i)

/-- Bitset cardinality bound satisfied by every index built from `n` routes:
at most `n` distinct IPv4 lengths and at most `n` distinct IPv6 lengths are set. -/
def IndexBitsLe (n : Nat) (idx : order.RouteIndex) : Prop :=
  bitCount (idx.v4_lens &&& 8589934591#u64) ≤ n ∧
  bitCount idx.v6_lens_hi + bitCount idx.v6_lens_lo + (if idx.v6_len_128 then 1 else 0) ≤ n

theorem bitCount_le_64 (mask : U64) : bitCount mask ≤ 64 := by
  unfold bitCount
  exact Nat.le_trans (List.countP_le_length) (by simp)

theorem bitCount_v4_le_33 (mask : U64) :
    bitCount (mask &&& 8589934591#u64) ≤ 33 := by
  unfold bitCount
  have hsplit : List.range 64 = List.range 33 ++ (List.range 31).map (· + 33) := by
    decide
  rw [hsplit, List.countP_append]
  have h1 : (List.range 33).countP (fun i => (mask &&& 8589934591#u64).bv.getLsbD i) ≤ 33 :=
    Nat.le_trans List.countP_le_length (by simp)
  have h2 : ((List.range 31).map (· + 33)).countP
      (fun i => (mask &&& 8589934591#u64).bv.getLsbD i) = 0 := by
    rw [List.countP_eq_zero]
    intro x hx
    rw [List.mem_map] at hx
    obtain ⟨j, hj, rfl⟩ := hx
    rw [List.mem_range] at hj
    have hbit : (8589934591 : Nat).testBit (j + 33) = false := by
      have hpow : 2 ^ 33 ≤ 2 ^ (j + 33) := Nat.pow_le_pow_right (by decide) (by omega)
      exact Nat.testBit_lt_two_pow (by omega)
    change ((mask.val &&& 8589934591).testBit (j + 33)) ≠ true
    rw [Nat.testBit_and, hbit, Bool.and_false]
    decide
  rw [h2, Nat.add_zero]
  exact h1

private theorem bitCount_clear {lens lens1 : U64} {k : Nat} (hk : k < 64)
    (hset : lens.bv.getLsbD k = true)
    (hclr : ∀ n < 64, lens1.bv.getLsbD n = (lens.bv.getLsbD n && decide (n ≠ k))) :
    bitCount lens = bitCount lens1 + 1 := by
  unfold bitCount
  have hgen : ∀ l : List Nat, l.Nodup → (∀ x ∈ l, x < 64) →
      l.countP (fun i => lens.bv.getLsbD i) =
        l.countP (fun i => lens1.bv.getLsbD i) + (if k ∈ l then 1 else 0) := by
    intro l hnd hall
    induction l with
    | nil => simp
    | cons a t ih =>
      rw [List.nodup_cons] at hnd
      have ha : a < 64 := hall a (List.mem_cons_self ..)
      have ht := ih hnd.2 (fun x hx => hall x (List.mem_cons_of_mem a hx))
      rw [List.countP_cons, List.countP_cons, hclr a ha]
      by_cases hak : a = k
      · subst hak
        have hnot : a ∉ t := hnd.1
        simp [hset, hnot, ht]
      · have hmem : (k ∈ a :: t) ↔ (k ∈ t) := by simp [Ne.symm hak]
        simp [hak, hmem, ht]
        cases lens.bv.getLsbD a <;> (simp; try omega)
  have := hgen (List.range 64) (List.nodup_range) (fun x hx => List.mem_range.mp hx)
  simpa [List.mem_range, hk] using this

private theorem bandCount_clear (routes : List (Usize × fictionet_net.iface.types.Route))
    {lens lens1 : U64} {base len : U8} {k : Nat} (hk : k < 64)
    (hlen : len.val = base.val + k)
    (hset : lens.bv.getLsbD k = true)
    (hclr : ∀ n < 64, lens1.bv.getLsbD n = (lens.bv.getLsbD n && decide (n ≠ k))) :
    bandCount routes lens base.val = countLen routes len + bandCount routes lens1 base.val := by
  unfold bandCount countLen
  induction routes with
  | nil => simp
  | cons p t ih =>
    rw [List.countP_cons, List.countP_cons, List.countP_cons, ih]
    by_cases hin : base.val ≤ p.2.cidr.length.val ∧ p.2.cidr.length.val < base.val + 64
    · have hsub : p.2.cidr.length.val - base.val < 64 := by omega
      rw [hclr _ hsub]
      by_cases heq : p.2.cidr.length.val = base.val + k
      · have hpeq : (p.2.cidr.length == len) = true :=
          beq_iff_eq.mpr (UScalar.eq_of_val_eq (by omega))
        have hd : p.2.cidr.length.val - base.val = k := by omega
        simp [hin, hpeq, hd, hset]; omega
      · have hpne : (p.2.cidr.length == len) = false :=
          beq_eq_false_iff_ne.mpr (fun h => heq (by rw [h, hlen]))
        have hd : p.2.cidr.length.val - base.val ≠ k := by omega
        simp [hin, hpne, hd]; omega
    · have hpne : (p.2.cidr.length == len) = false :=
        beq_eq_false_iff_ne.mpr (fun h => hin (by rw [h, hlen]; omega))
      simp [hin, hpne]

theorem bandCount_le_length (routes : List (Usize × fictionet_net.iface.types.Route))
    (mask : U64) (base : Nat) : bandCount routes mask base ≤ routes.length :=
  List.countP_le_length

theorem v6_bandCount_sum_le (routes : List (Usize × fictionet_net.iface.types.Route))
    (hi lo : U64) :
    countLen routes 128#u8 + bandCount routes hi 64 + bandCount routes lo 0 ≤ routes.length := by
  unfold countLen bandCount
  induction routes with
  | nil => simp
  | cons p t ih =>
    rw [List.countP_cons, List.countP_cons, List.countP_cons, List.length_cons]
    have h128 : (128#u8 : U8).val = 128 := by decide
    have hstep : (if (p.2.cidr.length == 128#u8) = true then 1 else 0) +
        (if (decide (64 ≤ p.2.cidr.length.val ∧ p.2.cidr.length.val < 64 + 64) &&
          hi.bv.getLsbD (p.2.cidr.length.val - 64)) = true then 1 else 0) +
        (if (decide (0 ≤ p.2.cidr.length.val ∧ p.2.cidr.length.val < 0 + 64) &&
          lo.bv.getLsbD (p.2.cidr.length.val - 0)) = true then 1 else 0) ≤ 1 := by
      by_cases h1 : p.2.cidr.length.val = 128
      · have h2 : ¬ (64 ≤ p.2.cidr.length.val ∧ p.2.cidr.length.val < 64 + 64) := by omega
        have h3 : ¬ (0 ≤ p.2.cidr.length.val ∧ p.2.cidr.length.val < 0 + 64) := by omega
        simp only [h2, h3, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        split <;> omega
      · have hne : (p.2.cidr.length == 128#u8) = false :=
          beq_eq_false_iff_ne.mpr (fun h => h1 (by rw [h, h128]))
        by_cases h2 : 64 ≤ p.2.cidr.length.val ∧ p.2.cidr.length.val < 64 + 64
        · have h3 : ¬ (0 ≤ p.2.cidr.length.val ∧ p.2.cidr.length.val < 0 + 64) := by omega
          simp only [hne, h3, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
          split <;> omega
        · simp only [hne, h2, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
          split <;> omega
    omega

private theorem div2_val' {x y : Usize} (h : x / 2#usize = ok y) : y.val = x.val / 2 := by
  obtain ⟨z, hz, hzv⟩ := Library.ok_of_spec (Usize.div_spec (x := x) (y := 2#usize) (by decide))
  have heq : z = y := Library.ok_inj (hz.symm.trans h)
  have h2 : (2#usize : Usize).val = 2 := rfl
  subst heq; rw [hzv, h2]

private theorem v4_key_lt_cost_le : Counted.table.v4_key_lt.cost ≤ 3 := by cost_norm; omega
private theorem v6_key_lt_cost_le : Counted.table.v6_key_lt.cost ≤ 3 := by cost_norm; omega
private theorem v4_same_prefix_cost_le : Counted.table.v4_same_prefix.cost ≤ 2 := by cost_norm; omega
private theorem v6_same_prefix_cost_le : Counted.table.v6_same_prefix.cost ≤ 2 := by cost_norm; omega
private theorem leads_match_cost_le : Counted.table.Table.leads_match.cost ≤ 8 := by cost_norm; omega
private theorem cidr_length_cost_le : fictionet_core.Counted.addresses.Cidr.impl.length.cost ≤ 1 := by
  cost_norm; omega
private theorem mask4_cost_le : fictionet_layer_ip.Counted.mask4.cost ≤ 1 := by cost_norm; omega
private theorem mask6_cost_le : fictionet_layer_ip.Counted.mask6.cost ≤ 1 := by cost_norm; omega

private theorem lower_bound_v4_loop_bounded
    (routes : Slice (Usize × fictionet_net.iface.types.Route))
    (len : U8) (mask target : U32) (lo hi : Usize) :
    Bounded (Counted.table.Table.lower_bound_v4_loop routes len mask target lo hi)
      (4 * (Nat.log 2 (hi.val - lo.val) + 1)) := by
  generalize hk : hi.val - lo.val = k
  induction k using Nat.strong_induction_on generalizing lo hi with
  | _ k ih =>
    subst hk
    rw [Counted.table.Table.lower_bound_v4_loop]
    by_cases hlt : lo < hi
    · simp only [hlt, ↓reduceIte]
      have hltv : lo.val < hi.val := by scalar_tac
      have hltc := v4_key_lt_cost_le
      refine Bounded.bind_tick_sub ?_ (by omega)
      refine Bounded.bind_lift fun diff hdiff => ?_
      have hdiffv : diff.val = hi.val - lo.val := by have := Library.sub_val hdiff; omega
      refine Bounded.bind_lift fun half hhalf => ?_
      have hhalfv : half.val = diff.val / 2 := div2_val' hhalf
      refine Bounded.bind_lift fun mid hmid => ?_
      have hmidv : mid.val = lo.val + half.val := Library.add_val hmid
      refine Bounded.bind_lift fun pr _ => ?_
      rcases pr with ⟨_, r⟩
      dsimp only
      refine Bounded.bind_sub (Counted.table.v4_key_lt.bounded r.cidr len mask target)
        (fun b _ _ => ?_) (by omega)
      cases b with
      | true =>
        simp only [↓reduceIte]
        refine Bounded.bind_lift fun lo1 hlo1 => ?_
        have hlo1v : lo1.val = mid.val + 1 := Library.add_val hlo1
        by_cases h1 : hi.val - lo.val = 1
        · have hdone : ¬ (lo1 < hi) := by scalar_tac
          rw [Counted.table.Table.lower_bound_v4_loop]; simp only [hdone, ↓reduceIte]
          exact Bounded.pure_le _ _
        · have hge2 : 2 ≤ hi.val - lo.val := by omega
          have hlog : Nat.log 2 (hi.val - lo1.val) + 1 ≤ Nat.log 2 (hi.val - lo.val) := by
            have := Nat.log_mono_right (b := 2) (show hi.val - lo1.val ≤ (hi.val - lo.val) / 2 by omega)
            have := log2_half_lt hge2; omega
          exact (ih (hi.val - lo1.val) (by omega) lo1 hi rfl).mono (by omega)
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        by_cases h1 : hi.val - lo.val = 1
        · have hdone : ¬ (lo < mid) := by scalar_tac
          rw [Counted.table.Table.lower_bound_v4_loop]; simp only [hdone, ↓reduceIte]
          exact Bounded.pure_le _ _
        · have hge2 : 2 ≤ hi.val - lo.val := by omega
          have hlog : Nat.log 2 (mid.val - lo.val) + 1 ≤ Nat.log 2 (hi.val - lo.val) := by
            have := Nat.log_mono_right (b := 2) (show mid.val - lo.val ≤ (hi.val - lo.val) / 2 by omega)
            have := log2_half_lt hge2; omega
          exact (ih (mid.val - lo.val) (by omega) lo mid rfl).mono (by omega)
    · simp only [hlt, ↓reduceIte]; exact Bounded.pure_le _ _

private theorem lower_bound_v6_loop_bounded
    (routes : Slice (Usize × fictionet_net.iface.types.Route))
    (len : U8) (mask target : U128) (lo hi : Usize) :
    Bounded (Counted.table.Table.lower_bound_v6_loop routes len mask target lo hi)
      (4 * (Nat.log 2 (hi.val - lo.val) + 1)) := by
  generalize hk : hi.val - lo.val = k
  induction k using Nat.strong_induction_on generalizing lo hi with
  | _ k ih =>
    subst hk
    rw [Counted.table.Table.lower_bound_v6_loop]
    by_cases hlt : lo < hi
    · simp only [hlt, ↓reduceIte]
      have hltv : lo.val < hi.val := by scalar_tac
      have hltc := v6_key_lt_cost_le
      refine Bounded.bind_tick_sub ?_ (by omega)
      refine Bounded.bind_lift fun diff hdiff => ?_
      have hdiffv : diff.val = hi.val - lo.val := by have := Library.sub_val hdiff; omega
      refine Bounded.bind_lift fun half hhalf => ?_
      have hhalfv : half.val = diff.val / 2 := div2_val' hhalf
      refine Bounded.bind_lift fun mid hmid => ?_
      have hmidv : mid.val = lo.val + half.val := Library.add_val hmid
      refine Bounded.bind_lift fun pr _ => ?_
      rcases pr with ⟨_, r⟩
      dsimp only
      refine Bounded.bind_sub (Counted.table.v6_key_lt.bounded r.cidr len mask target)
        (fun b _ _ => ?_) (by omega)
      cases b with
      | true =>
        simp only [↓reduceIte]
        refine Bounded.bind_lift fun lo1 hlo1 => ?_
        have hlo1v : lo1.val = mid.val + 1 := Library.add_val hlo1
        by_cases h1 : hi.val - lo.val = 1
        · have hdone : ¬ (lo1 < hi) := by scalar_tac
          rw [Counted.table.Table.lower_bound_v6_loop]; simp only [hdone, ↓reduceIte]
          exact Bounded.pure_le _ _
        · have hge2 : 2 ≤ hi.val - lo.val := by omega
          have hlog : Nat.log 2 (hi.val - lo1.val) + 1 ≤ Nat.log 2 (hi.val - lo.val) := by
            have := Nat.log_mono_right (b := 2) (show hi.val - lo1.val ≤ (hi.val - lo.val) / 2 by omega)
            have := log2_half_lt hge2; omega
          exact (ih (hi.val - lo1.val) (by omega) lo1 hi rfl).mono (by omega)
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        by_cases h1 : hi.val - lo.val = 1
        · have hdone : ¬ (lo < mid) := by scalar_tac
          rw [Counted.table.Table.lower_bound_v6_loop]; simp only [hdone, ↓reduceIte]
          exact Bounded.pure_le _ _
        · have hge2 : 2 ≤ hi.val - lo.val := by omega
          have hlog : Nat.log 2 (mid.val - lo.val) + 1 ≤ Nat.log 2 (hi.val - lo.val) := by
            have := Nat.log_mono_right (b := 2) (show mid.val - lo.val ≤ (hi.val - lo.val) / 2 by omega)
            have := log2_half_lt hge2; omega
          exact (ih (mid.val - lo.val) (by omega) lo mid rfl).mono (by omega)
    · simp only [hlt, ↓reduceIte]; exact Bounded.pure_le _ _

private theorem countLen_drop_step {routes : Slice (Usize × fictionet_net.iface.types.Route)}
    {at_ : Usize} {p : Usize × fictionet_net.iface.types.Route} {len : U8}
    (hidx : Slice.index_usize routes at_ = ok p) (heq : p.2.cidr.length = len) :
    countLen (routes.val.drop at_.val) len = 1 + countLen (routes.val.drop (at_.val + 1)) len := by
  have hlt : at_.val < routes.val.length := by
    by_contra hge
    unfold Slice.index_usize at hidx
    simp [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hidx
  obtain ⟨p', hspec, hp'⟩ := Library.ok_of_spec (Slice.index_usize_spec routes at_ hlt)
  have hpeq : p' = p := Library.ok_inj (hspec.symm.trans hidx)
  rw [← hpeq] at heq
  rw [List.drop_eq_getElem_cons hlt]
  unfold countLen
  rw [List.countP_cons, ← hp', heq]
  simp; omega

private theorem find_v4_at_loop_bounded {Ports Routes D : Type}
    (portRoom : room.Room Ports (interface.Port D))
    (routeRoom : room.Room Routes (Usize × fictionet_net.iface.types.Route))
    (t : table.Table Ports Routes)
    (routes : Slice (Usize × fictionet_net.iface.types.Route))
    (end_ : Usize) (to_ : fictionet_core.addresses.Address)
    (len : U8) (mask target : U32) (at_ : Usize) :
    Bounded (Counted.table.Table.find_v4_at_loop portRoom routeRoom t routes end_ to_ len mask target at_)
      (4 + 12 * countLen (routes.val.drop at_.val) len) := by
  generalize hk : end_.val - at_.val = k
  induction k using Nat.strong_induction_on generalizing at_ with
  | _ k ih =>
    rw [Counted.table.Table.find_v4_at_loop]
    by_cases hlt : at_ < end_
    · simp only [hlt, ↓reduceIte]
      have hltv : at_.val < end_.val := by scalar_tac
      have hlc := cidr_length_cost_le
      have hsc := v4_same_prefix_cost_le
      have hmc := leads_match_cost_le
      refine Bounded.bind_tick_sub ?_ (by omega)
      refine Bounded.bind_lift fun p hidx => ?_
      rcases p with ⟨port, route⟩
      dsimp only
      refine Bounded.bind_sub (fictionet_core.Counted.addresses.Cidr.impl.length.bounded route.cidr)
        (fun i c1 hrun1 => ?_) (by omega)
      have hi_eq : i = route.cidr.length := by
        have hok := (fictionet_core.Counted.addresses.Cidr.impl.length.erase route.cidr i).mpr ⟨c1, hrun1⟩
        rw [CidrFacts.length_eq] at hok; exact (Library.ok_inj hok).symm
      by_cases hne : i != len
      · simp only [hne, ↓reduceIte]; exact Bounded.pure_le _ _
      · simp only [hne, Bool.false_eq_true, ↓reduceIte]
        have hlen_eq : route.cidr.length = len := by
          rw [← hi_eq]; exact UScalar.eq_of_val_eq (by simpa [bne] using hne)
        have hstep := countLen_drop_step hidx hlen_eq
        refine Bounded.bind_sub (Counted.table.v4_same_prefix.bounded route.cidr mask target)
          (fun sp _ _ => ?_) (by omega)
        cases sp with
        | false => simp only [Bool.false_eq_true, ↓reduceIte]; exact Bounded.pure_le _ _
        | true =>
          simp only [↓reduceIte]
          refine Bounded.bind_sub (Counted.table.Table.leads_match.bounded portRoom routeRoom t port route to_)
            (fun b1 _ _ => ?_) (by omega)
          cases b1 with
          | true => simp only [↓reduceIte]; exact Bounded.pure_le _ _
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            refine Bounded.bind_lift fun at1 hat1 => ?_
            have hat1v : at1.val = at_.val + 1 := Library.add_val hat1
            exact (ih (end_.val - at1.val) (by omega) at1 rfl).mono (by rw [hat1v]; omega)
    · simp only [hlt, ↓reduceIte]; exact Bounded.pure_le _ _

private theorem find_v6_at_loop_bounded {Ports Routes D : Type}
    (portRoom : room.Room Ports (interface.Port D))
    (routeRoom : room.Room Routes (Usize × fictionet_net.iface.types.Route))
    (t : table.Table Ports Routes)
    (routes : Slice (Usize × fictionet_net.iface.types.Route))
    (to_ : fictionet_core.addresses.Address)
    (len : U8) (mask target : U128) (at_ : Usize) :
    Bounded (Counted.table.Table.find_v6_at_loop portRoom routeRoom t routes to_ len mask target at_)
      (4 + 12 * countLen (routes.val.drop at_.val) len) := by
  generalize hk : routes.length - at_.val = k
  induction k using Nat.strong_induction_on generalizing at_ with
  | _ k ih =>
    rw [Counted.table.Table.find_v6_at_loop]
    by_cases hlt : at_ < Slice.len routes
    · simp only [hlt, ↓reduceIte]
      have hltv : at_.val < routes.length := by
        have : at_.val < (Slice.len routes).val := by scalar_tac
        rwa [Slice.len_val] at this
      have hlc := cidr_length_cost_le
      have hsc := v6_same_prefix_cost_le
      have hmc := leads_match_cost_le
      refine Bounded.bind_tick_sub ?_ (by omega)
      refine Bounded.bind_lift fun p hidx => ?_
      rcases p with ⟨port, route⟩
      dsimp only
      refine Bounded.bind_sub (fictionet_core.Counted.addresses.Cidr.impl.length.bounded route.cidr)
        (fun i c1 hrun1 => ?_) (by omega)
      have hi_eq : i = route.cidr.length := by
        have hok := (fictionet_core.Counted.addresses.Cidr.impl.length.erase route.cidr i).mpr ⟨c1, hrun1⟩
        rw [CidrFacts.length_eq] at hok; exact (Library.ok_inj hok).symm
      by_cases hne : i != len
      · simp only [hne, ↓reduceIte]; exact Bounded.pure_le _ _
      · simp only [hne, Bool.false_eq_true, ↓reduceIte]
        have hlen_eq : route.cidr.length = len := by
          rw [← hi_eq]; exact UScalar.eq_of_val_eq (by simpa [bne] using hne)
        have hstep := countLen_drop_step hidx hlen_eq
        refine Bounded.bind_sub (Counted.table.v6_same_prefix.bounded route.cidr mask target)
          (fun sp _ _ => ?_) (by omega)
        cases sp with
        | false => simp only [Bool.false_eq_true, ↓reduceIte]; exact Bounded.pure_le _ _
        | true =>
          simp only [↓reduceIte]
          refine Bounded.bind_sub (Counted.table.Table.leads_match.bounded portRoom routeRoom t port route to_)
            (fun b1 _ _ => ?_) (by omega)
          cases b1 with
          | true => simp only [↓reduceIte]; exact Bounded.pure_le _ _
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            refine Bounded.bind_lift fun at1 hat1 => ?_
            have hat1v : at1.val = at_.val + 1 := Library.add_val hat1
            exact (ih (routes.length - at1.val) (by omega) at1 rfl).mono (by rw [hat1v]; omega)
    · simp only [hlt, ↓reduceIte]; exact Bounded.pure_le _ _

private theorem countLen_drop_le (l : List (Usize × fictionet_net.iface.types.Route)) (k : Nat) (len : U8) :
    countLen (l.drop k) len ≤ countLen l len := by
  unfold countLen
  conv_rhs => rw [← List.take_append_drop k l, List.countP_append]
  omega

private theorem lower_bound_v4_bounded {Ports Routes D : Type}
    (portRoom : room.Room Ports (interface.Port D))
    (routeRoom : room.Room Routes (Usize × fictionet_net.iface.types.Route))
    (routes : Slice (Usize × fictionet_net.iface.types.Route))
    (end_ : Usize) (len : U8) (mask target : U32) :
    Bounded (Counted.table.Table.lower_bound_v4 portRoom routeRoom routes end_ len mask target)
      (1 + 4 * (Nat.log 2 (end_.val - (0#usize).val) + 1)) := by
  unfold Counted.table.Table.lower_bound_v4
  exact Bounded.bind_tick (lower_bound_v4_loop_bounded routes len mask target 0#usize end_)

private theorem lower_bound_v6_bounded {Ports Routes D : Type}
    (portRoom : room.Room Ports (interface.Port D))
    (routeRoom : room.Room Routes (Usize × fictionet_net.iface.types.Route))
    (routes : Slice (Usize × fictionet_net.iface.types.Route))
    (start : Usize) (len : U8) (mask target : U128) :
    Bounded (Counted.table.Table.lower_bound_v6 portRoom routeRoom routes start len mask target)
      (1 + 4 * (Nat.log 2 ((Slice.len routes).val - start.val) + 1)) := by
  unfold Counted.table.Table.lower_bound_v6
  exact Bounded.bind_tick
    (lower_bound_v6_loop_bounded routes len mask target start (Slice.len routes))

private theorem find_v4_at_bounded {Ports Routes D : Type}
    (portRoom : room.Room Ports (interface.Port D))
    (routeRoom : room.Room Routes (Usize × fictionet_net.iface.types.Route))
    (t : table.Table Ports Routes)
    (routes : Slice (Usize × fictionet_net.iface.types.Route))
    (end_ : Usize) (to_ : fictionet_core.addresses.Address)
    (addr : U32) (len : U8) (hend : end_.val ≤ routes.length) :
    Bounded (Counted.table.Table.find_v4_at portRoom routeRoom t routes end_ to_ addr len)
      (7 + 4 * (Nat.log 2 routes.length + 1) + 12 * countLen routes.val len) := by
  unfold Counted.table.Table.find_v4_at
  have hm := mask4_cost_le
  have hlog : 4 * (Nat.log 2 (end_.val - (0#usize).val) + 1) ≤ 4 * (Nat.log 2 routes.length + 1) :=
    Nat.mul_le_mul_left 4 (Nat.add_le_add_right (Nat.log_mono_right (by omega)) 1)
  refine Bounded.bind_tick_sub ?_ (by omega)
  refine Bounded.bind_sub (fictionet_layer_ip.Counted.mask4.bounded len) (fun mask _ _ => ?_) (by omega)
  refine Bounded.bind_lift fun target _ => ?_
  refine Bounded.bind_sub (lower_bound_v4_bounded portRoom routeRoom routes end_ len mask target)
    (fun at_ _ _ => ?_) (by omega)
  exact (find_v4_at_loop_bounded portRoom routeRoom t routes end_ to_ len mask target at_).mono (by
    have := countLen_drop_le routes.val at_.val len; omega)

theorem find_v6_at_bounded {Ports Routes D : Type}
    (portRoom : room.Room Ports (interface.Port D))
    (routeRoom : room.Room Routes (Usize × fictionet_net.iface.types.Route))
    (t : table.Table Ports Routes)
    (routes : Slice (Usize × fictionet_net.iface.types.Route))
    (start : Usize) (to_ : fictionet_core.addresses.Address)
    (addr : U128) (len : U8) :
    Bounded (Counted.table.Table.find_v6_at portRoom routeRoom t routes start to_ addr len)
      (7 + 4 * (Nat.log 2 routes.length + 1) + 12 * countLen routes.val len) := by
  unfold Counted.table.Table.find_v6_at
  have hm := mask6_cost_le
  have hlog : 4 * (Nat.log 2 ((Slice.len routes).val - start.val) + 1) ≤ 4 * (Nat.log 2 routes.length + 1) := by
    rw [Slice.len_val]
    exact Nat.mul_le_mul_left 4 (Nat.add_le_add_right (Nat.log_mono_right (by omega)) 1)
  refine Bounded.bind_tick_sub ?_ (by omega)
  refine Bounded.bind_sub (fictionet_layer_ip.Counted.mask6.bounded len) (fun mask _ _ => ?_) (by omega)
  refine Bounded.bind_lift fun target _ => ?_
  refine Bounded.bind_sub (lower_bound_v6_bounded portRoom routeRoom routes start len mask target)
    (fun at_ _ _ => ?_) (by omega)
  exact (find_v6_at_loop_bounded portRoom routeRoom t routes to_ len mask target at_).mono (by
    have := countLen_drop_le routes.val at_.val len; omega)

theorem route_for_v4_loop_bounded {Ports Routes D : Type}
    (portRoom : room.Room Ports (interface.Port D))
    (routeRoom : room.Room Routes (Usize × fictionet_net.iface.types.Route))
    (t : table.Table Ports Routes)
    (routes : Slice (Usize × fictionet_net.iface.types.Route))
    (to_ : fictionet_core.addresses.Address) (addr : U32) (end_ : Usize) (lens : U64)
    (hend : end_.val ≤ routes.length) :
    Bounded (Counted.table.Table.route_for_v4_loop portRoom routeRoom t.ports t.routes
        t.index.v4_end t.index.v4_lens t.index.v6_lens_lo t.index.v6_lens_hi t.index.v6_len_128
        t.now t.expiry t.has_net t.waiting t.limit t.identification routes to_ addr end_ lens)
      (bitCount lens * (8 + 4 * (Nat.log 2 routes.length + 1)) + 12 * bandCount routes.val lens 0) := by
  generalize hk : lens.val = k
  induction k using Nat.strong_induction_on generalizing lens with
  | _ k ih =>
    subst hk
    rw [Counted.table.Table.route_for_v4_loop]
    by_cases h0 : lens = 0#u64
    · simp only [h0, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      exact Bounded.pure_le _ _
    · have hne : (lens != 0#u64) = true := bne_iff_ne.mpr h0
      simp only [hne, ↓reduceIte]
      obtain ⟨i, bit, m, hi, hbit, hm, _, hbit64, hlt, hclr, _, hset⟩ :=
        Table.clear_top_bit_spec lens h0
      have hbc := bitCount_clear hbit64 hset hclr
      have h0u : (0#u8 : U8).val = 0 := by decide
      have hrc := bandCount_clear routes.val (base := 0#u8) (len := bit) hbit64
        (by rw [h0u, Nat.zero_add]) hset hclr
      rw [h0u] at hrc
      set perBit := 8 + 4 * (Nat.log 2 routes.length + 1)
      have hsplit : bitCount lens * perBit + 12 * bandCount routes.val lens 0 =
          perBit + 12 * countLen routes.val bit +
          (bitCount (lens &&& ~~~m) * perBit + 12 * bandCount routes.val (lens &&& ~~~m) 0) := by
        rw [hbc, hrc, Nat.add_mul, Nat.one_mul, Nat.mul_add]; omega
      refine Bounded.bind_tick_sub ?_ (by omega)
      refine Bounded.bind_lift fun zeros hzeros => ?_
      have hzeros_eq : zeros = core.num.U64.leading_zeros lens := by
        simp only [Std.lift] at hzeros; exact (Library.ok_inj hzeros).symm
      subst zeros
      refine Bounded.bind_lift fun i7 hi7 => ?_
      have hi7_eq : i7 = i := Library.ok_inj (hi7.symm.trans hi)
      subst i7
      refine Bounded.bind_lift fun len hlen => ?_
      have hlen_eq : len = bit := by
        simp only [Std.lift] at hlen; rw [hbit]; exact (Library.ok_inj hlen).symm
      subst len
      refine Bounded.bind_lift fun i8 hi8 => ?_
      have hi8_eq : i8 = m := Library.ok_inj (hi8.symm.trans hm)
      subst i8
      refine Bounded.bind_lift fun i9 hi9 => ?_
      have hi9_eq : i9 = ~~~m := by
        simp only [Std.lift] at hi9; exact (Library.ok_inj hi9).symm
      subst i9
      refine Bounded.bind_lift fun lens1 hlens1 => ?_
      have hlens1_eq : lens1 = lens &&& ~~~m := by
        simp only [Std.lift] at hlens1; exact (Library.ok_inj hlens1).symm
      subst lens1
      refine Bounded.bind_sub (find_v4_at_bounded portRoom routeRoom _ routes end_ to_ addr bit hend)
        (fun o _ _ => ?_) (by omega)
      cases o with
      | some _ => exact Bounded.pure_le _ _
      | none => exact (ih (lens &&& ~~~m).val (by omega) (lens &&& ~~~m) rfl).mono (by omega)

theorem route_for_v6_band_loop_bounded {Ports Routes D : Type}
    (portRoom : room.Room Ports (interface.Port D))
    (routeRoom : room.Room Routes (Usize × fictionet_net.iface.types.Route))
    (t : table.Table Ports Routes)
    (routes : Slice (Usize × fictionet_net.iface.types.Route))
    (start : Usize) (to_ : fictionet_core.addresses.Address)
    (addr : U128) (lens : U64) (base : U8) (_hbase : base.val ≤ 64) :
    Bounded (Counted.table.Table.route_for_v6_band_loop portRoom routeRoom t routes start to_ addr lens base)
      (bitCount lens * (8 + 4 * (Nat.log 2 routes.length + 1)) + 12 * bandCount routes.val lens base.val) := by
  generalize hk : lens.val = k
  induction k using Nat.strong_induction_on generalizing lens with
  | _ k ih =>
    subst hk
    rw [Counted.table.Table.route_for_v6_band_loop]
    by_cases h0 : lens = 0#u64
    · simp only [h0, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      exact Bounded.pure_le _ _
    · have hne : (lens != 0#u64) = true := bne_iff_ne.mpr h0
      simp only [hne, ↓reduceIte]
      obtain ⟨i, bit, m, hi, hbit, hm, _, hbit64, hlt, hclr, _, hset⟩ :=
        Table.clear_top_bit_spec lens h0
      have hbc := bitCount_clear hbit64 hset hclr
      set perBit := 8 + 4 * (Nat.log 2 routes.length + 1)
      refine Bounded.bind_tick_sub ?_ (by
        rw [hbc, Nat.add_mul, Nat.one_mul]; omega)
      refine Bounded.bind_lift fun zeros hzeros => ?_
      have hzeros_eq : zeros = core.num.U64.leading_zeros lens := by
        simp only [Std.lift] at hzeros; exact (Library.ok_inj hzeros).symm
      subst zeros
      refine Bounded.bind_lift fun i7 hi7 => ?_
      have hi7_eq : i7 = i := Library.ok_inj (hi7.symm.trans hi)
      subst i7
      refine Bounded.bind_lift fun bit' hbit' => ?_
      have hbit'_eq : bit' = bit := by
        simp only [Std.lift] at hbit'; rw [hbit]; exact (Library.ok_inj hbit').symm
      subst bit'
      refine Bounded.bind_lift fun i8 hi8 => ?_
      have hi8_eq : i8 = m := Library.ok_inj (hi8.symm.trans hm)
      subst i8
      refine Bounded.bind_lift fun i9 hi9 => ?_
      have hi9_eq : i9 = ~~~m := by
        simp only [Std.lift] at hi9; exact (Library.ok_inj hi9).symm
      subst i9
      refine Bounded.bind_lift fun lens1 hlens1 => ?_
      have hlens1_eq : lens1 = lens &&& ~~~m := by
        simp only [Std.lift] at hlens1; exact (Library.ok_inj hlens1).symm
      subst lens1
      refine Bounded.bind_lift fun len hlen => ?_
      have hlen_val : len.val = base.val + bit.val := Library.add_val hlen
      have hrc := bandCount_clear routes.val (base := base) (len := len) hbit64 hlen_val hset hclr
      have hsplit : bitCount lens * perBit + 12 * bandCount routes.val lens base.val =
          perBit + 12 * countLen routes.val len +
          (bitCount (lens &&& ~~~m) * perBit + 12 * bandCount routes.val (lens &&& ~~~m) base.val) := by
        rw [hbc, hrc, Nat.add_mul, Nat.one_mul, Nat.mul_add]; omega
      refine Bounded.bind_sub (find_v6_at_bounded portRoom routeRoom t routes start to_ addr len)
        (fun o _ _ => ?_) (by omega)
      cases o with
      | some _ => exact Bounded.pure_le _ _
      | none => exact (ih (lens &&& ~~~m).val (by omega) (lens &&& ~~~m) rfl).mono (by omega)

private theorem log_linear_bound (R : Nat) :
    516 * (Nat.log 2 R + 1) ≤ 2500 + 20 * R := by
  by_cases h0 : R = 0
  · subst h0; simp
  · by_cases hlt : R < 128
    · have hlog : Nat.log 2 R ≤ 6 := by
        have : Nat.log 2 R < 7 := (Nat.log_lt_iff_lt_pow (by decide) h0).mpr (by omega)
        omega
      by_cases h32 : R < 32
      · have hlog5 : Nat.log 2 R ≤ 4 := by
          have : Nat.log 2 R < 5 := (Nat.log_lt_iff_lt_pow (by decide) h0).mpr (by omega)
          omega
        by_cases h16 : R < 16
        · have hlog4 : Nat.log 2 R ≤ 3 := by
            have : Nat.log 2 R < 4 := (Nat.log_lt_iff_lt_pow (by decide) h0).mpr (by omega)
            omega
          omega
        · omega
      · by_cases h64 : R < 64
        · have hlog6 : Nat.log 2 R ≤ 5 := by
            have : Nat.log 2 R < 6 := (Nat.log_lt_iff_lt_pow (by decide) h0).mpr (by omega)
            omega
          omega
        · omega
    · set k := Nat.log 2 R
      have hpow : 2 ^ k ≤ R := Nat.pow_log_le_self 2 h0
      have hk7 : 7 ≤ k := by
        have := Nat.log_mono_right (b := 2) (show 128 ≤ R by omega)
        exact Nat.le_trans (by decide : 7 ≤ Nat.log 2 128) this
      have hexp : ∀ n, 7 ≤ n → 516 * (n + 1) ≤ 2500 + 20 * 2 ^ n := by
        intro n hn
        induction n with
        | zero => omega
        | succ m ihm =>
          by_cases hm : 7 ≤ m
          · have hih := ihm hm
            have h2m : 128 ≤ 2 ^ m := by
              calc 128 = 2 ^ 7 := by decide
                _ ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) hm
            rw [Nat.pow_succ]; omega
          · have hmeq : m = 6 := by omega
            subst hmeq; decide
      have h1 := hexp k hk7
      omega

/-- `Table::route_for` takes at most `routeForBaseCost + (routesIn t.routes).length * routeForRoundCost`
steps, unconditionally for every table state. -/
theorem table_route_for_bounded {Ports Routes D : Type}
    (portRoom : room.Room Ports (interface.Port D))
    {routeRoom : room.Room Routes (Usize × fictionet_net.iface.types.Route)}
    {routesIn : Routes → List (Usize × fictionet_net.iface.types.Route)}
    (hRoutes : Keeps routeRoom routesIn)
    (t : table.Table Ports Routes) (to_ : fictionet_core.addresses.Address) :
    Bounded (Counted.table.Table.route_for portRoom routeRoom t to_)
      (routeForBaseCost + (routesIn t.routes).length * routeForRoundCost) := by
  obtain ⟨routes, hall, _, hlen, _⟩ := Room.all_spec hRoutes t.routes
  have hlog_bd := log_linear_bound routes.length
  unfold Counted.table.Table.route_for
  refine Bounded.bind_tick_sub ?_ (by unfold routeForBaseCost; omega)
  refine Bounded.storage_known_sub hall ?_ (by unfold routeForBaseCost; omega)
  cases to_ with
  | V4 bytes =>
    refine Bounded.bind_lift fun addr _ => ?_
    unfold Counted.table.Table.route_for_v4
    refine Bounded.bind_tick_sub ?_ (by unfold routeForBaseCost; omega)
    have hend_bd : Bounded (if t.index.v4_end ≤ Slice.len routes then _root_.Counted.C.pure t.index.v4_end
        else _root_.Counted.C.pure (Slice.len routes)) 0 := by
      by_cases h : t.index.v4_end ≤ Slice.len routes <;> simp only [h, ↓reduceIte] <;> exact Bounded.pure_le _ _
    refine Bounded.bind_sub hend_bd (fun end_ c1 hrun1 => ?_) (by unfold routeForBaseCost; omega)
    have hend : end_.val ≤ routes.length := by
      by_cases h : t.index.v4_end ≤ Slice.len routes
      · simp only [h, ↓reduceIte] at hrun1
        obtain ⟨rfl, _⟩ := Common.run_pure_inv hrun1
        have : t.index.v4_end.val ≤ (Slice.len routes).val := by scalar_tac
        rwa [Slice.len_val] at this
      · simp only [h, ↓reduceIte] at hrun1
        obtain ⟨rfl, _⟩ := Common.run_pure_inv hrun1
        rw [Slice.len_val]
    refine Bounded.bind_lift fun lens hlens => ?_
    have hlens_eq : lens = t.index.v4_lens &&& 8589934591#u64 := by
      simp only [Std.lift] at hlens; exact (Library.ok_inj hlens).symm
    subst hlens_eq
    have hbc := bitCount_v4_le_33 t.index.v4_lens
    have hrc := bandCount_le_length routes.val (t.index.v4_lens &&& 8589934591#u64) 0
    have hmul : bitCount (t.index.v4_lens &&& 8589934591#u64) * (8 + 4 * (Nat.log 2 routes.length + 1)) ≤
        33 * (8 + 4 * (Nat.log 2 routes.length + 1)) :=
      Nat.mul_le_mul_right _ hbc
    exact (route_for_v4_loop_bounded portRoom routeRoom t routes (.V4 bytes) addr end_
      (t.index.v4_lens &&& 8589934591#u64) hend).mono (by
        unfold routeForBaseCost routeForRoundCost
        have hrl : routes.val.length = routes.length := rfl
        omega)
  | V6 bytes =>
    refine Bounded.bind_lift fun addr _ => ?_
    unfold Counted.table.Table.route_for_v6
    refine Bounded.bind_tick_sub ?_ (by unfold routeForBaseCost; omega)
    have hst_bd : Bounded (if t.index.v4_end ≤ Slice.len routes then _root_.Counted.C.pure t.index.v4_end
        else _root_.Counted.C.pure (Slice.len routes)) 0 := by
      by_cases h : t.index.v4_end ≤ Slice.len routes <;> simp only [h, ↓reduceIte] <;> exact Bounded.pure_le _ _
    refine Bounded.bind_sub hst_bd (fun start _ _ => ?_) (by unfold routeForBaseCost; omega)
    have hbc_hi := bitCount_le_64 t.index.v6_lens_hi
    have hbc_lo := bitCount_le_64 t.index.v6_lens_lo
    have hsum_rc := v6_bandCount_sum_le routes.val t.index.v6_lens_hi t.index.v6_lens_lo
    have hrl : routes.val.length = routes.length := rfl
    have hmul_hi : bitCount t.index.v6_lens_hi * (8 + 4 * (Nat.log 2 routes.length + 1)) ≤
        64 * (8 + 4 * (Nat.log 2 routes.length + 1)) := Nat.mul_le_mul_right _ hbc_hi
    have hmul_lo : bitCount t.index.v6_lens_lo * (8 + 4 * (Nat.log 2 routes.length + 1)) ≤
        64 * (8 + 4 * (Nat.log 2 routes.length + 1)) := Nat.mul_le_mul_right _ hbc_lo
    have h64 : (64#u8 : U8).val = 64 := by decide
    have h0 : (0#u8 : U8).val = 0 := by decide
    have hband_hi : Bounded (Counted.table.Table.route_for_v6_band portRoom routeRoom t routes start
        (.V6 bytes) addr t.index.v6_lens_hi 64#u8)
        (1 + bitCount t.index.v6_lens_hi * (8 + 4 * (Nat.log 2 routes.length + 1)) +
          12 * bandCount routes.val t.index.v6_lens_hi 64) := by
      unfold Counted.table.Table.route_for_v6_band
      refine Bounded.bind_tick_sub ?_ (by omega)
      exact (route_for_v6_band_loop_bounded portRoom routeRoom t routes start (.V6 bytes) addr
        t.index.v6_lens_hi 64#u8 (by omega)).mono (by rw [h64]; omega)
    have hband_lo : Bounded (Counted.table.Table.route_for_v6_band portRoom routeRoom t routes start
        (.V6 bytes) addr t.index.v6_lens_lo 0#u8)
        (1 + bitCount t.index.v6_lens_lo * (8 + 4 * (Nat.log 2 routes.length + 1)) +
          12 * bandCount routes.val t.index.v6_lens_lo 0) := by
      unfold Counted.table.Table.route_for_v6_band
      refine Bounded.bind_tick_sub ?_ (by omega)
      exact (route_for_v6_band_loop_bounded portRoom routeRoom t routes start (.V6 bytes) addr
        t.index.v6_lens_lo 0#u8 (by omega)).mono (by rw [h0]; omega)
    cases t.index.v6_len_128 with
    | true =>
      simp only [↓reduceIte]
      refine Bounded.bind_sub (find_v6_at_bounded portRoom routeRoom t routes start (.V6 bytes) addr 128#u8)
        (fun o _ _ => ?_) (by unfold routeForBaseCost routeForRoundCost; omega)
      cases o with
      | some _ => exact Bounded.pure_le _ _
      | none =>
        refine Bounded.bind_sub hband_hi (fun o1 _ _ => ?_)
          (by unfold routeForBaseCost routeForRoundCost; omega)
        cases o1 with
        | some _ => exact Bounded.pure_le _ _
        | none => exact hband_lo.mono (by unfold routeForBaseCost routeForRoundCost; omega)
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      refine Bounded.bind_sub hband_hi (fun o _ _ => ?_)
        (by unfold routeForBaseCost routeForRoundCost; omega)
      cases o with
      | some _ => exact Bounded.pure_le _ _
      | none => exact hband_lo.mono (by unfold routeForBaseCost routeForRoundCost; omega)

end RouterProofs.Work
