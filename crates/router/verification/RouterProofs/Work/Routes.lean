import FictionetRouterCounted.order_prepare_loop
import FictionetRouterCounted.table_Table_prepare_routes
import CoreProofs.Lemmas.CountedBound
import RouterProofs.Inv.Room
import RouterProofs.Work.RoutesMerge

/-! # Counted work bounds for route sorting and indexing

Proves `O(R log² R)` counted step bounds for `routes::merge_pass`,
`routes::build_index`, `routes::prepare`, and `Table::prepare_routes`. -/

open Aeneas Aeneas.Std Result Counted fictionet_router RouterAccept

set_option autoImplicit false

namespace RouterProofs.Work

theorem routes_merge_pass_loop_bounded
    (routes : Slice (Usize × fictionet_net.iface.types.Route)) (width len lo : Usize)
    (hw : 0 < width.val) :
    Bounded (Counted.order.merge_pass_loop routes width len lo)
      (2 * (len.val - lo.val) * (Nat.log 2 width.val + 1) + 16 * (len.val - lo.val) +
        14 * min (len.val - lo.val) width.val) := by
  generalize hk : len.val - lo.val = k
  induction k using Nat.strong_induction_on generalizing routes lo with
  | _ k ih =>
    subst hk
    rw [Counted.order.merge_pass_loop]
    by_cases hlt : lo < len
    · simp only [hlt, ↓reduceIte]
      have hltv : lo.val < len.val := by scalar_tac
      refine Bounded.bind_tick_sub ?_ (by omega)
      refine Bounded.bind_lift fun rem1 hrem1 => ?_
      have hrem1v : rem1.val = len.val - lo.val := by have := Library.sub_val hrem1; omega
      have hend_bd : ∀ (rem at_ : Usize),
          Bounded (if rem > width then _root_.Counted.lift (at_ + width) else _root_.Counted.C.pure len) 0 :=
        fun rem _ => by split_ifs; exacts [Bounded.lift _, Bounded.pure_le _ _]
      have hend : ∀ {rem at_ e : Usize} {c : Nat}, rem.val = len.val - at_.val → at_.val ≤ len.val →
          (if rem > width then _root_.Counted.lift (at_ + width) else _root_.Counted.C.pure len).run = ok (e, c) →
          e.val = at_.val + min (len.val - at_.val) width.val := by
        intro rem at_ e c hrem hat hrun
        split_ifs at hrun with h1
        · have h1v : width.val < rem.val := by scalar_tac
          have := Library.add_val (Common.run_lift_inv hrun).1
          omega
        · have h1v : rem.val ≤ width.val := by scalar_tac
          obtain ⟨rfl, _⟩ := Common.run_pure_inv hrun
          omega
      refine Bounded.bind_sub (hend_bd rem1 lo) (fun mid _ hrun1 => ?_) (Nat.zero_le _)
      have hmid := hend hrem1v (by omega) hrun1
      refine Bounded.bind_lift fun rem2 hrem2 => ?_
      have hrem2v : rem2.val = len.val - mid.val := by have := Library.sub_val hrem2; omega
      refine Bounded.bind_sub (hend_bd rem2 mid) (fun hi _ hrun2 => ?_) (Nat.zero_le _)
      have hhi := hend hrem2v (by omega) hrun2
      have hsplit : 2 * (hi.val - lo.val) * (Nat.log 2 width.val + 1) +
          2 * (len.val - hi.val) * (Nat.log 2 width.val + 1) =
            2 * (len.val - lo.val) * (Nat.log 2 width.val + 1) := by
        rw [← Nat.add_mul, ← Nat.mul_add]; congr 2; omega
      by_cases hmh : mid < hi
      · simp only [hmh, ↓reduceIte]
        have hmhv : mid.val < hi.val := by scalar_tac
        have hmerge : 2 * (hi.val - lo.val) * (Nat.log 2 (mid.val - lo.val) + 1) ≤
            2 * (hi.val - lo.val) * (Nat.log 2 width.val + 1) :=
          Nat.mul_le_mul_left _ (Nat.succ_le_succ (Nat.log_mono_right (by omega)))
        refine Bounded.bind_sub (routes_merge_bounded routes lo mid hi) (fun routes1 _ _ => ?_) (by omega)
        exact (ih (len.val - hi.val) (by omega) routes1 hi rfl).mono (by omega)
      · simp only [hmh, ↓reduceIte]
        have hmhv : hi.val ≤ mid.val := by scalar_tac
        exact (ih (len.val - hi.val) (by omega) routes hi rfl).mono (by omega)
    · simp only [hlt, ↓reduceIte]
      exact Bounded.pure_le _ _

/-- `routes::merge_pass` over runs of `width` takes at most
`1 + 2 * len * (Nat.log 2 width + 1) + 16 * len + 14 * width` steps. -/
theorem routes_merge_pass_bounded
    (routes : Slice (Usize × fictionet_net.iface.types.Route)) (width : Usize)
    (hw : 0 < width.val) :
    Bounded (Counted.order.merge_pass routes width)
      (1 + 2 * routes.length * (Nat.log 2 width.val + 1) + 16 * routes.length + 14 * width.val) := by
  unfold Counted.order.merge_pass
  have h0 : (0#usize).val = 0 := by decide
  refine Bounded.bind_tick_sub ?_ (by omega)
  exact (routes_merge_pass_loop_bounded routes width (Slice.len routes) 0#usize hw).mono (by
    rw [Slice.len_val, h0, Nat.sub_zero]; omega)

private theorem swap_length_eq {α : Type _} {s s' : Slice α} {a b : Usize}
    (h : core.slice.Slice.swap s a b = ok s') : s'.length = s.length := by
  unfold core.slice.Slice.swap at h
  obtain ⟨av, _, h⟩ := Library.bind_ok_inv h
  obtain ⟨bv, _, h⟩ := Library.bind_ok_inv h
  obtain ⟨one, hone, h⟩ := Library.bind_ok_inv h
  have hupd : ∀ {x y : Slice α} {i : Usize} {v : α}, Slice.update x i v = ok y → y.length = x.length := by
    intro x y i v hu
    unfold Slice.update at hu
    split at hu <;> simp at hu
    cases hu; simp
  exact (hupd h).trans (hupd hone)

private theorem reverse_loop_length_ok :
    ∀ (routes : Slice (Usize × fictionet_net.iface.types.Route)) (lo hi : Usize),
      OkThen (fictionet_router.order.reverse_loop routes lo hi)
        (fun r' => r'.length = routes.length) := by
  apply fictionet_router.order.reverse_loop.fixpoint_induct
    (motive := fun f => ∀ routes lo hi, OkThen (f routes lo hi) (fun r' => r'.length = routes.length))
  · (iterate 2 count_curry_admissible); repeat' (apply Lean.Order.admissible_pi; intro)
    apply okThen_func_admissible
  · intro recF recIh routes lo hi
    rw [Counted.okThen_iff]
    intro r' hr'
    dsimp only at hr'
    by_cases h1 : lo < hi
    · simp only [h1, ↓reduceIte] at hr'
      obtain ⟨hi1, _, hr'⟩ := Library.bind_ok_inv hr'
      by_cases h2 : lo < hi1
      · simp only [h2, ↓reduceIte] at hr'
        obtain ⟨routes1, hswap, hr'⟩ := Library.bind_ok_inv hr'
        obtain ⟨lo1, _, hr'⟩ := Library.bind_ok_inv hr'
        exact ((Counted.okThen_iff _ _).mp (recIh routes1 lo1 hi1) r' hr').trans (swap_length_eq hswap)
      · simp only [h2, ↓reduceIte] at hr'
        exact (Counted.okThen_iff _ _).mp (recIh routes lo hi1) r' hr'
    · simp only [h1, ↓reduceIte, ok.injEq] at hr'
      subst hr'; rfl

private theorem reverse_loop_length_eq
    (routes : Slice (Usize × fictionet_net.iface.types.Route)) (lo hi : Usize)
    {routes' : Slice (Usize × fictionet_net.iface.types.Route)}
    (h : fictionet_router.order.reverse_loop routes lo hi = ok routes') :
    routes'.length = routes.length :=
  (Counted.okThen_iff _ _).mp (reverse_loop_length_ok routes lo hi) routes' h

private theorem rotate_length_eq
    (routes : Slice (Usize × fictionet_net.iface.types.Route)) (lo mid hi : Usize)
    {routes' : Slice (Usize × fictionet_net.iface.types.Route)}
    (h : fictionet_router.order.rotate routes lo mid hi = ok routes') :
    routes'.length = routes.length := by
  unfold fictionet_router.order.rotate at h
  by_cases h1 : lo < mid
  · simp only [h1, ↓reduceIte] at h
    by_cases h2 : mid < hi
    · simp only [h2, ↓reduceIte, fictionet_router.order.reverse] at h
      obtain ⟨r1, hr1, h⟩ := Library.bind_ok_inv h
      obtain ⟨r2, hr2, h⟩ := Library.bind_ok_inv h
      exact (reverse_loop_length_eq r2 lo hi h).trans
        ((reverse_loop_length_eq r1 mid hi hr2).trans (reverse_loop_length_eq routes lo mid hr1))
    · simp only [h2, ↓reduceIte, ok.injEq] at h; subst h; rfl
  · simp only [h1, ↓reduceIte, ok.injEq] at h; subst h; rfl

private theorem merge_loop_length_ok :
    ∀ (routes : Slice (Usize × fictionet_net.iface.types.Route))
      (stack : Array (Usize × Usize × Usize) 64#usize) (sp l m h : Usize),
      OkThen (fictionet_router.order.merge_loop routes stack sp l m h)
        (fun r' => r'.length = routes.length) := by
  apply fictionet_router.order.merge_loop.fixpoint_induct
    (motive := fun f => ∀ routes stack sp l m h,
      OkThen (f routes stack sp l m h) (fun r' => r'.length = routes.length))
  · (iterate 5 count_curry_admissible); repeat' (apply Lean.Order.admissible_pi; intro)
    apply okThen_func_admissible
  · intro recF recIh routes stack sp l m h
    rw [Counted.okThen_iff]
    intro r' hr'
    dsimp only at hr'
    by_cases hlm : l < m
    · simp only [hlm, ↓reduceIte] at hr'
      by_cases hmh : m < h
      · simp only [hmh, ↓reduceIte] at hr'
        obtain ⟨_, _, hr'⟩ := Library.bind_ok_inv hr'
        obtain ⟨_, _, hr'⟩ := Library.bind_ok_inv hr'
        obtain ⟨m1, _, hr'⟩ := Library.bind_ok_inv hr'
        obtain ⟨_, _, hr'⟩ := Library.bind_ok_inv hr'
        obtain ⟨m2, _, hr'⟩ := Library.bind_ok_inv hr'
        obtain ⟨routes1, hrot, hr'⟩ := Library.bind_ok_inv hr'
        obtain ⟨_, _, hr'⟩ := Library.bind_ok_inv hr'
        obtain ⟨p, _, hr'⟩ := Library.bind_ok_inv hr'
        obtain ⟨rl, _, hr'⟩ := Library.bind_ok_inv hr'
        have hrot_len := rotate_length_eq routes m1 m m2 hrot
        split_ifs at hr'
        · obtain ⟨a, _, hr'⟩ := Library.bind_ok_inv hr'
          obtain ⟨sp1, _, hr'⟩ := Library.bind_ok_inv hr'
          exact ((Counted.okThen_iff _ _).mp (recIh routes1 a sp1 l m1 p) r' hr').trans hrot_len
        all_goals exact ((Counted.okThen_iff _ _).mp (recIh routes1 stack sp l m1 p) r' hr').trans hrot_len
      · simp only [hmh, ↓reduceIte] at hr'
        by_cases hsp0 : sp > 0#usize
        · simp only [hsp0, ↓reduceIte] at hr'
          obtain ⟨sp1, _, hr'⟩ := Library.bind_ok_inv hr'
          obtain ⟨⟨l1, m1, h1⟩, _, hr'⟩ := Library.bind_ok_inv hr'
          exact (Counted.okThen_iff _ _).mp (recIh routes stack sp1 l1 m1 h1) r' hr'
        · simp only [hsp0, ↓reduceIte, ok.injEq] at hr'; subst hr'; rfl
    · simp only [hlm, ↓reduceIte] at hr'
      by_cases hsp0 : sp > 0#usize
      · simp only [hsp0, ↓reduceIte] at hr'
        obtain ⟨sp1, _, hr'⟩ := Library.bind_ok_inv hr'
        obtain ⟨⟨l1, m1, h1⟩, _, hr'⟩ := Library.bind_ok_inv hr'
        exact (Counted.okThen_iff _ _).mp (recIh routes stack sp1 l1 m1 h1) r' hr'
      · simp only [hsp0, ↓reduceIte, ok.injEq] at hr'; subst hr'; rfl

private theorem merge_loop_length_eq
    (routes : Slice (Usize × fictionet_net.iface.types.Route))
    (stack : Array (Usize × Usize × Usize) 64#usize) (sp l m h : Usize)
    {routes' : Slice (Usize × fictionet_net.iface.types.Route)}
    (hr : fictionet_router.order.merge_loop routes stack sp l m h = ok routes') :
    routes'.length = routes.length :=
  (Counted.okThen_iff _ _).mp (merge_loop_length_ok routes stack sp l m h) routes' hr

private theorem merge_pass_loop_length_ok (width len : Usize) :
    ∀ (routes : Slice (Usize × fictionet_net.iface.types.Route)) (lo : Usize),
      OkThen (fictionet_router.order.merge_pass_loop routes width len lo)
        (fun r' => r'.length = routes.length) := by
  apply fictionet_router.order.merge_pass_loop.fixpoint_induct width len
    (motive := fun f => ∀ routes lo, OkThen (f routes lo) (fun r' => r'.length = routes.length))
  · (iterate 1 count_curry_admissible); repeat' (apply Lean.Order.admissible_pi; intro)
    apply okThen_func_admissible
  · intro recF recIh routes lo
    rw [Counted.okThen_iff]
    intro r' hr'
    dsimp only at hr'
    by_cases hlt : lo < len
    · simp only [hlt, ↓reduceIte] at hr'
      obtain ⟨_, _, hr'⟩ := Library.bind_ok_inv hr'
      obtain ⟨mid, _, hr'⟩ := Library.bind_ok_inv hr'
      obtain ⟨_, _, hr'⟩ := Library.bind_ok_inv hr'
      obtain ⟨hi, _, hr'⟩ := Library.bind_ok_inv hr'
      by_cases hmh : mid < hi
      · simp only [hmh, ↓reduceIte] at hr'
        obtain ⟨routes1, hmerge, hr'⟩ := Library.bind_ok_inv hr'
        unfold fictionet_router.order.merge at hmerge
        exact ((Counted.okThen_iff _ _).mp (recIh routes1 hi) r' hr').trans
          (merge_loop_length_eq routes _ 0#usize lo mid hi hmerge)
      · simp only [hmh, ↓reduceIte] at hr'
        exact (Counted.okThen_iff _ _).mp (recIh routes hi) r' hr'
    · simp only [hlt, ↓reduceIte, ok.injEq] at hr'; subst hr'; rfl

private theorem merge_pass_loop_length_eq
    (routes : Slice (Usize × fictionet_net.iface.types.Route)) (width len lo : Usize)
    {routes' : Slice (Usize × fictionet_net.iface.types.Route)}
    (hr : fictionet_router.order.merge_pass_loop routes width len lo = ok routes') :
    routes'.length = routes.length :=
  (Counted.okThen_iff _ _).mp (merge_pass_loop_length_ok width len routes lo) routes' hr

private theorem prepare_loop_length_ok (len : Usize) :
    ∀ (routes : Slice (Usize × fictionet_net.iface.types.Route)) (width : Usize),
      OkThen (fictionet_router.order.prepare_loop routes len width)
        (fun r' => r'.length = routes.length) := by
  apply fictionet_router.order.prepare_loop.fixpoint_induct len
    (motive := fun f => ∀ routes width, OkThen (f routes width) (fun r' => r'.length = routes.length))
  · (iterate 1 count_curry_admissible); repeat' (apply Lean.Order.admissible_pi; intro)
    apply okThen_func_admissible
  · intro recF recIh routes width
    rw [Counted.okThen_iff]
    intro r' hr'
    dsimp only at hr'
    by_cases hlt : width < len
    · simp only [hlt, ↓reduceIte] at hr'
      obtain ⟨routes1, hpass, hr'⟩ := Library.bind_ok_inv hr'
      unfold fictionet_router.order.merge_pass at hpass
      have hlen1 : routes1.length = routes.length := merge_pass_loop_length_eq routes width _ 0#usize hpass
      obtain ⟨rem, _, hr'⟩ := Library.bind_ok_inv hr'
      by_cases hgt : width > rem
      · simp only [hgt, ↓reduceIte, ok.injEq] at hr'; subst hr'; exact hlen1
      · simp only [hgt, ↓reduceIte] at hr'
        obtain ⟨width1, _, hr'⟩ := Library.bind_ok_inv hr'
        exact ((Counted.okThen_iff _ _).mp (recIh routes1 width1) r' hr').trans hlen1
    · simp only [hlt, ↓reduceIte, ok.injEq] at hr'; subst hr'; rfl

private theorem prepare_loop_length_eq
    (routes : Slice (Usize × fictionet_net.iface.types.Route)) (len width : Usize)
    {routes' : Slice (Usize × fictionet_net.iface.types.Route)}
    (hr : fictionet_router.order.prepare_loop routes len width = ok routes') :
    routes'.length = routes.length :=
  (Counted.okThen_iff _ _).mp (prepare_loop_length_ok len routes width) routes' hr

/-- What the passes over runs of `2 ^ 0` to `2 ^ (k - 1)` routes take, but for the steps that grow with the run. -/
private def passesCost (len k : Nat) : Nat := k * (2 + 16 * len) + len * (k * (k + 1))

private theorem passesCost_succ (len k : Nat) :
    passesCost len (k + 1) = passesCost len k + (2 + 2 * len * (k + 1) + 16 * len) := by
  unfold passesCost; ring

private theorem passesCost_mono (len : Nat) {j k : Nat} (h : j ≤ k) : passesCost len j ≤ passesCost len k :=
  Nat.add_le_add (Nat.mul_le_mul_right _ h) (Nat.mul_le_mul_left _ (Nat.mul_le_mul h (Nat.succ_le_succ h)))

/-- `routes::prepare_loop` from runs of `width` takes at most what the passes up to half the length take, less those
already done. -/
theorem routes_prepare_loop_bounded
    (routes : Slice (Usize × fictionet_net.iface.types.Route)) (len width : Usize) {bound : Nat}
    (hw : 0 < width.val) (hlen : routes.length = len.val)
    (enough : passesCost len.val (Nat.log 2 len.val + 1) + 28 * len.val ≤
      bound + 14 * width.val + passesCost len.val (Nat.log 2 width.val)) :
    Bounded (Counted.order.prepare_loop routes len width) bound := by
  generalize hk : len.val - width.val = k
  induction k using Nat.strong_induction_on generalizing routes width bound with
  | _ k ih =>
    rw [Counted.order.prepare_loop]
    by_cases hlt : width < len
    · simp only [hlt, ↓reduceIte]
      have hltv : width.val < len.val := by scalar_tac
      have hpass := passesCost_succ len.val (Nat.log 2 width.val)
      have hleft := passesCost_mono len.val (Nat.add_le_add_right (Nat.log_mono_right (b := 2) hltv.le) 1)
      refine Bounded.bind_tick_sub ?_ (by omega)
      refine Bounded.bind_sub (routes_merge_pass_bounded routes width hw)
        (fun routes1 c1 hrun1 => ?_) (by rw [hlen]; omega)
      have hlen1 : routes1.length = len.val := by
        have hok := (Counted.order.merge_pass.erase routes width routes1).mpr ⟨c1, hrun1⟩
        unfold fictionet_router.order.merge_pass at hok
        exact (merge_pass_loop_length_eq routes width (Slice.len routes) 0#usize hok).trans hlen
      refine Bounded.bind_lift fun rem hrem => ?_
      have hremv : rem.val = len.val - width.val := by have := Library.sub_val hrem; omega
      by_cases hgt : width > rem
      · simp only [hgt, ↓reduceIte]
        exact Bounded.pure_le _ _
      · simp only [hgt, ↓reduceIte]
        refine Bounded.bind_lift fun width1 hwidth1 => ?_
        have hw1v : width1.val = width.val * 2 := by have := Library.add_val hwidth1; omega
        have hlog : Nat.log 2 width1.val = Nat.log 2 width.val + 1 := by
          rw [hw1v]; exact Nat.log_mul_base (by decide) (by omega)
        exact ih (len.val - width1.val) (by omega) routes1 width1 (by omega) hlen1
          (by rw [hlog, hlen]; omega) rfl
    · simp only [hlt, ↓reduceIte]
      exact Bounded.pure_le _ _

/-- Per-round step bound of `routes::build_index_loop`. -/
noncomputable abbrev buildIndexRoundCost : Nat :=
  1 + fictionet_core.Counted.addresses.Cidr.impl.length.cost +
    fictionet_core.Counted.addresses.Cidr.impl.address.cost

theorem buildIndexRoundCost_le : buildIndexRoundCost ≤ 3 := by
  unfold buildIndexRoundCost; cost_norm; omega

/-- `routes::build_index_loop` takes at most `(routes.length - at_) * buildIndexRoundCost` steps. -/
theorem routes_build_index_loop_bounded
    (routes : Slice (Usize × fictionet_net.iface.types.Route))
    (v4_end : Usize) (v4_lens v6_lens_lo v6_lens_hi : U64) (v6_len_128 : Bool) (at_ : Usize) :
    Bounded (Counted.order.build_index_loop routes v4_end v4_lens v6_lens_lo v6_lens_hi
        v6_len_128 at_)
      ((routes.length - at_.val) * buildIndexRoundCost) := by
  generalize hk : routes.length - at_.val = k
  induction k using Nat.strong_induction_on generalizing v4_end v4_lens v6_lens_lo v6_lens_hi
      v6_len_128 at_ with
  | _ k ih =>
    subst hk
    rw [Counted.order.build_index_loop]
    by_cases hlt : at_ < Slice.len routes
    · simp only [hlt, ↓reduceIte]
      have hltv : at_.val < routes.length := by
        have : at_.val < (Slice.len routes).val := by scalar_tac
        rwa [Slice.len_val] at this
      have hrc : buildIndexRoundCost =
          1 + fictionet_core.Counted.addresses.Cidr.impl.length.cost +
            fictionet_core.Counted.addresses.Cidr.impl.address.cost := rfl
      have hstep : buildIndexRoundCost + (routes.length - (at_.val + 1)) * buildIndexRoundCost ≤
          (routes.length - at_.val) * buildIndexRoundCost := by
        rw [Nat.add_comm, ← Nat.succ_mul]
        exact Nat.mul_le_mul_right _ (by omega)
      refine Bounded.mono ?_ hstep
      refine Bounded.bind_tick_sub ?_ (by omega)
      refine Bounded.bind_lift fun pr _ => ?_
      rcases pr with ⟨_, r⟩
      dsimp only
      refine Bounded.bind_sub (fictionet_core.Counted.addresses.Cidr.impl.length.bounded r.cidr)
        (fun len _ _ => ?_) (by omega)
      refine Bounded.bind_sub (fictionet_core.Counted.addresses.Cidr.impl.address.bounded r.cidr)
        (fun a _ _ => ?_) (by omega)
      have hbody : Bounded (match a with
          | .V4 _ =>
            _root_.Counted.C.bind (_root_.Counted.lift (at_ + 1#usize)) fun v4_end2 =>
              _root_.Counted.C.bind (if len ≤ 32#u8 then
                _root_.Counted.C.bind (_root_.Counted.lift (1#u64 <<< len)) fun i2 =>
                  _root_.Counted.C.pure (v4_lens ||| i2)
              else _root_.Counted.C.pure v4_lens) fun i1 =>
                _root_.Counted.C.pure (v4_end2, i1, v6_lens_lo, v6_lens_hi, v6_len_128)
          | .V6 _ =>
            _root_.Counted.C.bind (if len < 64#u8 then
                _root_.Counted.C.bind (_root_.Counted.lift (1#u64 <<< len)) fun i3 =>
                  _root_.Counted.C.bind (_root_.Counted.lift (lift (v6_lens_lo ||| i3))) fun v6_lo2 =>
                    _root_.Counted.C.pure (v6_lo2, v6_lens_hi, v6_len_128)
              else
                _root_.Counted.C.bind (if len < 128#u8 then
                    _root_.Counted.C.bind (_root_.Counted.lift (len - 64#u8)) fun i4 =>
                      _root_.Counted.C.bind (_root_.Counted.lift (1#u64 <<< i4)) fun i5 =>
                        _root_.Counted.C.bind (_root_.Counted.lift (lift (v6_lens_hi ||| i5))) fun v6_hi2 =>
                          _root_.Counted.C.pure (v6_hi2, v6_len_128)
                  else
                    _root_.Counted.C.bind (if len = 128#u8 then _root_.Counted.C.pure true
                        else _root_.Counted.C.pure v6_len_128) fun b2 =>
                      _root_.Counted.C.pure (v6_lens_hi, b2)) fun p =>
                  _root_.Counted.C.pure (v6_lens_lo, p.1, p.2)) fun q =>
              _root_.Counted.C.pure (v4_end, v4_lens, q.1, q.2.1, q.2.2)) 0 := by
        cases a with
        | V4 _ =>
          refine Bounded.bind_lift fun _ _ => ?_
          refine Bounded.bind_sub ?_ (fun _ _ _ => Bounded.pure_le _ _) (Nat.le_refl 0)
          by_cases hle : len ≤ 32#u8
          · simp only [hle, ↓reduceIte]
            exact Bounded.bind_lift fun _ _ => Bounded.pure_le _ _
          · simp only [hle, ↓reduceIte]; exact Bounded.pure_le _ _
        | V6 _ =>
          refine Bounded.bind_sub ?_ (fun _ _ _ => Bounded.pure_le _ _) (Nat.le_refl 0)
          by_cases h64 : len < 64#u8
          · simp only [h64, ↓reduceIte]
            exact Bounded.bind_lift fun _ _ => Bounded.bind_lift fun _ _ => Bounded.pure_le _ _
          · simp only [h64, ↓reduceIte]
            refine Bounded.bind_sub ?_ (fun _ _ _ => Bounded.pure_le _ _) (Nat.le_refl 0)
            by_cases h128 : len < 128#u8
            · simp only [h128, ↓reduceIte]
              exact Bounded.bind_lift fun _ _ => Bounded.bind_lift fun _ _ =>
                Bounded.bind_lift fun _ _ => Bounded.pure_le _ _
            · simp only [h128, ↓reduceIte]
              refine Bounded.bind_sub ?_ (fun _ _ _ => Bounded.pure_le _ _) (Nat.le_refl 0)
              by_cases heq : len = 128#u8 <;> simp only [heq, ↓reduceIte] <;> exact Bounded.pure_le _ _
      refine Bounded.bind_sub hbody (fun res _ _ => ?_) (by omega)
      rcases res with ⟨v4e, v4l, v6lo, v6hi, v6128⟩
      dsimp only
      refine Bounded.bind_lift fun at1 hat1 => ?_
      have hat1v : at1.val = at_.val + 1 := Library.add_val hat1
      exact (ih (routes.length - at1.val) (by omega) v4e v4l v6lo v6hi v6128 at1 rfl).mono (by
        rw [hat1v]; omega)
    · simp only [hlt, ↓reduceIte]
      exact Bounded.pure_le _ _

/-- `routes::build_index` takes at most `1 + 3 * routes.length` steps. -/
theorem routes_build_index_bounded
    (routes : Slice (Usize × fictionet_net.iface.types.Route)) :
    Bounded (Counted.order.build_index routes) (1 + 3 * routes.length) := by
  unfold Counted.order.build_index
  have h0 : (0#usize).val = 0 := by decide
  refine Bounded.bind_tick_sub ?_ (by omega)
  refine Bounded.bind_sub
    (routes_build_index_loop_bounded routes 0#usize 0#u64 0#u64 0#u64 false 0#usize)
    (fun _ _ _ => Bounded.pure_le _ _) (by
      rw [h0, Nat.sub_zero]
      have h3 : routes.length * buildIndexRoundCost ≤ 3 * routes.length := by
        calc routes.length * buildIndexRoundCost
            ≤ routes.length * 3 := Nat.mul_le_mul_left routes.length buildIndexRoundCost_le
          _ = 3 * routes.length := Nat.mul_comm _ _
      omega)

/-- What sorting `len` routes takes at most, but for a fixed number of steps for each route. -/
abbrev sortCost (len : Nat) : Nat := len * (Nat.log 2 len + 1) * (Nat.log 2 len + 18)

/-- `routes::prepare` takes at most `2 + 33 * routes.length + sortCost routes.length` steps. -/
theorem routes_prepare_bounded
    (routes : Slice (Usize × fictionet_net.iface.types.Route)) :
    Bounded (Counted.order.prepare routes) (2 + 33 * routes.length + sortCost routes.length) := by
  unfold Counted.order.prepare
  have hlog := Nat.log_le_self 2 routes.length
  have hpasses : passesCost routes.length (Nat.log 2 routes.length + 1) =
      2 * (Nat.log 2 routes.length + 1) + sortCost routes.length := by
    unfold passesCost sortCost; ring
  have hloop : Bounded (Counted.order.prepare_loop routes (Slice.len routes) 1#usize)
      (30 * routes.length + sortCost routes.length) :=
    routes_prepare_loop_bounded routes (Slice.len routes) 1#usize (by decide) (Slice.len_val routes).symm (by
      have hone : passesCost routes.length (Nat.log 2 (1#usize : Usize).val) = 0 := by simp [passesCost]
      have hval : (1#usize : Usize).val = 1 := by decide
      rw [Slice.len_val, hpasses, hone, hval]; omega)
  refine Bounded.bind_tick_sub ?_ (by omega)
  refine Bounded.bind_sub hloop (fun routes1 c1 hrun1 => ?_) (by omega)
  have hlen1 : routes1.length = routes.length := by
    have hok := (Counted.order.prepare_loop.erase routes (Slice.len routes) 1#usize routes1).mpr ⟨c1, hrun1⟩
    exact prepare_loop_length_eq routes (Slice.len routes) 1#usize hok
  exact Bounded.bind_sub (routes_build_index_bounded routes1) (fun _ _ _ => Bounded.pure_le _ _)
    (by rw [hlen1]; omega)

/-- `Table::prepare_routes` takes at most as many steps as `routes::prepare`, and two more. -/
theorem table_prepare_routes_bounded {Ports Routes D : Type}
    (portRoom : room.Room Ports (interface.Port D))
    {routeRoom : room.Room Routes (Usize × fictionet_net.iface.types.Route)}
    {routesIn : Routes → List (Usize × fictionet_net.iface.types.Route)}
    (hRoutes : Keeps routeRoom routesIn) (t : table.Table Ports Routes) :
    Bounded (Counted.table.Table.prepare_routes portRoom routeRoom t)
      (4 + 33 * (routesIn t.routes).length + sortCost (routesIn t.routes).length) := by
  obtain ⟨s, back, hmut, _, hlen, _, _⟩ := Room.change_spec hRoutes t.routes
  unfold Counted.table.Table.prepare_routes
  refine Bounded.bind_tick_sub ?_ (by omega)
  refine Bounded.storage_known_sub hmut ?_ (by omega)
  refine Bounded.bind_sub (routes_prepare_bounded s) (fun _ _ _ => Bounded.pure_le _ _)
    (by rw [hlen]; omega)

end RouterProofs.Work
