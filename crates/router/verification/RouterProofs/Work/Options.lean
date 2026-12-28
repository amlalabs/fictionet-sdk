import CoreProofs.Lemmas.CountedBound
import IpWork.FixedWrites
import IpWork.ProtocolHelpers
import FictionetRouterCounted.options_end_of
import FictionetRouterCounted.options_once_bit
import FictionetRouterCounted.options_TIMESTAMP
import FictionetRouterCounted.options_quad
import FictionetRouterCounted.options_fault_loop
import FictionetRouterCounted.options_LOOSE
import FictionetRouterCounted.options_has_route
import FictionetRouterCounted.options_is_strict
import FictionetRouterCounted.options_follow_one
import FictionetRouterCounted.options_follow_route_loop
import FictionetRouterCounted.options_stamp
import FictionetRouterCounted.options_RECORD
import RouterProofs.Effect.Options.EndOf
import RouterProofs.Effect.Options.FollowOne
import RouterProofs.Effect.Options.RouteOf
import RouterProofs.Effect.Options.Stamp

/-! # Work bounds for IPv4 options helpers

Counted step bounds for all non-constant-cost functions in `router/src/options.rs`,
parameterized over a work bound `OwnsBounded` for `interface.owns`. -/

open Aeneas Aeneas.Std Result Counted fictionet_router
open RouterProofs.Effect.Options

set_option autoImplicit false

namespace RouterProofs.Work.Options

unseal Bounded

/-- Parameterized work bound contract for `interface.owns`. -/
def OwnsBounded (D : Type) (O : Nat) : Prop :=
  ∀ (ports : Slice (interface.Port D)) (orig : rules.Origin)
    (addr : fictionet_core.addresses.Address),
    Bounded (fictionet_router.Counted.interface.owns ports orig addr) O

/-- Triangular sum used to account for repeated option prefix checks. -/
private def faultTri (m : Nat) : Nat → Nat
  | 0 => 0
  | r + 1 => (m - r) + faultTri m r

private theorem faultTri_step (m : Nat) :
    ∀ {r' r}, r' < r → (m - r') + faultTri m r' ≤ faultTri m r := by
  intro r' r hlt
  induction r with
  | zero => omega
  | succ k ih =>
    simp only [faultTri]
    by_cases heq : r' = k
    · subst heq; omega
    · have := ih (by omega)
      omega

private theorem faultTri_mono_m : ∀ {m₁ m₂ r}, m₁ ≤ m₂ → faultTri m₁ r ≤ faultTri m₂ r := by
  intro m₁ m₂ r hm
  induction r with
  | zero => exact Nat.le_refl 0
  | succ k ih => simp only [faultTri]; omega

private theorem faultTri_mono_r (m : Nat) :
    ∀ {r₁ r₂}, r₁ ≤ r₂ → faultTri m r₁ ≤ faultTri m r₂ := by
  intro r₁ r₂ hr
  induction r₂ with
  | zero =>
    have : r₁ = 0 := by omega
    subst this; exact Nat.le_refl 0
  | succ k ih =>
    by_cases heq : r₁ = k + 1
    · subst heq; exact Nat.le_refl _
    · simp only [faultTri]
      have := ih (by omega)
      omega

private theorem faultTri_le_820 {m r : Nat} (hm : m ≤ 40) (hr : r ≤ 40) :
    faultTri m r ≤ 820 := by
  have h1 := faultTri_mono_m (r := r) hm
  have h2 := faultTri_mono_r 40 hr
  have h3 : faultTri 40 40 = 820 := by decide
  omega

private theorem next_v4_option_tight (header : Array U8 60#usize)
    (j length : Usize) (direction : fictionet_proto_ip.ip.Direction)
    (r : core.result.Result Usize fictionet_proto_ip.ip.Error) (c : Nat)
    (hrun : (fictionet_proto_ip.Counted.ip.next_v4_option header j length direction).run = ok (r, c)) :
    match r with
    | .Err _ => c ≤ 8
    | .Ok nxt =>
      (nxt = length ∧ c ≤ 2) ∨
      (nxt.val = j.val + 1 ∧ c ≤ 2) ∨
      (j.val + 2 ≤ nxt.val ∧ nxt.val ≤ length.val ∧ c ≤ 8) := by
  have hctot : c ≤ 8 :=
    (fictionet_proto_ip.Counted.ip.next_v4_option.bounded header j length direction).run_le hrun
  have herase :=
    (fictionet_proto_ip.Counted.ip.next_v4_option.erase header j length direction r).2 ⟨c, hrun⟩
  unfold fictionet_proto_ip.Counted.ip.next_v4_option at hrun
  obtain ⟨_, c0, c1, h0, hrun1, hceq⟩ := Counted.run_bind_inv_explicit hrun
  have hc0 : c0 ≤ 1 := Bounded.tick.run_le h0
  obtain ⟨kind, c2, c3, h2, hrun2, hc1eq⟩ := Counted.run_bind_inv_explicit hrun1
  have hc2 : c2 ≤ 1 := (fictionet_proto_ip.Counted.ip.octet.bounded header j).run_le h2
  have hkind : fictionet_proto_ip.ip.octet header j = ok kind :=
    (fictionet_proto_ip.Counted.ip.octet.erase header j kind).2 ⟨c2, h2⟩
  by_cases hk0 : kind = 0#u8
  · simp only [hk0, ↓reduceIte] at hrun2
    obtain ⟨rfl, hc3⟩ := Counted.run_pure_value_ok hrun2
    exact Or.inl ⟨rfl, by omega⟩
  · simp only [hk0, ↓reduceIte] at hrun2
    by_cases hk1 : kind = 1#u8
    · simp only [hk1, ↓reduceIte] at hrun2
      obtain ⟨i, c4, c5, h4, hrun3, hc3eq⟩ := Counted.run_bind_inv_explicit hrun2
      have hi : i.val = j.val + 1 := Library.add_val (Counted.run_lift_ok h4)
      have hc4 : c4 ≤ 0 := (Bounded.lift _).run_le h4
      obtain ⟨rfl, hc5⟩ := Counted.run_pure_value_ok hrun3
      exact Or.inr (Or.inl ⟨hi, by omega⟩)
    · unfold fictionet_proto_ip.ip.next_v4_option at herase
      rw [hkind, bind_ok] at herase
      simp only [hk0, hk1, ↓reduceIte] at herase
      obtain ⟨i, _, herase⟩ := Library.bind_ok_inv herase
      split at herase
      · simp only [ok.injEq] at herase; subst herase; exact hctot
      · obtain ⟨size, _, herase⟩ := Library.bind_ok_inv herase
        obtain ⟨_, _, herase⟩ := Library.bind_ok_inv herase
        obtain ⟨_, _, herase⟩ := Library.bind_ok_inv herase
        obtain ⟨_, _, herase⟩ := Library.bind_ok_inv herase
        obtain ⟨_, _, herase⟩ := Library.bind_ok_inv herase
        split at herase
        · simp only [ok.injEq] at herase; subst herase; exact hctot
        · rename_i hge2
          simp only [Std.lift, bind_ok] at herase
          obtain ⟨e, he_add, herase⟩ := Library.bind_ok_inv herase
          have he_val : e.val = j.val + size.val := by
            have := Library.add_val he_add
            rw [core.convert.num.FromUsizeU8.from_val_eq] at this
            exact this
          split at herase
          · simp only [ok.injEq] at herase; subst herase; exact hctot
          · rename_i hle
            obtain ⟨b, _, herase⟩ := Library.bind_ok_inv herase
            split at herase
            · simp only [ok.injEq] at herase; subst herase; exact hctot
            · simp only [ok.injEq] at herase; subst herase
              exact Or.inr (Or.inr ⟨by scalar_tac, by scalar_tac, hctot⟩)

theorem check_v4_option_contents_loop_tight (header : Array U8 60#usize)
    (length : Usize) (direction : fictionet_proto_ip.ip.Direction) (j : Usize) (seen : U8) :
    Bounded (fictionet_proto_ip.Counted.ip.check_v4_option_contents_loop header length direction j seen)
      ((length.val - j.val) * 7 + 7) := by
  generalize hk : length.val - j.val = k
  induction k using Nat.strong_induction_on generalizing j seen with
  | _ k ih =>
    subst hk
    rw [fictionet_proto_ip.Counted.ip.check_v4_option_contents_loop]
    bound_ite
    · rename_i hlt
      have hn : j.val < length.val := by scalar_tac
      refine (Bounded.bind_tick (K := (length.val - j.val) * 7 + 6) ?_).mono (by omega)
      refine (Bounded.bind (K₁ := 1) (K₂ := (length.val - j.val) * 7 + 5)
        (fictionet_proto_ip.Counted.ip.octet.bounded header j) fun i => ?_).mono (by omega)
      apply Bounded.bind_lift; intro i1 _
      refine (Bounded.bind (K₁ := 1) (K₂ := (length.val - j.val) * 7 + 4)
        (fictionet_proto_ip.Counted.ip.octet.bounded header i1) fun i2 => ?_).mono (by omega)
      refine (Bounded.bind (K₁ := 1) (K₂ := (length.val - j.val) * 7 + 3)
        (fictionet_proto_ip.Counted.ip.once_bit.bounded i i2) fun bit => ?_).mono (by omega)
      refine (Bounded.bind (K₁ := 1) (K₂ := (length.val - j.val) * 7 + 2)
        (fictionet_proto_ip.Counted.ip.check_once.bounded direction seen bit) fun r => ?_).mono (by omega)
      apply Bounded.bind_lift; intro cf _
      cases cf with
      | Break residual =>
        dsimp only
        exact (Bounded.liftT _).mono (Nat.zero_le _)
      | Continue val =>
        dsimp only
        intro res c_tot hrun
        obtain ⟨r1, c1, c2, h1, h2, hceq⟩ := Counted.run_bind_inv_explicit hrun
        have hnt := next_v4_option_tight header j length direction r1 c1 h1
        obtain ⟨cf1, c3, c4, h3, h4, hc2eq⟩ := Counted.run_bind_inv_explicit h2
        have hc3 : c3 ≤ 0 := (Bounded.lift _).run_le h3
        have hcf1 := Counted.run_lift_ok h3
        cases r1 with
        | Err e =>
          simp only [core.result.Result.Insts.CoreOpsTry.branch, ok.injEq] at hcf1
          subst hcf1
          have hc4 : c4 ≤ 0 := (Bounded.liftT _).run_le h4
          omega
        | Ok nxt =>
          simp only [core.result.Result.Insts.CoreOpsTry.branch, ok.injEq] at hcf1
          subst hcf1
          dsimp only at h4
          rcases hnt with ⟨heq, hc1⟩ | ⟨hnxt, hc1⟩ | ⟨hge2, hle, hc1⟩
          · rw [fictionet_proto_ip.Counted.ip.check_v4_option_contents_loop.eq_def] at h4
            have hnot : ¬ (nxt < length) := by rw [heq]; scalar_tac
            simp only [hnot, ↓reduceIte] at h4
            have hc4 := (Counted.run_pure_value_ok h4).2
            omega
          · have hc4 := (ih (length.val - nxt.val) (by omega) nxt val rfl).run_le h4
            omega
          · have hc4 := (ih (length.val - nxt.val) (by omega) nxt val rfl).run_le h4
            omega
    · exact Bounded.pure_le _ _

theorem check_v4_option_contents_tight (header : Array U8 60#usize)
    (length : Usize) (direction : fictionet_proto_ip.ip.Direction) :
    Bounded (fictionet_proto_ip.Counted.ip.check_v4_option_contents header length direction)
      ((length.val - 20) * 7 + 8) := by
  unfold fictionet_proto_ip.Counted.ip.check_v4_option_contents
  refine (Bounded.bind_tick
    (check_v4_option_contents_loop_tight header length direction 20#usize 0#u8)).mono ?_
  simp only [UScalar.ofNatCore_val_eq]
  omega

theorem fault_loop_work (header : Slice U8) (copy : Array U8 60#usize)
    (seen : U8) (j : Usize) (hj20 : 20 ≤ j.val) (_h60 : header.length ≤ 60) :
    Bounded (fictionet_router.Counted.options.fault_loop header copy seen j)
      ((header.length - j.val) *
        (fictionet_router.Counted.options.once_bit.cost +
         fictionet_router.Counted.options.end_of.cost + 9) +
       7 * faultTri (header.length - 20) (header.length - j.val) +
       fictionet_router.Counted.options.fault_in.cost) := by
  generalize hk : header.length - j.val = k
  induction k using Nat.strong_induction_on generalizing seen j with
  | _ k ih =>
    subst hk
    rw [fictionet_router.Counted.options.fault_loop]
    bound_ite
    · rename_i hlt
      have hj : j.val < header.length := by scalar_tac
      refine (Bounded.bind_tick
        (K := fictionet_router.Counted.options.once_bit.cost +
          (fictionet_router.Counted.options.end_of.cost +
           (header.length - j.val - 1) *
             (fictionet_router.Counted.options.once_bit.cost +
              fictionet_router.Counted.options.end_of.cost + 9) +
           8 + 7 * faultTri (header.length - 20) (header.length - j.val) +
           fictionet_router.Counted.options.fault_in.cost)) ?_).mono ?_
      · apply Bounded.bind_lift; intro b _
        refine (Bounded.bind
          (K₂ := fictionet_router.Counted.options.end_of.cost +
            (header.length - j.val - 1) *
              (fictionet_router.Counted.options.once_bit.cost +
               fictionet_router.Counted.options.end_of.cost + 9) +
            8 + 7 * faultTri (header.length - 20) (header.length - j.val) +
            fictionet_router.Counted.options.fault_in.cost)
          (fictionet_router.Counted.options.once_bit.bounded b) fun once => ?_).mono (by omega)
        apply Bounded.bind_lift; intro i2 _
        bound_ite
        · apply Bounded.bind_lift; intro _ _
          exact Bounded.pure_le _ _
        · apply Bounded.bind_lift; intro seen1 _
          refine (Bounded.bind_dep
            (K₂ := (header.length - j.val - 1) *
              (fictionet_router.Counted.options.once_bit.cost +
               fictionet_router.Counted.options.end_of.cost + 9) +
              8 + 7 * faultTri (header.length - 20) (header.length - j.val) +
              fictionet_router.Counted.options.fault_in.cost)
            (fictionet_router.Counted.options.end_of.bounded header j)
            fun e ce he_run => ?_).mono (by omega)
          have he_ok := (fictionet_router.Counted.options.end_of.erase header j e).2 ⟨ce, he_run⟩
          have ⟨hje, heL⟩ := end_of_ok_progress header j e hj he_ok
          have htri := faultTri_step (header.length - 20)
            (r' := header.length - e.val) (r := header.length - j.val) (by omega)
          have hsub : (header.length - 20) - (header.length - e.val) = e.val - 20 := by omega
          rw [hsub] at htri
          refine (Bounded.bind
            (K₂ := (header.length - e.val) *
              (fictionet_router.Counted.options.once_bit.cost +
               fictionet_router.Counted.options.end_of.cost + 9) +
              7 * faultTri (header.length - 20) (header.length - e.val) +
              fictionet_router.Counted.options.fault_in.cost)
            (check_v4_option_contents_tight copy e .Receive) fun r => ?_).mono ?_
          · cases r with
            | Ok _ =>
              exact ih (header.length - e.val) (by omega) seen1 e (by omega) rfl
            | Err _ =>
              apply Bounded.bind_lift; intro s _
              refine (Bounded.bind (K₂ := 0)
                (fictionet_router.Counted.options.fault_in.bounded s) fun _ =>
                Bounded.bind_lift fun _ _ => Bounded.bind_lift fun _ _ => Bounded.pure _).mono (by omega)
          · have hmul_le : (header.length - e.val) *
                (fictionet_router.Counted.options.once_bit.cost +
                 fictionet_router.Counted.options.end_of.cost + 9) ≤
                (header.length - j.val - 1) *
                (fictionet_router.Counted.options.once_bit.cost +
                 fictionet_router.Counted.options.end_of.cost + 9) :=
              Nat.mul_le_mul_right _ (by omega)
            omega
      · have hmul : (header.length - j.val) *
            (fictionet_router.Counted.options.once_bit.cost +
             fictionet_router.Counted.options.end_of.cost + 9) =
            (header.length - j.val - 1) *
            (fictionet_router.Counted.options.once_bit.cost +
             fictionet_router.Counted.options.end_of.cost + 9) +
            (fictionet_router.Counted.options.once_bit.cost +
             fictionet_router.Counted.options.end_of.cost + 9) := by
          have h1 : (header.length - j.val - 1) + 1 = header.length - j.val := by omega
          calc (header.length - j.val) *
                (fictionet_router.Counted.options.once_bit.cost +
                 fictionet_router.Counted.options.end_of.cost + 9)
            _ = ((header.length - j.val - 1) + 1) *
                (fictionet_router.Counted.options.once_bit.cost +
                 fictionet_router.Counted.options.end_of.cost + 9) := by rw [h1]
            _ = (header.length - j.val - 1) *
                (fictionet_router.Counted.options.once_bit.cost +
                 fictionet_router.Counted.options.end_of.cost + 9) +
                (fictionet_router.Counted.options.once_bit.cost +
                 fictionet_router.Counted.options.end_of.cost + 9) := by
              rw [Nat.add_mul, Nat.one_mul]
        omega
    · exact Bounded.pure_le _ _

theorem fault_work (header : Slice U8) :
    Bounded (fictionet_router.Counted.options.fault header)
      (5805 + 40 * (fictionet_router.Counted.options.once_bit.cost +
                    fictionet_router.Counted.options.end_of.cost + 9) +
       fictionet_router.Counted.options.fault_in.cost) := by
  unfold fictionet_router.Counted.options.fault
  refine (Bounded.bind_tick
    (K := 5804 + 40 * (fictionet_router.Counted.options.once_bit.cost +
                       fictionet_router.Counted.options.end_of.cost + 9) +
      fictionet_router.Counted.options.fault_in.cost) ?_).mono (by omega)
  apply Bounded.bind_lift
  rintro ⟨s, back⟩ him
  obtain ⟨h60, hs60⟩ : header.length ≤ 60 ∧ s.length ≤ 60 := by
    unfold core.array.Array.index_mut at him
    obtain ⟨⟨x, k⟩, hp, heq⟩ := Counted.bind_ok_inv him
    simp only [ok.injEq, Prod.mk.injEq] at heq
    have hs : core.slice.index.Slice.index_mut
        (core.slice.index.SliceIndexRangeToUsizeSlice U8)
        (Array.repeat 60#usize 0#u8).to_slice { «end» := Slice.len header } = ok (x, k) := hp
    have h60' : header.length ≤ 60 := by simpa using (Counted.len_index_mut_range_to' hs).2
    have hs60' : s.length ≤ 60 := by
      rw [← heq.1]
      have := (Counted.len_index_mut_range_to' hs).1
      simpa using this.le.trans h60'
    exact ⟨h60', hs60'⟩
  clear him
  refine (Bounded.bind
    (K₂ := 5740 + 40 * (fictionet_router.Counted.options.once_bit.cost +
                        fictionet_router.Counted.options.end_of.cost + 9) +
      fictionet_router.Counted.options.fault_in.cost)
    (Bounded.copy_from_slice_le core.marker.CopyU8 s header hs60)
    fun s1 => ?_).mono ?_
  · refine (fault_loop_work header (back s1) 0#u8 20#usize (by decide) h60).mono ?_
    have htri : faultTri (header.length - 20) (header.length - 20) ≤ 820 :=
      faultTri_le_820 (by omega) (by omega)
    have hmul : (header.length - 20) *
        (fictionet_router.Counted.options.once_bit.cost +
         fictionet_router.Counted.options.end_of.cost + 9) ≤
        40 * (fictionet_router.Counted.options.once_bit.cost +
              fictionet_router.Counted.options.end_of.cost + 9) :=
      Nat.mul_le_mul_right _ (by omega)
    simp only [UScalar.ofNatCore_val_eq]
    omega
  · rw [← Nat.add_assoc, ← Nat.add_assoc]
    exact Nat.add_le_add_right (Nat.add_le_add_right (by decide : 1 + 60 + 5740 ≤ 5804) _) _

theorem route_of_loop_work (header : Slice U8) (j : Usize) :
    Bounded (fictionet_router.Counted.options.route_of_loop header j)
      ((header.length - j.val) * (fictionet_router.Counted.options.end_of.cost + 4)) := by
  generalize hk : header.length - j.val = k
  induction k using Nat.strong_induction_on generalizing j with
  | _ k ih =>
    subst hk
    rw [fictionet_router.Counted.options.route_of_loop]
    bound_ite
    · rename_i h
      have hj : j.val < header.length := by scalar_tac
      have hmul : (header.length - j.val - 1) * (fictionet_router.Counted.options.end_of.cost + 4) +
          (fictionet_router.Counted.options.end_of.cost + 4) =
          (header.length - j.val) * (fictionet_router.Counted.options.end_of.cost + 4) := by
        have h1 : (header.length - j.val - 1) + 1 = header.length - j.val := by omega
        calc (header.length - j.val - 1) * (fictionet_router.Counted.options.end_of.cost + 4) +
              (fictionet_router.Counted.options.end_of.cost + 4)
          _ = ((header.length - j.val - 1) + 1) * (fictionet_router.Counted.options.end_of.cost + 4) := by
            rw [Nat.add_mul, Nat.one_mul]
          _ = (header.length - j.val) * (fictionet_router.Counted.options.end_of.cost + 4) := by
            rw [h1]
      refine Bounded.bind_tick_sub ?_ (by omega)
      refine Bounded.bind_lift fun i1 _ => ?_
      bound_ite
      · exact Bounded.pure_le _ _
      · refine (Bounded.bind_dep
          (K₂ := (header.length - j.val - 1) * (fictionet_router.Counted.options.end_of.cost + 4))
          (fictionet_router.Counted.options.end_of.bounded header j)
          fun e c hrun => ?_).mono (by omega)
        have he := (fictionet_router.Counted.options.end_of.erase header j e).2 ⟨c, hrun⟩
        have hje := (end_of_ok_progress header j e hj he).1
        exact (ih (header.length - e.val) (by omega) e rfl).mono
          (Nat.mul_le_mul_right _ (by omega))
    · exact Bounded.pure_le _ _

theorem route_of_work (header : Slice U8) :
    Bounded (fictionet_router.Counted.options.route_of header)
      (1 + header.length * (fictionet_router.Counted.options.end_of.cost + 4)) := by
  unfold fictionet_router.Counted.options.route_of
  refine Bounded.bind_tick ((route_of_loop_work header 20#usize).mono ?_)
  exact Nat.mul_le_mul_right _ (Nat.sub_le _ _)

theorem has_route_work (header : Slice U8) :
    Bounded (fictionet_router.Counted.options.has_route header)
      (2 + header.length * (fictionet_router.Counted.options.end_of.cost + 4)) := by
  unfold fictionet_router.Counted.options.has_route
  refine (Bounded.bind_tick
    (Bounded.bind (K₂ := 0) (route_of_work header) fun _ => Bounded.pure _)).mono (by omega)

theorem is_strict_work (header : Slice U8) :
    Bounded (fictionet_router.Counted.options.is_strict header)
      (2 + header.length * (fictionet_router.Counted.options.end_of.cost + 4)) := by
  unfold fictionet_router.Counted.options.is_strict
  refine (Bounded.bind_tick
    (Bounded.bind (K₂ := 0) (route_of_work header) fun o => by
      cases o with
      | none => exact Bounded.pure _
      | some _ => exact Bounded.bind_lift fun _ _ => Bounded.pure _)).mono (by omega)

theorem follow_one_work {D : Type} {O : Nat} (hOwns : OwnsBounded D O)
    (header : Slice U8) (j : Usize)
    (ports : Slice (interface.Port D)) (orig : rules.Origin) (me : Array U8 4#usize) :
    Bounded (fictionet_router.Counted.options.follow_one header j ports orig me)
      (O + fictionet_router.Counted.options.quad.cost * 2 + 20) := by
  unfold fictionet_router.Counted.options.follow_one
  refine (Bounded.bind_tick (K := O + fictionet_router.Counted.options.quad.cost * 2 + 19) ?_).mono (by omega)
  refine Bounded.bind_lift fun _ _ => Bounded.bind_lift fun _ _ =>
    Bounded.bind_lift fun _ _ => Bounded.bind_lift fun _ _ => ?_
  bound_ite
  · exact Bounded.pure_le _ _
  · refine (Bounded.bind (K₂ := O + fictionet_router.Counted.options.quad.cost + 19)
      (fictionet_router.Counted.options.quad.bounded header 16#usize) fun a => ?_).mono (by omega)
    refine (Bounded.bind (K₂ := fictionet_router.Counted.options.quad.cost + 19)
      (hOwns ports orig (.V4 a)) fun _ => ?_).mono (by omega)
    bound_ite
    · refine Bounded.bind_lift fun _ _ => Bounded.bind_lift fun _ _ =>
        Bounded.bind_lift fun _ _ => Bounded.bind_lift fun slot _ => ?_
      refine (Bounded.bind (K₂ := 19)
        (fictionet_router.Counted.options.quad.bounded header slot) fun next => ?_).mono (by omega)
      refine Bounded.bind_lift fun _ _ => Bounded.bind_lift fun ⟨s, _⟩ _ =>
        Bounded.bind_lift fun s1 hs1 => ?_
      have hs1len : s1.length = 4 := fictionet_proto_ip.Counted.lifted_array_slice_length me hs1
      refine (Bounded.bind (K₂ := 10)
        ((Bounded.copy_from_slice core.marker.CopyU8 s s1).mono (K' := 5) (by omega))
        fun _ => Bounded.bind_lift fun _ _ => Bounded.bind_lift fun _ _ =>
          Bounded.bind_lift fun _ _ =>
          Bounded.bind_lift fun ⟨s3, _⟩ _ =>
          Bounded.bind_lift fun s4 hs4 => ?_).mono (by omega)
      have hs4len : s4.length = 4 := fictionet_proto_ip.Counted.lifted_array_slice_length next hs4
      refine (Bounded.bind (K₂ := 0)
        ((Bounded.copy_from_slice core.marker.CopyU8 s3 s4).mono (K' := 5) (by omega))
        fun _ => Bounded.pure _).mono (by omega)
    · exact Bounded.pure_le _ _

theorem follow_route_loop_work {D : Type} {O : Nat}
    (hOwnsT : OwnsTotal D) (hOwnsB : OwnsBounded D O)
    (header : Slice U8) (ports : Slice (interface.Port D))
    (orig : rules.Origin) (me : Array U8 4#usize) (j : Usize)
    (h20 : 20 ≤ header.length) (h60 : header.length ≤ 60)
    (hj20 : 20 ≤ j.val)
    (hj1 : j.val + 1 < header.length)
    (hfit : j.val + header.val[j.val + 1]!.val ≤ header.length)
    (hopt : RouteOptOk header.val[j.val + 1]!.val header.val[j.val + 2]!.val) :
    Bounded (fictionet_router.Counted.options.follow_route_loop header ports orig me j)
      (((header.val[j.val + 1]!.val + 1 - header.val[j.val + 2]!.val) / 4 + 1) *
        (O + fictionet_router.Counted.options.quad.cost * 2 + 25)) := by
  generalize hk : (header.val[j.val + 1]!.val + 1 - header.val[j.val + 2]!.val) / 4 = k
  induction k using Nat.strong_induction_on generalizing header with
  | _ k ih =>
    subst hk
    rw [fictionet_router.Counted.options.follow_route_loop]
    refine (Bounded.bind_dep
      (K₂ := 1 + ((header.val[j.val + 1]!.val + 1 - header.val[j.val + 2]!.val) / 4) *
        (O + fictionet_router.Counted.options.quad.cost * 2 + 25))
      (follow_one_work hOwnsB header j ports orig me) fun pair c hrun => ?_).mono ?_
    · rcases pair with ⟨cont, header1⟩
      have he := (fictionet_router.Counted.options.follow_one.erase header j ports orig me
        (cont, header1)).2 ⟨c, hrun⟩
      have hs := follow_one_spec hOwnsT header j ports orig me h20 h60 hj20 hj1 hfit hopt
      rw [he, WP.spec_ok] at hs
      obtain ⟨hlen1, hsz1, hopt1, hinc⟩ := hs
      dsimp only at hlen1 hsz1 hopt1 hinc
      cases cont with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact Bounded.pure_le _ _
      | true =>
        simp only [↓reduceIte]
        obtain ⟨hple, hptr_inc⟩ := hinc rfl
        have hptr3 : header.val[j.val + 2]!.val + 3 ≤ header.val[j.val + 1]!.val := (hopt.2.2.2 hple).2
        have hdec : (header1.val[j.val + 1]!.val + 1 - header1.val[j.val + 2]!.val) / 4 <
            (header.val[j.val + 1]!.val + 1 - header.val[j.val + 2]!.val) / 4 := by
          rw [hsz1, hptr_inc]; omega
        refine Bounded.bind_tick_sub ?_ (by omega)
        refine (ih _ hdec header1 (by omega) (by omega) (by omega)
          (by rw [hsz1, hlen1]; exact hfit) hopt1 rfl).mono ?_
        rw [Nat.add_sub_cancel_left]
        exact Nat.mul_le_mul_right _ (by rw [hsz1, hptr_inc]; omega)
    · rw [Nat.add_mul, Nat.one_mul]
      omega

theorem follow_route_work {D : Type} {O : Nat}
    (hOwnsT : OwnsTotal D) (hOwnsB : OwnsBounded D O)
    (header : Slice U8) (ports : Slice (interface.Port D))
    (orig : rules.Origin) (me : Array U8 4#usize)
    (hvalid : SourceRoutesOk header) :
    Bounded (fictionet_router.Counted.options.follow_route header ports orig me)
      (1 + (1 + header.length * (fictionet_router.Counted.options.end_of.cost + 4)) +
        11 * (O + fictionet_router.Counted.options.quad.cost * 2 + 25)) := by
  unfold fictionet_router.Counted.options.follow_route
  refine (Bounded.bind_tick
    (K := (1 + header.length * (fictionet_router.Counted.options.end_of.cost + 4)) +
      11 * (O + fictionet_router.Counted.options.quad.cost * 2 + 25)) ?_).mono (by omega)
  refine Bounded.bind_dep
    (K₂ := 11 * (O + fictionet_router.Counted.options.quad.cost * 2 + 25))
    (route_of_work header) ?_
  intro o c hrun
  cases o with
  | none => exact Bounded.pure_le _ _
  | some pos =>
    have he := (fictionet_router.Counted.options.route_of.erase header (some pos)).2 ⟨c, hrun⟩
    have hs := route_of_valid header hvalid
    rw [he, WP.spec_ok] at hs
    obtain ⟨hp20, hp1, hfit, hopt⟩ := hs
    refine (follow_route_loop_work hOwnsT hOwnsB header ports orig me pos
      hvalid.1 hvalid.2.1 hp20 hp1 hfit hopt).mono ?_
    have hsz40 : header.val[pos.val + 1]!.val ≤ 40 := by have := hvalid.2.1; omega
    have hle : (header.val[pos.val + 1]!.val + 1 - header.val[pos.val + 2]!.val) / 4 + 1 ≤ 11 := by
      omega
    exact Nat.mul_le_mul_right _ hle

theorem stamp_work {D : Type} {O : Nat} (hOwns : OwnsBounded D O)
    (option : Slice U8) (ports : Slice (interface.Port D))
    (orig : rules.Origin) (me : Array U8 4#usize) (clock : U32) :
    Bounded (fictionet_router.Counted.options.stamp option ports orig me clock)
      (O + fictionet_router.Counted.options.quad.cost + 20) := by
  unfold fictionet_router.Counted.options.stamp
  refine (Bounded.bind_tick (K := O + fictionet_router.Counted.options.quad.cost + 19) ?_).mono (by omega)
  refine Bounded.bind_lift fun _ _ => Bounded.bind_lift fun _ _ =>
    Bounded.bind_lift fun _ _ => Bounded.bind_lift fun _ _ => ?_
  bound_ite
  · bound_ite
    · exact Bounded.bind_lift fun _ _ => (Bounded.liftT _).mono (Nat.zero_le _)
    · exact Bounded.pure_le _ _
  · refine Bounded.bind_lift fun _ _ => Bounded.bind_lift fun slot _ =>
      Bounded.bind_lift fun time _ => ?_
    bound_ite
    · refine Bounded.bind_lift fun _ _ => Bounded.bind_lift fun ⟨s, _⟩ _ =>
        Bounded.bind_lift fun s1 hs1 => ?_
      have hs1len : s1.length = 4 := fictionet_proto_ip.Counted.lifted_array_slice_length time hs1
      refine (Bounded.bind (K₂ := 0)
        ((Bounded.copy_from_slice core.marker.CopyU8 s s1).mono (K' := 5) (by omega))
        fun _ => Bounded.bind_lift fun _ _ => Bounded.bind_lift fun _ _ =>
          (Bounded.liftT _).mono (Nat.zero_le _)).mono (by omega)
    · bound_ite
      · refine Bounded.bind_lift fun _ _ => Bounded.bind_lift fun ⟨s, _⟩ _ =>
          Bounded.bind_lift fun s1 hs1 => ?_
        have hs1len : s1.length = 4 := fictionet_proto_ip.Counted.lifted_array_slice_length me hs1
        refine (Bounded.bind (K₂ := 5)
          ((Bounded.copy_from_slice core.marker.CopyU8 s s1).mono (K' := 5) (by omega))
          fun _ => Bounded.bind_lift fun _ _ =>
            Bounded.bind_lift fun ⟨s3, _⟩ _ =>
            Bounded.bind_lift fun s4 hs4 => ?_).mono (by omega)
        have hs4len : s4.length = 4 := fictionet_proto_ip.Counted.lifted_array_slice_length time hs4
        refine (Bounded.bind (K₂ := 0)
          ((Bounded.copy_from_slice core.marker.CopyU8 s3 s4).mono (K' := 5) (by omega))
          fun _ => Bounded.bind_lift fun _ _ => Bounded.bind_lift fun _ _ =>
            (Bounded.liftT _).mono (Nat.zero_le _)).mono (by omega)
      · refine (Bounded.bind (K₂ := O + 19)
          (fictionet_router.Counted.options.quad.bounded option slot) fun a => ?_).mono (by omega)
        refine (Bounded.bind (K₂ := 19)
          (hOwns ports orig (.V4 a)) fun _ => ?_).mono (by omega)
        bound_ite
        · refine Bounded.bind_lift fun _ _ => Bounded.bind_lift fun _ _ =>
            Bounded.bind_lift fun ⟨s, _⟩ _ =>
            Bounded.bind_lift fun s1 hs1 => ?_
          have hs1len : s1.length = 4 := fictionet_proto_ip.Counted.lifted_array_slice_length time hs1
          refine (Bounded.bind (K₂ := 0)
            ((Bounded.copy_from_slice core.marker.CopyU8 s s1).mono (K' := 5) (by omega))
            fun _ => Bounded.bind_lift fun _ _ => Bounded.bind_lift fun _ _ =>
              (Bounded.liftT _).mono (Nat.zero_le _)).mono (by omega)
        · exact Bounded.pure_le _ _

theorem record_loop_work {D : Type} {O : Nat} (hOwns : OwnsBounded D O)
    (header : Slice U8) (ports : Slice (interface.Port D))
    (orig : rules.Origin) (me : Array U8 4#usize) (clock : U32) (j : Usize) :
    Bounded (fictionet_router.Counted.options.record_loop header ports orig me clock j)
      ((header.length - j.val) *
        (O + fictionet_router.Counted.options.end_of.cost +
         fictionet_router.Counted.options.quad.cost + 35)) := by
  have himLen : ∀ (x : Slice U8) (a b : Usize) (sub : Slice U8) (bk : Slice U8 → Slice U8),
      core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeUsizeSlice U8) x
        { start := a, «end» := b } = ok (sub, bk) →
      ∀ sub', (bk sub').length = x.length := by
    intro x a b sub bk hm sub'
    simp only [core.slice.index.Slice.index_mut,
      core.slice.index.SliceIndexRangeUsizeSlice.index_mut] at hm
    split at hm
    · obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj hm)
      simp [Slice.length, List.length_setSlice!]
    · simp at hm
  have hupdLen : ∀ (x x' : Slice U8) (i : Usize) (v : U8),
      Slice.update x i v = ok x' → x'.length = x.length := by
    intro x x' i v hu
    unfold Slice.update at hu
    split at hu
    · simp at hu
    · obtain rfl := Library.ok_inj hu; simp [Slice.length]
  generalize hk : header.length - j.val = k
  induction k using Nat.strong_induction_on generalizing header j with
  | _ k ih =>
    subst hk
    rw [fictionet_router.Counted.options.record_loop]
    bound_ite
    · rename_i h
      have hj : j.val < header.length := by scalar_tac
      set C := O + fictionet_router.Counted.options.end_of.cost +
        fictionet_router.Counted.options.quad.cost + 35
      have hmul : (header.length - j.val - 1) * C + C = (header.length - j.val) * C := by
        have h1 : (header.length - j.val - 1) + 1 = header.length - j.val := by omega
        calc (header.length - j.val - 1) * C + C = ((header.length - j.val - 1) + 1) * C := by
              rw [Nat.add_mul, Nat.one_mul]
          _ = (header.length - j.val) * C := by rw [h1]
      refine Bounded.bind_tick_sub ?_ (by omega)
      refine (Bounded.bind_dep
        (K₂ := (O + fictionet_router.Counted.options.quad.cost + 20) +
          (header.length - j.val - 1) * C)
        (fictionet_router.Counted.options.end_of.bounded header j)
        fun e c hrun => ?_).mono (by dsimp only [C] at hmul ⊢; omega)
      have he := (fictionet_router.Counted.options.end_of.erase header j e).2 ⟨c, hrun⟩
      have hje := (end_of_ok_progress header j e hj he).1
      have hIH : ∀ h', h'.length = header.length →
          Bounded (fictionet_router.Counted.options.record_loop h' ports orig me clock e)
            ((header.length - j.val - 1) * C) := fun h' hlen =>
        (ih (h'.length - e.val) (by omega) h' e rfl).mono
          (by rw [hlen]; exact Nat.mul_le_mul_right C (by omega))
      refine Bounded.bind_lift fun i1 _ => ?_
      bound_ite
      · refine Bounded.bind_lift fun i2 _ => Bounded.bind_lift fun i3 _ =>
          Bounded.bind_lift fun i4 _ => Bounded.bind_lift fun i5 _ => ?_
        bound_ite
        · refine Bounded.bind_lift fun i6 _ => Bounded.bind_lift fun i7 _ =>
            Bounded.bind_lift fun i8 _ => Bounded.bind_lift fun slot _ =>
            Bounded.bind_lift fun i9 _ => Bounded.bind_lift fun ⟨s, index_mut_back⟩ hpr =>
            Bounded.bind_lift fun s1 hs1 => ?_
          have hs1len : s1.length = 4 := fictionet_proto_ip.Counted.lifted_array_slice_length me hs1
          refine (Bounded.bind
            (K₂ := (header.length - j.val - 1) * C)
            ((Bounded.copy_from_slice core.marker.CopyU8 s s1).mono (K' := 5) (by omega))
            fun s2 => Bounded.bind_lift fun i10 _ => Bounded.bind_lift fun i11 _ =>
              Bounded.bind_lift fun s3 hs3 =>
                hIH s3 ((hupdLen _ s3 i2 i11 hs3).trans (himLen header slot i9 s index_mut_back hpr s2))).mono (by omega)
        · exact (hIH header rfl).mono (by omega)
      · bound_ite
        · refine Bounded.bind_lift fun ⟨s, index_mut_back⟩ hpr => ?_
          refine Bounded.bind (K₂ := (header.length - j.val - 1) * C)
            (stamp_work hOwns s ports orig me clock)
            fun s1 => hIH (index_mut_back s1) (himLen header j e s index_mut_back hpr s1)
        · exact (hIH header rfl).mono (by omega)
    · exact Bounded.pure_le _ _

theorem record_work {D : Type} {O : Nat} (hOwns : OwnsBounded D O)
    (header : Slice U8) (ports : Slice (interface.Port D))
    (orig : rules.Origin) (me : Array U8 4#usize) (clock : U32) :
    Bounded (fictionet_router.Counted.options.record header ports orig me clock)
      (1 + header.length *
        (O + fictionet_router.Counted.options.end_of.cost +
         fictionet_router.Counted.options.quad.cost + 35)) := by
  unfold fictionet_router.Counted.options.record
  refine Bounded.bind_tick ((record_loop_work hOwns header ports orig me clock 20#usize).mono ?_)
  exact Nat.mul_le_mul_right _ (Nat.sub_le _ _)

end RouterProofs.Work.Options
