import FictionetRouter.Groups.options_follow_one
import RouterProofs.Effect.Options.Quad
import RouterProofs.Effect.Options.Valid

/-! # Advancing one hop along an IPv4 source route option

`options.follow_one` swaps the destination IPv4 address (`header[16..20]`) with
the next hop in the source route option at `at` when `interface.owns` reports
the current destination as ours, advancing the option's pointer by 4. -/

open Aeneas Aeneas.Std Result fictionet_router

set_option autoImplicit false

namespace RouterProofs.Effect.Options

/-- Parameterized totality contract for `interface.owns` (discharged by the
interface proof module). -/
def OwnsTotal (D : Type) : Prop :=
  ∀ (ports : Slice (interface.Port D)) (orig : rules.Origin)
    (addr : fictionet_core.addresses.Address),
    ∃ b, interface.owns ports orig addr = ok b

theorem routeOptOk_step (size ptr : Nat) (hok : RouteOptOk size ptr) (hle : ptr ≤ size) :
    RouteOptOk size (ptr + 4) := by
  obtain ⟨h3, hmod, h4, hstep⟩ := hok
  obtain ⟨hp4, hroom⟩ := hstep hle
  refine ⟨h3, hmod, by omega, fun hle' => ?_⟩
  constructor
  · omega
  · omega

theorem follow_one_spec {D : Type} (hOwns : OwnsTotal D)
    (header : Slice U8) (j : Usize)
    (ports : Slice (interface.Port D)) (orig : rules.Origin) (me : Array U8 4#usize)
    (h20 : 20 ≤ header.length) (h60 : header.length ≤ 60)
    (hj20 : 20 ≤ j.val)
    (hj1 : j.val + 1 < header.length)
    (hfit : j.val + header.val[j.val + 1]!.val ≤ header.length)
    (hopt : RouteOptOk header.val[j.val + 1]!.val header.val[j.val + 2]!.val) :
    options.follow_one header j ports orig me ⦃ r =>
      r.2.length = header.length ∧
      r.2.val[j.val + 1]! = header.val[j.val + 1]! ∧
      RouteOptOk r.2.val[j.val + 1]!.val r.2.val[j.val + 2]!.val ∧
      (r.1 = true →
        header.val[j.val + 2]!.val ≤ header.val[j.val + 1]!.val ∧
        r.2.val[j.val + 2]!.val = header.val[j.val + 2]!.val + 4) ⦄ := by
  have hmax : header.length ≤ Usize.max := header.property
  have hsz3 : 3 ≤ header.val[j.val + 1]!.val := hopt.1
  have hsz40 : header.val[j.val + 1]!.val ≤ 40 := by omega
  have hj2 : j.val + 2 < header.length := by omega
  have hplen : header.val.length = header.length := rfl
  unfold options.follow_one
  step as ⟨i, hi⟩
  step as ⟨ptr, hptr⟩
  have hptr_eq : ptr = header.val[j.val + 2]! := by
    rw [hptr, ← getElem!_pos header.val i.val (by omega), hi]
  step as ⟨i2, hi2⟩
  step as ⟨sz, hsz⟩
  have hsz_eq : sz = header.val[j.val + 1]! := by
    rw [hsz, ← getElem!_pos header.val i2.val (by omega), hi2]
  by_cases hgt : ptr > sz
  · simp only [hgt, ↓reduceIte, WP.spec_ok]
    exact ⟨trivial, trivial, hopt, fun h => by cases h⟩
  · simp only [hgt, ↓reduceIte]
    have hple : header.val[j.val + 2]!.val ≤ header.val[j.val + 1]!.val := by
      have : ptr.val ≤ sz.val := by scalar_tac
      rw [hptr_eq, hsz_eq] at this
      exact this
    obtain ⟨hp4, hroom⟩ := hopt.2.2.2 hple
    have hp_ge4 : 4 ≤ header.val[j.val + 2]!.val := hopt.2.2.1
    step with quad_spec header 16#usize (by scalar_tac) as ⟨a, _⟩
    obtain ⟨b, hb⟩ := hOwns ports orig (fictionet_core.addresses.Address.V4 a)
    rw [hb, bind_ok]
    cases b with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
      exact ⟨trivial, trivial, hopt, fun h => by cases h⟩
    | true =>
      simp only [↓reduceIte]
      step as ⟨i4, hi4⟩
      have hi4_eq : i4 = header.val[j.val + 2]! := by
        rw [hi4, ← getElem!_pos header.val i.val (by omega), hi]
      step as ⟨i5, hi5⟩
      have hi5_val : i5.val = header.val[j.val + 2]!.val := by
        rw [hi5, U8.cast_Usize_val_eq, hi4_eq]
      step as ⟨i6, hi6⟩
      step as ⟨slot, hslot⟩
      have hslot_ge : j.val + 3 ≤ slot.val := by omega
      have hslot_le : slot.val + 4 ≤ header.length := by omega
      step with quad_spec header slot (by omega) as ⟨next, _⟩
      step as ⟨i7, hi7⟩
      step as ⟨s, back, hs, hsl, hback⟩
      simp only [lift, bind_ok]
      step with core.slice.Slice.copy_from_slice.step_spec _ s (Array.to_slice me)
        (by simp [hsl, hi7, Array.to_slice, Slice.length]) as ⟨s2, hs2⟩
      have hlen1 : (back s2).length = header.length := by
        show (back s2).val.length = header.val.length
        rw [hback, Slice.setSlice!_val]
        simp [List.length_setSlice!]
      have hblen : (back s2).val.length = (back s2).length := rfl
      have hsame_pre : ∀ k, k < slot.val → (back s2).val[k]! = header.val[k]! := by
        intro k hk
        rw [hback, Slice.setSlice!_val]
        simp [List.getElem!_eq_getElem?_getD, List.setSlice!_getElem?_prefix _ _ _ _ hk]
      have h1_eq1 : (back s2).val[j.val + 1]! = header.val[j.val + 1]! :=
        hsame_pre (j.val + 1) (by omega)
      have h2_eq1 : (back s2).val[j.val + 2]! = header.val[j.val + 2]! :=
        hsame_pre (j.val + 2) (by omega)
      step as ⟨i8, hi8⟩
      have hi8_eq : i8.val = header.val[j.val + 2]!.val := by
        have : i8 = (back s2).val[j.val + 2]! := by
          rw [hi8, ← getElem!_pos (back s2).val i.val (by omega), hi]
        rw [this, h2_eq1]
      step as ⟨i9, hi9⟩
      step as ⟨header2, hheader2⟩
      have hlen2 : header2.length = header.length := by
        show header2.val.length = header.val.length
        rw [hheader2, Slice.set_val_eq, List.length_set]
        exact hlen1
      have h1_eq2 : header2.val[j.val + 1]! = header.val[j.val + 1]! := by
        rw [hheader2, Slice.set_val_eq, ← h1_eq1]
        have hne : i.val ≠ j.val + 1 := by omega
        simp [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne hne]
      have h2_eq2 : header2.val[j.val + 2]! = i9 := by
        rw [hheader2, Slice.set_val_eq]
        have hlt : j.val + 2 < (back s2).val.length := by omega
        simp [List.getElem!_eq_getElem?_getD, hi, List.getElem?_set_self hlt]
      step as ⟨s3, back1, hs3, hsl3, hback1⟩
      step with core.slice.Slice.copy_from_slice.step_spec _ s3 (Array.to_slice next)
        (by simp [hsl3, Array.to_slice, Slice.length]) as ⟨s5, hs5⟩
      have hlen3 : (back1 s5).length = header.length := by
        show (back1 s5).val.length = header.val.length
        rw [hback1, Slice.setSlice!_val]
        simp [List.length_setSlice!, hlen2]
      have hsame_post : ∀ k, 20 ≤ k → k < header.length →
          (back1 s5).val[k]! = header2.val[k]! := by
        intro k hk20 _
        rw [hback1, Slice.setSlice!_val]
        have hlen_s5 : s5.val.length = 4 := by
          rw [hs5]; simp [Array.to_slice]
        rw [List.getElem!_eq_getElem?_getD, List.getElem!_eq_getElem?_getD,
          List.setSlice!_getElem?_suffix header2.val s5.val 16 k (by omega)]
      have h1_eq3 : (back1 s5).val[j.val + 1]! = header.val[j.val + 1]! := by
        rw [hsame_post (j.val + 1) (by omega) (by omega), h1_eq2]
      have h2_eq3 : (back1 s5).val[j.val + 2]! = i9 := by
        rw [hsame_post (j.val + 2) (by omega) (by omega), h2_eq2]
      refine ⟨hlen3, h1_eq3, ?_, fun _ => ⟨hple, ?_⟩⟩
      · rw [h1_eq3, h2_eq3, hi9, hi8_eq]
        exact routeOptOk_step _ _ hopt hple
      · rw [h2_eq3, hi9, hi8_eq]

end RouterProofs.Effect.Options
