import FictionetLayerLink

/-! # `nd::Nd::default_router`, the one place proofs read it

Effect relations characterizing `nd.Nd.reachable_router`, `nd.Nd.any_router`,
and `nd.Nd.default_router`. Calls to `nd.Nd.routers_len` and `nd.Nd.resolved`
appear directly as callee premises without unfolding them. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link

set_option autoImplicit false

namespace LinkEffect

private theorem bind_ok_elim {α β : Type _} {m : Result α} {f : α → Result β} {y : β}
    (h : (do let x ← m; f x) = ok y) : ∃ x, m = ok x ∧ f x = ok y := by
  cases m with
  | ret a => exact ⟨a, rfl, by simpa only [Std.bind_ok] using h⟩
  | vis _ _ => simp at h
  | div => simp at h

private theorem ok_of_spec {α : Type _} {m : Result α} {P : α → Prop} (h : m ⦃ P ⦄) :
    ∃ v, m = ok v ∧ P v := by
  cases m <;> simp_all

/-- Pure inductive effect relation of `nd.Nd.reachable_router_loop`. -/
inductive ReachableRouterRun
    {M A N O N6 R6 D6 Ow OU : Type _}
    (mem : memory.Memory M A N O N6 R6 D6 Ow OU)
    (self : nd.Nd M A N O N6 R6 D6 Ow OU) (count : Usize) : Usize → U128 → Prop
  | done {at_ : Usize} :
      ¬ (at_ < count) →
      ReachableRouterRun mem self count at_ 0#u128
  | found {at_ : Usize} {routers : Slice nd.Router6} {router : nd.Router6} {mac : Std.Array U8 6#usize} :
      at_ < count →
      mem.coreconvertAsRefSelf_Routers6SliceRouter6Inst.as_ref self.routers = ok routers →
      Slice.index_usize routers at_ = ok router →
      nd.Nd.resolved mem self router.address = ok (some mac) →
      router.address ≠ 0#u128 →
      ReachableRouterRun mem self count at_ router.address
  | skip {at_ atNext : Usize} {routers : Slice nd.Router6} {router : nd.Router6}
      {resolved : Option (Std.Array U8 6#usize)} {addr : U128} :
      at_ < count →
      mem.coreconvertAsRefSelf_Routers6SliceRouter6Inst.as_ref self.routers = ok routers →
      Slice.index_usize routers at_ = ok router →
      nd.Nd.resolved mem self router.address = ok resolved →
      ((router.address != 0#u128) && resolved.isSome) = false →
      at_ + 1#usize = ok atNext →
      ReachableRouterRun mem self count atNext addr →
      ReachableRouterRun mem self count at_ addr

/-- Pure inductive effect relation of `nd.Nd.any_router_loop`. -/
inductive AnyRouterRun (routers : Slice nd.Router6) : Usize → U128 → Prop
  | done {at_ : Usize} :
      ¬ (at_ < Slice.len routers) →
      AnyRouterRun routers at_ 0#u128
  | found {at_ : Usize} {router : nd.Router6} :
      at_ < Slice.len routers →
      Slice.index_usize routers at_ = ok router →
      router.address ≠ 0#u128 →
      AnyRouterRun routers at_ router.address
  | skip {at_ atNext : Usize} {router : nd.Router6} {addr : U128} :
      at_ < Slice.len routers →
      Slice.index_usize routers at_ = ok router →
      router.address = 0#u128 →
      at_ + 1#usize = ok atNext →
      AnyRouterRun routers atNext addr →
      AnyRouterRun routers at_ addr

/-- Pure branching effect relation of `nd::Nd::default_router`. -/
inductive DefaultRouterRun
    {M A N O N6 R6 D6 Ow OU : Type _}
    (mem : memory.Memory M A N O N6 R6 D6 Ow OU)
    (self : nd.Nd M A N O N6 R6 D6 Ow OU) : U128 → Prop
  | reachable {count : Usize} {addr : U128} :
      nd.Nd.routers_len mem self = ok count →
      ReachableRouterRun mem self count 0#usize addr →
      addr ≠ 0#u128 →
      DefaultRouterRun mem self addr
  | fallback {count : Usize} {routers : Slice nd.Router6} {addr : U128} :
      nd.Nd.routers_len mem self = ok count →
      ReachableRouterRun mem self count 0#usize 0#u128 →
      mem.coreconvertAsRefSelf_Routers6SliceRouter6Inst.as_ref self.routers = ok routers →
      AnyRouterRun routers 0#usize addr →
      DefaultRouterRun mem self addr

private theorem reachable_loop_of_run
    {M A N O N6 R6 D6 Ow OU : Type _}
    (mem : memory.Memory M A N O N6 R6 D6 Ow OU)
    (self : nd.Nd M A N O N6 R6 D6 Ow OU) {count at_ : Usize} {addr : U128}
    (run : ReachableRouterRun mem self count at_ addr) :
    nd.Nd.reachable_router_loop mem self count at_ = ok addr := by
  induction run with
  | done hge =>
    conv_lhs => rw [nd.Nd.reachable_router_loop]
    simp [hge]
  | @found at_ routers router mac hlt href hidx hres hne =>
    conv_lhs => rw [nd.Nd.reachable_router_loop]
    have hne' : (router.address != 0#u128) = true := by simp [hne]
    simp only [hlt, ↓reduceIte, href, hidx, hres, Std.bind_ok, core.option.Option.is_some,
      hne', Option.isSome_some, Bool.and_true]
  | @skip at_ atNext routers router resolved addr hlt href hidx hres hfalse hadd _ ih =>
    conv_lhs => rw [nd.Nd.reachable_router_loop]
    have hfalse' : ((router.address != 0#u128) && core.option.Option.is_some resolved) = false := by
      cases resolved with
      | none => simp [core.option.Option.is_some]
      | some _ => simpa [core.option.Option.is_some] using hfalse
    simp only [hlt, ↓reduceIte, href, hidx, hres, Std.bind_ok, hfalse', Bool.false_eq_true, hadd]
    exact ih

private theorem reachable_loop_to_run
    {M A N O N6 R6 D6 Ow OU : Type _}
    (mem : memory.Memory M A N O N6 R6 D6 Ow OU)
    (self : nd.Nd M A N O N6 R6 D6 Ow OU) (count : Usize) :
    ∀ (rem : Nat) (at_ : Usize) (addr : U128),
      count.val - at_.val ≤ rem →
      nd.Nd.reachable_router_loop mem self count at_ = ok addr →
      ReachableRouterRun mem self count at_ addr := by
  intro rem
  induction rem with
  | zero =>
    intro at_ addr hrem h
    have hnot : ¬ (at_ < count) := by scalar_tac
    conv_lhs at h => rw [nd.Nd.reachable_router_loop]
    simp only [hnot, ↓reduceIte, ok.injEq] at h
    subst h
    exact .done hnot
  | succ k ih =>
    intro at_ addr hrem h
    conv_lhs at h => rw [nd.Nd.reachable_router_loop]
    by_cases hlt : at_ < count
    · simp only [hlt, ↓reduceIte] at h
      obtain ⟨routers, href, h⟩ := bind_ok_elim h
      obtain ⟨router, hidx, h⟩ := bind_ok_elim h
      obtain ⟨res, hres, h⟩ := bind_ok_elim h
      have hisSomeEq : core.option.Option.is_some res = res.isSome := by
        cases res <;> rfl
      rw [hisSomeEq] at h
      cases hcond : ((router.address != 0#u128) && res.isSome) with
      | true =>
        simp only [hcond, ↓reduceIte, ok.injEq] at h
        subst h
        simp only [Bool.and_eq_true, bne_iff_ne] at hcond
        cases res with
        | none => simp at hcond
        | some mac => exact .found hlt href hidx hres hcond.1
      | false =>
        simp only [hcond, Bool.false_eq_true, ↓reduceIte] at h
        obtain ⟨atNext, hadd, h⟩ := bind_ok_elim h
        obtain ⟨v, hv, hvv⟩ := ok_of_spec (Usize.add_spec (x := at_) (y := 1#usize) (by
          have h1 : at_.val < count.val := hlt
          have h2 : count.val ≤ Usize.max := by scalar_tac
          scalar_tac))
        rw [hv, ok.injEq] at hadd
        subst hadd
        have h1 : (1#usize : Usize).val = 1 := rfl
        exact .skip hlt href hidx hres hcond hv (ih v addr (by omega) h)
    · simp only [hlt, ↓reduceIte, ok.injEq] at h
      subst h
      exact .done hlt

private theorem any_loop_of_run {routers : Slice nd.Router6} {at_ : Usize} {addr : U128}
    (run : AnyRouterRun routers at_ addr) :
    nd.Nd.any_router_loop routers at_ = ok addr := by
  induction run with
  | done hge =>
    conv_lhs => rw [nd.Nd.any_router_loop]
    simp [hge]
  | @found at_ router hlt hidx hne =>
    conv_lhs => rw [nd.Nd.any_router_loop]
    have hne' : (router.address != 0#u128) = true := by simp [hne]
    simp only [hlt, ↓reduceIte, hidx, Std.bind_ok, hne']
  | @skip at_ atNext router addr hlt hidx hzero hadd _ ih =>
    conv_lhs => rw [nd.Nd.any_router_loop]
    simp only [hlt, ↓reduceIte, hidx, hzero, bne_self_eq_false, Bool.false_eq_true,
      hadd, Std.bind_ok]
    exact ih

private theorem any_loop_to_run (routers : Slice nd.Router6) :
    ∀ (rem : Nat) (at_ : Usize) (addr : U128),
      (Slice.len routers).val - at_.val ≤ rem →
      nd.Nd.any_router_loop routers at_ = ok addr →
      AnyRouterRun routers at_ addr := by
  intro rem
  induction rem with
  | zero =>
    intro at_ addr hrem h
    have hnot : ¬ (at_ < Slice.len routers) := by scalar_tac
    conv_lhs at h => rw [nd.Nd.any_router_loop]
    simp only [hnot, ↓reduceIte, ok.injEq] at h
    subst h
    exact .done hnot
  | succ k ih =>
    intro at_ addr hrem h
    conv_lhs at h => rw [nd.Nd.any_router_loop]
    by_cases hlt : at_ < Slice.len routers
    · simp only [hlt, ↓reduceIte] at h
      obtain ⟨router, hidx, h⟩ := bind_ok_elim h
      by_cases hne : router.address = 0#u128
      · simp only [hne, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at h
        obtain ⟨atNext, hadd, h⟩ := bind_ok_elim h
        obtain ⟨v, hv, hvv⟩ := ok_of_spec (Usize.add_spec (x := at_) (y := 1#usize) (by
          have h1 : at_.val < (Slice.len routers).val := hlt
          have h2 : (Slice.len routers).val ≤ Usize.max := by scalar_tac
          scalar_tac))
        rw [hv, ok.injEq] at hadd
        subst hadd
        have h1 : (1#usize : Usize).val = 1 := rfl
        exact .skip hlt hidx hne hv (ih v addr (by omega) h)
      · have hne' : (router.address != 0#u128) = true := by simp [hne]
        simp only [hne', ↓reduceIte, ok.injEq] at h
        subst h
        exact .found hlt hidx hne
    · simp only [hlt, ↓reduceIte, ok.injEq] at h
      subst h
      exact .done hlt

theorem default_router_to_run
    {M A N O N6 R6 D6 Ow OU : Type _}
    (mem : memory.Memory M A N O N6 R6 D6 Ow OU)
    (self : nd.Nd M A N O N6 R6 D6 Ow OU) (addr : U128)
    (h : nd.Nd.default_router mem self = ok addr) :
    DefaultRouterRun mem self addr := by
  unfold nd.Nd.default_router at h
  obtain ⟨reach, hreach, h⟩ := bind_ok_elim h
  unfold nd.Nd.reachable_router at hreach
  obtain ⟨count, hlen, hreach⟩ := bind_ok_elim hreach
  have hrRun := reachable_loop_to_run mem self count count.val 0#usize reach (by omega) hreach
  by_cases hzero : reach = 0#u128
  · subst hzero
    simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at h
    unfold nd.Nd.any_router at h
    obtain ⟨routers, href, hany⟩ := bind_ok_elim h
    exact .fallback hlen hrRun href
      (any_loop_to_run routers (Slice.len routers).val 0#usize addr (by omega) hany)
  · have hne' : (reach != 0#u128) = true := by simp [hzero]
    simp only [hne', ↓reduceIte, ok.injEq] at h
    subst h
    exact .reachable hlen hrRun hzero

theorem default_router_of_run
    {M A N O N6 R6 D6 Ow OU : Type _}
    (mem : memory.Memory M A N O N6 R6 D6 Ow OU)
    (self : nd.Nd M A N O N6 R6 D6 Ow OU) (addr : U128)
    (run : DefaultRouterRun mem self addr) :
    nd.Nd.default_router mem self = ok addr := by
  unfold nd.Nd.default_router nd.Nd.reachable_router
  cases run with
  | reachable hlen hrRun hne =>
    have hne' : (addr != 0#u128) = true := by simp [hne]
    rw [hlen, Std.bind_ok, reachable_loop_of_run mem self hrRun, Std.bind_ok]
    simp [hne']
  | fallback hlen hrRun href haRun =>
    rw [hlen, Std.bind_ok, reachable_loop_of_run mem self hrRun, Std.bind_ok]
    simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    unfold nd.Nd.any_router
    rw [href, Std.bind_ok, any_loop_of_run haRun]

/-- Characterization of `nd::Nd::default_router` in terms of `DefaultRouterRun`. -/
theorem default_router_effect
    {M A N O N6 R6 D6 Ow OU : Type _}
    (mem : memory.Memory M A N O N6 R6 D6 Ow OU)
    (self : nd.Nd M A N O N6 R6 D6 Ow OU) (addr : U128) :
    nd.Nd.default_router mem self = ok addr ↔ DefaultRouterRun mem self addr :=
  ⟨default_router_to_run mem self addr, default_router_of_run mem self addr⟩

private theorem reachable_zero_of_all_zero
    {M A N O N6 R6 D6 Ow OU : Type _}
    {mem : memory.Memory M A N O N6 R6 D6 Ow OU}
    {self : nd.Nd M A N O N6 R6 D6 Ow OU} {count at_ : Usize} {addr : U128}
    {routers : Slice nd.Router6}
    (href : mem.coreconvertAsRefSelf_Routers6SliceRouter6Inst.as_ref self.routers = ok routers)
    (hall : ∀ r ∈ routers.val, r.address = 0#u128)
    (run : ReachableRouterRun mem self count at_ addr) :
    addr = 0#u128 := by
  induction run with
  | done _ => rfl
  | @found at_ rs router _ _ href' hidx _ hne =>
    have hrs : rs = routers := Result.ok_injective (href'.symm.trans href)
    rw [hrs] at hidx
    have hmem : router ∈ routers.val := by
      unfold Slice.index_usize at hidx
      cases hg : routers.val[at_.val]? with
      | none => simp [hg] at hidx
      | some x =>
        simp [hg] at hidx
        subst hidx
        exact List.mem_of_getElem? hg
    exact absurd (hall router hmem) hne
  | skip _ _ _ _ _ _ _ ih => exact ih

private theorem any_zero_of_all_zero
    {routers : Slice nd.Router6} {at_ : Usize} {addr : U128}
    (hall : ∀ r ∈ routers.val, r.address = 0#u128)
    (run : AnyRouterRun routers at_ addr) :
    addr = 0#u128 := by
  induction run with
  | done _ => rfl
  | @found at_ router _ hidx hne =>
    have hmem : router ∈ routers.val := by
      unfold Slice.index_usize at hidx
      cases hg : routers.val[at_.val]? with
      | none => simp [hg] at hidx
      | some x =>
        simp [hg] at hidx
        subst hidx
        exact List.mem_of_getElem? hg
    exact absurd (hall router hmem) hne
  | skip _ _ _ _ _ ih => exact ih

/-- Corollary: when every slot in `self.routers` has address `0`, any successful
    `nd.Nd.default_router` call returns `0`. -/
theorem default_router_zero_of_all_zero
    {M A N O N6 R6 D6 Ow OU : Type _}
    {mem : memory.Memory M A N O N6 R6 D6 Ow OU}
    {self : nd.Nd M A N O N6 R6 D6 Ow OU} {routers : Slice nd.Router6} {addr : U128}
    (href : mem.coreconvertAsRefSelf_Routers6SliceRouter6Inst.as_ref self.routers = ok routers)
    (hall : ∀ r ∈ routers.val, r.address = 0#u128)
    (h : nd.Nd.default_router mem self = ok addr) :
    addr = 0#u128 := by
  cases default_router_to_run mem self addr h with
  | reachable _ hreach hne =>
    exact absurd (reachable_zero_of_all_zero href hall hreach) hne
  | fallback _ _ href' hany =>
    have hrs : _ = routers := Result.ok_injective (href'.symm.trans href)
    rw [hrs] at hany
    exact any_zero_of_all_zero hall hany

end LinkEffect
