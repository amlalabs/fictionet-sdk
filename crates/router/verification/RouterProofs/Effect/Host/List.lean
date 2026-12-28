import FictionetRouter.Groups.host_List_add_loop
import FictionetRouter.Groups.host_List_add_all_loop
import RouterProofs.Effect.Kinds.Total
import CoreProofs.Lemmas.Loop.For

/-! # Totality and length invariant of `host::List`

`host.List.add` and `host.List.add_all` always return without panicking while
`list.len ≤ 8`, and preserve `list.len ≤ 8`. -/

open Aeneas Aeneas.Std Result fictionet_router

set_option autoImplicit false

namespace RouterProofs.Effect.Host

theorem list_add_loop_ok (self : host.List) (new : fictionet_core.addresses.Cidr)
    («at» : Usize) (hlen : self.len.val ≤ 8) :
    ∃ r a len', host.List.add_loop self new «at» = ok (r, a, len') ∧ len'.val ≤ 8 := by
  generalize hk : self.len.val - «at».val = k
  induction k using Nat.strong_induction_on generalizing «at» with
  | _ k ih =>
    subst hk
    rw [host.List.add_loop.eq_def]
    by_cases hlt : «at» < self.len
    · rw [ite_eq_left hlt]
      have hatLt : «at».val < self.len.val := hlt
      obtain ⟨ic, hic⟩ := Loop.loopIndex_ok self.cidrs «at» (by scalar_tac)
      obtain ⟨eq, heq⟩ := Kinds.same_ok ic.address new.address
      simp only [hic, fictionet_core.addresses.Cidr.impl.address, heq, Std.bind_ok]
      cases eq with
      | true => exact ⟨.Ok (), self.cidrs, self.len, rfl, hlen⟩
      | false =>
        obtain ⟨at1, hat1, hat1v⟩ := Loop.loopIndex_next «at» self.len hatLt
        simp only [hat1, Std.bind_ok]
        exact ih (self.len.val - at1.val) (by omega) at1 rfl
    · rw [ite_eq_right hlt]
      simp only [lift, Std.bind_ok]
      have hsliceLen : (Slice.len (Array.to_slice self.cidrs)).val = 8 := by
        simp [Slice.len, Array.to_slice]
      by_cases hfull : self.len >= Slice.len (Array.to_slice self.cidrs)
      · rw [ite_eq_left hfull]
        exact ⟨.Err .Address, self.cidrs, self.len, rfl, hlen⟩
      · rw [ite_eq_right hfull]
        have hlenLt : self.len.val < 8 := by
          have : ¬ self.len.val ≥ (Slice.len (Array.to_slice self.cidrs)).val := hfull
          omega
        obtain ⟨a, ha, -⟩ := Library.ok_of_spec (Array.update_spec self.cidrs self.len new (by scalar_tac))
        obtain ⟨i1, hi1, hi1v⟩ := Library.ok_of_spec
          (UScalar.add_spec (x := self.len) (y := 1#usize) (by scalar_tac))
        exact ⟨.Ok (), a, i1, by simp [ha, hi1], by scalar_tac⟩

theorem list_add_ok (self : host.List) (new : fictionet_core.addresses.Cidr)
    (hlen : self.len.val ≤ 8) :
    ∃ r self', host.List.add self new = ok (r, self') ∧ self'.len.val ≤ 8 := by
  unfold host.List.add
  obtain ⟨r, a, len', hloop, hlen'⟩ := list_add_loop_ok self new 0#usize hlen
  exact ⟨r, { cidrs := a, len := len' }, by simp [hloop], hlen'⟩

theorem list_add_all_loop_ok (self : host.List) (own : Slice fictionet_core.addresses.Cidr)
    («at» : Usize) (hlen : self.len.val ≤ 8) :
    ∃ r self', host.List.add_all_loop self own «at» = ok (r, self') ∧ self'.len.val ≤ 8 := by
  generalize hk : own.length - «at».val = k
  induction k using Nat.strong_induction_on generalizing self «at» with
  | _ k ih =>
    subst hk
    rw [host.List.add_all_loop.eq_def]
    by_cases hlt : «at» < Slice.len own
    · rw [ite_eq_left hlt]
      have hatLt : «at».val < own.length := by
        have h1 : «at».val < (Slice.len own).val := hlt
        have h2 : (Slice.len own).val = own.length := by simp [Slice.len]
        omega
      obtain ⟨gc, hgc, -⟩ := Library.ok_of_spec (Slice.index_usize_spec own «at» hatLt)
      obtain ⟨ll, hll⟩ := Kinds.is_link_local_ok gc.address
      simp only [hgc, fictionet_core.addresses.Cidr.impl.address, hll, Std.bind_ok]
      cases ll with
      | true =>
        obtain ⟨at1, hat1, hat1v⟩ := Loop.loopIndex_next «at» (Slice.len own) hlt
        simp only [↓reduceIte, hat1, Std.bind_ok]
        exact ih (own.length - at1.val) (by omega) self at1 hlen rfl
      | false =>
        obtain ⟨r, self1, hadd, hlen1⟩ := list_add_ok self gc hlen
        simp only [Bool.false_eq_true, ↓reduceIte, hadd, Std.bind_ok]
        cases r with
        | Ok u =>
          obtain ⟨at1, hat1, hat1v⟩ := Loop.loopIndex_next «at» (Slice.len own) hlt
          obtain ⟨r', self', hih, hlen'⟩ := ih (own.length - at1.val) (by omega) self1 at1 hlen1 rfl
          exact ⟨r', self', by simp [core.result.Result.Insts.CoreOpsTry.branch, hat1, hih], hlen'⟩
        | Err e =>
          exact ⟨.Err e, self1, by
            simp [core.result.Result.Insts.CoreOpsTry.branch,
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
              core.convert.FromSame.from], hlen1⟩
    · rw [ite_eq_right hlt]
      exact ⟨.Ok (), self, rfl, hlen⟩

theorem list_add_all_ok {D : Type} (self : host.List) (used : interface.Used D)
    (hlen : self.len.val ≤ 8) (hown : ∃ own, interface.Used.impl.own used = ok own) :
    ∃ r self', host.List.add_all self used = ok (r, self') ∧ self'.len.val ≤ 8 := by
  unfold host.List.add_all
  obtain ⟨own, hown⟩ := hown
  rw [hown, Std.bind_ok]
  exact list_add_all_loop_ok self own 0#usize hlen

end RouterProofs.Effect.Host
