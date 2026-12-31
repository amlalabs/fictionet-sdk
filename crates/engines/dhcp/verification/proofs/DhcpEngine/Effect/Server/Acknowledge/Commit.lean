import DhcpEngine.Lemmas.Server.Lib
import DhcpEngine.Lemmas.Server.Select.Items

/-! # `acknowledge::State::commit`, the one place proofs read it

`commit slot binding`: when `slot < bindings_len`, unmarks the overwritten
row's live and recorded marks (`unmark_live`, `unmark_recorded`); writes
`binding` into row `slot` of the bindings arena (`Slice.update`); grows
`bindings_len` by one when `slot = bindings_len`; and marks `binding` in the
places arena (`mark_binding`).

Form: branching (two outcomes: `overwrite` and `grow`). `CommitRun` has one
constructor per outcome and `commit_effect` is the iff. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp
open DhcpServerEffect

set_option autoImplicit false

namespace DhcpServerAck

variable {M B O D Pl J Po Va Pa Cl Cs Su : Type}

/-- A run of `commit`, one constructor per outcome. -/
inductive CommitRun (inst : server.Memory M B O D Pl J Po Va Pa Cl Cs Su)
    (s : server.State M B O D Pl J Po Va Pa Cl Cs Su) (config : server.config.Config)
    (slot : Usize) (nb : server.Binding) : server.State M B O D Pl J Po Va Pa Cl Cs Su → Prop
  /-- `slot < bindings_len`: old row unmarked, overwritten, new binding marked. -/
  | overwrite {s1 s2 s3 : server.State M B O D Pl J Po Va Pa Cl Cs Su}
      {sb sb' : Slice server.Binding} {back : Slice server.Binding → B}
      (in_use : slot < s.bindings_len)
      (unmark_live : server.upkeep.State.unmark_live inst s config slot = ok s1)
      (unmark_rec : server.upkeep.State.unmark_recorded inst s1 config slot = ok s2)
      (view : inst.coreconvertAsMutSelf_BindingsSliceBindingInst.as_mut s2.bindings =
        ok (sb, back))
      (updated : Slice.update sb slot nb = ok sb')
      (not_end : slot ≠ s2.bindings_len)
      (marked : server.upkeep.State.mark_binding inst
        { s2 with bindings := back sb' } config nb = ok s3) :
      CommitRun inst s config slot nb s3
  /-- `slot = bindings_len`: written at the end, `bindings_len` incremented,
  new binding marked. -/
  | grow {s3 : server.State M B O D Pl J Po Va Pa Cl Cs Su}
      {sb sb' : Slice server.Binding} {back : Slice server.Binding → B} {n : Usize}
      (at_end : slot = s.bindings_len)
      (view : inst.coreconvertAsMutSelf_BindingsSliceBindingInst.as_mut s.bindings =
        ok (sb, back))
      (updated : Slice.update sb slot nb = ok sb')
      (count : s.bindings_len + 1#usize = ok n)
      (marked : server.upkeep.State.mark_binding inst
        { s with bindings_len := n, bindings := back sb' } config nb = ok s3) :
      CommitRun inst s config slot nb s3
  /-- `slot > bindings_len` (unreachable in invariant runs, included for exact iff):
  written without unmarking or growing. -/
  | past {s3 : server.State M B O D Pl J Po Va Pa Cl Cs Su}
      {sb sb' : Slice server.Binding} {back : Slice server.Binding → B}
      (not_lt : ¬ slot < s.bindings_len)
      (not_eq : slot ≠ s.bindings_len)
      (view : inst.coreconvertAsMutSelf_BindingsSliceBindingInst.as_mut s.bindings =
        ok (sb, back))
      (updated : Slice.update sb slot nb = ok sb')
      (marked : server.upkeep.State.mark_binding inst
        { s with bindings := back sb' } config nb = ok s3) :
      CommitRun inst s config slot nb s3
  /-- `slot < bindings_len` but `slot = s2.bindings_len` (unreachable when `unmark`
  keeps `bindings_len`, included for exact iff). -/
  | overwrite_grow {s1 s2 s3 : server.State M B O D Pl J Po Va Pa Cl Cs Su}
      {sb sb' : Slice server.Binding} {back : Slice server.Binding → B} {n : Usize}
      (in_use : slot < s.bindings_len)
      (unmark_live : server.upkeep.State.unmark_live inst s config slot = ok s1)
      (unmark_rec : server.upkeep.State.unmark_recorded inst s1 config slot = ok s2)
      (view : inst.coreconvertAsMutSelf_BindingsSliceBindingInst.as_mut s2.bindings =
        ok (sb, back))
      (updated : Slice.update sb slot nb = ok sb')
      (at_end : slot = s2.bindings_len)
      (count : s2.bindings_len + 1#usize = ok n)
      (marked : server.upkeep.State.mark_binding inst
        { s2 with bindings_len := n, bindings := back sb' } config nb =
          ok s3) :
      CommitRun inst s config slot nb s3

private theorem commit_mpr_tail (inst : server.Memory M B O D Pl J Po Va Pa Cl Cs Su)
    (s0 : server.State M B O D Pl J Po Va Pa Cl Cs Su) (config : server.config.Config)
        (slot : Usize) (nb : server.Binding)
    (s' : server.State M B O D Pl J Po Va Pa Cl Cs Su)
    (sb sb' : Slice server.Binding) (back : Slice server.Binding → B)
    (hv : inst.coreconvertAsMutSelf_BindingsSliceBindingInst.as_mut s0.bindings =
      ok (sb, back))
    (hup : Slice.update sb slot nb = ok sb')
    (hstep : (do
      let i10 ← if slot = s0.bindings_len then s0.bindings_len + 1#usize else ok s0.bindings_len
      server.upkeep.State.mark_binding inst
        { s0 with
            bindings_len := i10
            bindings := back sb' } config nb) = ok s') :
    (do
      let (s8, as_mut_back) ←
        inst.coreconvertAsMutSelf_BindingsSliceBindingInst.as_mut s0.bindings
      let s9 ← s8.update slot nb
      let i10 ← if slot = s0.bindings_len then s0.bindings_len + 1#usize else ok s0.bindings_len
      server.upkeep.State.mark_binding inst
        { s0 with
            bindings_len := i10
            bindings := as_mut_back s9 } config nb) = ok s' := by
  rw [bind_pair _ _ _ _ hv, hup, bind_ok]
  exact hstep

/-- The effect lemma of `acknowledge::State::commit`. -/
theorem commit_effect (inst : server.Memory M B O D Pl J Po Va Pa Cl Cs Su)
    (s : server.State M B O D Pl J Po Va Pa Cl Cs Su) (config : server.config.Config)
    (slot : Usize) (nb : server.Binding) (s' : server.State M B O D Pl J Po Va Pa Cl Cs Su) :
    server.acknowledge.State.commit inst s config slot nb = ok s' ↔ CommitRun inst s config slot nb
        s' := by
  unfold server.acknowledge.State.commit
  constructor
  · intro h
    by_cases hlt : slot < s.bindings_len
    · simp only [hlt, ↓reduceIte] at h
      obtain ⟨s2, htup, h⟩ := bind_ok_iff.1 h
      obtain ⟨s1, hu1, hu2⟩ := bind_ok_iff.1 htup
      obtain ⟨⟨sb, back⟩, hv, h⟩ := bind_ok_iff.1 h
      obtain ⟨sb', hup, h⟩ := bind_ok_iff.1 h
      by_cases he : slot = s2.bindings_len
      · simp only [he, ↓reduceIte] at h
        obtain ⟨n, hn, h⟩ := bind_ok_iff.1 h
        exact .overwrite_grow hlt hu1 hu2 hv hup he hn h
      · simp only [he, ↓reduceIte, bind_ok] at h
        exact .overwrite hlt hu1 hu2 hv hup he h
    · simp only [hlt, ↓reduceIte, bind_ok] at h
      obtain ⟨⟨sb, back⟩, hv, h⟩ := bind_ok_iff.1 h
      obtain ⟨sb', hup, h⟩ := bind_ok_iff.1 h
      by_cases he : slot = s.bindings_len
      · simp only [he, ↓reduceIte] at h
        obtain ⟨n, hn, h⟩ := bind_ok_iff.1 h
        exact .grow he hv hup hn h
      · simp only [he, ↓reduceIte, bind_ok] at h
        exact .past hlt he hv hup h
  · intro hr
    cases hr with
    | overwrite hlt hu1 hu2 hv hup he hm =>
      simp only [hlt, ↓reduceIte, hu1, bind_ok, hu2]
      exact commit_mpr_tail _ _ _ _ _ _ _ _ _ hv hup
          (by simp only [he, ↓reduceIte, bind_ok]; exact hm)
    | grow he hv hup hn hm =>
      have hlt : ¬ slot < s.bindings_len := by
        subst he
        exact fun h => by have := (UScalar.lt_equiv _ _).1 h; omega
      simp only [hlt, ↓reduceIte, bind_ok]
      exact commit_mpr_tail _ _ _ _ _ _ _ _ _ hv hup
        (by simp only [he, ↓reduceIte, hn, bind_ok]; exact hm)
    | past hlt he hv hup hm =>
      simp only [hlt, ↓reduceIte, bind_ok]
      exact commit_mpr_tail _ _ _ _ _ _ _ _ _ hv hup
          (by simp only [he, ↓reduceIte, bind_ok]; exact hm)
    | overwrite_grow hlt hu1 hu2 hv hup he hn hm =>
      simp only [hlt, ↓reduceIte, hu1, bind_ok, hu2]
      exact commit_mpr_tail _ _ _ _ _ _ _ _ _ hv hup
        (by simp only [he, ↓reduceIte, hn, bind_ok]; exact hm)

end DhcpServerAck
