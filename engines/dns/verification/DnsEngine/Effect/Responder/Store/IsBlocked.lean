import DnsEngine.Effect.Responder.Store.Scan

/-! # `Server::is_blocked`, the one place proofs read it

`is_blocked` reads the blocked arena (`rows`) and walks its first
`blocked_len` rows in order: true at the first row in the arena whose name
the name at `a` in `x` is at or below (`zones::below`); false past the last
row. `is_blocked_effect` states the walk as a `Scan` whose index steps are
`IsBlocked.Hit` and `IsBlocked.Pass`. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

namespace DnsEffect.Responder.Store

variable {M Z R B O S X : Type} (MI : responder.Memory M Z R B O S X)

/-- Blocked row `i` is in the arena and the name is at or below its name. -/
inductive IsBlocked.Hit (s : responder.Server M Z R B O S X) (x : Slice U8) (a : Usize)
    (rows : Slice responder.BlockedRow) (i : Usize) : Prop
  | mk {row : responder.BlockedRow} {o : Slice U8} (inArena : i < Slice.len rows)
      (read : Slice.index_usize rows i = ok row)
      (octets : responder.store.Server.octets MI s = ok o)
      (test : zones.below x a o row.name = ok true)

/-- Blocked row `i` is past the arena, or the name is not at or below its name. -/
inductive IsBlocked.Pass (s : responder.Server M Z R B O S X) (x : Slice U8) (a : Usize)
    (rows : Slice responder.BlockedRow) (i : Usize) : Prop
  | outside (past : ¬ i < Slice.len rows)
  | miss {row : responder.BlockedRow} {o : Slice U8} (inArena : i < Slice.len rows)
      (read : Slice.index_usize rows i = ok row)
      (octets : responder.store.Server.octets MI s = ok o)
      (test : zones.below x a o row.name = ok false)

/-- The walk of `is_blocked` over the arena `rows` from row `i`. -/
def IsBlocked (s : responder.Server M Z R B O S X) (x : Slice U8) (a : Usize)
    (rows : Slice responder.BlockedRow) : Usize → Bool → Prop :=
  Scan s.blocked_len.val (IsBlocked.Pass MI s x a rows)
    (fun i v => v = true ∧ IsBlocked.Hit MI s x a rows i) false

private theorem is_blocked_step (s : responder.Server M Z R B O S X) (x : Slice U8) (a : Usize)
    (rows : Slice responder.BlockedRow) (i : Usize) (v : Bool) (hi : i.val < s.blocked_len.val) :
    responder.store.Server.is_blocked_loop MI s.zones_len s.records_len s.blocked_len
        s.octets_len s.config s.truncate s.arenas.zones s.arenas.records s.arenas.blocked s.arenas.octets
        s.arenas.stage s.arenas.sections s.scratch x a rows i = ok v ↔
      (v = true ∧ IsBlocked.Hit MI s x a rows i) ∨
        (∃ i1 : Usize, ScanPast (IsBlocked.Pass MI s x a rows) i i1 (
          responder.store.Server.is_blocked_loop MI s.zones_len s.records_len s.blocked_len
            s.octets_len s.config s.truncate s.arenas.zones s.arenas.records s.arenas.blocked
            s.arenas.octets s.arenas.stage s.arenas.sections s.scratch x a rows i1 = ok v)) := by
  obtain ⟨i1, hi1, hi1v⟩ := usize_succ_lt i s.blocked_len hi
  have hlt : i < s.blocked_len := by scalar_tac
  rw [responder.store.Server.is_blocked_loop]
  simp only [hlt, ↓reduceIte]
  constructor
  · intro h
    by_cases hin : i < Slice.len rows
    · rw [ite_yes hin] at h
      obtain ⟨row, hrow, h⟩ := bind_ok_iff.mp h
      obtain ⟨o, ho, h⟩ := bind_ok_iff.mp h
      obtain ⟨b, hb, h⟩ := bind_ok_iff.mp h
      cases b
      · rw [ite_no Bool.false_ne_true] at h
        obtain ⟨j, hj, h⟩ := bind_ok_iff.mp h
        rw [hi1] at hj
        have hj' := DnsEffect.Lib.ok_inj hj
        subst hj'
        exact Or.inr ⟨i1, { pass := IsBlocked.Pass.miss hin hrow ho hb, succ := hi1v, rest := h }⟩
      · rw [ite_yes rfl] at h
        exact Or.inl ⟨(DnsEffect.Lib.ok_inj h).symm, IsBlocked.Hit.mk hin hrow ho hb⟩
    · rw [ite_no hin] at h
      obtain ⟨j, hj, h⟩ := bind_ok_iff.mp h
      rw [hi1] at hj
      have hj' := DnsEffect.Lib.ok_inj hj
      subst hj'
      exact Or.inr ⟨i1, { pass := IsBlocked.Pass.outside hin, succ := hi1v, rest := h }⟩
  · rintro (⟨rfl, hit⟩ | ⟨j, hpast⟩)
    · cases hit with
      | mk hin hrow ho hb =>
        simp only [ite_yes hin, hrow, bind_ok, ho, hb, ↓reduceIte]
    · have pass := hpast.pass; have hj := hpast.succ; have hf := hpast.rest
      have he : j = i1 := usize_eq (hj.trans hi1v.symm)
      subst he
      cases pass with
      | outside hin =>
        simp only [ite_no hin, hi1, bind_ok, hf]
      | miss hin hrow ho hb =>
        simp only [ite_yes hin, hrow, bind_ok, ho, hb, Bool.false_eq_true, ↓reduceIte, hi1, hf]

private theorem is_blocked_stop (s : responder.Server M Z R B O S X) (x : Slice U8) (a : Usize)
    (rows : Slice responder.BlockedRow) (i : Usize) (hi : s.blocked_len.val ≤ i.val) :
    responder.store.Server.is_blocked_loop MI s.zones_len s.records_len s.blocked_len
        s.octets_len s.config s.truncate s.arenas.zones s.arenas.records s.arenas.blocked s.arenas.octets
        s.arenas.stage s.arenas.sections s.scratch x a rows i = ok false := by
  rw [responder.store.Server.is_blocked_loop]
  have : ¬ i < s.blocked_len := by simp only [UScalar.lt_equiv]; omega
  simp [this]

/-- The effect of `Server::is_blocked`: the arena's view, then its walk from row 0. -/
theorem is_blocked_effect (s : responder.Server M Z R B O S X) (x : Slice U8) (a : Usize)
    (v : Bool) :
    responder.store.Server.is_blocked MI s x a = ok v ↔
      ∃ rows, MI.coreconvertAsRefSelf_BlockedSliceBlockedRowInst.as_ref s.arenas.blocked = ok rows ∧
        IsBlocked MI s x a rows 0#usize v := by
  have walk := fun rows => scan_effect s.blocked_len.val (IsBlocked.Pass MI s x a rows)
    (fun i v => v = true ∧ IsBlocked.Hit MI s x a rows i) false
    (fun i => responder.store.Server.is_blocked_loop MI s.zones_len s.records_len s.blocked_len
        s.octets_len s.config s.truncate s.arenas.zones s.arenas.records s.arenas.blocked s.arenas.octets
        s.arenas.stage s.arenas.sections s.scratch x a rows i)
    (fun i v hi => is_blocked_step MI s x a rows i v hi)
    (fun i hi => is_blocked_stop MI s x a rows i hi) 0#usize v
  unfold responder.store.Server.is_blocked
  constructor
  · intro h
    obtain ⟨rows, hr, h⟩ := bind_ok_iff.mp h
    exact ⟨rows, hr, (walk rows).mp h⟩
  · rintro ⟨rows, hr, h⟩
    rw [hr, bind_ok]
    exact (walk rows).mpr h

end DnsEffect.Responder.Store
