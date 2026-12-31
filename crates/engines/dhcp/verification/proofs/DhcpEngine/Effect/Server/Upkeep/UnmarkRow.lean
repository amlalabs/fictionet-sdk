import DhcpEngine.Record.Address
import DhcpEngine.Effect.Server.Upkeep.Mark
import CoreProofs.Lemmas.Loop.For

/-! # The loops of `upkeep` that unmark rows

Each walks a table of the state, asks one question of every row and marks the address of the
rows that say yes (`UnmarkRow`). The mark changes `places` alone, so the count of rows stays
(`unmark_rows`). -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp
open DhcpAddress (num)

set_option autoImplicit false

namespace DhcpServerUpkeep

variable {M B O D Pl J Po Va Pa Cl Cs Su Row : Type}

/-- One row of a loop that marks `m` on the addresses of the rows for which `ends` says yes. -/
inductive UnmarkRow (inst : server.Memory M B O D Pl J Po Va Pa Cl Cs Su)
    (config : server.config.Config)
    (rowsOf : server.State M B O D Pl J Po Va Pa Cl Cs Su → Result (Slice Row))
    (address : Row → core.net.ip_addr.Ipv4Addr) (ends : Row → Result Bool)
    (m : server.places.Mark) (i : Usize) (s : server.State M B O D Pl J Po Va Pa Cl Cs Su) :
    server.State M B O D Pl J Po Va Pa Cl Cs Su → Prop
  | ended {rows : Slice Row} {x : Row} {s' : server.State M B O D Pl J Po Va Pa Cl Cs Su}
      (view : rowsOf s = ok rows) (read : Slice.index_usize rows i = ok x)
      (yes : ends x = ok true)
      (marked : server.upkeep.State.mark inst s config (num (address x)) m = ok s') :
      UnmarkRow inst config rowsOf address ends m i s s'
  | kept {rows : Slice Row} {x : Row} (view : rowsOf s = ok rows)
      (read : Slice.index_usize rows i = ok x) (no : ends x = ok false) :
      UnmarkRow inst config rowsOf address ends m i s s

/-- A run of such a loop from row `i`: `loop` answers the fields `out` of the last state. -/
theorem unmark_rows {inst : server.Memory M B O D Pl J Po Va Pa Cl Cs Su}
    {config : server.config.Config}
    {rowsOf : server.State M B O D Pl J Po Va Pa Cl Cs Su → Result (Slice Row)}
    {address : Row → core.net.ip_addr.Ipv4Addr} {ends : Row → Result Bool}
    {m : server.places.Mark} {β : Type}
    (loop : server.State M B O D Pl J Po Va Pa Cl Cs Su → Usize → Result β)
    (count : server.State M B O D Pl J Po Va Pa Cl Cs Su → Usize)
    (out : server.State M B O D Pl J Po Va Pa Cl Cs Su → β)
    (keeps : ∀ s p, count { s with places := p } = count s)
    (round : ∀ s i, loop s i =
      if i < count s then do
        let rows ← rowsOf s
        let x ← Slice.index_usize rows i
        let b ← ends x
        let s' ← if b then server.upkeep.State.mark inst s config (num (address x)) m else ok s
        let i1 ← i + 1#usize
        loop s' i1
      else ok (out s)) :
    ∀ i s r, loop s i = ok r ↔
      ∃ last, Loop.LoopFold (count s) (UnmarkRow inst config rowsOf address ends m) i s last ∧
        r = out last := by
  intro i s r
  have same : ∀ {j t t'}, UnmarkRow inst config rowsOf address ends m j t t' →
      count t' = count t := by
    intro j t t' h
    cases h with
    | ended _ _ _ marked => cases (mark_effect inst t config _ m t').1 marked with
      | marked => exact keeps ..
    | kept => rfl
  generalize hk : (count s).val - i.val = k
  induction k generalizing i s with
  | zero =>
    have past : ¬ i.val < (count s).val := by omega
    rw [round, ite_eq_right (fun h => past ((UScalar.lt_equiv _ _).1 h)), ok.injEq]
    constructor
    · exact fun h => ⟨s, .done past, h.symm⟩
    · rintro ⟨last, run, rfl⟩
      cases run with
      | done => rfl
      | step below => exact absurd below past
  | succ k ih =>
    have below : i.val < (count s).val := by omega
    obtain ⟨i1, hi1, hv⟩ := Loop.loopIndex_next i _ below
    rw [round, ite_eq_left ((UScalar.lt_equiv _ _).2 below)]
    simp only [hi1, bind_ok]
    have next : ∀ {t}, UnmarkRow inst config rowsOf address ends m i s t →
        (loop t i1 = ok r ↔ ∃ last,
          Loop.LoopFold (count s) (UnmarkRow inst config rowsOf address ends m) i1 t last ∧
            r = out last) := fun st => by
      rw [← same st]
      exact ih i1 _ (by rw [same st]; omega)
    constructor
    · intro h
      obtain ⟨rows, view, h⟩ := Library.bind_eq_ok.1 h
      obtain ⟨x, read, h⟩ := Library.bind_eq_ok.1 h
      obtain ⟨b, hb, h⟩ := Library.bind_eq_ok.1 h
      obtain ⟨t, ht, h⟩ := Library.bind_eq_ok.1 h
      have st : UnmarkRow inst config rowsOf address ends m i s t := by
        cases b with
        | true => exact .ended view read hb ht
        | false => cases Library.ok_inj ht; exact .kept view read hb
      obtain ⟨last, run, hr⟩ := (next st).1 h
      exact ⟨last, .step below st hi1 run, hr⟩
    · rintro ⟨last, run, hr⟩
      cases run with
      | done past => exact absurd below past
      | step _ st inc run =>
        cases Library.ok_inj (hi1.symm.trans inc)
        have h := (next st).2 ⟨last, run, hr⟩
        cases st with
        | ended view read yes marked =>
          simp only [view, read, yes, marked, bind_ok, ↓reduceIte, h]
        | kept view read no => simp only [view, read, no, bind_ok, Bool.false_eq_true, ↓reduceIte,
          h]

end DhcpServerUpkeep
