import FictionetEngineDhcp.Groups.server_places_Found
import DhcpEngine.Record.Server.View
import DhcpEngine.Lemmas.Server.Lib
import CoreProofs.Lemmas.Loop.For
import FictionetEngineDhcp.Groups.server_places_find_loop

/-! # `places::find`, the one place proofs read it

`find pools a`: scans `pools` for the first pool with `p.first ≤ a ≤ p.last`,
returning `{ pool := i, row := base + (a - p.first) }` or `none`.

Form: search loop (`Loop.LoopFirst` via `Loop.loopSearch_iff`).
`find_effect` is the only proof that unfolds `server.places.find` or
`server.places.find_loop`. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp
open DhcpServerView

set_option autoImplicit false

namespace DhcpServerPlaces

/-- `poolSum` distributes over list append. -/
theorem poolSum_append (a b : List server.config.PoolRow) :
    poolSum (a ++ b) = poolSum a + poolSum b := by
  simp [poolSum, List.map_append, List.sum_append]

/-- `poolSum` of a prefix is at most `poolSum` of the whole list. -/
theorem poolSum_take_le (l : List server.config.PoolRow) (i : Nat) :
    poolSum (l.take i) ≤ poolSum l := by
  have h := congrArg poolSum (List.take_append_drop i l)
  rw [poolSum_append] at h
  omega

/-- Cumulative address count of the first `i` pools, as a `Usize`. -/
def poolBase (pools : Slice server.config.PoolRow) (i : Nat)
    (hsum : poolSum pools.val ≤ Usize.max) : Usize :=
  UScalar.ofNatCore (poolSum (pools.val.take i)) (by
    have hle := poolSum_take_le pools.val i
    scalar_tac)

theorem poolBase_val (pools : Slice server.config.PoolRow) (i : Nat)
    (hsum : poolSum pools.val ≤ Usize.max) :
    (poolBase pools i hsum).val = poolSum (pools.val.take i) :=
  UScalar.ofNatCore_val_eq _

theorem poolBase_zero (pools : Slice server.config.PoolRow)
    (hsum : poolSum pools.val ≤ Usize.max) :
    poolBase pools 0 hsum = 0#usize :=
  UScalar.eq_of_val_eq (by rw [poolBase_val]; rfl)

theorem poolSum_take_succ (l : List server.config.PoolRow) (i : Nat) (hi : i < l.length) :
    poolSum (l.take (i + 1)) = poolSum (l.take i) +
      (if (l[i]'hi).first.val ≤ (l[i]'hi).last.val then
        (l[i]'hi).last.val + 1 - (l[i]'hi).first.val else 0) := by
  rw [List.take_succ_eq_append_getElem hi, poolSum_append]
  simp [poolSum]

/-- Pool `i` matches `a` with result `r`. -/
inductive FindHit (pools : Slice server.config.PoolRow) (a : U32)
    (hsum : poolSum pools.val ≤ Usize.max) : Usize → Option server.places.Found → Prop
  | hit {i row : Usize} {p : server.config.PoolRow}
      (read : Slice.index_usize pools i = ok p)
      (in_range : p.first.val ≤ a.val ∧ a.val ≤ p.last.val)
      (row_val : row.val = (poolBase pools i.val hsum).val + (a.val - p.first.val)) :
      FindHit pools a hsum i (some { pool := i, row := row })

/-- Pool `i` does not match `a`. -/
inductive FindSkip (pools : Slice server.config.PoolRow) (a : U32) : Usize → Prop
  | skip {i : Usize} {p : server.config.PoolRow}
      (read : Slice.index_usize pools i = ok p)
      (out_of_range : ¬ (p.first.val ≤ a.val ∧ a.val ≤ p.last.val)) :
      FindSkip pools a i

private theorem find_loop_effect (pools : Slice server.config.PoolRow) (a : U32)
    (hsum : poolSum pools.val ≤ Usize.max) :
    ∀ start r,
      server.places.find_loop pools a (poolBase pools start.val hsum) start = ok r ↔
        Loop.LoopFirst (Slice.len pools) (FindSkip pools a) (FindHit pools a hsum) none start r :=
            by
  apply Loop.loopSearch_iff
    (fun i => server.places.find_loop pools a (poolBase pools i.val hsum) i)
    (Slice.len pools) (FindSkip pools a) (FindHit pools a hsum) none
  · intro i r hge
    rw [server.places.find_loop]
    have hnot : ¬ (i < Slice.len pools) := fun h => hge ((UScalar.lt_equiv _ _).1 h)
    simp only [hnot, ↓reduceIte, ok.injEq, eq_comm]
  · intro i i1 r hlt hi1
    have hlt' : i < Slice.len pools := (UScalar.lt_equiv _ _).2 hlt
    have hi : i.val < pools.val.length := by simpa [Slice.len_val, Slice.length] using hlt
    have hi1v : i1.val = i.val + 1 := by
      have ⟨_, hz, hv⟩ := Loop.loopIndex_next i (Slice.len pools) hlt
      rw [hz] at hi1; cases Library.ok_inj hi1; exact hv
    set p := pools.val[i.val]'hi
    have hp : Slice.index_usize pools i = ok p := DhcpServerEffect.index_ok pools i hi
    have hsum_step := poolSum_take_succ pools.val i.val hi
    have hsum_le : poolSum (pools.val.take (i.val + 1)) ≤ Usize.max :=
      le_trans (poolSum_take_le pools.val (i.val + 1)) hsum
    rw [server.places.find_loop]
    simp only [hlt', ↓reduceIte, hp, bind_ok]
    by_cases hne : p.first ≤ p.last
    · have hne' : p.first.val ≤ p.last.val := (UScalar.le_equiv _ _).1 hne
      simp only [p, hne', ↓reduceIte] at hsum_step
      simp only [hne, ↓reduceIte]
      by_cases hin : p.first.val ≤ a.val ∧ a.val ≤ p.last.val
      · have hcond : ((p.first <= a) && (a <= p.last)) = true := by
          simp [(UScalar.le_equiv _ _).2 hin.1, (UScalar.le_equiv _ _).2 hin.2]
        simp only [hcond, ↓reduceIte]
        obtain ⟨d, hd, hdv, -⟩ := Library.ok_of_spec
          (UScalar.sub_spec (x := a) (y := p.first) (by scalar_tac))
        have hdc : (UScalar.cast .Usize d).val = a.val - p.first.val := by
          rw [Library.cast_u32_usize_val]; exact hdv
        have hbv : (poolBase pools i.val hsum).val = poolSum (pools.val.take i.val) :=
          poolBase_val pools i.val hsum
        obtain ⟨row, hrow, hrowv⟩ := Library.ok_of_spec
          (UScalar.add_spec (x := poolBase pools i.val hsum) (y := UScalar.cast .Usize d)
            (by scalar_tac))
        rw [hd, bind_ok, lift, bind_ok, hrow, bind_ok]
        constructor
        · intro hr
          cases Library.ok_inj hr
          exact Or.inl (.hit hp hin (by omega))
        · rintro (hh | ⟨hs, -⟩)
          · match hh with
            | .hit (read := hp') (row_val := hrv') .. =>
              cases Library.ok_inj (hp.symm.trans hp')
              congr 1; congr 1; congr 1
              exact UScalar.eq_of_val_eq (by omega)
          · match hs with
            | .skip (read := hp') (out_of_range := hout) .. =>
              cases Library.ok_inj (hp.symm.trans hp')
              exact absurd hin hout
      · have hcond : ((p.first <= a) && (a <= p.last)) = false := by
          by_cases h1 : p.first.val ≤ a.val
          · have h2 : ¬ (a.val ≤ p.last.val) := fun h2 => hin ⟨h1, h2⟩
            have h2' : ¬ (a ≤ p.last) := fun h => h2 ((UScalar.le_equiv _ _).1 h)
            simp [h2']
          · have h1' : ¬ (p.first ≤ a) := fun h => h1 ((UScalar.le_equiv _ _).1 h)
            simp [h1']
        simp only [hcond, Bool.false_eq_true, ↓reduceIte]
        obtain ⟨d, hd, hdv, -⟩ := Library.ok_of_spec
          (UScalar.sub_spec (x := p.last) (y := p.first) (by scalar_tac))
        have hdc : (UScalar.cast .Usize d).val = p.last.val - p.first.val := by
          rw [Library.cast_u32_usize_val]; exact hdv
        have hbv : (poolBase pools i.val hsum).val = poolSum (pools.val.take i.val) :=
          poolBase_val pools i.val hsum
        obtain ⟨c1, hc1, hc1v⟩ := Library.ok_of_spec
          (UScalar.add_spec (x := UScalar.cast .Usize d) (y := 1#usize) (by scalar_tac))
        obtain ⟨b1, hb1, hb1v⟩ := Library.ok_of_spec
          (UScalar.add_spec (x := poolBase pools i.val hsum) (y := c1) (by scalar_tac))
        have hb1_eq : b1 = poolBase pools i1.val hsum := UScalar.eq_of_val_eq (by
          rw [poolBase_val, hi1v, hsum_step]
          have : c1.val = d.val + 1 := by simpa [hdc, hdv] using hc1v
          dsimp only [p] at this hdv hne' ⊢
          omega)
        rw [hd, bind_ok, lift, bind_ok, hc1, bind_ok, hb1, bind_ok, hi1, bind_ok, hb1_eq]
        constructor
        · intro h; exact Or.inr ⟨.skip hp hin, h⟩
        · rintro (hh | ⟨-, h⟩)
          · match hh with
            | .hit (read := hp') (in_range := hin') .. =>
              cases Library.ok_inj (hp.symm.trans hp')
              exact absurd hin' hin
          · exact h
    · have hne' : ¬ (p.first.val ≤ p.last.val) := fun h => hne ((UScalar.le_equiv _ _).2 h)
      simp only [p, hne', ↓reduceIte, Nat.add_zero] at hsum_step
      have hin : ¬ (p.first.val ≤ a.val ∧ a.val ≤ p.last.val) := fun h => hne' (by omega)
      have hb_eq : poolBase pools i.val hsum = poolBase pools i1.val hsum := UScalar.eq_of_val_eq
          (by
        rw [poolBase_val, poolBase_val, hi1v, hsum_step])
      simp only [hne, ↓reduceIte, hi1, bind_ok, hb_eq]
      constructor
      · intro h; exact Or.inr ⟨.skip hp hin, h⟩
      · rintro (hh | ⟨-, h⟩)
        · match hh with
          | .hit (read := hp') (in_range := hin') .. =>
            cases Library.ok_inj (hp.symm.trans hp')
            exact absurd hin' hin
        · exact h

/-- The effect lemma of `places::find`. -/
theorem find_effect (pools : Slice server.config.PoolRow) (a : U32)
    (hsum : poolSum pools.val ≤ Usize.max) (r : Option server.places.Found) :
    server.places.find pools a = ok r ↔
      Loop.LoopFirst (Slice.len pools) (FindSkip pools a) (FindHit pools a hsum) none 0#usize r :=
          by
  unfold server.places.find
  rw [← poolBase_zero pools hsum]
  exact find_loop_effect pools a hsum 0#usize r

end DhcpServerPlaces
