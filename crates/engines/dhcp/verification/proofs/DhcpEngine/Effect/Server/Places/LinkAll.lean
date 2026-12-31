import FictionetEngineDhcp.Groups.server_places_link_all_loop0_loop0
import DhcpEngine.Effect.Server.Places.Find
import CoreProofs.Lemmas.Loop.For

/-! # `places::link_all`, the one place proofs read it

`link_all places pools heads`: settles every address row of every pool into
its pool's fresh or reused free list.

Form: nested fold loops (`Loop.LoopFold` via `Loop.loopFold_iff`).
`link_all_effect` is the only proof that unfolds `server.places.link_all`,
`server.places.link_all_loop0`, or `server.places.link_all_loop0_loop0`. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp
open DhcpServerView

set_option autoImplicit false

namespace DhcpServerPlaces

/-- One row step of `link_all_loop0_loop0`. -/
inductive LinkRowStep (heads base pool : Usize) :
    Usize → Slice server.places.Place → Slice server.places.Place → Prop
  | settled {row idx : Usize} {pl pl' : Slice server.places.Place}
      (pos : base + row = ok idx)
      (settled : server.places.settle pl heads { pool := pool, row := idx } = ok pl') :
      LinkRowStep heads base pool row pl pl'

private theorem link_all_inner_effect (heads base pool count : Usize) :
    ∀ row pl r,
      server.places.link_all_loop0_loop0 pl heads base pool count row = ok r ↔
        Loop.LoopFold count (LinkRowStep heads base pool) row pl r := by
  apply Loop.loopFold_iff
    (fun pl row => server.places.link_all_loop0_loop0 pl heads base pool count row)
    count (LinkRowStep heads base pool)
  · intro pl row r hge
    rw [server.places.link_all_loop0_loop0]
    have hnot : ¬ (row < count) := fun h => hge ((UScalar.lt_equiv _ _).1 h)
    simp only [hnot, ↓reduceIte, ok.injEq, eq_comm]
  · intro pl row row1 r hlt hrow1
    have hlt' : row < count := (UScalar.lt_equiv _ _).2 hlt
    rw [server.places.link_all_loop0_loop0]
    simp only [hlt', ↓reduceIte]
    constructor
    · intro h
      obtain ⟨idx, hidx, h⟩ := Library.bind_eq_ok.1 h
      obtain ⟨pl1, hs, h⟩ := Library.bind_eq_ok.1 h
      rw [hrow1, bind_ok] at h
      exact ⟨pl1, .settled hidx hs, h⟩
    · rintro ⟨pl1, hst, hrest⟩
      match hst with
      | .settled (pos := hidx) (settled := hs) .. =>
        rw [hidx, bind_ok, hs, bind_ok, hrow1, bind_ok]
        exact hrest

/-- One pool step of `places::link_all` at pool index `i`. -/
inductive LinkPoolStep (pools : Slice server.config.PoolRow) (heads : Usize)
    (hsum : poolSum pools.val ≤ Usize.max) :
    Usize → Slice server.places.Place → Slice server.places.Place → Prop
  | non_empty {i count : Usize} {p : server.config.PoolRow} {pl pl' : Slice server.places.Place}
      (read : Slice.index_usize pools i = ok p)
      (non_empty : p.first.val ≤ p.last.val)
      (count_val : count.val = p.last.val - p.first.val + 1)
      (rows_settled : Loop.LoopFold count
        (LinkRowStep heads (poolBase pools i.val hsum) i) 0#usize pl pl') :
      LinkPoolStep pools heads hsum i pl pl'
  | empty {i : Usize} {p : server.config.PoolRow} {pl : Slice server.places.Place}
      (read : Slice.index_usize pools i = ok p)
      (is_empty : ¬ p.first.val ≤ p.last.val) :
      LinkPoolStep pools heads hsum i pl pl

private theorem link_all_loop0_effect (pools : Slice server.config.PoolRow) (heads : Usize)
    (hsum : poolSum pools.val ≤ Usize.max) :
    ∀ i pl r,
      server.places.link_all_loop0 pl pools heads (poolBase pools i.val hsum) i = ok r ↔
        Loop.LoopFold (Slice.len pools) (LinkPoolStep pools heads hsum) i pl r := by
  apply Loop.loopFold_iff
    (fun pl i => server.places.link_all_loop0 pl pools heads (poolBase pools i.val hsum) i)
    (Slice.len pools) (LinkPoolStep pools heads hsum)
  · intro pl i r hge
    rw [server.places.link_all_loop0]
    have hnot : ¬ (i < Slice.len pools) := fun h => hge ((UScalar.lt_equiv _ _).1 h)
    simp only [hnot, ↓reduceIte, ok.injEq, eq_comm]
  · intro pl i i1 r hlt hi1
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
    rw [server.places.link_all_loop0]
    simp only [hlt', ↓reduceIte, hp, bind_ok]
    by_cases hne : p.first ≤ p.last
    · have hne' : p.first.val ≤ p.last.val := (UScalar.le_equiv _ _).1 hne
      simp only [p, hne', ↓reduceIte] at hsum_step
      simp only [hne, ↓reduceIte]
      obtain ⟨d, hd, hdv, -⟩ := Library.ok_of_spec
        (UScalar.sub_spec (x := p.last) (y := p.first) (by scalar_tac))
      have hdc : (UScalar.cast .Usize d).val = p.last.val - p.first.val := by
        rw [Library.cast_u32_usize_val]; exact hdv
      have hbv : (poolBase pools i.val hsum).val = poolSum (pools.val.take i.val) :=
        poolBase_val pools i.val hsum
      obtain ⟨cnt, hcntu, hcntv⟩ := Library.ok_of_spec
        (UScalar.add_spec (x := UScalar.cast .Usize d) (y := 1#usize) (by scalar_tac))
      have hcntv' : cnt.val = p.last.val - p.first.val + 1 := by simpa [hdc] using hcntv
      obtain ⟨b1, hb1, hb1v⟩ := Library.ok_of_spec
        (UScalar.add_spec (x := poolBase pools i.val hsum) (y := cnt) (by scalar_tac))
      have hb1_eq : b1 = poolBase pools i1.val hsum := UScalar.eq_of_val_eq (by
        rw [poolBase_val, hi1v, hsum_step]
        dsimp only [p] at hcntv' hne' ⊢
        omega)
      rw [hd, bind_ok, lift, bind_ok, hcntu, bind_ok]
      constructor
      · intro h
        obtain ⟨pl1, hpl1, h⟩ := Library.bind_eq_ok.1 h
        rw [hb1, bind_ok, hi1, bind_ok, hb1_eq] at h
        exact ⟨pl1, .non_empty hp hne' hcntv'
          ((link_all_inner_effect heads (poolBase pools i.val hsum) i cnt 0#usize pl pl1).1 hpl1),
              h⟩
      · rintro ⟨pl1, hst, hrest⟩
        match hst with
        | .non_empty (count := count') (read := hp') (count_val := hcv') (rows_settled := hrows) ..
            =>
          cases Library.ok_inj (hp.symm.trans hp')
          have hceq : cnt = count' := UScalar.eq_of_val_eq (hcntv'.trans hcv'.symm)
          rw [hceq, (link_all_inner_effect heads (poolBase pools i.val hsum) i count' 0#usize pl
              pl1).2 hrows,
            bind_ok, ← hceq, hb1, bind_ok, hi1, bind_ok, hb1_eq]
          exact hrest
        | .empty (read := hp') (is_empty := hemp) .. =>
          cases Library.ok_inj (hp.symm.trans hp')
          exact absurd hne' hemp
    · have hne' : ¬ (p.first.val ≤ p.last.val) := fun h => hne ((UScalar.le_equiv _ _).2 h)
      simp only [p, hne', ↓reduceIte, Nat.add_zero] at hsum_step
      have hb_eq : poolBase pools i.val hsum = poolBase pools i1.val hsum := UScalar.eq_of_val_eq
          (by
        rw [poolBase_val, poolBase_val, hi1v, hsum_step])
      simp only [hne, ↓reduceIte, hi1, bind_ok, hb_eq]
      constructor
      · intro h; exact ⟨pl, .empty hp hne', h⟩
      · rintro ⟨pl1, hst, hrest⟩
        match hst with
        | .non_empty (read := hp') (non_empty := hne0) .. =>
          cases Library.ok_inj (hp.symm.trans hp')
          exact absurd hne0 hne'
        | .empty (read := hp') .. =>
          cases Library.ok_inj (hp.symm.trans hp')
          exact hrest

/-- The effect lemma of `places::link_all`. -/
theorem link_all_effect (pl : Slice server.places.Place) (pools : Slice server.config.PoolRow)
    (heads : Usize) (hsum : poolSum pools.val ≤ Usize.max) (r : Slice server.places.Place) :
    server.places.link_all pl pools heads = ok r ↔
      Loop.LoopFold (Slice.len pools) (LinkPoolStep pools heads hsum) 0#usize pl r := by
  unfold server.places.link_all
  rw [← poolBase_zero pools hsum]
  exact link_all_loop0_effect pools heads hsum 0#usize pl r

end DhcpServerPlaces
