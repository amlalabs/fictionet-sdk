import FictionetEngineDhcp.Groups.server_places_clear
import DhcpEngine.Effect.Server.Places.Find
import CoreProofs.Lemmas.Loop.For
import FictionetEngineDhcp.Groups.server_places_reset_loop0_loop0

/-! # `places::reset`, the one place proofs read it

`reset places pools heads`: clears every pool's address rows and both list
heads per pool via `places::clear`.

Form: nested fold loops (`Loop.LoopFold` via `Loop.loopFold_iff`).
`reset_effect` is the only proof that unfolds `server.places.reset`,
`server.places.reset_loop0`, or `server.places.reset_loop0_loop0`. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp
open DhcpServerView

set_option autoImplicit false

namespace DhcpServerPlaces

/-- One address step of `reset_loop0_loop0` at offset `off` from `first`. -/
inductive ResetAddrStep (base : Usize) (first : U32) :
    Usize → Slice server.places.Place → Slice server.places.Place → Prop
  | cleared {off idx : Usize} {a : U32} {pl pl' : Slice server.places.Place}
      (addr_val : a.val = first.val + off.val)
      (pos : base + off = ok idx)
      (cleared : server.places.clear pl idx a = ok pl') :
      ResetAddrStep base first off pl pl'

private def resetAddr (first last : U32) (off : Usize) : U32 :=
  if h : off.val < last.val - first.val then
    UScalar.ofNatCore (first.val + off.val) (by
      have hl := last.hBounds; omega)
  else last

private theorem reset_inner_effect (base : Usize) (first last : U32)
    (hle : first.val ≤ last.val) :
    let span : Usize := UScalar.ofNatCore (last.val - first.val) (by
      have hl := last.hBounds; simp only [UScalarTy.numBits] at hl; scalar_tac)
    ∀ off pl r,
      server.places.reset_loop0_loop0 pl base first last (resetAddr first last off) = ok r ↔
        Loop.LoopFold span (ResetAddrStep base first) off pl r := by
  intro span
  have hspan : span.val = last.val - first.val := UScalar.ofNatCore_val_eq _
  apply Loop.loopFold_iff
    (fun pl off => server.places.reset_loop0_loop0 pl base first last (resetAddr first last off))
    span (ResetAddrStep base first)
  · intro pl off r hge
    have hnot : ¬ (off.val < last.val - first.val) := by omega
    have ha : resetAddr first last off = last := by simp [resetAddr, hnot]
    rw [ha, server.places.reset_loop0_loop0]
    have hnl : ¬ (last < last) := fun h => by have := (UScalar.lt_equiv _ _).1 h; omega
    simp only [hnl, ↓reduceIte, ok.injEq, eq_comm]
  · intro pl off off1 r hlt hoff1
    have hlt' : off.val < last.val - first.val := by omega
    have hoff1v : off1.val = off.val + 1 := by
      have ⟨_, hz, hv⟩ := Loop.loopIndex_next off span hlt
      rw [hz] at hoff1; cases Library.ok_inj hoff1; exact hv
    have ha_val : (resetAddr first last off).val = first.val + off.val := by
      simp [resetAddr, hlt']
    have ha_lt : resetAddr first last off < last := (UScalar.lt_equiv _ _).2 (by omega)
    rw [server.places.reset_loop0_loop0]
    simp only [ha_lt, ↓reduceIte]
    obtain ⟨d, hd, hdv, -⟩ := Library.ok_of_spec
      (UScalar.sub_spec (x := resetAddr first last off) (y := first) (by scalar_tac))
    have hdc : UScalar.cast .Usize d = off := UScalar.eq_of_val_eq (by
      rw [Library.cast_u32_usize_val, hdv, ha_val]; omega)
    obtain ⟨a2, ha2, ha2v⟩ := Library.ok_of_spec
      (U32.add_spec (x := resetAddr first last off) (y := 1#u32) (by
        have hl := last.hBounds
        rw [ha_val]
        simp [U32.max, U32.numBits, UScalarTy.numBits] at hl ⊢
        omega))
    have ha2_eq : a2 = resetAddr first last off1 := UScalar.eq_of_val_eq (by
      have ha2v' : a2.val = first.val + off.val + 1 := by simpa [ha_val] using ha2v
      unfold resetAddr
      split
      · rw [UScalar.ofNatCore_val_eq, hoff1v]; omega
      · rename_i hge; omega)
    rw [hd, bind_ok, lift, bind_ok, hdc]
    constructor
    · intro h
      obtain ⟨idx, hidx, h⟩ := Library.bind_eq_ok.1 h
      obtain ⟨pl1, hcl, h⟩ := Library.bind_eq_ok.1 h
      rw [ha2, bind_ok, ha2_eq] at h
      exact ⟨pl1, .cleared ha_val hidx hcl, h⟩
    · rintro ⟨pl1, hst, hrest⟩
      match hst with
      | .cleared (a := a') (addr_val := hav) (pos := hidx) (cleared := hcl) .. =>
        have haeq : resetAddr first last off = a' := UScalar.eq_of_val_eq (ha_val.trans hav.symm)
        rw [hidx, bind_ok, haeq, hcl, bind_ok, ← haeq, ha2, bind_ok, ha2_eq]
        exact hrest

/-- One pool step of `places::reset` at pool index `i`. -/
inductive ResetPoolStep (pools : Slice server.config.PoolRow) (heads : Usize)
    (hsum : poolSum pools.val ≤ Usize.max) :
    Usize → Slice server.places.Place → Slice server.places.Place → Prop
  | non_empty {i lastIdx head0 head1 : Usize} {p : server.config.PoolRow}
      {pl pl1 pl2 pl3 pl4 : Slice server.places.Place}
      (read : Slice.index_usize pools i = ok p)
      (non_empty : p.first.val ≤ p.last.val)
      (prefix_cleared : Loop.LoopFold
        (UScalar.ofNatCore (p.last.val - p.first.val) (by
          have hl := p.last.hBounds; simp only [UScalarTy.numBits] at hl; scalar_tac))
        (ResetAddrStep (poolBase pools i.val hsum) p.first) 0#usize pl pl1)
      (last_pos : lastIdx.val = (poolBase pools i.val hsum).val + (p.last.val - p.first.val))
      (last_cleared : server.places.clear pl1 lastIdx p.last = ok pl2)
      (head_idx : server.places.fresh_head heads i = ok head0)
      (fresh_cleared : server.places.clear pl2 head0 0#u32 = ok pl3)
      (reused_idx : head0 + 1#usize = ok head1)
      (reused_cleared : server.places.clear pl3 head1 0#u32 = ok pl4) :
      ResetPoolStep pools heads hsum i pl pl4
  | empty {i head0 head1 : Usize} {p : server.config.PoolRow}
      {pl pl1 pl2 : Slice server.places.Place}
      (read : Slice.index_usize pools i = ok p)
      (is_empty : ¬ p.first.val ≤ p.last.val)
      (head_idx : server.places.fresh_head heads i = ok head0)
      (fresh_cleared : server.places.clear pl head0 0#u32 = ok pl1)
      (reused_idx : head0 + 1#usize = ok head1)
      (reused_cleared : server.places.clear pl1 head1 0#u32 = ok pl2) :
      ResetPoolStep pools heads hsum i pl pl2

private theorem reset_loop0_effect (pools : Slice server.config.PoolRow) (heads : Usize)
    (hsum : poolSum pools.val ≤ Usize.max) :
    ∀ i pl r,
      server.places.reset_loop0 pl pools heads (poolBase pools i.val hsum) i = ok r ↔
        Loop.LoopFold (Slice.len pools) (ResetPoolStep pools heads hsum) i pl r := by
  apply Loop.loopFold_iff
    (fun pl i => server.places.reset_loop0 pl pools heads (poolBase pools i.val hsum) i)
    (Slice.len pools) (ResetPoolStep pools heads hsum)
  · intro pl i r hge
    rw [server.places.reset_loop0]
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
    rw [server.places.reset_loop0]
    simp only [hlt', ↓reduceIte, hp, bind_ok]
    by_cases hne : p.first ≤ p.last
    · have hne' : p.first.val ≤ p.last.val := (UScalar.le_equiv _ _).1 hne
      simp only [p, hne', ↓reduceIte] at hsum_step
      simp only [hne, ↓reduceIte]
      have ha0 : resetAddr p.first p.last 0#usize = p.first := by
        unfold resetAddr
        split
        · apply UScalar.eq_of_val_eq; simp
        · rename_i hge; apply UScalar.eq_of_val_eq; simp at hge; omega
      have hinner := reset_inner_effect (poolBase pools i.val hsum) p.first p.last hne' 0#usize pl
      rw [ha0] at hinner
      obtain ⟨d, hd, hdv, -⟩ := Library.ok_of_spec
        (UScalar.sub_spec (x := p.last) (y := p.first) (by scalar_tac))
      have hdc : (UScalar.cast .Usize d).val = p.last.val - p.first.val := by
        rw [Library.cast_u32_usize_val]; exact hdv
      have hbv : (poolBase pools i.val hsum).val = poolSum (pools.val.take i.val) :=
        poolBase_val pools i.val hsum
      obtain ⟨lastIdx, hlastIdx, hlastIdxv⟩ := Library.ok_of_spec
        (UScalar.add_spec (x := poolBase pools i.val hsum) (y := UScalar.cast .Usize d)
          (by scalar_tac))
      obtain ⟨c1, hc1, hc1v⟩ := Library.ok_of_spec
        (UScalar.add_spec (x := UScalar.cast .Usize d) (y := 1#usize) (by scalar_tac))
      obtain ⟨b1, hb1, hb1v⟩ := Library.ok_of_spec
        (UScalar.add_spec (x := poolBase pools i.val hsum) (y := c1) (by
          have : c1.val = d.val + 1 := by simpa [hdc, hdv] using hc1v
          dsimp only [p] at this hdv hne'
          scalar_tac))
      have hb1_eq : b1 = poolBase pools i1.val hsum := UScalar.eq_of_val_eq (by
        rw [poolBase_val, hi1v, hsum_step]
        have : c1.val = d.val + 1 := by simpa [hdc, hdv] using hc1v
        dsimp only [p] at this hdv hne' ⊢
        omega)
      constructor
      · intro h
        obtain ⟨pl1, hpl1, h⟩ := Library.bind_eq_ok.1 h
        rw [hd, bind_ok, lift, bind_ok, hlastIdx, bind_ok] at h
        obtain ⟨pl2, hpl2, h⟩ := Library.bind_eq_ok.1 h
        rw [bind_ok, hc1, bind_ok, hb1, bind_ok] at h
        obtain ⟨head0, hfh, h⟩ := Library.bind_eq_ok.1 h
        obtain ⟨pl3, hpl3, h⟩ := Library.bind_eq_ok.1 h
        obtain ⟨head1, hh1, h⟩ := Library.bind_eq_ok.1 h
        obtain ⟨pl4, hpl4, h⟩ := Library.bind_eq_ok.1 h
        rw [hi1, bind_ok, hb1_eq] at h
        exact ⟨pl4, .non_empty hp hne' ((hinner pl1).1 hpl1) (by omega) hpl2 hfh hpl3 hh1 hpl4, h⟩
      · rintro ⟨pl4, hst, hrest⟩
        match hst with
        | .non_empty (lastIdx := lastIdx') (read := hp') (prefix_cleared := hpre) (last_pos := hlp)
            (last_cleared := hpl2) (head_idx := hfh) (fresh_cleared := hpl3)
            (reused_idx := hh1) (reused_cleared := hpl4) .. =>
          cases Library.ok_inj (hp.symm.trans hp')
          have hleq : lastIdx = lastIdx' := UScalar.eq_of_val_eq (by omega)
          rw [(hinner _).2 hpre, bind_ok, hd, bind_ok, lift, bind_ok, hlastIdx, bind_ok,
            hleq, hpl2, bind_ok, bind_ok, hc1, bind_ok, hb1, bind_ok,
            hfh, bind_ok, hpl3, bind_ok, hh1, bind_ok, hpl4, bind_ok, hi1, bind_ok, hb1_eq]
          exact hrest
        | .empty (read := hp') (is_empty := hemp) .. =>
          cases Library.ok_inj (hp.symm.trans hp')
          exact absurd hne' hemp
    · have hne' : ¬ (p.first.val ≤ p.last.val) := fun h => hne ((UScalar.le_equiv _ _).2 h)
      simp only [p, hne', ↓reduceIte, Nat.add_zero] at hsum_step
      have hb_eq : poolBase pools i.val hsum = poolBase pools i1.val hsum := UScalar.eq_of_val_eq
          (by
        rw [poolBase_val, poolBase_val, hi1v, hsum_step])
      simp only [hne, ↓reduceIte]
      constructor
      · intro h
        obtain ⟨head0, hfh, h⟩ := Library.bind_eq_ok.1 h
        obtain ⟨pl1, hpl1, h⟩ := Library.bind_eq_ok.1 h
        obtain ⟨head1, hh1, h⟩ := Library.bind_eq_ok.1 h
        obtain ⟨pl2, hpl2, h⟩ := Library.bind_eq_ok.1 h
        rw [hi1, bind_ok, hb_eq] at h
        exact ⟨pl2, .empty hp hne' hfh hpl1 hh1 hpl2, h⟩
      · rintro ⟨pl2, hst, hrest⟩
        match hst with
        | .non_empty (read := hp') (non_empty := hne0) .. =>
          cases Library.ok_inj (hp.symm.trans hp')
          exact absurd hne0 hne'
        | .empty (read := hp') (head_idx := hfh) (fresh_cleared := hpl1)
            (reused_idx := hh1) (reused_cleared := hpl2) .. =>
          cases Library.ok_inj (hp.symm.trans hp')
          rw [hfh, bind_ok, hpl1, bind_ok, hh1, bind_ok, hpl2, bind_ok, hi1, bind_ok, hb_eq]
          exact hrest

/-- The effect lemma of `places::reset`. -/
theorem reset_effect (pl : Slice server.places.Place) (pools : Slice server.config.PoolRow)
    (heads : Usize) (hsum : poolSum pools.val ≤ Usize.max) (r : Slice server.places.Place) :
    server.places.reset pl pools heads = ok r ↔
      Loop.LoopFold (Slice.len pools) (ResetPoolStep pools heads hsum) 0#usize pl r := by
  unfold server.places.reset
  rw [← poolBase_zero pools hsum]
  exact reset_loop0_effect pools heads hsum 0#usize pl r

end DhcpServerPlaces
