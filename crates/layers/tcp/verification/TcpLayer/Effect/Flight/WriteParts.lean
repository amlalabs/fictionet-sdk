import FictionetLayerTcp.Groups.flight_write_parts_loop
import CoreProofs.Lemmas.Loop.For
import Library

/-! # `flight::write_parts`, the one place proofs read it

Packs every non-empty `PacketRun` from `parts` into `groups` starting at ring
offset `first`.

`flight_write_parts_effect` states a run via `Loop.LoopFoldOut` (`LoopFold`
over `(groups, at_)`). This is the only file that unfolds `flight.write_parts`
and `flight.write_parts_loop`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

/-- One step of `write_parts_loop` at index `j` updating `(groups, at_)`. -/
inductive WritePartsStep (head capacity : Usize) (parts : Slice flight.PacketRun) (una : U64) :
    Usize → (Slice assemble.Run × Usize) → (Slice assemble.Run × Usize) → Prop
  | write {j at_ at1 idx : Usize} {groups groups' : Slice assemble.Run}
      {part : flight.PacketRun} {packed : assemble.Run}
      (read_ok : Slice.index_usize parts j = ok part)
      (non_empty : part.start < part.end)
      (pack_ok : flight.PacketRun.pack part una = ok packed)
      (idx_ok : flight.index head capacity at_ = ok idx)
      (upd_ok : Slice.update groups idx packed = ok groups')
      (add_ok : at_ + 1#usize = ok at1) :
      WritePartsStep head capacity parts una j (groups, at_) (groups', at1)
  | skip {j at_ : Usize} {groups : Slice assemble.Run} {part : flight.PacketRun}
      (read_ok : Slice.index_usize parts j = ok part)
      (empty : ¬ part.start < part.end) :
      WritePartsStep head capacity parts una j (groups, at_) (groups, at_)

private theorem write_parts_loop_iff (head capacity : Usize)
    (parts : Slice flight.PacketRun) (una : U64) :
    ∀ j st out,
      flight.write_parts_loop st.1 head capacity parts una st.2 j = ok out ↔
        ∃ at', Loop.LoopFold (Slice.len parts)
          (WritePartsStep head capacity parts una) j st (out, at') := by
  intro j st out
  have hiff := Loop.loopFoldOut_iff
    (fun (p : Slice assemble.Run × Usize) j =>
      flight.write_parts_loop p.1 head capacity parts una p.2 j)
    (Slice.len parts) (WritePartsStep head capacity parts una) Prod.fst
  have := hiff (by
    intro ⟨g, a⟩ i r hge
    have hlt : ¬ i < Slice.len parts := hge
    conv_lhs => unfold flight.write_parts_loop
    simp only [hlt, ↓reduceIte]
    exact ⟨fun h => (Library.ok_inj h).symm, fun h => by rw [h]⟩)
    (by
      intro ⟨g, a⟩ i i1 r hlt hi1
      have hi : i < Slice.len parts := hlt
      constructor
      · intro h
        conv_lhs at h => unfold flight.write_parts_loop
        simp only [hi, ↓reduceIte] at h
        obtain ⟨part, hread, h⟩ := Library.bind_ok_inv h
        obtain ⟨⟨g1, a1⟩, hbody, h⟩ := Library.bind_ok_inv h
        obtain ⟨i1', hi1', hk⟩ := Library.bind_ok_inv h
        rw [hi1, Result.ok.injEq] at hi1'; subst hi1'
        have hst : WritePartsStep head capacity parts una i (g, a) (g1, a1) := by
          by_cases hne : part.start < part.end
          · simp only [hne, ↓reduceIte] at hbody
            obtain ⟨packed, hpack, hbody⟩ := Library.bind_ok_inv hbody
            obtain ⟨idx, hidx, hbody⟩ := Library.bind_ok_inv hbody
            obtain ⟨g', hupd, hbody⟩ := Library.bind_ok_inv hbody
            obtain ⟨a', hadd, hbody⟩ := Library.bind_ok_inv hbody
            cases Library.ok_inj hbody
            exact .write hread hne hpack hidx hupd hadd
          · simp only [hne, ↓reduceIte] at hbody
            cases Library.ok_inj hbody
            exact .skip hread hne
        exact ⟨(g1, a1), hst, hk⟩
      · rintro ⟨⟨g1, a1⟩, hst, hk⟩
        conv_lhs => unfold flight.write_parts_loop
        simp only [hi, ↓reduceIte]
        match hst with
        | .write (read_ok := hread) (non_empty := hne) (pack_ok := hpack)
            (idx_ok := hidx) (upd_ok := hupd) (add_ok := hadd) =>
          simp only [hread, bind_ok, hne, ↓reduceIte, hpack, hidx, hupd, hadd, uncurry_apply_pair, hi1, hk]
        | .skip (read_ok := hread) (empty := hemp) =>
          simp only [hread, bind_ok, hemp, ↓reduceIte, uncurry_apply_pair, hi1, hk])
    j st out
  rw [this]
  constructor
  · rintro ⟨⟨g', a'⟩, hfold, rfl⟩
    exact ⟨a', hfold⟩
  · rintro ⟨a', hfold⟩
    exact ⟨(out, a'), hfold, rfl⟩

/-- The effect lemma of `flight::write_parts`, the only proof that unfolds it. -/
theorem flight_write_parts_effect (groups : Slice assemble.Run)
    (head capacity first : Usize) (parts : Slice flight.PacketRun) (una : U64)
    (out : Slice assemble.Run) :
    flight.write_parts groups head capacity first parts una = ok out ↔
      ∃ at', Loop.LoopFold (Slice.len parts)
        (WritePartsStep head capacity parts una) 0#usize (groups, first) (out, at') := by
  unfold flight.write_parts
  exact write_parts_loop_iff head capacity parts una 0#usize (groups, first) out

end TcpEffect
