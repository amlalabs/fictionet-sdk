import DnsEncBackPass
import DnsEncEmitLoop

/-! # `WriteMessage::emit` on any pieces: what it keeps

Whatever the pieces, `Piece::copy` and `WriteMessage::emit` change only the
output octets from `written` on, and keep its length (`copy_gen`,
`emit_loop_gen`). A copy reported complete from the piece's start wrote the
whole piece at `written` (`copy_full`). -/

open Aeneas Aeneas.Std Result fictionet_proto_dns

namespace DnsEncBack

open DnsEncWalk DnsEncEmit

theorem take_setSlice (l d : List U8) (a : Nat) : (l.setSlice! a d).take a = l.take a := by
  simp only [List.setSlice!, List.append_assoc]
  by_cases ha : a ≤ l.length
  · rw [List.take_append_of_le_length (by simp; omega)]
    simp
  · have h0 : min d.length (l.length - a) = 0 := by omega
    rw [h0]
    simp only [List.take_zero, List.nil_append, Nat.add_zero]
    rw [List.drop_eq_nil_of_le (by omega), List.append_nil,
      List.take_of_length_le (show l.length ≤ a by omega), List.take_of_length_le (show l.length ≤ a by omega)]

/-- What a range write of a slice gives back: the slice's length, the
octets before the range. -/
theorem get_mut_gen (s : Slice U8) (a b : Usize) (o : Option (Slice U8))
    (back : Option (Slice U8) → Slice U8)
    (h : core.slice.Slice.get_mut (core.slice.index.SliceIndexRangeUsizeSlice U8) s
      { start := a, «end» := b } = ok (o, back)) :
    ∀ x, (back x).length = s.length ∧ (back x).val.take a.val = s.val.take a.val := by
  unfold core.slice.Slice.get_mut at h
  simp only [core.slice.index.SliceIndexRangeUsizeSlice.get_mut] at h
  split at h
  · simp only [ok.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h
    intro x
    cases x with
    | none => exact ⟨rfl, rfl⟩
    | some t =>
      dsimp only
      split
      · refine ⟨?_, ?_⟩
        · simp only [Slice.length, Slice.from_val]; exact List.length_setSlice! _ _ _
        · rw [Slice.from_val]; exact take_setSlice _ _ _
      · exact ⟨rfl, rfl⟩
  · simp only [ok.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h
    intro x
    exact ⟨rfl, rfl⟩

/-- `copy_part` keeps the output's length and its octets before `written`. -/
theorem copy_part_gen (part : Slice U8) (at' : Usize) (out : Slice U8) (written : Usize)
    (r : Usize × Bool) (out1 : Slice U8)
    (h : dns_message.copy_part part at' out written = ok (r, out1)) :
    out1.length = out.length ∧ out1.val.take written.val = out.val.take written.val := by
  unfold dns_message.copy_part at h
  obtain ⟨i1, -, h⟩ := DnsNameRun.bind_ok_inv h
  obtain ⟨i3, -, h⟩ := DnsNameRun.bind_ok_inv h
  obtain ⟨tk, -, h⟩ := DnsNameRun.bind_ok_inv h
  obtain ⟨en, -, h⟩ := DnsNameRun.bind_ok_inv h
  obtain ⟨oe, -, h⟩ := DnsNameRun.bind_ok_inv h
  obtain ⟨o, -, h⟩ := DnsNameRun.bind_ok_inv h
  obtain ⟨⟨o1, back⟩, hgm, h⟩ := DnsNameRun.bind_ok_inv h
  obtain ⟨out2, ho2, h⟩ := DnsNameRun.bind_ok_inv h
  simp only [ok.injEq, Prod.mk.injEq] at h
  obtain ⟨-, rfl⟩ := h
  have hg := get_mut_gen out written _ o1 back hgm
  split at ho2
  · rw [ok.injEq] at ho2; rw [← ho2]; exact hg _
  · split at ho2
    · rw [ok.injEq] at ho2; rw [← ho2]; exact hg _
    · obtain ⟨t, -, ho2⟩ := DnsNameRun.bind_ok_inv ho2
      rw [ok.injEq] at ho2; rw [← ho2]; exact hg _

/-- `copy_fixed` keeps the output's length and its octets before `written`. -/
theorem copy_fixed_gen {N : Usize} (part : Std.Array U8 N) (at' : Usize) (out : Slice U8)
    (written : Usize) (r : Usize × Bool) (out1 : Slice U8)
    (h : dns_message.copy_fixed part at' out written = ok (r, out1)) :
    out1.length = out.length ∧ out1.val.take written.val = out.val.take written.val := by
  unfold dns_message.copy_fixed at h
  split at h
  · obtain ⟨i, -, h⟩ := DnsNameRun.bind_ok_inv h
    obtain ⟨⟨o, back⟩, hgm, h⟩ := DnsNameRun.bind_ok_inv h
    have hg := get_mut_gen out written _ o back hgm
    simp only [Aeneas.Std.uncurry_apply_pair] at h
    split at h
    · obtain ⟨s, -, h⟩ := DnsNameRun.bind_ok_inv h
      obtain ⟨hl, ht⟩ := copy_part_gen _ _ _ _ _ _ h
      obtain ⟨hl', ht'⟩ := hg none
      exact ⟨hl.trans hl', ht.trans ht'⟩
    · split at h
      · obtain ⟨s, -, h⟩ := DnsNameRun.bind_ok_inv h
        obtain ⟨t1, -, h⟩ := DnsNameRun.bind_ok_inv h
        simp only [ok.injEq, Prod.mk.injEq] at h
        obtain ⟨-, rfl⟩ := h
        exact hg _
      · obtain ⟨s, -, h⟩ := DnsNameRun.bind_ok_inv h
        obtain ⟨hl, ht⟩ := copy_part_gen _ _ _ _ _ _ h
        obtain ⟨hl', ht'⟩ := hg _
        exact ⟨hl.trans hl', ht.trans ht'⟩
  · obtain ⟨s, -, h⟩ := DnsNameRun.bind_ok_inv h
    exact copy_part_gen _ _ _ _ _ _ h

/-- One bind of a hypothesis `x >>= f = ok y`, forgetting `x`'s value. -/
macro "eat " h:ident : tactic => `(tactic| obtain ⟨_, -, $h:ident⟩ := DnsNameRun.bind_ok_inv $h:ident)

/-- `Piece::copy` keeps the output's length and its octets before `written`. -/
theorem copy_gen (x : dns_message.Piece) (bytes : Slice U8) (at' : Usize) (out : Slice U8)
    (written : Usize) (r : Option (Usize × Bool)) (out1 : Slice U8)
    (h : dns_message.Piece.copy x bytes at' out written = ok (r, out1)) :
    out1.length = out.length ∧ out1.val.take written.val = out.val.take written.val := by
  unfold dns_message.Piece.copy at h
  split at h
  · eat h
    obtain ⟨⟨p, o⟩, hc, h⟩ := DnsNameRun.bind_ok_inv h
    simp only [Aeneas.Std.uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h
    exact copy_fixed_gen _ _ _ _ _ _ hc
  · eat h; eat h; eat h; eat h; eat h; eat h
    obtain ⟨⟨p, o⟩, hc, h⟩ := DnsNameRun.bind_ok_inv h
    simp only [Aeneas.Std.uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h
    exact copy_fixed_gen _ _ _ _ _ _ hc
  · eat h; eat h; eat h; eat h; eat h; eat h; eat h; eat h; eat h; eat h; eat h; eat h; eat h
    eat h
    obtain ⟨⟨p, o⟩, hc, h⟩ := DnsNameRun.bind_ok_inv h
    simp only [Aeneas.Std.uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h
    exact copy_fixed_gen _ _ _ _ _ _ hc
  · obtain ⟨o, -, h⟩ := DnsNameRun.bind_ok_inv h
    cases o with
    | none =>
      simp only [ok.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      exact ⟨rfl, rfl⟩
    | some part =>
      obtain ⟨⟨p, o⟩, hc, h⟩ := DnsNameRun.bind_ok_inv h
      simp only [Aeneas.Std.uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      exact copy_part_gen _ _ _ _ _ _ hc

theorem take_take_le (l m : List U8) (a b : Nat) (hab : a ≤ b) (h : l.take b = m.take b) :
    l.take a = m.take a := by
  have h1 : (l.take b).take a = (m.take b).take a := by rw [h]
  simpa [List.take_take, Nat.min_eq_left hab] using h1

theorem sat_ge (x y : Usize) : x.val ≤ (core.num.Usize.saturating_add x y).val := by
  rw [sat_val]; have := x.hBounds; scalar_tac

/-- After a copy: the loop's result keeps what the copy kept. -/
theorem after_copy (out out1 out' : Slice U8) (written written1 : Usize)
    (h1 : out1.length = out.length ∧ out1.val.take written.val = out.val.take written.val)
    (hw : written.val ≤ written1.val)
    (h2 : out'.length = out1.length ∧ out'.val.take written1.val = out1.val.take written1.val) :
    out'.length = out.length ∧ out'.val.take written.val = out.val.take written.val :=
  ⟨h2.1.trans h1.1, (take_take_le _ _ _ _ hw h2.2).trans h1.2⟩

/-- **`WriteMessage::emit`'s loop keeps the output's length and its octets
before `written`, and reports at least `written`**, whatever the pieces. -/
theorem emit_loop_gen (qs : Slice dns_message.Question) (an ns ar : Slice dns_message.Record)
    (bytes : Slice U8) (ch : dns_message.Chains) :
    ∀ (o : Option dns_message.Piece) (P : dns_message.Pieces) (i : Usize) (out : Slice U8)
      (written : Usize),
      Ok (dns_message.WriteMessage.Insts.Fictionet_codecEmitEmit.emit_loop o qs an ns ar bytes ch P i
        out written) (fun r => written.val ≤ r.1.val ∧ r.2.2.2.2.2.length = out.length ∧
          r.2.2.2.2.2.val.take written.val = out.val.take written.val) := by
  apply dns_message.WriteMessage.Insts.Fictionet_codecEmitEmit.emit_loop.fixpoint_induct
    qs an ns ar bytes ch
    (motive := fun f => ∀ o P i out written, Ok (f o P i out written) (fun r =>
      written.val ≤ r.1.val ∧ r.2.2.2.2.2.length = out.length ∧
        r.2.2.2.2.2.val.take written.val = out.val.take written.val))
  · exact Ok.admissible5 _
  · intro f ih o P i out written r h
    dsimp only at h
    rw [Library.option_take] at h
    simp only [Aeneas.Std.uncurry_apply_pair] at h
    have hcont : ∀ (out1 : Slice U8) (j tk : Usize) (cp : Bool) (P1 : dns_message.Pieces)
        (kont : Option dns_message.Piece),
        out1.length = out.length ∧ out1.val.take written.val = out.val.take written.val →
        (do
          let i1 ← lift (core.num.Usize.saturating_add j tk)
          let written1 ← lift (core.num.Usize.saturating_add written tk)
          if cp = true then f none P1 i1 out1 written1
          else ok (written1, false, P1, kont, i1, out1)) = ok r →
        written.val ≤ r.1.val ∧ r.2.2.2.2.2.length = out.length ∧
          r.2.2.2.2.2.val.take written.val = out.val.take written.val := by
      intro out1 j tk cp P1 kont hcg h
      obtain ⟨i1, hi1, h⟩ := DnsNameRun.bind_ok_inv h
      obtain ⟨w1, hw1, h⟩ := DnsNameRun.bind_ok_inv h
      simp only [lift, ok.injEq] at hi1 hw1
      subst hi1 hw1
      have hge := sat_ge written tk
      cases cp with
      | true =>
        simp only [↓reduceIte] at h
        obtain ⟨hw, hl, ht⟩ := ih none P1 _ out1 _ r h
        exact ⟨le_trans hge hw, (after_copy out out1 r.2.2.2.2.2 written _ hcg hge ⟨hl, ht⟩)⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq] at h
        subst h
        exact ⟨hge, hcg⟩
    cases o with
    | none =>
      obtain ⟨⟨rr, p1⟩, hn, h⟩ := DnsNameRun.bind_ok_inv h
      cases rr with
      | Err err =>
        have h' : (ok (written, true, p1, (none : Option dns_message.Piece), 0#usize, out) :
          Result _) = ok r := h
        rw [ok.injEq] at h'; subst h'
        exact ⟨le_refl _, rfl, rfl⟩
      | Ok piece =>
        cases piece with
        | none =>
          have h' : (ok (written, true, p1, (none : Option dns_message.Piece), 0#usize, out) :
            Result _) = ok r := h
          rw [ok.injEq] at h'; subst h'
          exact ⟨le_refl _, rfl, rfl⟩
        | some piece1 =>
          obtain ⟨⟨o3, out1⟩, hc, h⟩ := DnsNameRun.bind_ok_inv h
          have hcg := copy_gen _ bytes _ out written o3 out1 hc
          cases o3 with
          | none =>
            have h' : (ok (written, true, p1, (none : Option dns_message.Piece), 0#usize, out1) :
              Result _) = ok r := h
            rw [ok.injEq] at h'; subst h'
            exact ⟨le_refl _, hcg⟩
          | some p2 =>
            obtain ⟨tk, cp⟩ := p2
            simp only [Aeneas.Std.uncurry_apply_pair] at h
            exact hcont out1 0#usize tk cp p1 (some piece1) hcg h
    | some piece =>
      obtain ⟨⟨o3, out1⟩, hc, h⟩ := DnsNameRun.bind_ok_inv h
      have hcg := copy_gen _ bytes _ out written o3 out1 hc
      cases o3 with
      | none =>
        have h' : (ok (written, true, P, (none : Option dns_message.Piece), i, out1) :
          Result _) = ok r := h
        rw [ok.injEq] at h'; subst h'
        exact ⟨le_refl _, hcg⟩
      | some p2 =>
        obtain ⟨tk, cp⟩ := p2
        simp only [Aeneas.Std.uncurry_apply_pair] at h
        exact hcont out1 i tk cp P (some piece) hcg h

/-- `WriteMessage::emit` keeps the output's length. -/
theorem emit_len (w w' : dns_message.WriteMessage) (out out' : Slice U8) (n : Usize) (d : Bool)
    (h : dns_message.WriteMessage.Insts.Fictionet_codecEmitEmit.emit w out = ok ((n, d), w', out')) :
    out'.length = out.length := by
  unfold dns_message.WriteMessage.Insts.Fictionet_codecEmitEmit.emit at h
  obtain ⟨r, hr, h⟩ := DnsNameRun.bind_ok_inv h
  obtain ⟨-, hl, -⟩ := emit_loop_gen _ _ _ _ _ _ _ _ _ _ _ r hr
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := r
  simp only [Aeneas.Std.uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at h
  rw [← h.2.2]; exact hl

/-! ## A copy reported complete wrote the whole piece -/

theorem copy_part_complete (part out : Slice U8) (written tk : Usize) (out1 : Slice U8)
    (hw : written.val ≤ out.length)
    (h : dns_message.copy_part part 0#usize out written = ok ((tk, true), out1)) :
    written.val + part.length ≤ out.length := by
  unfold dns_message.copy_part at h
  obtain ⟨i1, hi1, h⟩ := DnsNameRun.bind_ok_inv h
  obtain ⟨i3, hi3, h⟩ := DnsNameRun.bind_ok_inv h
  obtain ⟨t, ht, h⟩ := DnsNameRun.bind_ok_inv h
  obtain ⟨en, hen, h⟩ := DnsNameRun.bind_ok_inv h
  obtain ⟨oe, -, h⟩ := DnsNameRun.bind_ok_inv h
  obtain ⟨o, -, h⟩ := DnsNameRun.bind_ok_inv h
  obtain ⟨⟨o1, back⟩, -, h⟩ := DnsNameRun.bind_ok_inv h
  obtain ⟨out2, -, h⟩ := DnsNameRun.bind_ok_inv h
  simp only [lift, ok.injEq] at hi1 hi3 ht hen
  subst hi1 hi3 ht hen
  simp only [ok.injEq, Prod.mk.injEq] at h
  obtain ⟨⟨-, hc⟩, -⟩ := h
  have hc0 : Slice.len part ≤
      core.num.Usize.saturating_add 0#usize (core.cmp.impls.OrdUsize.min
        (core.num.Usize.saturating_sub (Slice.len part) 0#usize)
        (core.num.Usize.saturating_sub (Slice.len out) written)) := by
    simpa using hc
  have hc' := (UScalar.le_equiv _ _).mp hc0
  rw [sat_val, DnsRData.ord_usize_min_val, sat_sub_eq, sat_sub_eq, Slice.len_val, Slice.len_val] at hc'
  simp only [Slice.length]
  have h0 : (0#usize : Usize).val = 0 := rfl
  rw [h0] at hc'
  have : out.val.length ≤ Usize.max := by scalar_tac
  simp only [Slice.length] at *
  omega

theorem copy_fixed_complete {N : Usize} (part : Std.Array U8 N) (out : Slice U8) (written tk : Usize)
    (out1 : Slice U8) (hw : written.val ≤ out.length)
    (h : dns_message.copy_fixed part 0#usize out written = ok ((tk, true), out1)) :
    written.val + N.val ≤ out.length := by
  have hpl : (Array.to_slice part).length = N.val := by
    rw [Slice.length, Array.val_to_slice]; exact part.length_eq
  unfold dns_message.copy_fixed at h
  simp only [↓reduceIte] at h
  obtain ⟨i, hi, h⟩ := DnsNameRun.bind_ok_inv h
  obtain ⟨⟨o, back⟩, hgm, h⟩ := DnsNameRun.bind_ok_inv h
  simp only [Aeneas.Std.uncurry_apply_pair] at h
  simp only [lift, ok.injEq] at hi
  subst hi
  cases o with
  | none =>
    obtain ⟨sl, hsl, h⟩ := DnsNameRun.bind_ok_inv h
    simp only [lift, ok.injEq] at hsl; subst hsl
    have := copy_part_complete _ _ written tk out1 (by rw [(get_mut_gen _ _ _ _ _ hgm none).1]; exact hw) h
    rw [hpl, (get_mut_gen _ _ _ _ _ hgm none).1] at this
    exact this
  | some t0 =>
    have hrange : written ≤ core.num.Usize.saturating_add written N ∧
        (core.num.Usize.saturating_add written N).val ≤ out.length := by
      unfold core.slice.Slice.get_mut at hgm
      simp only [core.slice.index.SliceIndexRangeUsizeSlice.get_mut] at hgm
      split at hgm
      · rename_i hc; exact hc
      · simp at hgm
    have hto : t0.length = (core.num.Usize.saturating_add written N).val - written.val := by
      unfold core.slice.Slice.get_mut at hgm
      simp only [core.slice.index.SliceIndexRangeUsizeSlice.get_mut, hrange.1, hrange.2, and_self,
        ↓reduceIte, ok.injEq, Prod.mk.injEq, Option.some.injEq] at hgm
      rw [← hgm.1]
      simp [Slice.length, List.slice]
      have := hrange.1; scalar_tac
    split at h
    · rename_i heq; simp at heq
    rename_i to' heq
    simp only [Option.some.injEq] at heq
    subst heq
    split at h
    · rename_i hN
      have hNv : t0.length = N.val := by
        have := congrArg UScalar.val hN; rw [Slice.len_val] at this; exact this
      have h1 := (UScalar.le_equiv _ _).mp hrange.1
      have h2 := hrange.2
      omega
    · obtain ⟨sl, hsl, h⟩ := DnsNameRun.bind_ok_inv h
      simp only [lift, ok.injEq] at hsl; subst hsl
      have hb := get_mut_gen _ _ _ _ _ hgm (some t0)
      have := copy_part_complete _ _ written tk out1 (by rw [hb.1]; exact hw) h
      rw [hpl, hb.1] at this
      exact this

theorem pieceOcts_len_header (bytes : Slice U8) (hd : dns_message.Header) :
    (pieceOcts bytes (.Header hd)).length = 12 := by
  simp [pieceOcts]

theorem pieceOcts_len_question (bytes : Slice U8) (k c : U16) :
    (pieceOcts bytes (.Question k c)).length = 4 := by
  simp [pieceOcts]

theorem pieceOcts_len_record (bytes : Slice U8) (k c : U16) (t : U32) (l : U16) :
    (pieceOcts bytes (.Record k c t l)).length = 10 := by
  simp [pieceOcts]

/-- **A copy reported complete, from the piece's start, wrote the whole
piece** at `written`. -/
theorem copy_full (x : dns_message.Piece) (bytes out : Slice U8) (written tk : Usize)
    (out1 : Slice U8) (hw : written.val ≤ out.length)
    (h : dns_message.Piece.copy x bytes 0#usize out written = ok (some (tk, true), out1)) :
    PieceOk bytes x ∧ tk.val = (pieceOcts bytes x).length ∧
      written.val + tk.val ≤ out.length ∧
      spec out1 = (spec out).take written.val ++ pieceOcts bytes x ++
        (spec out).drop (written.val + tk.val) := by
  have hfit : PieceOk bytes x ∧ written.val + (pieceOcts bytes x).length ≤ out.length := by
    cases x with
    | Header hd =>
      unfold dns_message.Piece.copy at h
      eat h
      obtain ⟨⟨p, o⟩, hc, h⟩ := DnsNameRun.bind_ok_inv h
      simp only [Aeneas.Std.uncurry_apply_pair, ok.injEq, Prod.mk.injEq, Option.some.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have := copy_fixed_complete _ out written tk _ hw hc
      rw [pieceOcts_len_header]
      exact ⟨trivial, by simpa using this⟩
    | Question k c =>
      unfold dns_message.Piece.copy at h
      eat h; eat h; eat h; eat h; eat h; eat h
      obtain ⟨⟨p, o⟩, hc, h⟩ := DnsNameRun.bind_ok_inv h
      simp only [Aeneas.Std.uncurry_apply_pair, ok.injEq, Prod.mk.injEq, Option.some.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have := copy_fixed_complete _ out written tk _ hw hc
      rw [pieceOcts_len_question]
      exact ⟨trivial, by simpa using this⟩
    | Record k c t l =>
      unfold dns_message.Piece.copy at h
      eat h; eat h; eat h; eat h; eat h; eat h; eat h; eat h; eat h; eat h; eat h; eat h; eat h
      eat h
      obtain ⟨⟨p, o⟩, hc, h⟩ := DnsNameRun.bind_ok_inv h
      simp only [Aeneas.Std.uncurry_apply_pair, ok.injEq, Prod.mk.injEq, Option.some.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have := copy_fixed_complete _ out written tk _ hw hc
      rw [pieceOcts_len_record]
      exact ⟨trivial, by simpa using this⟩
    | Bytes sp =>
      unfold dns_message.Piece.copy at h
      obtain ⟨o, ho, h⟩ := DnsNameRun.bind_ok_inv h
      cases o with
      | none => simp at h
      | some part =>
        obtain ⟨⟨p, o⟩, hc, h⟩ := DnsNameRun.bind_ok_inv h
        simp only [Aeneas.Std.uncurry_apply_pair, ok.injEq, Prod.mk.injEq, Option.some.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        have hsp : sp.start ≤ sp.end ∧ sp.end.val ≤ bytes.length := by
          unfold fictionet_codec.parse.Span.of at ho
          simp only [core.slice.Slice.get, core.slice.index.SliceIndexRangeUsizeSlice.get] at ho
          by_contra hc
          simp only [hc, ↓reduceIte] at ho
          simp at ho
        have hpart : part.val = (bytes.val.drop sp.start.val).take (sp.end.val - sp.start.val) := by
          unfold fictionet_codec.parse.Span.of at ho
          simp only [core.slice.Slice.get, core.slice.index.SliceIndexRangeUsizeSlice.get, hsp,
            and_self, ↓reduceIte, ok.injEq, Option.some.injEq] at ho
          rw [← ho, Slice.from_val]
          simp [List.slice]
        have hse := (UScalar.le_equiv _ _).mp hsp.1
        have := copy_part_complete part out written tk _ hw hc
        have hpl : part.length = (pieceOcts bytes (.Bytes sp)).length := by
          simp only [Slice.length, hpart, pieceOcts, Dns.slice, spec, List.length_take,
            List.length_drop, List.length_map]
        refine ⟨⟨hse, hsp.2⟩, by rw [← hpl]; exact this⟩
  obtain ⟨hok, hroom⟩ := hfit
  obtain ⟨len, out', hc, hl, hol, hsp⟩ := copy_piece x bytes out written hok hroom
  rw [hc, ok.injEq, Prod.mk.injEq, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨⟨rfl, -⟩, rfl⟩ := h
  exact ⟨hok, hl, by rw [hl]; exact hroom, hsp⟩

end DnsEncBack
