import Http3Proofs.Lemmas.Pair

set_option autoImplicit false

/-! # Effect lemmas for `http3.ReadPair`

Single owning `Effect` module for `http3.ReadPair.new`, `reset`, `full`,
`byte`, `advance_byte`, and `next`. -/

open Aeneas Aeneas.Std Result
open fictionet_proto_quic fictionet_proto_http3 Wire

namespace Http3Rfc.Pair

variable {T : Type} (PI : http3.Pair T)

theorem new_first : ∃ s, http3.ReadPair.new PI = ok s ∧ PairFirst s [] :=
  ⟨_, by unfold http3.ReadPair.new; rw [default_eq, bind_ok],
    { int := empty_on, first := rfl, used := rfl, done := rfl, out := rfl }⟩

theorem reset_first (s : http3.ReadPair T) :
    ∃ s', http3.ReadPair.Insts.Fictionet_codecParseParseTError.reset PI s = ok s' ∧
      PairFirst s' [] := by
  obtain ⟨s', h, hf⟩ := new_first PI
  exact ⟨s', by simp only [http3.ReadPair.Insts.Fictionet_codecParseParseTError.reset, h], hf⟩

theorem full_open (s : http3.ReadPair T) (hd : s.done = false) (ho : s.out = none) :
    http3.ReadPair.Insts.Fictionet_codecParseBytewise.full PI s = ok false := by
  simp [http3.ReadPair.Insts.Fictionet_codecParseBytewise.full, hd, ho,
    core.option.Option.is_some]

theorem byte_done (s : http3.ReadPair T) (hd : s.done = true) (b : U8) :
    pairByte PI s b = ok s := by
  simp [pairByte, http3.ReadPair.Insts.Fictionet_codecParseBytewise.byte,
    http3.ReadPair.Insts.Fictionet_codecParseBytewise.full, hd]

theorem next_eq (s : http3.ReadPair T) :
    http3.ReadPair.Insts.Fictionet_codecParseParseTError.next PI s =
      ok (s.out, { s with out := none }) := rfl

/-- One octet of the first integer: still not whole, or whole and then
checked by the first rule, which passes or refuses it. -/
theorem first_step (s : http3.ReadPair T) (p : List U8) (hs : PairFirst s p) (c : U8)
    (hF : ∀ x, ∃ r, PI.first x = ok r) :
    ∃ s', pairByte PI s c = ok s' ∧
      (PairFirst s' (p ++ [c]) ∨ Nonempty (FirstIntDone PI s' p c)) := by
  have hp := (intOn_short hs.int).2
  obtain ⟨m, hm, hmv⟩ := usize_succ s.used (by have := usize_big; rw [hs.used]; omega)
  obtain ⟨i, hi, hn⟩ := int_step s.integer p hs.int c
  have hfull := full_open PI s hs.done hs.out
  rcases hn with ⟨hon, hout⟩ | ⟨hd⟩
  · refine ⟨{ s with integer := { i with out := none }, used := m }, ?_, Or.inl {
      int := by rw [clear_out i hout]; exact hon
      first := hs.first
      used := by simp [hmv, hs.used]
      done := hs.done
      out := hs.out
    }⟩
    simp only [pairByte, http3.ReadPair.Insts.Fictionet_codecParseBytewise.byte, hfull,
      Bool.false_eq_true, ↓reduceIte, bind_ok, http3.ReadPair.advance_byte, lift, hm,
      core.option.Option.ok_or, Library.result_branch_ok, hi]
    rw [int_next_eq]
    simp only [bind_ok, uncurry_apply_pair, hout]
    rw [found_none]
    simp only [bind_ok, Library.result_branch_ok, uncurry_apply_pair]
  · obtain ⟨hd⟩ := hd
    obtain ⟨r, hr⟩ := hF hd.varint
    cases r with
    | Ok u =>
      cases u
      refine ⟨{ s with integer := quic.varint.Integer.EMPTY, first := some hd.varint, used := m }, ?_,
        Or.inr ⟨{
          x := hd.varint
          dec := hd.dec_eq
          width := hd.width_eq
          outcome := Or.inl ⟨hr, {
            int := empty_on
            first := rfl
            dec := hd.dec_eq
            width := hd.width_eq
            used := by simp [hmv, hs.used]
            done := hs.done
            out := hs.out
          }⟩
        }⟩⟩
      simp only [pairByte, http3.ReadPair.Insts.Fictionet_codecParseBytewise.byte, hfull,
        Bool.false_eq_true, ↓reduceIte, bind_ok, http3.ReadPair.advance_byte, lift, hm,
        core.option.Option.ok_or, Library.result_branch_ok, hi]
      rw [int_next_eq]
      simp only [bind_ok, uncurry_apply_pair, hd.out_eq]
      rw [found_last]
      simp only [bind_ok, Library.result_branch_ok, hs.first, hr]
      rw [reset_eq]
      simp only [bind_ok, uncurry_apply_pair]
    | Err e =>
      refine ⟨{ s with integer := { i with out := none }, used := m, done := true, out := some (.Err e) },
        ?_, Or.inr ⟨{
          x := hd.varint
          dec := hd.dec_eq
          width := hd.width_eq
          outcome := Or.inr ⟨e, hr, rfl, rfl⟩
        }⟩⟩
      simp only [pairByte, http3.ReadPair.Insts.Fictionet_codecParseBytewise.byte, hfull,
        Bool.false_eq_true, ↓reduceIte, bind_ok, http3.ReadPair.advance_byte, lift, hm,
        core.option.Option.ok_or, Library.result_branch_ok, hi]
      rw [int_next_eq]
      simp only [bind_ok, uncurry_apply_pair, hd.out_eq]
      rw [found_last]
      simp only [bind_ok, Library.result_branch_ok, hs.first, hr, Library.result_branch_err,
        Library.result_residual_same, uncurry_apply_pair]

/-- One octet of the second integer: still not whole, or whole and then
checked by the second rule, which gives the pair or refuses it. -/
theorem second_step (s : http3.ReadPair T) (x : quic.varint.VarInt) (a q : List U8)
    (hs : PairSecond s x a q) (c : U8) (hS : ∀ x y, ∃ r, PI.second x y = ok r)
    (hO : ∀ x y, ∃ t, PI.of x y = ok t) :
    ∃ s', pairByte PI s c = ok s' ∧
      (PairSecond s' x a (q ++ [c]) ∨ Nonempty (SecondIntDone PI s' x a q c)) := by
  have hp := (intOn_short hs.int).2
  have ha := dec_length a _ hs.dec
  obtain ⟨m, hm, hmv⟩ := usize_succ s.used (by have := usize_big; rw [hs.used]; omega)
  obtain ⟨i, hi, hn⟩ := int_step s.integer q hs.int c
  have hfull := full_open PI s hs.done hs.out
  rcases hn with ⟨hon, hout⟩ | ⟨hd⟩
  · refine ⟨{ s with integer := { i with out := none }, used := m }, ?_, Or.inl {
      int := by rw [clear_out i hout]; exact hon
      first := hs.first
      dec := hs.dec
      width := hs.width
      used := by simp [hmv, hs.used]; omega
      done := hs.done
      out := hs.out
    }⟩
    simp only [pairByte, http3.ReadPair.Insts.Fictionet_codecParseBytewise.byte, hfull,
      Bool.false_eq_true, ↓reduceIte, bind_ok, http3.ReadPair.advance_byte, lift, hm,
      core.option.Option.ok_or, Library.result_branch_ok, hi]
    rw [int_next_eq]
    simp only [bind_ok, uncurry_apply_pair, hout]
    rw [found_none]
    simp only [bind_ok, Library.result_branch_ok, uncurry_apply_pair]
  · obtain ⟨hd⟩ := hd
    obtain ⟨r, hr⟩ := hS x hd.varint
    cases r with
    | Ok u =>
      cases u
      obtain ⟨t, ht⟩ := hO x hd.varint
      refine ⟨{ s with integer := { i with out := none }, used := m, done := true, out := some (.Ok (.Last t)) },
        ?_, Or.inr ⟨{
          y := hd.varint
          dec := hd.dec_eq
          width := hd.width_eq
          done := rfl
          used := by simp [hmv, hs.used]; omega
          outcome := Or.inl ⟨hr, t, ht, rfl⟩
        }⟩⟩
      simp only [pairByte, http3.ReadPair.Insts.Fictionet_codecParseBytewise.byte, hfull,
        Bool.false_eq_true, ↓reduceIte, bind_ok, http3.ReadPair.advance_byte, lift, hm,
        core.option.Option.ok_or, Library.result_branch_ok, hi]
      rw [int_next_eq]
      simp only [bind_ok, uncurry_apply_pair, hd.out_eq]
      rw [found_last]
      simp only [bind_ok, Library.result_branch_ok, hs.first, hr, ht, uncurry_apply_pair]
    | Err e =>
      refine ⟨{ s with integer := { i with out := none }, used := m, done := true, out := some (.Err e) },
        ?_, Or.inr ⟨{
          y := hd.varint
          dec := hd.dec_eq
          width := hd.width_eq
          done := rfl
          used := by simp [hmv, hs.used]; omega
          outcome := Or.inr ⟨e, hr, rfl⟩
        }⟩⟩
      simp only [pairByte, http3.ReadPair.Insts.Fictionet_codecParseBytewise.byte, hfull,
        Bool.false_eq_true, ↓reduceIte, bind_ok, http3.ReadPair.advance_byte, lift, hm,
        core.option.Option.ok_or, Library.result_branch_ok, hi]
      rw [int_next_eq]
      simp only [bind_ok, uncurry_apply_pair, hd.out_eq]
      rw [found_last]
      simp only [bind_ok, Library.result_branch_ok, hs.first, hr, Library.result_branch_err,
        Library.result_residual_same, uncurry_apply_pair]

end Http3Rfc.Pair
