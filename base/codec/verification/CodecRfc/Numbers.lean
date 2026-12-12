module

public import CodecMeaning.Read
public import CodecMeaning.Uint
public import CodecRfc.Rooms

@[expose] public section

/-! # Fixed-width numbers against the wire prelude

The wire prelude states how an unsigned number sits in a fixed number of
octets: most significant first (`Wire.beNat`, `Wire.beBytes`, network byte
order as RFC 791 Appendix B and RFC 1700 state it) or least significant
first (`Wire.leNat`, `Wire.leBytes`). Each theorem states a translated
reader or writer against them. -/

open Aeneas Aeneas.Std Result
open fictionet_codec Library

namespace CodecRfc.Numbers

/-- `Be::number` reads a field of at most eight bytes as its big-endian
number. -/
theorem be_number_rfc (field : Slice U8) (h : field.val.length ≤ 8) :
    parse.Be.Insts.Fictionet_codecParseEndian.number field ⦃ v =>
      v.val = Wire.beNat field.val ⦄ := by
  obtain ⟨v, hv, hval⟩ := CodecMeaning.be_number.number field h
  change parse.Be.Insts.Fictionet_codecParseEndian.number field = ok v at hv
  rw [hv, WP.spec_ok]
  exact hval

/-- `Le::number` reads a field of at most eight bytes as its little-endian
number. -/
theorem le_number_rfc (field : Slice U8) (h : field.val.length ≤ 8) :
    parse.Le.Insts.Fictionet_codecParseEndian.number field ⦃ v =>
      v.val = Wire.leNat field.val ⦄ := by
  obtain ⟨v, hv, hval⟩ := CodecMeaning.le_number.number field h
  change parse.Le.Insts.Fictionet_codecParseEndian.number field = ok v at hv
  rw [hv, WP.spec_ok]
  exact hval

/-- `Uint::<N, Be, u64>::read` gives the big-endian number of the first `N`
bytes, and `N`, when the width is one to eight and there are `N` bytes; and
nothing otherwise. -/
theorem uint_read_be_rfc (N : Usize) (bytes : Slice U8) :
    parse.Uint.read N parse.Be.Insts.Fictionet_codecParseEndian
        U64.Insts.Fictionet_codecParseNumber bytes =
      ok (if N.val ≠ 0 ∧ N.val ≤ 8 ∧ N.val ≤ bytes.val.length
        then some (⟨BitVec.ofNat 64 (Wire.beNat (bytes.val.take N.val))⟩, N) else none) := by
  rw [CodecMeaning.uint_read_eq N _ _ CodecMeaning.be_number CodecMeaning.u64_number bytes]
  congr 1
  by_cases hc : N.val ≠ 0 ∧ N.val ≤ 8 ∧ N.val ≤ bytes.val.length
  · have hlt := Wire.beNat_lt (bytes.val.take N.val)
    have hlen : (bytes.val.take N.val).length ≤ 8 := by rw [List.length_take]; omega
    have hpow : 256 ^ (bytes.val.take N.val).length ≤ 256 ^ 8 :=
      Nat.pow_le_pow_right (by decide) hlen
    have hm : Wire.beNat (bytes.val.take N.val) ≤ 18446744073709551615 := by
      have : (256 : Nat) ^ 8 = 18446744073709551616 := by decide
      omega
    simp only [hc, hm, and_self, ↓reduceIte, ne_eq, not_false_eq_true]
    rfl
  · simp only [hc, ↓reduceIte, ite_eq_right_iff]
    intro h
    exact absurd ⟨h.1, h.2.1, h.2.2.1⟩ hc

/-- `Uint::<N, Le, u64>::read` gives the little-endian number of the first
`N` bytes, and `N`, when the width is one to eight and there are `N` bytes;
and nothing otherwise. -/
theorem uint_read_le_rfc (N : Usize) (bytes : Slice U8) :
    parse.Uint.read N parse.Le.Insts.Fictionet_codecParseEndian
        U64.Insts.Fictionet_codecParseNumber bytes =
      ok (if N.val ≠ 0 ∧ N.val ≤ 8 ∧ N.val ≤ bytes.val.length
        then some (⟨BitVec.ofNat 64 (Wire.leNat (bytes.val.take N.val))⟩, N) else none) := by
  rw [CodecMeaning.uint_read_eq N _ _ CodecMeaning.le_number CodecMeaning.u64_number bytes]
  congr 1
  by_cases hc : N.val ≠ 0 ∧ N.val ≤ 8 ∧ N.val ≤ bytes.val.length
  · have hlt := Wire.leNat_lt (bytes.val.take N.val)
    have hlen : (bytes.val.take N.val).length ≤ 8 := by rw [List.length_take]; omega
    have hpow : 256 ^ (bytes.val.take N.val).length ≤ 256 ^ 8 :=
      Nat.pow_le_pow_right (by decide) hlen
    have hm : Wire.leNat (bytes.val.take N.val) ≤ 18446744073709551615 := by
      have : (256 : Nat) ^ 8 = 18446744073709551616 := by decide
      omega
    simp only [hc, hm, and_self, ↓reduceIte, ne_eq, not_false_eq_true]
    rfl
  · simp only [hc, ↓reduceIte, ite_eq_right_iff]
    intro h
    exact absurd ⟨h.1, h.2.1, h.2.2.1⟩ hc

/-- `PutUint::<N, Be>::new(v)` writes `v` big-endian in `N` bytes into any
rooms, one `emit` call per room: the first bytes of the encoding, as many as
the rooms hold together. -/
theorem put_uint_be_rfc (N : Usize) (v : U64) (e : emit.PutUint parse.Be N)
    (he : emit.PutUint.new parse.Be N v = ok e) (rooms : List (Slice U8)) :
    ∃ e', rooms.foldlM (fun acc out => do
        let r ← emit.PutUint.Insts.Fictionet_codecEmitEmit.emit
          parse.Be.Insts.Fictionet_codecParseEndian acc.2 out
        ok (acc.1 ++ r.2.2.val.take r.1.1.val, r.2.1)) ([], e) =
      ok ((Wire.beBytes N.val v.val).take (rooms.map (·.val.length)).sum, e') := by
  obtain ⟨e', h⟩ := rooms_of_writes rooms [] (CodecMeaning.putUint_be_writes v e he)
  exact ⟨e', h⟩

/-- `PutUint::<N, Le>::new(v)` writes `v` little-endian in `N` bytes into
any rooms, one `emit` call per room. -/
theorem put_uint_le_rfc (N : Usize) (v : U64) (e : emit.PutUint parse.Le N)
    (he : emit.PutUint.new parse.Le N v = ok e) (rooms : List (Slice U8)) :
    ∃ e', rooms.foldlM (fun acc out => do
        let r ← emit.PutUint.Insts.Fictionet_codecEmitEmit.emit
          parse.Le.Insts.Fictionet_codecParseEndian acc.2 out
        ok (acc.1 ++ r.2.2.val.take r.1.1.val, r.2.1)) ([], e) =
      ok ((Wire.leBytes N.val v.val).take (rooms.map (·.val.length)).sum, e') := by
  obtain ⟨e', h⟩ := rooms_of_writes rooms [] (CodecMeaning.putUint_le_writes v e he)
  exact ⟨e', h⟩

/-- Feeding bytes to a lawful parser, one translated `byte` call per byte,
reaches the state the meaning's `feed` reaches when it takes every byte. -/
theorem foldlM_of_feed {P : Type} {PI : parse.Bytewise P} {full : P → Bool}
    {byte : P → U8 → P} (law : CodecInputProofs.Lawful PI full byte) :
    ∀ (l : List U8) (s s1 : P), CodecInputProofs.feed full byte s l = (s1, []) →
      l.foldlM PI.byte s = ok s1 := by
  intro l
  induction l with
  | nil =>
    intro s s1 h
    simp only [CodecInputProofs.feed, Prod.mk.injEq] at h
    rw [← h.1]
    rfl
  | cons b l ih =>
    intro s s1 h
    by_cases hf : full s = true
    · simp [CodecInputProofs.feed, hf] at h
    · simp only [CodecInputProofs.feed, hf, Bool.false_eq_true, ↓reduceIte] at h
      rw [List.foldlM_cons, law.byte_eq, bind_tc_ok]
      exact ih _ _ h

/-- `Uint::<N, Be, u64>`, from `Uint::new`, fed up to `N` bytes one `byte`
call at a time: after exactly `N` bytes it is full and gives their
big-endian number as its last value; after fewer it is not full and gives
nothing yet. -/
theorem uint_bytes_be_rfc (N : Usize) (hN : 1 ≤ N.val ∧ N.val ≤ 8) (l : List U8)
    (hl : l.length ≤ N.val) :
    ∃ s t, (do
        let s0 ← parse.Uint.new parse.Be U64 N
        l.foldlM (parse.Uint.Insts.Fictionet_codecParseBytewise.byte
          parse.Be.Insts.Fictionet_codecParseEndian U64.Insts.Fictionet_codecParseNumber) s0) =
          ok s ∧
      (l.length = N.val →
        parse.Uint.Insts.Fictionet_codecParseBytewise.full
          parse.Be.Insts.Fictionet_codecParseEndian U64.Insts.Fictionet_codecParseNumber s =
          ok true ∧
        parse.Uint.Insts.Fictionet_codecParseParseTUintError.next
          parse.Be.Insts.Fictionet_codecParseEndian U64.Insts.Fictionet_codecParseNumber s =
          ok (some (.Ok (.Last ⟨BitVec.ofNat 64 (Wire.beNat l)⟩)), t)) ∧
      (l.length < N.val →
        parse.Uint.Insts.Fictionet_codecParseBytewise.full
          parse.Be.Insts.Fictionet_codecParseEndian U64.Insts.Fictionet_codecParseNumber s =
          ok false ∧
        parse.Uint.Insts.Fictionet_codecParseParseTUintError.next
          parse.Be.Insts.Fictionet_codecParseEndian U64.Insts.Fictionet_codecParseNumber s = ok (none, s)) := by
  have law := CodecInputProofs.uint_lawful N parse.Be.Insts.Fictionet_codecParseEndian
    U64.Insts.Fictionet_codecParseNumber CodecMeaning.be_push.total
    (by obtain ⟨m, hm, _⟩ := CodecMeaning.u64_number.max_eq; exact ⟨m, hm⟩)
    CodecMeaning.u64_number.total
  obtain ⟨s0, hs0⟩ : ∃ s0, parse.Uint.new parse.Be U64 N = ok s0 := ⟨_, CodecMeaning.uint_new _ _ N⟩
  have hr := (CodecMeaning.uint_reads N parse.Be.Insts.Fictionet_codecParseEndian
    U64.Insts.Fictionet_codecParseNumber CodecMeaning.be_push CodecMeaning.u64_number s0 hs0).meets l
  have hbad : ¬ (N.val = 0 ∨ 8 < N.val) := by omega
  rw [hs0, bind_ok]
  by_cases heq : l.length = N.val
  · have hm : Wire.beNat (l.take N.val) ≤ 18446744073709551615 := by
      rw [← heq, List.take_length]
      have hlt := Wire.beNat_lt l
      have hpow : 256 ^ l.length ≤ 256 ^ 8 := Nat.pow_le_pow_right (by decide) (by omega)
      have : (256 : Nat) ^ 8 = 18446744073709551616 := by decide
      omega
    simp only [CodecMeaning.uintReads, hbad, ↓reduceIte, show N.val ≤ l.length by omega, hm,
      CodecMeaning.Parser.MeetsAt] at hr
    obtain ⟨-, s1, s2, hfeed, hfull, hnext⟩ := hr
    rw [← heq, List.drop_length] at hfeed
    refine ⟨s1, s2, foldlM_of_feed law l s0 s1 hfeed, fun _ => ⟨?_, ?_⟩, fun h => absurd heq (by omega)⟩
    · rw [← hfull]
      exact law.full_eq s1
    · rw [← heq, List.take_length] at hnext
      exact hnext
  · have hlt : l.length < N.val := by omega
    simp only [CodecMeaning.uintReads, hbad, ↓reduceIte, show ¬ N.val ≤ l.length by omega,
      CodecMeaning.Parser.MeetsAt] at hr
    obtain ⟨s1, hfeed, hfull, hnext, -⟩ := hr
    refine ⟨s1, s1, foldlM_of_feed law l s0 s1 hfeed, fun h => absurd h heq, fun _ => ⟨?_, hnext⟩⟩
    rw [← hfull]
    exact law.full_eq s1

/-- `Uint::<N, Le, u64>`, from `Uint::new`, fed up to `N` bytes one `byte`
call at a time: after exactly `N` bytes it is full and gives their
little-endian number as its last value; after fewer it is not full and gives
nothing yet. -/
theorem uint_bytes_le_rfc (N : Usize) (hN : 1 ≤ N.val ∧ N.val ≤ 8) (l : List U8)
    (hl : l.length ≤ N.val) :
    ∃ s t, (do
        let s0 ← parse.Uint.new parse.Le U64 N
        l.foldlM (parse.Uint.Insts.Fictionet_codecParseBytewise.byte
          parse.Le.Insts.Fictionet_codecParseEndian U64.Insts.Fictionet_codecParseNumber) s0) =
          ok s ∧
      (l.length = N.val →
        parse.Uint.Insts.Fictionet_codecParseBytewise.full
          parse.Le.Insts.Fictionet_codecParseEndian U64.Insts.Fictionet_codecParseNumber s =
          ok true ∧
        parse.Uint.Insts.Fictionet_codecParseParseTUintError.next
          parse.Le.Insts.Fictionet_codecParseEndian U64.Insts.Fictionet_codecParseNumber s =
          ok (some (.Ok (.Last ⟨BitVec.ofNat 64 (Wire.leNat l)⟩)), t)) ∧
      (l.length < N.val →
        parse.Uint.Insts.Fictionet_codecParseBytewise.full
          parse.Le.Insts.Fictionet_codecParseEndian U64.Insts.Fictionet_codecParseNumber s =
          ok false ∧
        parse.Uint.Insts.Fictionet_codecParseParseTUintError.next
          parse.Le.Insts.Fictionet_codecParseEndian U64.Insts.Fictionet_codecParseNumber s = ok (none, s)) := by
  have law := CodecInputProofs.uint_lawful N parse.Le.Insts.Fictionet_codecParseEndian
    U64.Insts.Fictionet_codecParseNumber CodecMeaning.le_push.total
    (by obtain ⟨m, hm, _⟩ := CodecMeaning.u64_number.max_eq; exact ⟨m, hm⟩)
    CodecMeaning.u64_number.total
  obtain ⟨s0, hs0⟩ : ∃ s0, parse.Uint.new parse.Le U64 N = ok s0 := ⟨_, CodecMeaning.uint_new _ _ N⟩
  have hr := (CodecMeaning.uint_reads N parse.Le.Insts.Fictionet_codecParseEndian
    U64.Insts.Fictionet_codecParseNumber CodecMeaning.le_push CodecMeaning.u64_number s0 hs0).meets l
  have hbad : ¬ (N.val = 0 ∨ 8 < N.val) := by omega
  rw [hs0, bind_ok]
  by_cases heq : l.length = N.val
  · have hm : Wire.leNat (l.take N.val) ≤ 18446744073709551615 := by
      rw [← heq, List.take_length]
      have hlt := Wire.leNat_lt l
      have hpow : 256 ^ l.length ≤ 256 ^ 8 := Nat.pow_le_pow_right (by decide) (by omega)
      have : (256 : Nat) ^ 8 = 18446744073709551616 := by decide
      omega
    simp only [CodecMeaning.uintReads, hbad, ↓reduceIte, show N.val ≤ l.length by omega, hm,
      CodecMeaning.Parser.MeetsAt] at hr
    obtain ⟨-, s1, s2, hfeed, hfull, hnext⟩ := hr
    rw [← heq, List.drop_length] at hfeed
    refine ⟨s1, s2, foldlM_of_feed law l s0 s1 hfeed, fun _ => ⟨?_, ?_⟩, fun h => absurd heq (by omega)⟩
    · rw [← hfull]
      exact law.full_eq s1
    · rw [← heq, List.take_length] at hnext
      exact hnext
  · have hlt : l.length < N.val := by omega
    simp only [CodecMeaning.uintReads, hbad, ↓reduceIte, show ¬ N.val ≤ l.length by omega,
      CodecMeaning.Parser.MeetsAt] at hr
    obtain ⟨s1, hfeed, hfull, hnext, -⟩ := hr
    refine ⟨s1, s1, foldlM_of_feed law l s0 s1 hfeed, fun h => absurd h heq, fun _ => ⟨?_, hnext⟩⟩
    rw [← hfull]
    exact law.full_eq s1

end CodecRfc.Numbers
