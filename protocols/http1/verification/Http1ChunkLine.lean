import FictionetProtoHttp1
import Http1Numeral
import Http1ChunkLineFacts
import CodecMeaning
import Proofs

/-! # The chunk line reader

`protocols/http1/src/http1/chunk_line.rs` reads the line that starts a chunk,
`chunk-size [ chunk-ext ] CRLF` (RFC 9112 7.1, 7.1.1), with BWS parsed and a
bare CR rejected or read as SP as the recipient chose (RFC 9112 2.2).

One theorem per translated function, each caller using its callees'
theorems; each states that the function returns `ok` and what it returns.
`byte_spec` shows the translated byte transition is `Http1ChunkLineFacts.step`
on the octet's spec byte, and `chunk_line_reads` is the closing theorem: from
`ChunkLine::new`, on every input, the reader gives the spec's first chunk
size line with its size (exact up to the limit, otherwise `TooLarge`),
refuses with `Malformed` exactly at the first byte after which no line can
follow, or takes every byte when they can still start a line (ending there
refuses with `Cut`, unless no byte came). -/

open Aeneas Aeneas.Std Result
open fictionet_proto_http1 fictionet_codec
open CodecMeaning CodecInputProofs
open Http1Spec (Choices)

namespace Http1ChunkLine

abbrev ChunkLine := http1.chunk_line.ChunkLine
abbrev TSpot := http1.chunk_line.Spot
abbrev ChunkSize := http1.chunk_line.ChunkSize
abbrev ChunkLineError := http1.chunk_line.ChunkLineError

namespace F
export Http1ChunkLineFacts (Spot adv ends St step fresh isReplace init afeed Inv trace Trace
  outcome afeed_outcome Outcome)
end F

/-! ## Bytes and spots -/

theorem of_spec {α : Type} {m : Result α} {p : α → Prop} (h : WP.spec m p) :
    ∃ y, m = ok y ∧ p y := by
  cases m with
  | ret y => exact ⟨y, rfl, (WP.spec_ok y).mp h⟩
  | vis e k => exact absurd h (by simp)
  | div => exact absurd h (by simp)

/-- The spec octet a translated byte stands for. -/
def specByte (b : U8) : Http1Spec.Byte := UInt8.ofNat b.val

def specBytes (l : List U8) : Http1Spec.Bytes := l.map specByte

theorem octet_specByte (b : U8) : Http1Spec.Shared.octet (specByte b) = b := by
  unfold Http1Spec.Shared.octet specByte
  rw [UInt8.toNat_ofNat']
  have : b.val % 2 ^ 8 = b.val := Nat.mod_eq_of_lt (by have := Wire.val_lt b; omega)
  rw [this]
  exact Wire.byte_val_self b

theorem specByte_inj {a b : U8} (h : specByte a = specByte b) : a = b := by
  rw [← octet_specByte a, ← octet_specByte b, h]

theorem specByte_eq_iff (a b : U8) : a = b ↔ specByte a = specByte b :=
  ⟨fun h => h ▸ rfl, specByte_inj⟩

theorem specBytes_append (a b : List U8) : specBytes (a ++ b) = specBytes a ++ specBytes b := by
  simp [specBytes]

theorem specBytes_length (l : List U8) : (specBytes l).length = l.length := by
  simp [specBytes]

theorem specBytes_drop (l : List U8) (k : Nat) : specBytes (l.drop k) = (specBytes l).drop k := by
  simp [specBytes, List.map_drop]

theorem specBytes_nil (l : List U8) : specBytes l = [] ↔ l = [] := by
  simp [specBytes]

/-- A predicate on translated bytes agrees with one on spec bytes when it does
on every octet. -/
theorem by_octet (P : U8 → Bool) (Q : Http1Spec.Byte → Bool)
    (h : ∀ x : UInt8, P (Http1Spec.Shared.octet x) = Q x) (b : U8) : P b = Q (specByte b) := by
  rw [← h, octet_specByte]

def spotOf : TSpot → F.Spot
  | .Start => .start
  | .Size => .size
  | .Gap => .gap
  | .Semi => .semi
  | .Name => .extName
  | .NameGap => .nameGap
  | .Equals => .equals
  | .Word => .word
  | .Quoted => .quoted
  | .Escape => .escape
  | .Closed => .closed
  | .Bad => .bad

def spotTo : F.Spot → TSpot
  | .start => .Start
  | .size => .Size
  | .gap => .Gap
  | .semi => .Semi
  | .extName => .Name
  | .nameGap => .NameGap
  | .equals => .Equals
  | .word => .Word
  | .quoted => .Quoted
  | .escape => .Escape
  | .closed => .Closed
  | .bad => .Bad

theorem spotOf_to (s : F.Spot) : spotOf (spotTo s) = s := by cases s <;> rfl

theorem spotTo_of (s : TSpot) : spotTo (spotOf s) = s := by cases s <;> rfl

/-! ## Byte classes, one theorem per translated function -/

theorem is_ws_spec (b : U8) : http1.chunk_line.is_ws b = ok (Http1Spec.isWsp (specByte b)) := by
  unfold http1.chunk_line.is_ws
  congr 1
  exact by_octet (fun b => (b = 32#u8) || (b = 9#u8)) Http1Spec.isWsp (by decide) b

theorem is_qdtext_spec (b : U8) :
    http1.chunk_line.is_qdtext b = ok (Http1Spec.isQdtext (specByte b)) := by
  unfold http1.chunk_line.is_qdtext
  congr 1
  exact by_octet (fun b => (b = 9#u8) || ((((b >= 32#u8) && (b != 127#u8)) && (b != 34#u8)) &&
    (b != 92#u8))) Http1Spec.isQdtext (by decide) b

theorem is_pair_spec (b : U8) :
    http1.chunk_line.is_pair b = ok (Http1Spec.isQuotedPairChar (specByte b)) := by
  unfold http1.chunk_line.is_pair
  congr 1
  exact by_octet (fun b => (b = 9#u8) || ((b >= 32#u8) && (b != 127#u8)))
    Http1Spec.isQuotedPairChar (by decide) b

theorem is_hex_spec (b : U8) : http1.chunk_line.is_hex b = ok (Http1Spec.isHexdig (specByte b)) := by
  unfold http1.chunk_line.is_hex
  obtain ⟨d, hd, hiff, _⟩ := of_spec (Http1Numeral.digit_spec b 16#u64 (Or.inr rfl))
  have h1 : Http1NumeralFacts.isDigitOf 16 b = Http1Spec.isHexdig (specByte b) := by
    rw [← Http1NumeralFacts.hexdig_octet, octet_specByte]
  rw [hd]
  simp only [bind_ok, ok.injEq]
  have h16 : (16#u64 : U64).val = 16 := rfl
  rw [h16] at hiff
  rw [← h1, Bool.eq_iff_iff, decide_eq_true_iff, ← hiff]
  exact ⟨fun h => by scalar_tac, fun h => by scalar_tac⟩

theorem token_spec (b : U8) :
    ascii.Token.Insts.Fictionet_codecAsciiClass.has b = ok (Http1Spec.isTchar (specByte b)) := by
  rw [token_has_spec]
  congr 1
  exact by_octet tokenByte Http1Spec.isTchar (by decide) b

theorem byte_lit (b : U8) (k : U8) : (b = k) = (specByte b = specByte k) :=
  propext (specByte_eq_iff b k)


theorem if_t {α : Type} {c : Prop} [Decidable c] (h : c) (a b : α) :
    (if c then a else b) = a := by simp [h]

theorem if_f {α : Type} {c : Prop} [Decidable c] (h : ¬ c) (a b : α) :
    (if c then a else b) = b := by simp [h]

theorem lit10 (b : U8) : (b = 10#u8) = (specByte b = Http1Spec.bLF) := by
  rw [byte_lit]; rfl
theorem lit13 (b : U8) : (b = 13#u8) = (specByte b = Http1Spec.bCR) := by
  rw [byte_lit]; rfl
theorem lit34 (b : U8) : (b = 34#u8) = (specByte b = Http1Spec.bDQUOTE) := by
  rw [byte_lit]; rfl
theorem lit59 (b : U8) : (b = 59#u8) = (specByte b = Http1Spec.bSemi) := by
  rw [byte_lit]; rfl
theorem lit61 (b : U8) : (b = 61#u8) = (specByte b = Http1Spec.bEq) := by
  rw [byte_lit]; rfl
theorem lit92 (b : U8) : (b = 92#u8) = (specByte b = Http1Spec.bBackslash) := by
  rw [byte_lit]; rfl
theorem sp32 : specByte 32#u8 = Http1Spec.bSP := rfl

/-! ## The automaton, one theorem per translated function -/

theorem after_run_eq (b : U8) (more : Bool) (same : TSpot) :
    http1.chunk_line.after_run b more same =
      ok (spotTo (Http1ChunkLineFacts.afterRun (specByte b) more (spotOf same))) := by
  unfold http1.chunk_line.after_run Http1ChunkLineFacts.afterRun
  cases more
  · simp only [Bool.false_eq_true, ↓reduceIte, is_ws_spec, bind_ok, lit59]
    split_ifs <;> simp_all [spotTo]
  · simp [spotTo_of]

theorem advance_eq (g : TSpot) (b : U8) :
    http1.chunk_line.advance g b = ok (spotTo (F.adv (spotOf g) (specByte b))) := by
  cases g <;>
    simp only [http1.chunk_line.advance, Http1ChunkLineFacts.adv, spotOf, is_ws_spec,
      is_hex_spec, token_spec, is_qdtext_spec, is_pair_spec, after_run_eq, bind_ok, lit34, lit59,
      lit61, lit92, beq_iff_eq] <;>
    (try split_ifs) <;> simp_all [spotTo]

theorem ends_eq (g : TSpot) : http1.chunk_line.ends g = ok (F.ends (spotOf g)) := by
  cases g <;> rfl

theorem is_bad_eq (g : TSpot) : http1.chunk_line.is_bad g = ok (decide (spotOf g = .bad)) := by
  cases g <;> rfl

theorem is_start_eq (g : TSpot) :
    http1.chunk_line.is_start g = ok (decide (spotOf g = .start)) := by
  cases g <;> rfl

/-! ## The reader's state -/

/-- The size a line gives: exact up to the limit, otherwise `TooLarge`. -/
def sizeOf (most : U64) (v : Nat) : ChunkSize :=
  if v ≤ most.val then .Exact ⟨BitVec.ofNat 64 v⟩ else .TooLarge

/-- The translated reader stands for the abstract reader state. -/
def Rel (ch : Choices) (most : U64) (st : ChunkLine) : F.St → Prop
  | .running g cr v => st.cr_as_space = F.isReplace ch ∧ st.size.most = most ∧
      st.given = false ∧ st.out = none ∧ spotOf st.spot = g ∧ st.cr = cr ∧
      Http1Numeral.Holds st.size v ∧ st.size.seen = (g != .start)
  | .done v => st.given = true ∧ st.out = some (.Ok (.Last (sizeOf most v)))
  | .failed => st.given = true ∧ st.out = some (.Err .Malformed)

theorem give_eq (st : ChunkLine) (out) :
    http1.chunk_line.ChunkLine.give st out = ok { st with given := true, out := some out } := rfl

theorem rel_failed (ch : Choices) (most : U64) (st : ChunkLine) :
    Rel ch most { st with given := true, out := some (.Err .Malformed) } .failed :=
  ⟨rfl, rfl⟩

theorem finish_spec {ch : Choices} {most : U64} {st : ChunkLine} {g : F.Spot} {cr : Bool} {v : Nat}
    (h : Rel ch most st (.running g cr v)) (he : F.ends g = true) :
    ∃ st', http1.chunk_line.ChunkLine.finish st = ok st' ∧ Rel ch most st' (.done v) := by
  obtain ⟨_, hmost, _, _, _, _, hh, hseen⟩ := h
  have hs : st.size.seen = true := by
    rw [hseen]; cases g <;> simp_all [Http1ChunkLineFacts.ends]
  obtain ⟨a, ha, hm⟩ := of_spec (Http1Numeral.amount_spec st.size v hh)
  unfold http1.chunk_line.ChunkLine.finish
  rw [ha]
  simp only [bind_ok]
  rw [hs, hmost] at hm
  cases a with
  | Empty => simp [Http1Numeral.Means] at hm
  | Value x =>
    obtain ⟨_, hle, hx⟩ := hm
    refine ⟨_, give_eq _ _, rfl, ?_⟩
    simp only [sizeOf, hle, ↓reduceIte, Option.some.injEq, core.result.Result.Ok.injEq,
      parse.Fed.Last.injEq, http1.chunk_line.ChunkSize.Exact.injEq]
    apply UScalar.eq_of_val_eq
    rw [hx]
    show v = (BitVec.ofNat 64 v).toNat
    rw [BitVec.toNat_ofNat]
    have := most.hmax
    exact (Nat.mod_eq_of_lt (by simp [UScalarTy.numBits] at this ⊢; omega)).symm
  | Exceeds =>
    obtain ⟨_, hgt⟩ := hm
    refine ⟨_, give_eq _ _, rfl, ?_⟩
    simp [sizeOf, Nat.not_le.mpr hgt]

/-- `adv` never goes back to the start, and from the start only to the size. -/
theorem adv_ne_start (g : F.Spot) (x : Http1Spec.Byte) : F.adv g x ≠ .start := by
  cases g <;> simp [Http1ChunkLineFacts.adv, Http1ChunkLineFacts.afterRun] <;>
    (repeat' split) <;> simp

theorem adv_start (x : Http1Spec.Byte) (h : F.adv .start x ≠ .bad) : F.adv .start x = .size := by
  simp only [Http1ChunkLineFacts.adv] at h ⊢
  split <;> simp_all

theorem adv_size_hex (g : F.Spot) (x : Http1Spec.Byte) (h : F.adv g x = .size) :
    Http1Spec.isHexdig x = true := by
  cases g <;> simp [Http1ChunkLineFacts.adv, Http1ChunkLineFacts.afterRun] at h <;>
    (repeat' split at h) <;> simp_all

/-- A spot other than `bad` or the size, after a byte: the size digits are
done, and the reader has left the start. -/
theorem seen_after {g : F.Spot} {x : Http1Spec.Byte} (hb : F.adv g x ≠ .bad) :
    (g != .start) = true ∨ F.adv g x = .size := by
  by_cases hg : g = .start
  · subst hg; exact Or.inr (adv_start x hb)
  · exact Or.inl (by simpa using hg)

theorem take_spec {ch : Choices} {most : U64} {st : ChunkLine} {g : F.Spot} {v : Nat}
    (h : Rel ch most st (.running g false v)) (b : U8) (hb : specByte b ≠ Http1Spec.bCR) :
    ∃ st', http1.chunk_line.ChunkLine.take st b = ok st' ∧
      Rel ch most st' (F.fresh ch g v (specByte b)) := by
  obtain ⟨hrep, hmost, hgiven, hout, hspot, hcr, hh, hseen⟩ := h
  have hb' : (specByte b == Http1Spec.bCR) = false := by simpa using hb
  unfold http1.chunk_line.ChunkLine.take Http1ChunkLineFacts.fresh
  simp only [hb', Bool.false_eq_true, ↓reduceIte]
  by_cases hl : specByte b = Http1Spec.bLF
  · rw [if_t (by rw [lit10]; exact hl)]
    simp only [hl, beq_self_eq_true, ↓reduceIte]
    exact ⟨_, give_eq _ _, rel_failed ch most st⟩
  · rw [if_f (by rw [lit10]; exact hl)]
    have hl' : (specByte b == Http1Spec.bLF) = false := by simpa using hl
    simp only [hl', Bool.false_eq_true, ↓reduceIte, advance_eq, bind_ok, is_bad_eq, spotOf_to,
      hspot]
    by_cases hbad : F.adv g (specByte b) = .bad
    · simp only [hbad, decide_true, ↓reduceIte]
      exact ⟨_, give_eq _ _, rel_failed ch most st⟩
    · simp only [hbad, decide_false, Bool.false_eq_true, ↓reduceIte]
      by_cases hsz : F.adv g (specByte b) = .size
      · rw [hsz]
        simp only [spotTo, ↓reduceIte]
        have hhex := adv_size_hex g _ hsz
        have hdig : Http1NumeralFacts.isDigitOf 16 b = true := by
          rw [← octet_specByte b, Http1NumeralFacts.hexdig_octet]; exact hhex
        obtain ⟨d, hd, _, hdv⟩ := of_spec (Http1Numeral.digit_spec b 16#u64 (Or.inr rfl))
        have h16 : (16#u64 : U64).val = 16 := rfl
        rw [h16] at hdv
        have hdv := hdv hdig
        rw [hd]
        simp only [bind_ok, lift]
        obtain ⟨n, hn, hnm, hns, hnh⟩ := of_spec (Http1Numeral.push_spec st.size v
          (UScalar.cast .U64 d) 16#u64 (by decide) hh)
        rw [hn]
        simp only [bind_ok]
        refine ⟨_, rfl, hrep, by rw [hnm, hmost], hgiven, hout, rfl, hcr, ?_, by rw [hns]; rfl⟩
        have hc : (UScalar.cast .U64 d).val = d.val := by
          rw [UScalar.cast_val_eq]; simp [UScalarTy.numBits]; scalar_tac
        rw [hc, h16, hdv, ← octet_specByte b,
          Http1NumeralFacts.value_octet _ hhex] at hnh
        rw [Nat.mul_comm v 16]
        exact hnh
      · simp only [hsz, ↓reduceIte]
        have hseen1 : st.size.seen = true := by
          rw [hseen]
          rcases seen_after hbad with h1 | h1
          · exact h1
          · exact absurd h1 hsz
        have hne := adv_ne_start g (specByte b)
        revert hbad hsz hne
        cases F.adv g (specByte b) <;> intro hbad hsz hne <;>
          first
          | exact absurd rfl hsz
          | exact absurd rfl hne
          | exact absurd rfl hbad
          | exact ⟨_, rfl, hrep, hmost, hgiven, hout, rfl, hcr, hh, by rw [hseen1]; rfl⟩

theorem carriage_spec {ch : Choices} {most : U64} {st : ChunkLine} {g : F.Spot} {v : Nat}
    (h : Rel ch most st (.running g false v)) :
    ∃ st', http1.chunk_line.ChunkLine.carriage st = ok st' ∧
      Rel ch most st' (F.fresh ch g v Http1Spec.bCR) := by
  obtain ⟨hrep, hmost, hgiven, hout, hspot, hcr, hh, hseen⟩ := h
  unfold http1.chunk_line.ChunkLine.carriage Http1ChunkLineFacts.fresh
  simp only [beq_self_eq_true, ↓reduceIte, ends_eq, hspot, bind_ok]
  by_cases he : F.ends g = true
  · simp only [he, ↓reduceIte, Bool.true_or]
    exact ⟨_, rfl, hrep, hmost, hgiven, hout, hspot, rfl, hh, hseen⟩
  · simp only [he, Bool.false_eq_true, ↓reduceIte, Bool.false_or]
    rw [hrep]
    by_cases hr : F.isReplace ch = true
    · simp only [hr, ↓reduceIte, Bool.true_and, advance_eq, bind_ok, is_bad_eq, spotOf_to,
        hspot, sp32]
      by_cases hsp : F.adv g Http1Spec.bSP = .bad
      · simp only [hsp, decide_true, ↓reduceIte, bne_self_eq_false, Bool.false_eq_true]
        exact ⟨_, give_eq _ _, rel_failed ch most st⟩
      · simp only [hsp, decide_false, Bool.false_eq_true, ↓reduceIte]
        have : (F.adv g Http1Spec.bSP != .bad) = true := by simpa using hsp
        simp only [this, ↓reduceIte]
        exact ⟨_, rfl, hr.symm, hmost, hgiven, hout, hspot, rfl, hh, hseen⟩
    · simp only [Bool.not_eq_true] at hr
      simp only [hr, Bool.false_eq_true, ↓reduceIte, Bool.false_and]
      exact ⟨_, give_eq _ _, rel_failed ch most st⟩

theorem after_carriage_spec {ch : Choices} {most : U64} {st : ChunkLine} {g : F.Spot} {v : Nat}
    (h : Rel ch most st (.running g true v)) (b : U8) :
    ∃ st', http1.chunk_line.ChunkLine.after_carriage st b = ok st' ∧
      Rel ch most st' (F.step ch (.running g true v) (specByte b)) := by
  have h0 := h
  obtain ⟨hrep, hmost, hgiven, hout, hspot, hcr, hh, hseen⟩ := h
  unfold http1.chunk_line.ChunkLine.after_carriage
  simp only [Http1ChunkLineFacts.step]
  by_cases hl : specByte b = Http1Spec.bLF
  · rw [if_t (by rw [lit10]; exact hl)]
    simp only [hl, beq_self_eq_true, ↓reduceIte, ends_eq, hspot, bind_ok]
    by_cases he : F.ends g = true
    · simp only [he, ↓reduceIte]
      exact finish_spec h0 he
    · simp only [he, Bool.false_eq_true, ↓reduceIte]
      exact ⟨_, give_eq _ _, rel_failed ch most st⟩
  · rw [if_f (by rw [lit10]; exact hl)]
    have hl' : (specByte b == Http1Spec.bLF) = false := by simpa using hl
    simp only [hl', Bool.false_eq_true, ↓reduceIte, hrep]
    by_cases hr : F.isReplace ch = true
    · simp only [hr, Bool.not_true, Bool.false_eq_true, ↓reduceIte, advance_eq, bind_ok,
        is_bad_eq, spotOf_to, hspot, sp32]
      by_cases hsp : F.adv g Http1Spec.bSP = .bad
      · simp only [hsp, decide_true, ↓reduceIte]
        exact ⟨_, give_eq _ _, rel_failed ch most st⟩
      · simp only [hsp, decide_false, Bool.false_eq_true, ↓reduceIte]
        have hst : g ≠ .start := by
          intro hg; subst hg; exact hsp (by decide)
        have h1 : Rel ch most
            { st with spot := spotTo (F.adv g Http1Spec.bSP), cr := false, cr_as_space := true }
            (.running (F.adv g Http1Spec.bSP) false v) :=
          ⟨hr.symm, hmost, hgiven, hout, spotOf_to _, rfl, hh,
            by
              show st.size.seen = _
              have e1 : (g != .start) = true := by simpa using hst
              have e2 : (F.adv g Http1Spec.bSP != .start) = true := by
                simpa using adv_ne_start g Http1Spec.bSP
              rw [hseen, e1, e2]⟩
        by_cases hc : specByte b = Http1Spec.bCR
        · rw [if_t (by rw [lit13]; exact hc), hc]
          exact carriage_spec h1
        · rw [if_f (by rw [lit13]; exact hc)]
          exact take_spec h1 b hc
    · simp only [Bool.not_eq_true] at hr
      simp only [hr, Bool.not_false, ↓reduceIte, Bool.false_eq_true]
      exact ⟨_, give_eq _ _, rel_failed ch most st⟩

/-- The translated byte transition is the abstract reader's `step` on the
octet's spec byte. -/
theorem byte_spec {ch : Choices} {most : U64} {st : ChunkLine} {a : F.St}
    (h : Rel ch most st a) (b : U8) :
    ∃ st', http1.chunk_line.ChunkLine.Insts.Fictionet_codecParseBytewise.byte st b = ok st' ∧
      Rel ch most st' (F.step ch a (specByte b)) := by
  unfold http1.chunk_line.ChunkLine.Insts.Fictionet_codecParseBytewise.byte
    http1.chunk_line.ChunkLine.on_byte
  match a, h with
  | .done v, h =>
    have h0 := h
    obtain ⟨hg, _⟩ := h
    simp only [hg, ↓reduceIte]
    exact ⟨st, rfl, h0⟩
  | .failed, h =>
    have h0 := h
    obtain ⟨hg, _⟩ := h
    simp only [hg, ↓reduceIte]
    exact ⟨st, rfl, h0⟩
  | .running g true v, h =>
    have h0 := h
    obtain ⟨_, _, hg, _, _, hcr, _⟩ := h
    simp only [hg, hcr, Bool.false_eq_true, ↓reduceIte]
    exact after_carriage_spec h0 b
  | .running g false v, h =>
    have h0 := h
    obtain ⟨_, _, hg, _, _, hcr, _⟩ := h
    simp only [hg, hcr, Bool.false_eq_true, ↓reduceIte, Http1ChunkLineFacts.step]
    by_cases hc : specByte b = Http1Spec.bCR
    · rw [if_t (by rw [lit13]; exact hc), hc]
      exact carriage_spec h0
    · rw [if_f (by rw [lit13]; exact hc)]
      exact take_spec h0 b hc

theorem full_eq (st : ChunkLine) :
    http1.chunk_line.ChunkLine.Insts.Fictionet_codecParseBytewise.full st = ok st.given := rfl

theorem rel_given {ch : Choices} {most : U64} {st : ChunkLine} {a : F.St} (h : Rel ch most st a) :
    st.given = (match a with | .running _ _ _ => false | _ => true) := by
  match a, h with
  | .running _ _ _, h => exact h.2.2.1
  | .done _, h => exact h.1
  | .failed, h => exact h.1

theorem next_eq (st : ChunkLine) :
    http1.chunk_line.ChunkLine.Insts.Fictionet_codecMachineSourceResultFedChunkSizeChunkLineError.next st =
      ok (st.out, { st with out := none }) := rfl

theorem end_eq (st : ChunkLine) :
    http1.chunk_line.ChunkLine.Insts.Fictionet_codecParseParseChunkSizeChunkLineError.end st =
      ok (if st.given then .Ok ()
        else if st.cr then .Err .Cut
        else if spotOf st.spot = .start then .Ok () else .Err .Cut, st) := by
  unfold http1.chunk_line.ChunkLine.Insts.Fictionet_codecParseParseChunkSizeChunkLineError.end
  split_ifs <;> simp_all [is_start_eq]

theorem new_spec (ch : Choices) (most : U64) (mode : Bool) (hm : F.isReplace ch = mode) :
    ∃ st, http1.chunk_line.ChunkLine.new most mode = ok st ∧ Rel ch most st F.init := by
  unfold http1.chunk_line.ChunkLine.new http1.numeral.Numeral.new
  simp only [bind_ok]
  refine ⟨_, rfl, ?_⟩
  exact ⟨hm.symm, rfl, rfl, rfl, rfl, rfl, ⟨fun _ => ⟨rfl, rfl⟩, fun h => by simp at h⟩, rfl⟩

theorem most_eq (n : http1.numeral.Numeral) : http1.numeral.Numeral.impl.most n = ok n.most := rfl

theorem reset_eq (st : ChunkLine) :
    http1.chunk_line.ChunkLine.Insts.Fictionet_codecParseParseChunkSizeChunkLineError.reset st =
      http1.chunk_line.ChunkLine.new st.size.most st.cr_as_space := by
  simp [http1.chunk_line.ChunkLine.Insts.Fictionet_codecParseParseChunkSizeChunkLineError.reset,
    most_eq]

/-- `show` names the size, as a number when it is exact. -/
theorem show_eq {V : Type} (VI : view.View V) (st : ChunkLine) (found : ChunkSize)
    (place : view.Place) (output : V) :
    http1.chunk_line.ChunkLine.Insts.Fictionet_codecParseParseChunkSizeChunkLineError.show VI st
        found place output =
      match found with
      | .Exact size => VI.field output (view.Name.Is (toStr "chunk-size")) place.at
          (view.Value.Number (UScalar.cast .U128 size))
      | .TooLarge => VI.field output (view.Name.Is (toStr "chunk-size")) place.at
          (view.Value.Word (toStr "too large")) := by
  cases found <;>
    simp [http1.chunk_line.ChunkLine.Insts.Fictionet_codecParseParseChunkSizeChunkLineError.show,
      lift]

/-- `step` is the shared driver. -/
theorem sm_step_eq {I : Type} (SI : fictionet_codec.machine.Source I U8) (st : ChunkLine)
    (now : fictionet_core.Time) (inputs : I) :
    http1.chunk_line.ChunkLine.Insts.Fictionet_codecMachineSMU8.step SI st now inputs =
      parse.pull http1.chunk_line.ChunkLine.Insts.Fictionet_codecParseBytewise SI st now inputs :=
  rfl


/-! ## What the reader reads -/

/-- The translated reader, as codec's meaning library takes a parser. -/
def chunkLineParser : Parser ChunkLine ChunkSize ChunkLineError :=
  Parser.ofParse http1.chunk_line.ChunkLine.Insts.Fictionet_codecParseParseChunkSizeChunkLineError
    http1.chunk_line.ChunkLine.Insts.Fictionet_codecParseBytewise

theorem parser_full (st : ChunkLine) : chunkLineParser.full st = st.given :=
  fullMeaning_of_eq _ _ _ (full_eq st)

theorem parser_byte {ch : Choices} {most : U64} {st : ChunkLine} {a : F.St}
    (h : Rel ch most st a) (b : U8) :
    Rel ch most (chunkLineParser.byte st b) (F.step ch a (specByte b)) := by
  obtain ⟨st', h1, h2⟩ := byte_spec h b
  rw [show chunkLineParser.byte st b = st' from byteMeaning_of_eq _ _ _ _ h1]
  exact h2

theorem specBytes_inj {a b : List U8} (h : specBytes a = specBytes b) : a = b :=
  List.map_injective_iff.mpr (fun _ _ h => specByte_inj h) h

/-- Feeding the translated reader is the abstract reader on the spec bytes. -/
theorem feed_rel {ch : Choices} {most : U64} (l : List U8) (st : ChunkLine) (a : F.St)
    (h : Rel ch most st a) :
    Rel ch most (chunkLineParser.feed st l).1 (F.afeed ch a (specBytes l)).1 ∧
      specBytes (chunkLineParser.feed st l).2 = (F.afeed ch a (specBytes l)).2 := by
  induction l generalizing st a with
  | nil => exact ⟨by simpa [Parser.feed, CodecInputProofs.feed, specBytes, Http1ChunkLineFacts.afeed] using h, by
      simp [Parser.feed, CodecInputProofs.feed, specBytes, Http1ChunkLineFacts.afeed]⟩
  | cons b l ih =>
    have hfeed : chunkLineParser.feed st (b :: l) =
        if chunkLineParser.full st then (st, b :: l)
        else chunkLineParser.feed (chunkLineParser.byte st b) l := by
      simp [Parser.feed, CodecInputProofs.feed]
    have hg := rel_given h
    rw [hfeed, parser_full, hg]
    match a, h with
    | .running g cr v, h =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have := ih _ _ (parser_byte h b)
      simpa [specBytes, Http1ChunkLineFacts.afeed] using this
    | .done v, h =>
      simp only [↓reduceIte]
      exact ⟨h, by simp [specBytes, Http1ChunkLineFacts.afeed]⟩
    | .failed, h =>
      simp only [↓reduceIte]
      exact ⟨h, by simp [specBytes, Http1ChunkLineFacts.afeed]⟩

/-! ## Runs

`run` takes the size digits, or the bytes that leave the reader as it is
(BWS, the rest of an extension name or value), and then a CRLF. Each part is
shown to leave the reader where feeding its bytes one at a time leaves it:
the scans by the class of bytes that keep the state, the digits by the same
pushes the byte transition makes, and the CRLF through the byte transition
itself. -/

theorem ws_has_spec (b : U8) :
    http1.chunk_line.Ws.Insts.Fictionet_codecAsciiClass.has b =
      ok (Http1Spec.isWsp (specByte b)) :=
  is_ws_spec b

theorem qdtext_has_spec (b : U8) :
    http1.chunk_line.Qdtext.Insts.Fictionet_codecAsciiClass.has b =
      ok (Http1Spec.isQdtext (specByte b)) :=
  is_qdtext_spec b

theorem zero_has_spec (b : U8) :
    http1.chunk_line.Zero.Insts.Fictionet_codecAsciiClass.has b = ok (decide (b = 48#u8)) := rfl

/-- The vectorizable hex test is the spec's HEXDIG. -/
theorem hex_has_spec (b : U8) :
    http1.chunk_line.Hex.Insts.Fictionet_codecAsciiClass.has b =
      ok (Http1NumeralFacts.isDigitOf 16 b) := by
  unfold http1.chunk_line.Hex.Insts.Fictionet_codecAsciiClass.has
  simp only [lift, bind_ok]
  congr 1
  rw [by_octet (fun b => (core.num.U8.wrapping_sub b 48#u8 < 10#u8) ||
    (core.num.U8.wrapping_sub (b ||| 32#u8) 97#u8 < 6#u8)) Http1Spec.isHexdig (by decide) b,
    ← Http1NumeralFacts.hexdig_octet, octet_specByte]

theorem settled_eq (n : http1.numeral.Numeral) :
    http1.numeral.Numeral.settled n = ok (n.seen && n.over) := rfl

theorem zeroable_eq (n : http1.numeral.Numeral) :
    http1.numeral.Numeral.zeroable n = ok (!n.over && decide (n.value = 0#u64)) := by
  unfold http1.numeral.Numeral.zeroable
  cases n.over <;> simp

theorem is_eq (o : Option U8) (w : U8) : http1.chunk_line.is o w = ok (decide (o = some w)) := by
  cases o <;> simp [http1.chunk_line.is]

theorem byte_on (st : ChunkLine) (b : U8) :
    http1.chunk_line.ChunkLine.Insts.Fictionet_codecParseBytewise.byte st b =
      http1.chunk_line.ChunkLine.on_byte st b := rfl

/-- The class of bytes that leave the reader as it is, off the size. -/
def idleClass (st : ChunkLine) : Option (U8 → Bool) :=
  match st.spot with
  | .Gap | .Semi | .NameGap | .Equals => some (fun b => Http1Spec.isWsp (specByte b))
  | .Name | .Word => some (fun b => Http1Spec.isTchar (specByte b))
  | .Quoted => some (fun b => Http1Spec.isQdtext (specByte b))
  | _ => none

theorem idle_spec (st : ChunkLine) (bytes : Slice U8) :
    ∃ n, http1.chunk_line.ChunkLine.idle st bytes = ok n ∧
      match idleClass st with
      | some pc => n.val = cnt pc bytes.val
      | none => n.val = 0 := by
  have hws := leading_spec http1.chunk_line.Ws.Insts.Fictionet_codecAsciiClass _ ws_has_spec bytes
  have htok := leading_short_spec ascii.Token.Insts.Fictionet_codecAsciiClass _ token_spec bytes
  have hqd := leading_spec http1.chunk_line.Qdtext.Insts.Fictionet_codecAsciiClass _
    qdtext_has_spec bytes
  cases hsp : st.spot <;>
    simp only [http1.chunk_line.ChunkLine.idle, hsp, idleClass] <;>
    first | exact hws | exact htok | exact hqd | exact ⟨_, rfl, rfl⟩

/-- Off the size, a byte whose spot stays leaves the reader as it is. -/
theorem take_keep (st : ChunkLine) (b : U8) (hb10 : ¬ b = 10#u8)
    (hadv : http1.chunk_line.advance st.spot b = ok st.spot)
    (hnb : st.spot ≠ .Bad) (hns : st.spot ≠ .Size) :
    http1.chunk_line.ChunkLine.take st b = ok st := by
  unfold http1.chunk_line.ChunkLine.take
  rw [if_f hb10, hadv]
  obtain ⟨spot, cr, cas, size, given, out⟩ := st
  simp only at hnb hns ⊢
  cases spot <;> simp_all [http1.chunk_line.is_bad]

/-- With no output and no CR waiting, a byte other than CR is taken. -/
theorem on_take (st : ChunkLine) (b : U8) (hg : st.given = false) (hc : st.cr = false)
    (h13 : ¬ b = 13#u8) :
    http1.chunk_line.ChunkLine.on_byte st b = http1.chunk_line.ChunkLine.take st b := by
  unfold http1.chunk_line.ChunkLine.on_byte
  simp only [hg, hc, Bool.false_eq_true, ↓reduceIte, h13]

/-- Off the size, a byte in the scanned class leaves the reader as it is. -/
theorem byte_idle {ch : Choices} {most : U64} {st : ChunkLine} {g : F.Spot} {v : Nat}
    (h : Rel ch most st (.running g false v)) {pc : U8 → Bool} (hpc : idleClass st = some pc)
    (b : U8) (hb : pc b = true) :
    http1.chunk_line.ChunkLine.Insts.Fictionet_codecParseBytewise.byte st b = ok st := by
  obtain ⟨_, _, hgiven, _, hspot, hcr, _, _⟩ := h
  have hsp : st.spot = spotTo g := by rw [← hspot, spotTo_of]
  have hkeep : F.adv g (specByte b) = g → specByte b ≠ Http1Spec.bCR →
      specByte b ≠ Http1Spec.bLF → g ≠ .size → g ≠ .bad →
      http1.chunk_line.ChunkLine.Insts.Fictionet_codecParseBytewise.byte st b = ok st := by
    intro hadv hcr' hlf hns hnb
    rw [byte_on, on_take st b hgiven hcr (by rw [lit13]; exact hcr')]
    apply take_keep st b (by rw [lit10]; exact hlf)
    · rw [advance_eq, hspot, hadv, hsp]
    · rw [hsp]; cases g <;> simp_all [spotTo]
    · rw [hsp]; cases g <;> simp_all [spotTo]
  unfold idleClass at hpc
  rw [hsp] at hpc
  cases g with
  | gap | semi | nameGap | equals =>
    simp only [spotTo, Option.some.injEq] at hpc
    subst hpc
    have hb' : Http1Spec.isWsp (specByte b) = true := hb
    refine hkeep ?_ ?_ ?_ (by simp) (by simp)
    · simp [Http1ChunkLineFacts.adv, hb']
    · intro hc; rw [hc] at hb'; exact absurd hb' (by decide)
    · intro hc; rw [hc] at hb'; exact absurd hb' (by decide)
  | extName | word =>
    simp only [spotTo, Option.some.injEq] at hpc
    subst hpc
    have hb' : Http1Spec.isTchar (specByte b) = true := hb
    refine hkeep ?_ ?_ ?_ (by simp) (by simp)
    · simp [Http1ChunkLineFacts.adv, Http1ChunkLineFacts.afterRun, hb']
    · intro hc; rw [hc] at hb'; exact absurd hb' (by decide)
    · intro hc; rw [hc] at hb'; exact absurd hb' (by decide)
  | quoted =>
    simp only [spotTo, Option.some.injEq] at hpc
    subst hpc
    have hb' : Http1Spec.isQdtext (specByte b) = true := hb
    have hq1 : (specByte b == Http1Spec.bDQUOTE) = false := by
      rw [beq_eq_false_iff_ne]; intro hc; rw [hc] at hb'; exact absurd hb' (by decide)
    have hq2 : (specByte b == Http1Spec.bBackslash) = false := by
      rw [beq_eq_false_iff_ne]; intro hc; rw [hc] at hb'; exact absurd hb' (by decide)
    refine hkeep ?_ ?_ ?_ (by simp) (by simp)
    · simp [Http1ChunkLineFacts.adv, hb', hq1, hq2]
    · intro hc; rw [hc] at hb'; exact absurd hb' (by decide)
    · intro hc; rw [hc] at hb'; exact absurd hb' (by decide)
  | size | start | escape | closed | bad => simp [spotTo] at hpc

/-- Feeding bytes each of which leaves the reader as it is leaves it as it is. -/
theorem feed_idle (st : ChunkLine) (hf : chunkLineParser.full st = false)
    (l : List U8) (hl : ∀ b ∈ l, chunkLineParser.byte st b = st) :
    chunkLineParser.feed st l = (st, []) := by
  induction l with
  | nil => simp [Parser.feed, CodecInputProofs.feed]
  | cons b l ih =>
    have hfeed : chunkLineParser.feed st (b :: l) =
        if chunkLineParser.full st then (st, b :: l)
        else chunkLineParser.feed (chunkLineParser.byte st b) l := by
      simp [Parser.feed, CodecInputProofs.feed]
    rw [hfeed, hf, hl b (by simp)]
    exact ih (fun x hx => hl x (by simp [hx]))

/-- A hex digit at the start or in the size moves to the size and pushes
the digit. -/
theorem on_digit (c : ChunkLine) (hg : c.given = false) (hc : c.cr = false)
    (hsp : c.spot = .Start ∨ c.spot = .Size) (b : U8)
    (hhex : Http1NumeralFacts.isDigitOf 16 b = true) (d : U8)
    (hd : http1.numeral.digit b 16#u64 = ok d) (n1 : http1.numeral.Numeral)
    (hn : http1.numeral.Numeral.push c.size (UScalar.cast .U64 d) 16#u64 = ok n1) :
    http1.chunk_line.ChunkLine.on_byte c b = ok { c with spot := .Size, size := n1 } := by
  have hx : Http1Spec.isHexdig (specByte b) = true := by
    rw [← Http1NumeralFacts.hexdig_octet, octet_specByte]; exact hhex
  have h13 : ¬ b = 13#u8 := by
    rw [lit13]; intro h; rw [h] at hx; exact absurd hx (by decide)
  have h10 : ¬ b = 10#u8 := by
    rw [lit10]; intro h; rw [h] at hx; exact absurd hx (by decide)
  rw [on_take c b hg hc h13]
  unfold http1.chunk_line.ChunkLine.take
  rw [if_f h10, advance_eq]
  have hadv : F.adv (spotOf c.spot) (specByte b) = .size := by
    rcases hsp with h | h <;> rw [h] <;>
      simp [spotOf, Http1ChunkLineFacts.adv, Http1ChunkLineFacts.afterRun, hx]
  rw [hadv]
  simp only [bind_ok, is_bad_eq, spotTo, spotOf, reduceCtorEq, decide_false, Bool.false_eq_true,
    ↓reduceIte, hd, lift, hn]

/-- The numeral's digit loop from `taken` reads the hex digits there with the
pushes the byte transition makes on them, so the reader ends where feeding
them leaves it. -/
theorem hex_feed (c : ChunkLine) (hg : c.given = false) (hc : c.cr = false)
    (hsp : c.spot = .Start ∨ c.spot = .Size) (v : Nat) (hh : Http1Numeral.Holds c.size v)
    (sl : Slice U8) (taken : Usize) (ht : taken.val ≤ sl.val.length) :
    ∃ n num, http1.numeral.Numeral.digits_loop c.size sl 16#u64 taken true = ok (n, num) ∧
      n.val = taken.val + (Http1Numeral.run 16 (sl.val.drop taken.val)).length ∧
      chunkLineParser.feed c (Http1Numeral.run 16 (sl.val.drop taken.val)) =
        (if n.val = taken.val then { c with size := num }
          else { c with spot := .Size, size := num }, []) := by
  generalize hk : sl.val.length - taken.val = k
  induction k using Nat.strong_induction_on generalizing c v taken with
  | _ k ih =>
    have hmax : sl.val.length ≤ Usize.max := by scalar_tac
    rw [http1.numeral.Numeral.digits_loop]
    by_cases hlt : taken.val < sl.val.length
    · have hget : sl.val[taken.val]? = some sl.val[taken.val] := by simp [hlt]
      have hdrop : sl.val.drop taken.val = sl.val[taken.val] :: sl.val.drop (taken.val + 1) := by
        simp
      simp only [core.slice.Slice.get, core.slice.index.Usize.get, Slice.getElem?_Usize_eq,
        hget, bind_ok, ↓reduceIte]
      obtain ⟨d, hd, hdlt, hdval⟩ :=
        of_spec (Http1Numeral.digit_spec sl.val[taken.val] 16#u64 (Or.inr rfl))
      rw [hd]
      simp only [lift, bind_ok]
      by_cases hdig : Http1NumeralFacts.isDigitOf 16 sl.val[taken.val] = true
      · have hlt' : (UScalar.cast .U64 d) < 16#u64 := by
          have := hdlt.mpr hdig
          have hcast : (UScalar.cast .U64 d).val = d.val := U8.cast_U64_val_eq d
          scalar_tac
        simp only [hlt', ↓reduceIte]
        obtain ⟨n1, hn1, _, _, hh1⟩ := of_spec (Http1Numeral.push_spec c.size v
          (UScalar.cast .U64 d) 16#u64 (by decide) hh)
        rw [hn1]
        simp only [bind_ok]
        obtain ⟨t1, ht1e, ht1v⟩ := of_spec (UScalar.add_spec (x := taken) (y := 1#usize)
          (by scalar_tac))
        have ht1v : t1.val = taken.val + 1 := by simpa using ht1v
        rw [ht1e]
        simp only [bind_ok]
        have hstep := on_digit c hg hc hsp _ hdig d hd n1 hn1
        obtain ⟨n, num, hloop, hn, hfeed⟩ := ih (sl.val.length - (taken.val + 1)) (by omega)
          { c with spot := .Size, size := n1 } hg hc (Or.inr rfl) _ hh1 t1 (by omega)
          (by omega)
        refine ⟨n, num, hloop, ?_, ?_⟩
        · rw [hn, ht1v, hdrop]
          simp only [Http1Numeral.run, List.takeWhile_cons_of_pos hdig, List.length_cons]
          omega
        · rw [hdrop]
          simp only [Http1Numeral.run, List.takeWhile_cons_of_pos hdig]
          have hne : ¬ n.val = taken.val := by omega
          simp only [hne, ↓reduceIte]
          have hcons : chunkLineParser.feed c (sl.val[taken.val] ::
              (sl.val.drop (taken.val + 1)).takeWhile (Http1NumeralFacts.isDigitOf 16)) =
              chunkLineParser.feed { c with spot := .Size, size := n1 }
                ((sl.val.drop (taken.val + 1)).takeWhile (Http1NumeralFacts.isDigitOf 16)) := by
            have hf : chunkLineParser.full c = false := by rw [parser_full]; exact hg
            have hb : chunkLineParser.byte c sl.val[taken.val] =
                { c with spot := .Size, size := n1 } :=
              byteMeaning_of_eq _ _ _ _ hstep
            simp [Parser.feed, CodecInputProofs.feed, hf, hb]
          rw [hcons]
          rw [ht1v] at hfeed
          rw [hfeed]
          split_ifs <;> rfl
      · have hge : ¬ (UScalar.cast .U64 d) < 16#u64 := by
          have hcast : (UScalar.cast .U64 d).val = d.val := U8.cast_U64_val_eq d
          have : ¬ d.val < 16 := fun h' => hdig (hdlt.mp h')
          scalar_tac
        simp only [hge, ↓reduceIte, Http1Numeral.digits_stop]
        refine ⟨taken, c.size, rfl, ?_, ?_⟩
        · rw [hdrop]; simp only [Http1Numeral.run, List.takeWhile_cons_of_neg hdig, List.length_nil, Nat.add_zero]
        · rw [hdrop]
          simp only [Http1Numeral.run, List.takeWhile_cons_of_neg hdig]
          simp [Parser.feed, CodecInputProofs.feed]
    · have hnone : sl.val[taken.val]? = none := by simp; omega
      have hdrop : sl.val.drop taken.val = [] := by simp; omega
      simp only [core.slice.Slice.get, core.slice.index.Usize.get, Slice.getElem?_Usize_eq,
        hnone, bind_ok, ↓reduceIte, Http1Numeral.digits_stop]
      refine ⟨taken, c.size, rfl, ?_, ?_⟩
      · rw [hdrop]; simp [Http1Numeral.run]
      · rw [hdrop]; simp [Http1Numeral.run, Parser.feed, CodecInputProofs.feed]

/-- A digit leaves a size past the limit as it is. -/
theorem push_over (n : http1.numeral.Numeral) (d : U64) (hs : n.seen = true)
    (ho : n.over = true) : http1.numeral.Numeral.push n d 16#u64 = ok n := by
  unfold http1.numeral.Numeral.push
  rw [ho]
  simp only [↓reduceIte]
  obtain ⟨most', value, seen, over⟩ := n
  simp_all

/-- A zero leaves a size of zero, with a digit read, as it is. -/
theorem push_zero (n : http1.numeral.Numeral) (d : U64) (hd : d.val = 0) (ho : n.over = false)
    (hv : n.value = 0#u64) :
    ∃ n1, http1.numeral.Numeral.push n d 16#u64 = ok n1 ∧ n1 = { n with seen := true } := by
  have hh0 : Http1Numeral.Holds n 0 :=
    ⟨fun _ => ⟨ho, by rw [hv]; rfl⟩, fun h => absurd h (by omega)⟩
  obtain ⟨n', hn', hm, hs', hh⟩ := of_spec (Http1Numeral.push_spec n 0 d 16#u64 (by decide) hh0)
  refine ⟨n', hn', ?_⟩
  obtain ⟨hov', hval'⟩ := hh.1 (by omega)
  rw [hd] at hval'
  obtain ⟨most', value, seen, over⟩ := n
  obtain ⟨most'', value', seen', over'⟩ := n'
  simp only at hm hs' hov' hval' hv ho ⊢
  subst hm hs' hov' ho hv
  have : value' = 0#u64 := UScalar.eq_of_val_eq (by rw [hval']; rfl)
  rw [this]

/-- In the size, a digit that cannot change the size leaves the reader as it
is. -/
theorem byte_size_keep (c : ChunkLine) (hg : c.given = false) (hc : c.cr = false)
    (hsp : c.spot = .Size) (b : U8) (hhex : Http1NumeralFacts.isDigitOf 16 b = true)
    (hkeep : ∀ d : U8, http1.numeral.digit b 16#u64 = ok d →
      http1.numeral.Numeral.push c.size (UScalar.cast .U64 d) 16#u64 = ok c.size) :
    chunkLineParser.byte c b = c := by
  obtain ⟨d, hd, _, _⟩ := of_spec (Http1Numeral.digit_spec b 16#u64 (Or.inr rfl))
  apply byteMeaning_of_eq
  show http1.chunk_line.ChunkLine.on_byte c b = ok c
  rw [on_digit c hg hc (Or.inr hsp) b hhex d hd c.size (hkeep d hd)]
  obtain ⟨spot, cr, cas, size, given, out⟩ := c
  simp only at hsp ⊢
  rw [hsp]

theorem take_takeWhile (p : U8 → Bool) (l : List U8) :
    l.take (l.takeWhile p).length = l.takeWhile p := by
  induction l with
  | nil => rfl
  | cons x l ih => by_cases hx : p x <;> simp [hx, ih]

/-- The digit `0` is the digit zero. -/
theorem digit_zero : http1.numeral.digit 48#u8 16#u64 = ok 0#u8 := by
  obtain ⟨d, hd, _, hdv⟩ := of_spec (Http1Numeral.digit_spec 48#u8 16#u64 (Or.inr rfl))
  rw [hd]
  congr 1
  apply UScalar.eq_of_val_eq
  rw [hdv (by decide)]
  rfl

/-- The size digits `digits` takes leave the reader where feeding them one
at a time does. -/
theorem digits_spec {ch : Choices} {most : U64} {c : ChunkLine} {g : F.Spot} {v : Nat}
    (h : Rel ch most c (.running g false v)) (hsp : c.spot = .Start ∨ c.spot = .Size)
    (r : Slice U8) :
    ∃ k c', http1.chunk_line.ChunkLine.digits c r = ok (k, c') ∧ k.val ≤ r.val.length ∧
      chunkLineParser.feed c (r.val.take k.val) = (c', []) := by
  obtain ⟨_, _, hg, _, hspot, hc, hh, hseen⟩ := h
  have hf : chunkLineParser.full c = false := by rw [parser_full]; exact hg
  unfold http1.chunk_line.ChunkLine.digits
  simp only [settled_eq, zeroable_eq, bind_ok]
  by_cases hset : (c.size.seen && c.size.over) = true
  · -- past the limit: the hex digits are scanned
    simp only [hset, ↓reduceIte]
    obtain ⟨n, hn, hv⟩ := leading_spec http1.chunk_line.Hex.Insts.Fictionet_codecAsciiClass _
      hex_has_spec r
    rw [hn]
    simp only [bind_ok]
    refine ⟨n, c, rfl, by rw [hv]; exact cnt_le _ r.val, ?_⟩
    simp only [Bool.and_eq_true] at hset
    have hsz : c.spot = .Size := by
      rcases hsp with h1 | h1
      · rw [h1] at hspot; simp [spotOf] at hspot; subst hspot; simp [hset.1] at hseen
      · exact h1
    apply feed_idle c hf
    intro b hb
    exact byte_size_keep c hg hc hsz b (cnt_take_mem _ r.val n.val (by omega) b hb)
      (fun d _ => push_over c.size _ hset.1 hset.2)
  · simp only [hset, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨n, num, hloop, hn, hfeed⟩ := hex_feed c hg hc hsp v hh r 0#usize (by simp)
    have h0 : (0#usize : Usize).val = 0 := rfl
    rw [h0] at hn hfeed
    simp only [List.drop_zero, Nat.zero_add] at hn hfeed
    have hhexr : http1.numeral.Numeral.hex c.size r = ok (n, num) := by
      unfold http1.numeral.Numeral.hex http1.numeral.Numeral.digits
      exact hloop
    have htake : r.val.take n.val = Http1Numeral.run 16 r.val := by
      rw [hn]; exact take_takeWhile _ r.val
    -- the hex branch, as both the zeroable and the plain case end in it
    have hhexcase : ∃ k c', (do
          let (taken, n) ← http1.numeral.Numeral.hex c.size r
          if taken != 0#usize then ok (taken, { c with spot := .Size, size := n })
          else ok (taken, { c with size := n })) = ok (k, c') ∧ k.val ≤ r.val.length ∧
          chunkLineParser.feed c (r.val.take k.val) = (c', []) := by
      rw [hhexr]
      simp only [bind_ok]
      refine ⟨n, if n.val = 0 then { c with size := num } else { c with spot := .Size, size := num },
        ?_, ?_, ?_⟩
      · by_cases h0 : n.val = 0
        · have : n = 0#usize := UScalar.eq_of_val_eq (by rw [h0]; rfl)
          simp [this]
        · have : n ≠ 0#usize := fun h => h0 (by rw [h]; rfl)
          simp [h0]
      · rw [hn]; exact (List.takeWhile_prefix _).length_le
      · rw [htake, hfeed]
    by_cases hz : (!c.size.over && decide (c.size.value = 0#u64)) = true
    · simp only [hz, ↓reduceIte]
      obtain ⟨z, hzr, hzv⟩ := leading_spec http1.chunk_line.Zero.Insts.Fictionet_codecAsciiClass _
        zero_has_spec r
      rw [hzr]
      simp only [bind_ok]
      by_cases hz0 : z = 0#usize
      · simp only [hz0, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
        exact hhexcase
      · simp only [bne_iff_ne, ne_eq, hz0, not_false_eq_true, ↓reduceIte]
        simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hz
        obtain ⟨n1, hn1, hn1e⟩ := push_zero c.size 0#u64 rfl hz.1 hz.2
        rw [hn1]
        simp only [bind_ok]
        refine ⟨z, { c with spot := .Size, size := n1 }, rfl, by rw [hzv]; exact cnt_le _ r.val, ?_⟩
        -- the first zero is a pushed digit, the rest leave the reader as it is
        have hzpos : 0 < z.val := by
          have : z.val ≠ 0 := fun h => hz0 (UScalar.eq_of_val_eq (by rw [h]; rfl))
          omega
        have hall : ∀ b ∈ r.val.take z.val, b = 48#u8 := by
          intro b hb
          have := cnt_take_mem (fun b => decide (b = 48#u8)) r.val z.val (by omega) b hb
          simpa using this
        obtain ⟨b0, rest, hsplit⟩ : ∃ b0 rest, r.val.take z.val = b0 :: rest := by
          cases hl : r.val.take z.val with
          | nil =>
            have hzle : z.val ≤ r.val.length := by rw [hzv]; exact cnt_le _ r.val
            have hlen := congrArg List.length hl
            simp only [List.length_take, List.length_nil] at hlen
            omega
          | cons b0 rest => exact ⟨b0, rest, rfl⟩
        have hb0 : b0 = 48#u8 := hall b0 (by rw [hsplit]; simp)
        have hrest : ∀ b ∈ rest, b = 48#u8 := fun b hb => hall b (by rw [hsplit]; simp [hb])
        rw [hsplit, hb0]
        have hstep : chunkLineParser.byte c 48#u8 = { c with spot := .Size, size := n1 } :=
          byteMeaning_of_eq _ _ _ _ (by
            exact on_digit c hg hc hsp 48#u8 (by decide) 0#u8 digit_zero n1
              (by rw [show (UScalar.cast .U64 (0#u8) : U64) = 0#u64 from rfl]; exact hn1))
        have hcons : chunkLineParser.feed c (48#u8 :: rest) =
            chunkLineParser.feed { c with spot := .Size, size := n1 } rest := by
          simp [Parser.feed, CodecInputProofs.feed, hf, hstep]
        rw [hcons]
        apply feed_idle _ (by rw [parser_full]; exact hg)
        intro b hb
        rw [hrest b hb]
        apply byte_size_keep { c with spot := .Size, size := n1 } hg hc rfl 48#u8 (by decide)
        intro d hd
        rw [digit_zero] at hd
        obtain rfl : d = 0#u8 := by simpa using hd.symm
        rw [hn1e]
        obtain ⟨n2, hn2, hn2e⟩ := push_zero { c.size with seen := true } 0#u64 rfl hz.1 hz.2
        rw [show (UScalar.cast .U64 (0#u8) : U64) = 0#u64 from rfl, hn2, hn2e]
    · simp only [Bool.not_eq_true] at hz
      simp only [hz, Bool.false_eq_true, ↓reduceIte]
      exact hhexcase

/-- The part of a run before a CRLF leaves the reader where feeding its bytes
does. -/
theorem lead_spec {ch : Choices} {most : U64} {c : ChunkLine} {g : F.Spot} {v : Nat}
    (h : Rel ch most c (.running g false v)) (r : Slice U8) :
    ∃ k c', http1.chunk_line.ChunkLine.lead c r = ok (k, c') ∧ k.val ≤ r.val.length ∧
      chunkLineParser.feed c (r.val.take k.val) = (c', []) := by
  have hg := h.2.2.1
  have hf : chunkLineParser.full c = false := by rw [parser_full]; exact hg
  have hidle : ∃ k, http1.chunk_line.ChunkLine.idle c r = ok k ∧ k.val ≤ r.val.length ∧
      chunkLineParser.feed c (r.val.take k.val) = (c, []) := by
    obtain ⟨n, hn, hv⟩ := idle_spec c r
    refine ⟨n, hn, ?_, ?_⟩
    · revert hv
      cases hic : idleClass c with
      | none => intro hv; omega
      | some pc => intro hv; rw [hv]; exact cnt_le pc r.val
    · revert hv
      cases hic : idleClass c with
      | none => intro hv; rw [hv]; simp [Parser.feed, CodecInputProofs.feed]
      | some pc =>
        intro hv
        apply feed_idle c hf
        intro b hb
        have hpb := cnt_take_mem pc r.val n.val (by omega) b hb
        exact byteMeaning_of_eq _ _ _ _ (byte_idle h hic b hpb)
  obtain ⟨k, hk, hkl, hkf⟩ := hidle
  unfold http1.chunk_line.ChunkLine.lead
  cases hsp : c.spot <;>
    first
    | exact digits_spec h (Or.inl hsp) r
    | exact digits_spec h (Or.inr hsp) r
    | (rw [hk, bind_ok]; exact ⟨k, c, rfl, hkl, hkf⟩)

/-- A CRLF after the leading part is taken through the byte transition. -/
theorem close_spec {ch : Choices} {most : U64} {c : ChunkLine} {a : F.St}
    (h : Rel ch most c a) (r : Slice U8) (k : Usize) (hk : k.val ≤ r.val.length) :
    ∃ j c', http1.chunk_line.ChunkLine.close c r k = ok (j, c') ∧ k.val + j.val ≤ r.val.length ∧
      chunkLineParser.feed c ((r.val.drop k.val).take j.val) = (c', []) := by
  unfold http1.chunk_line.ChunkLine.close
  by_cases hg : c.given = true
  · simp only [hg, ↓reduceIte]
    exact ⟨0#usize, c, rfl, by simp; omega, by simp [Parser.feed, CodecInputProofs.feed]⟩
  · simp only [Bool.not_eq_true] at hg
    simp only [hg, Bool.false_eq_true, ↓reduceIte]
    have hf : chunkLineParser.full c = false := by rw [parser_full]; exact hg
    simp only [core.slice.Slice.get, core.slice.index.Usize.get, Slice.getElem?_Usize_eq,
      bind_ok, is_eq]
    by_cases h1 : r.val[k.val]? = some 13#u8
    · simp only [h1, decide_true, ↓reduceIte, lift, bind_ok]
      have hk1 : k.val < r.val.length := (List.getElem?_eq_some_iff.mp h1).1
      have hw : (core.num.Usize.wrapping_add k 1#usize).val = k.val + 1 := by
        rw [core.num.Usize.wrapping_add_val_eq, UScalar.size_UScalarTyUsize]
        have h1v : (1#usize : Usize).val = 1 := rfl
        rw [h1v]
        apply Nat.mod_eq_of_lt
        have hm : r.val.length ≤ Usize.max := by scalar_tac
        rw [Usize.max_def] at hm
        rw [Usize.size_def]
        have : 0 < 2 ^ Usize.numBits := Nat.pow_pos (by decide)
        omega
      simp only [hw]
      by_cases h2 : r.val[k.val + 1]? = some 10#u8
      · simp only [h2, decide_true, ↓reduceIte]
        have hk2 : k.val + 1 < r.val.length := (List.getElem?_eq_some_iff.mp h2).1
        have e1 : r.val[k.val] = 13#u8 := by simpa [List.getElem?_eq_getElem hk1] using h1
        have e2 : r.val[k.val + 1] = 10#u8 := by simpa [List.getElem?_eq_getElem hk2] using h2
        have hdrop2 : r.val.drop k.val = 13#u8 :: 10#u8 :: r.val.drop (k.val + 2) := by
          rw [List.drop_eq_getElem_cons hk1, List.drop_eq_getElem_cons hk2, e1, e2]
        have hdrop : (r.val.drop k.val).take 2 = [13#u8, 10#u8] := by rw [hdrop2]; rfl
        obtain ⟨c1, hc1, hr1⟩ := byte_spec h 13#u8
        rw [← byte_on, hc1]
        simp only [bind_ok]
        have hb1 : chunkLineParser.byte c 13#u8 = c1 := byteMeaning_of_eq _ _ _ _ hc1
        by_cases hg1 : c1.given = true
        · simp only [hg1, ↓reduceIte]
          refine ⟨1#usize, c1, rfl, by simp; omega, ?_⟩
          have : (r.val.drop k.val).take 1 = [13#u8] := by rw [hdrop2]; rfl
          rw [show (1#usize : Usize).val = 1 from rfl, this]
          simp [Parser.feed, CodecInputProofs.feed, hf, hb1]
        · simp only [Bool.not_eq_true] at hg1
          simp only [hg1, Bool.false_eq_true, ↓reduceIte]
          obtain ⟨c2, hc2, _⟩ := byte_spec hr1 10#u8
          rw [← byte_on, hc2]
          simp only [bind_ok]
          refine ⟨2#usize, c2, rfl, by simp; omega, ?_⟩
          have hb2 : chunkLineParser.byte c1 10#u8 = c2 := byteMeaning_of_eq _ _ _ _ hc2
          have hf1 : chunkLineParser.full c1 = false := by rw [parser_full]; exact hg1
          rw [show (2#usize : Usize).val = 2 from rfl, hdrop]
          simp [Parser.feed, CodecInputProofs.feed, hf, hb1, hf1, hb2]
      · simp only [h2, decide_false, Bool.false_eq_true, ↓reduceIte]
        exact ⟨0#usize, c, rfl, by simp; omega, by simp [Parser.feed, CodecInputProofs.feed]⟩
    · simp only [h1, decide_false, Bool.false_eq_true, ↓reduceIte]
      exact ⟨0#usize, c, rfl, by simp; omega, by simp [Parser.feed, CodecInputProofs.feed]⟩

/-- The translated run takes bytes that feeding them one at a time takes, and
leaves the reader where they do. -/
theorem run_eq_feed {ch : Choices} {most : U64} {st : ChunkLine} {a : F.St}
    (h : Rel ch most st a) (hf : chunkLineParser.full st = false) (r : Slice U8) :
    ∃ n t1, http1.chunk_line.ChunkLine.Insts.Fictionet_codecParseBytewise.run st r = ok (n, t1) ∧
      n.val ≤ r.val.length ∧ chunkLineParser.feed st (r.val.take n.val) = (t1, []) := by
  rw [parser_full] at hf
  unfold http1.chunk_line.ChunkLine.Insts.Fictionet_codecParseBytewise.run
  simp only [hf, Bool.false_eq_true, ↓reduceIte]
  cases hcr : st.cr
  · simp only [Bool.false_eq_true, ↓reduceIte]
    match a, h with
    | .running g false v, h =>
      obtain ⟨k, c1, hl, hkl, hkf⟩ := lead_spec h r
      obtain ⟨a1, ha1⟩ : ∃ a1, Rel ch most c1 a1 := by
        have := (feed_rel (r.val.take k.val) st _ h).1
        rw [hkf] at this
        exact ⟨_, this⟩
      obtain ⟨j, c2, hc, hjl, hjf⟩ := close_spec ha1 r k hkl
      simp only [hl, bind_ok]
      show ∃ n t1, (do
          let (i, self2) ← http1.chunk_line.ChunkLine.close c1 r k
          let i1 ← k + i
          ok (i1, self2)) = ok (n, t1) ∧ n.val ≤ r.val.length ∧
        chunkLineParser.feed st (r.val.take n.val) = (t1, [])
      simp only [hc, bind_ok]
      show ∃ n t1, (do
          let i1 ← k + j
          ok (i1, c2)) = ok (n, t1) ∧ n.val ≤ r.val.length ∧
        chunkLineParser.feed st (r.val.take n.val) = (t1, [])
      obtain ⟨s, hs, hsv⟩ := of_spec (UScalar.add_spec (x := k) (y := j) (by scalar_tac))
      rw [hs]
      simp only [bind_ok]
      refine ⟨s, c2, rfl, by omega, ?_⟩
      rw [hsv, List.take_add]
      unfold Parser.feed
      rw [feed_cut]
      have hkf' : CodecInputProofs.feed chunkLineParser.full chunkLineParser.byte st
          (r.val.take k.val) = (c1, []) := hkf
      rw [hkf']
      simp only [↓reduceIte]
      exact hjf
    | .running g true v, h => exact absurd h.2.2.2.2.2.1 (by rw [hcr]; simp)
    | .done v, h => exact absurd h.1 (by rw [hf]; simp)
    | .failed, h => exact absurd h.1 (by rw [hf]; simp)
  · simp only [↓reduceIte]
    exact ⟨0#usize, st, rfl, by simp, by simp [Parser.feed, CodecInputProofs.feed]⟩

/-- What the reader reads, in the spec's terms (`Http1ChunkLineFacts.outcome`):
the first chunk size line and its size, exact up to `most` and otherwise
`TooLarge`; `Malformed` at the first byte after which no line can follow; or
every byte taken, ending there refusing with `Cut` unless no byte came. -/
noncomputable def chunkLineReads (ch : Choices) (most : U64) (l : List U8) :
    Verdict ChunkSize ChunkLineError :=
  match F.outcome ch (specBytes l) with
  | .line n v => .last (sizeOf most v) n
  | .broken n => .refuse .Malformed n
  | .viable => .short (if l = [] then .nothing else .refuse .Cut)

theorem next_none {st : ChunkLine} (h : st.out = none) :
    chunkLineParser.next st = ok (none, st) := by
  show http1.chunk_line.ChunkLine.Insts.Fictionet_codecMachineSourceResultFedChunkSizeChunkLineError.next st
    = _
  rw [next_eq]
  obtain ⟨spot, cr, cas, size, given, out⟩ := st
  simp only at h
  subst h
  rfl

/-- RFC 9112 7.1, 7.1.1, 2.2: from `ChunkLine::new most mode`, with `mode`
the recipient's bare-CR choice, the translated reader reads
`chunkLineReads`: on every input it gives what the spec's `RecvChunk` size line
gives, and its byte transitions are lawful on every state it reaches. -/
theorem chunk_line_reads (ch : Choices) (most : U64) (mode : Bool) (hm : F.isReplace ch = mode)
    (s : ChunkLine) (hs : http1.chunk_line.ChunkLine.new most mode = ok s) :
    chunkLineParser.ReadsFrom s (chunkLineReads ch most) := by
  obtain ⟨s0, hs0, hrel⟩ := new_spec ch most mode hm
  rw [hs0] at hs
  have hss : s0 = s := by simpa using hs
  subst hss
  refine ⟨?_, fun l => ?_⟩
  · refine chunkLineParser.lawfulFrom_of_inv (fun t => ∃ a, Rel ch most t a) ⟨_, hrel⟩
      (fun t b ⟨a, ha⟩ => ⟨_, parser_byte ha b⟩) (fun t t' v ⟨a, ha⟩ hn => ?_)
      (fun t _ => by rw [parser_full]; exact full_eq t)
      (fun t ⟨a, ha⟩ b => by
        obtain ⟨t', h1, _⟩ := byte_spec ha b
        rw [show chunkLineParser.byte t b = t' from byteMeaning_of_eq _ _ _ _ h1]
        exact h1)
      (fun t ⟨a, ha⟩ hf r => run_eq_feed ha hf r)
    exfalso
    have hn' : (t.out, { t with out := none }) = (some (.Ok (.More v)), t') := by
      have := hn
      simp only [chunkLineParser, Parser.ofParse] at this
      rw [next_eq] at this
      simpa using this
    have ho := (Prod.mk.inj hn').1
    match a, ha with
    | .running _ _ _, ha => rw [ha.2.2.2.1] at ho; cases ho
    | .done _, ha => rw [ha.2] at ho; cases ho
    | .failed, ha => rw [ha.2] at ho; cases ho
  · have ho := F.afeed_outcome ch (specBytes l)
    have ht := F.trace (Http1ChunkLineFacts.inv_init ch) (specBytes l)
    obtain ⟨hr1, hr2⟩ := feed_rel l s0 F.init hrel
    obtain ⟨k, hk, hsuf⟩ := Http1ChunkLineFacts.afeed_suffix ch F.init (specBytes l)
    unfold chunkLineReads
    rw [ho]
    cases hf : F.afeed ch F.init (specBytes l) with
    | mk a rest =>
      rw [hf] at hr1 hr2 hsuf ht
      simp only at hsuf
      have hrest : (chunkLineParser.feed s0 l).2 = l.drop k := by
        apply specBytes_inj
        rw [hr2, hsuf, specBytes_drop]
      rw [specBytes_length] at hk
      have hlen : (specBytes l).length - rest.length = k := by
        rw [hsuf, List.length_drop, specBytes_length]; omega
      cases a with
      | done v =>
        dsimp only
        rw [hlen]
        refine ⟨hk, (chunkLineParser.feed s0 l).1,
          { (chunkLineParser.feed s0 l).1 with out := none }, ?_, ?_, ?_⟩
        · rw [← hrest]
        · rw [parser_full]; exact hr1.1
        · show http1.chunk_line.ChunkLine.Insts.Fictionet_codecMachineSourceResultFedChunkSizeChunkLineError.next _
            = _
          rw [next_eq, hr1.2]
      | failed =>
        dsimp only
        rw [hlen]
        refine ⟨hk, (chunkLineParser.feed s0 l).1,
          { (chunkLineParser.feed s0 l).1 with out := none }, ?_, ?_, ?_⟩
        · rw [← hrest]
        · rw [parser_full]; exact hr1.1
        · show http1.chunk_line.ChunkLine.Insts.Fictionet_codecMachineSourceResultFedChunkSizeChunkLineError.next _
            = _
          rw [next_eq, hr1.2]
      | running g cr v =>
        dsimp only
        simp only [Http1ChunkLineFacts.Trace] at ht
        obtain ⟨hrest0, hinv⟩ := ht
        obtain ⟨_, _, hgiven, hout, hspot, hcr, _, _⟩ := hr1
        have hr : (chunkLineParser.feed s0 l).2 = [] := by
          apply specBytes_inj; rw [hr2, hrest0]; rfl
        refine ⟨(chunkLineParser.feed s0 l).1, by rw [← hr], by rw [parser_full]; exact hgiven,
          next_none hout, ?_⟩
        have hstop : ∀ t : ChunkLine, chunkLineParser.stop t =
            http1.chunk_line.ChunkLine.Insts.Fictionet_codecParseParseChunkSizeChunkLineError.end t :=
          fun _ => rfl
        by_cases hl : l = []
        · subst hl
          simp only [↓reduceIte]
          refine ⟨(chunkLineParser.feed s0 []).1, (chunkLineParser.feed s0 []).1, ?_, next_none hout⟩
          rw [hstop, end_eq, hgiven, hcr, hspot]
          simp only [Http1ChunkLineFacts.afeed, specBytes, List.map_nil] at hf
          cases hf
          rfl
        · simp only [hl, ↓reduceIte]
          refine ⟨(chunkLineParser.feed s0 l).1, ?_⟩
          rw [hstop, end_eq, hgiven, hcr, hspot]
          have hne : specBytes l ≠ [] := fun h => hl ((specBytes_nil l).mp h)
          rcases Http1ChunkLineFacts.inv_start hinv hne with h | h
          · simp [h]
          · simp [h]



/-! ## Derived impls, one theorem each -/

/-- `m` returns, and returns `true` exactly when `p` holds. -/
def Decides (m : Result Bool) (p : Prop) : Prop := ∃ r, m = ok r ∧ (r = true ↔ p)

theorem chunk_size_clone (a : ChunkSize) :
    http1.chunk_line.ChunkSize.Insts.CoreCloneClone.clone a = ok a := rfl

theorem chunk_size_assert_fields (a : ChunkSize) :
    http1.chunk_line.ChunkSize.Insts.CoreCmpEq.assert_fields_are_eq a = ok () := rfl

theorem chunk_size_eq (a b : ChunkSize) :
    Decides (http1.chunk_line.ChunkSize.Insts.CoreCmpPartialEqChunkSize.eq a b) (a = b) := by
  cases a <;> cases b <;>
    simp [Decides, http1.chunk_line.ChunkSize.Insts.CoreCmpPartialEqChunkSize.eq,
      http1.chunk_line.ChunkSize.read_discriminant, lift]

theorem chunk_line_error_clone (a : ChunkLineError) :
    http1.chunk_line.ChunkLineError.Insts.CoreCloneClone.clone a = ok a := rfl

theorem chunk_line_error_eq (a b : ChunkLineError) :
    Decides (http1.chunk_line.ChunkLineError.Insts.CoreCmpPartialEqChunkLineError.eq a b) (a = b) := by
  cases a <;> cases b <;>
    simp [Decides, http1.chunk_line.ChunkLineError.Insts.CoreCmpPartialEqChunkLineError.eq,
      http1.chunk_line.ChunkLineError.read_discriminant]

theorem spot_clone (a : TSpot) : http1.chunk_line.Spot.Insts.CoreCloneClone.clone a = ok a := rfl

theorem chunk_line_clone (a : ChunkLine) :
    http1.chunk_line.ChunkLine.Insts.CoreCloneClone.clone a = ok a := rfl

theorem amount_clone (a : http1.numeral.Amount) :
    http1.numeral.Amount.Insts.CoreCloneClone.clone a = ok a := rfl

theorem amount_assert_fields (a : http1.numeral.Amount) :
    http1.numeral.Amount.Insts.CoreCmpEq.assert_fields_are_eq a = ok () := rfl

theorem amount_eq (a b : http1.numeral.Amount) :
    Decides (http1.numeral.Amount.Insts.CoreCmpPartialEqAmount.eq a b) (a = b) := by
  cases a <;> cases b <;>
    simp [Decides, http1.numeral.Amount.Insts.CoreCmpPartialEqAmount.eq,
      http1.numeral.Amount.read_discriminant, lift]

theorem numeral_clone (a : http1.numeral.Numeral) :
    http1.numeral.Numeral.Insts.CoreCloneClone.clone a = ok a := rfl

#print axioms run_eq_feed
#print axioms chunk_line_reads

end Http1ChunkLine
