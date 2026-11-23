import Http1RfcChunkBytes
import Http1Reference

/-! # Chunk extensions, against RFC 9112 7.1.1

`chunk_line.rs`'s reader parses the chunk extensions of a chunk-size line,
with the BWS a recipient must accept around them, and keeps none of them
("A recipient MUST ignore unrecognized chunk extensions"). `chunk_ext_rfc`
says, from the reader fed a byte at a time, that a line of hex digits then
octets `e` then CRLF is read as a line exactly when `e` is a `chunk-ext`:
`*( BWS ";" BWS chunk-ext-name [ BWS "=" BWS chunk-ext-val ] )` (the spec's
`ChunkExts`, a sequence of `ChunkExtItem`). -/

open Aeneas Aeneas.Std Result
open fictionet_proto_http1 fictionet_codec
open Http1Spec Http1Spec.Ref

set_option autoImplicit false

namespace Http1Rfc

/-- A chunk-ext is empty or starts with SP, HTAB or ";": never with a hex
digit. -/
theorem wsp_not_hex : ∀ z : Http1Spec.Byte, isWsp z = true → isHexdig z = false := by decide

theorem semi_not_hex : isHexdig bSemi = false := by decide

theorem chunkExts_head {e : Bytes} {es : List ChunkExt} (h : ChunkExts BWS e es) :
    ∀ x t, e = x :: t → isHexdig x = false := by
  obtain ⟨parts, he, hp⟩ := h
  intro x t hx
  cases hp with
  | nil => simp [concat] at he; rw [he] at hx; cases hx
  | cons hi _ =>
    rename_i p ps _ _
    obtain ⟨w1, w2, vp, hpv, hw1, -, -, -⟩ := hi
    have hw1' : w1.all isWsp = true := (star_oneOf_iff isWsp w1).mp hw1
    simp only [concat, List.foldr_cons] at he
    rw [he, hpv] at hx
    cases w1 with
    | nil =>
      simp only [List.nil_append, List.append_assoc, List.cons_append, List.cons.injEq] at hx
      rw [← hx.1]; exact semi_not_hex
    | cons y w =>
      simp only [List.cons_append, List.append_assoc, List.cons.injEq] at hx
      rw [← hx.1]
      simp only [List.all_cons, Bool.and_eq_true] at hw1'
      exact wsp_not_hex y hw1'.1

theorem normCR_self (ch : Choices) {raw : Bytes} (h : bCR ∉ raw) : NormCR ch raw raw := by
  unfold NormCR
  cases ch.bareCR with
  | reject => exact ⟨h, rfl⟩
  | replaceWithSP =>
    show raw = raw.map _
    induction raw with
    | nil => rfl
    | cons x t ih =>
      have hx : x ≠ bCR := fun e => h (e ▸ List.mem_cons_self)
      have ht : bCR ∉ t := fun m => h (List.mem_cons_of_mem _ m)
      have hx' : (if (x == bCR) = true then bSP else x) = x := by simp [hx]
      rw [List.map_cons, hx', ← ih ht]

theorem normCR_eq_of {ch : Choices} {raw line : Bytes} (h : bCR ∉ raw) (hn : NormCR ch raw line) :
    line = raw := by
  unfold NormCR at hn
  revert hn
  cases ch.bareCR with
  | reject => exact fun hn => hn.2
  | replaceWithSP =>
    intro hn
    rw [hn]
    have := normCR_self { ch with bareCR := .replaceWithSP } h
    exact this.symm

theorem hex_no_cr {d : Bytes} (h : d.all isHexdig = true) : bCR ∉ d ∧ bLF ∉ d := by
  constructor <;> intro m <;> have := List.all_eq_true.mp h _ m <;> revert this <;> decide

/-- RFC 9112 7.1.1, RFC 9110 5.6.3: a fresh translated chunk-size line reader
(either bare-CR choice, any size limit), given a byte at a time the octets of
a chunk-size `d` (1*HEXDIG), then `e`, which holds no CR or LF and does not
start with a hex digit, then CRLF, reads them as a line exactly when `e` is a
`chunk-ext` with BWS allowed (`ChunkExts BWS`, a sequence of
`ChunkExtItem`s). -/
theorem chunk_ext_rfc (ch : Choices) (most : U64) (s : http1.chunk_line.ChunkLine)
    (hs : http1.chunk_line.ChunkLine.new most (ch.bareCR == .replaceWithSP) = ok s)
    (d e : Bytes) (hd : repMin 1 HEXDIG d) (he : ∀ x t, e = x :: t → ¬ HEXDIG [x])
    (hcr : bCR ∉ e) (hlf : bLF ∉ e)
    (l : List U8) (hl : l.map (fun b : U8 => UInt8.ofNat b.val) = d ++ e ++ CRLF) :
    (∃ s1 s2 v,
      List.foldlM http1.chunk_line.ChunkLine.Insts.Fictionet_codecParseBytewise.byte s l = ok s1 ∧
      http1.chunk_line.ChunkLine.Insts.Fictionet_codecMachineSourceResultFedChunkSizeChunkLineError.next s1 =
        ok (some (.Ok (.Last v)), s2)) ↔
    ∃ es, ChunkExts BWS e es := by
  obtain ⟨hd1, hd2⟩ := (repMin_oneOf_iff isHexdig 1 d).mp hd
  obtain ⟨hdcr, hdlf⟩ := hex_no_cr hd2
  have he' : ∀ x t, e = x :: t → isHexdig x = false := by
    intro x t h
    have := he x t h
    cases hx : isHexdig x
    · rfl
    · exact absurd ⟨x, rfl, hx⟩ this
  have hdecr : bCR ∉ d ++ e := by simp [hdcr, hcr]
  have hdelf : bLF ∉ d ++ e := by simp [hdlf, hlf]
  constructor
  · rintro ⟨s1, s2, v, hfold, hnext⟩
    obtain ⟨raw, line, rest, size, exts, hm, hlr, hnc, hz, -⟩ :=
      chunk_line_bytes_decode ch most s s1 s2 hs l hfold v hnext
    rw [hl] at hm
    have hm' : (d ++ e ++ [bCR]) ++ bLF :: [] = (raw ++ [bCR]) ++ bLF :: rest := by
      simpa [CRLF] using hm
    obtain ⟨h1, -⟩ := ChunkedFacts.first_unique bLF _ _ _ _
      (by simp [hdlf, hlf]; decide) (by simp [hlr]; decide) hm'
    have hraw : raw = d ++ e := (List.append_cancel_right h1).symm
    subst hraw
    have hline := normCR_eq_of hdecr hnc
    subst hline
    obtain ⟨sz, ext, hsplit, hsz, -, hext⟩ := hz
    obtain ⟨-, hsz2⟩ := (repMin_oneOf_iff isHexdig 1 sz).mp hsz
    refine ⟨exts, ?_⟩
    rcases List.append_eq_append_iff.mp hsplit with ⟨a', hsz', hea⟩ | ⟨c', hdc, hext'⟩
    · cases a' with
      | nil => simp only [List.nil_append] at hea; rw [hea]; exact hext
      | cons x t =>
        exfalso
        have hx : isHexdig x = true := by
          rw [hsz'] at hsz2; simp at hsz2; exact hsz2.2.1
        rw [he' x (t ++ ext) (by rw [hea]; rfl)] at hx
        cases hx
    · cases c' with
      | nil => simp only [List.nil_append] at hext'; rw [← hext']; exact hext
      | cons x t =>
        exfalso
        have hx : isHexdig x = true := by
          rw [hdc] at hd2; simp at hd2; exact hd2.2.1
        rw [chunkExts_head hext x (t ++ e) (by rw [hext']; rfl)] at hx
        cases hx
  · rintro ⟨es, hes⟩
    have hz : ChunkSizeLine BWS (d ++ e) (hexValue d) es := ⟨d, e, rfl, hd, rfl, hes⟩
    obtain ⟨s1, s2, v, hfold, hnext, -⟩ :=
      chunk_line_bytes_complete ch most s hs l (d ++ e) (d ++ e) [] (hexValue d) es
        (by rw [hl]; simp) hdelf (normCR_self ch hdecr) hz
    exact ⟨s1, s2, v, hfold, hnext⟩

#print axioms chunk_ext_rfc

end Http1Rfc
