import X509.Facts.PemPart

section

/-!
# Textual encodings (RFC 7468): a generator, its round trip, one meaning

* `base64EncodeWith_injective`, `Base64Decodes.unique`: a base64 string
  with pad bits in range is the encoding of one octet string with one choice
  of pad bits (RFC 4648 4), so a base64 body has one meaning.
* `pemEncode`: a generator that wraps the conforming base64 of the data at
  64 characters, with LF line ends and the same label on both boundaries.
  `pemEncode_generatorOk` proves it emits what RFC 7468 section 2 allows a
  generator to emit, and `pemEncode_recommended` that for non-empty data it
  emits the strict format that section 3 says new implementations SHOULD
  emit.
* `pemEncode_parses`: every parser RFC 7468 allows (the standard, lax and
  strict grammars, END label checked or disregarded, pad bits checked or
  not) reads the generator's output back as the same label and data.
-/

namespace X509Spec.Pem
namespace Properties

/-! ## base64 symbols -/

/-- The octet of the symbol for value `v`, range by range (RFC 4648 Table 1). -/
theorem base64Symbol_cases {v : Nat} (h : v < 64) :
    (v < 26 ∧ (base64Symbol v).toNat = 65 + v) ∨
      (26 ≤ v ∧ v < 52 ∧ (base64Symbol v).toNat = 71 + v) ∨
      (52 ≤ v ∧ v < 62 ∧ (base64Symbol v).toNat + 4 = v) ∨
      (v = 62 ∧ (base64Symbol v).toNat = 43) ∨ (v = 63 ∧ (base64Symbol v).toNat = 47) := by
  unfold base64Symbol
  by_cases h1 : v < 26
  · simp only [h1, ite_true, UInt8.toNat_ofNat', Nat.reducePow, true_and]
    omega
  by_cases h2 : v < 52
  · simp only [h1, h2, ite_true, ite_false, UInt8.toNat_ofNat', Nat.reducePow, true_and]
    omega
  by_cases h3 : v < 62
  · simp only [h1, h2, h3, ite_true, ite_false, UInt8.toNat_ofNat', Nat.reducePow, true_and]
    omega
  by_cases h4 : v = 62
  · simp only [h4, ite_true]
    decide
  · have h5 : v = 63 := by omega
    subst h5
    decide

theorem base64Symbol_injective {v w : Nat} (hv : v < 64) (hw : w < 64)
    (h : base64Symbol v = base64Symbol w) : v = w := by
  have e := congrArg UInt8.toNat h
  rcases base64Symbol_cases hv with a | a | a | a | a <;>
    rcases base64Symbol_cases hw with b | b | b | b | b <;> omega

theorem base64Symbol_char {v : Nat} (hv : v < 64) : Base64Char (base64Symbol v) := by
  unfold Base64Char
  rcases base64Symbol_cases hv with a | a | a | a | a <;> omega

theorem base64Symbol_ne_pad {v : Nat} (hv : v < 64) : base64Symbol v ≠ base64Pad := by
  intro h
  have e := congrArg UInt8.toNat h
  have p : base64Pad.toNat = 61 := rfl
  rcases base64Symbol_cases hv with a | a | a | a | a <;> omega

theorem pad_not_char : ¬ Base64Char base64Pad := by
  simp [Base64Char, base64Pad]

/-! ## The encoder's output -/

/-- The bound `Base64Decodes` puts on the pad bits of the encoding of `d`. -/
def padBound (d : Bytes) : Nat :=
  if d.length % 3 = 1 then 16 else if d.length % 3 = 2 then 4 else 1

theorem padBound_cons3 (a b c : UInt8) (r : Bytes) : padBound (a :: b :: c :: r) = padBound r := by
  have : (r.length + 1 + 1 + 1) % 3 = r.length % 3 := by omega
  simp only [padBound, List.length_cons, this]

/-- The quantum of three octets `a b c`, as one number below 2^24. -/
theorem quantum_lt (a b c : UInt8) : (a.toNat * 256 + b.toNat) * 256 + c.toNat < 2 ^ 24 := by
  have := a.toNat_lt; have := b.toNat_lt; have := c.toNat_lt
  simp only [Nat.reducePow] at *
  omega

theorem toNat_eq {a b : UInt8} (h : a.toNat = b.toNat) : a = b := UInt8.toNat_inj.mp h

theorem length_base64EncodeWith (p : Nat) : ∀ d : Bytes,
    (base64EncodeWith p d).length = 4 * ((d.length + 2) / 3)
  | a :: b :: c :: r => by
    simp only [base64EncodeWith, List.length_append, List.length_cons, List.length_nil,
      length_base64EncodeWith p r]
    omega
  | [_, _] => by simp [base64EncodeWith]
  | [_] => by simp [base64EncodeWith]
  | [] => by simp [base64EncodeWith]

/-- RFC 4648 4: a base64 string is the encoding of one octet string, with
one value of the pad bits. -/
theorem base64EncodeWith_injective : ∀ (d d' : Bytes) (p q : Nat), p < padBound d → q < padBound d' →
    base64EncodeWith p d = base64EncodeWith q d' → d = d' ∧ p = q
  | a :: b :: c :: r, a' :: b' :: c' :: r', p, q, hp, hq, h => by
    rw [padBound_cons3] at hp hq
    simp only [base64EncodeWith, List.cons_append, List.cons.injEq] at h
    obtain ⟨h0, h1, h2, h3, hr⟩ := h
    have n := quantum_lt a b c
    have n' := quantum_lt a' b' c'
    simp only [Nat.reducePow] at n n' h0 h1 h2 h3
    have e0 := base64Symbol_injective (by omega) (by omega) h0
    have e1 := base64Symbol_injective (by omega) (by omega) h1
    have e2 := base64Symbol_injective (by omega) (by omega) h2
    have e3 := base64Symbol_injective (by omega) (by omega) h3
    have := a.toNat_lt; have := b.toNat_lt; have := c.toNat_lt
    have := a'.toNat_lt; have := b'.toNat_lt; have := c'.toNat_lt
    have ha : a = a' := toNat_eq (by omega)
    have hb : b = b' := toNat_eq (by omega)
    have hc : c = c' := toNat_eq (by omega)
    obtain ⟨rfl, rfl⟩ := base64EncodeWith_injective r r' p q hp hq hr
    exact ⟨by rw [ha, hb, hc], rfl⟩
  | [a, b], [a', b'], p, q, hp, hq, h => by
    simp only [padBound, List.length_cons, List.length_nil] at hp hq
    simp at hp hq
    simp only [base64EncodeWith, List.cons.injEq, and_true] at h
    obtain ⟨h0, h1, h2⟩ := h
    have := a.toNat_lt; have := b.toNat_lt; have := a'.toNat_lt; have := b'.toNat_lt
    simp only [Nat.reducePow] at h0 h1 h2
    have e0 := base64Symbol_injective (by omega) (by omega) h0
    have e1 := base64Symbol_injective (by omega) (by omega) h1
    have e2 := base64Symbol_injective (by omega) (by omega) h2
    have ha : a = a' := toNat_eq (by omega)
    have hb : b = b' := toNat_eq (by omega)
    exact ⟨by rw [ha, hb], by omega⟩
  | [a], [a'], p, q, hp, hq, h => by
    simp only [padBound, List.length_cons, List.length_nil] at hp hq
    simp at hp hq
    simp only [base64EncodeWith, List.cons.injEq, and_true] at h
    obtain ⟨h0, h1⟩ := h
    have := a.toNat_lt; have := a'.toNat_lt
    simp only [Nat.reducePow] at h0 h1
    have e0 := base64Symbol_injective (by omega) (by omega) h0
    have e1 := base64Symbol_injective (by omega) (by omega) h1
    have ha : a = a' := toNat_eq (by omega)
    exact ⟨by rw [ha], by omega⟩
  | [], [], _, _, hp, hq, _ => by
    simp [padBound] at hp hq
    exact ⟨rfl, by omega⟩
  -- Different shapes: the encodings differ in length, or where one has a
  -- pad character the other has a symbol.
  | a :: b :: c :: r, [a', b'], p, q, _, _, h => by
    have e := congrArg (fun l => l[3]?) h
    simp only [base64EncodeWith, List.cons_append, List.getElem?_cons_succ, List.getElem?_cons_zero,
      Option.some.injEq] at e
    exact absurd e (base64Symbol_ne_pad (by omega))
  | [a', b'], a :: b :: c :: r, p, q, _, _, h => by
    have e := congrArg (fun l => l[3]?) h
    simp only [base64EncodeWith, List.cons_append, List.getElem?_cons_succ, List.getElem?_cons_zero,
      Option.some.injEq] at e
    exact absurd e.symm (base64Symbol_ne_pad (by omega))
  | a :: b :: c :: r, [a'], p, q, _, _, h => by
    have e := congrArg (fun l => l[2]?) h
    simp only [base64EncodeWith, List.cons_append, List.getElem?_cons_succ, List.getElem?_cons_zero,
      Option.some.injEq] at e
    exact absurd e (base64Symbol_ne_pad (by omega))
  | [a'], a :: b :: c :: r, p, q, _, _, h => by
    have e := congrArg (fun l => l[2]?) h
    simp only [base64EncodeWith, List.cons_append, List.getElem?_cons_succ, List.getElem?_cons_zero,
      Option.some.injEq] at e
    exact absurd e.symm (base64Symbol_ne_pad (by omega))
  | [a, b], [a'], p, q, hp, _, h => by
    simp only [padBound, List.length_cons, List.length_nil] at hp
    simp at hp
    have := a.toNat_lt; have := b.toNat_lt
    have e := congrArg (fun l => l[2]?) h
    simp only [base64EncodeWith, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at e
    exact absurd e (base64Symbol_ne_pad (by omega))
  | [a'], [a, b], p, q, _, hq, h => by
    simp only [padBound, List.length_cons, List.length_nil] at hq
    simp at hq
    have := a.toNat_lt; have := b.toNat_lt
    have e := congrArg (fun l => l[2]?) h
    simp only [base64EncodeWith, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at e
    exact absurd e.symm (base64Symbol_ne_pad (by omega))
  | [], _ :: _, p, q, _, _, h => by
    have e := congrArg List.length h
    rw [length_base64EncodeWith, length_base64EncodeWith] at e
    simp only [List.length_nil, List.length_cons] at e
    omega
  | _ :: _, [], p, q, _, _, h => by
    have e := congrArg List.length h
    rw [length_base64EncodeWith, length_base64EncodeWith] at e
    simp only [List.length_nil, List.length_cons] at e
    omega

/-- RFC 4648 4: base64 characters decode to at most one octet string. -/
theorem Base64Decodes.unique {c c' : Bool} {body d d' : Bytes}
    (h : Base64Decodes c body d) (h' : Base64Decodes c' body d') : d = d' := by
  obtain ⟨p, hp, rfl, -⟩ := h
  obtain ⟨q, hq, e, -⟩ := h'
  exact (base64EncodeWith_injective d d' p q hp hq e).1

/-- The pad characters at the end of the encoding of `d`. -/
def pads (d : Bytes) : Bytes :=
  if d.length % 3 = 1 then [base64Pad, base64Pad] else if d.length % 3 = 2 then [base64Pad] else []

/-- The conforming encoding of `d` is base64 characters followed by its pad
characters (RFC 4648 4, cases (1) to (3)). -/
theorem base64Encode_shape : ∀ d : Bytes,
    ∃ cs, base64Encode d = cs ++ pads d ∧ ∀ c ∈ cs, Base64Char c
  | a :: b :: c :: r => by
    obtain ⟨cs, e, hcs⟩ := base64Encode_shape r
    have n := quantum_lt a b c
    simp only [Nat.reducePow] at n
    have hp : pads (a :: b :: c :: r) = pads r := by
      have : (r.length + 1 + 1 + 1) % 3 = r.length % 3 := by omega
      simp only [pads, List.length_cons, this]
    refine ⟨[base64Symbol (((a.toNat * 256 + b.toNat) * 256 + c.toNat) / 2 ^ 18),
      base64Symbol (((a.toNat * 256 + b.toNat) * 256 + c.toNat) / 2 ^ 12 % 64),
      base64Symbol (((a.toNat * 256 + b.toNat) * 256 + c.toNat) / 2 ^ 6 % 64),
      base64Symbol (((a.toNat * 256 + b.toNat) * 256 + c.toNat) % 64)] ++ cs, ?_, ?_⟩
    · unfold base64Encode at e ⊢
      rw [hp, List.append_assoc, ← e]
      rfl
    · intro x hx
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with (rfl | rfl | rfl | rfl) | hx
      all_goals first
        | exact base64Symbol_char (by omega)
        | exact hcs x hx
  | [a, b] => by
    have := a.toNat_lt; have := b.toNat_lt
    refine ⟨[base64Symbol (((a.toNat * 256 + b.toNat) * 4 + 0) / 2 ^ 12),
      base64Symbol (((a.toNat * 256 + b.toNat) * 4 + 0) / 2 ^ 6 % 64),
      base64Symbol (((a.toNat * 256 + b.toNat) * 4 + 0) % 64)], ?_, ?_⟩
    · simp [base64Encode, base64EncodeWith, pads]
    · intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      simp only [Nat.reducePow] at hx
      rcases hx with rfl | rfl | rfl <;> exact base64Symbol_char (by omega)
  | [a] => by
    have := a.toNat_lt
    refine ⟨[base64Symbol ((a.toNat * 16 + 0) / 2 ^ 6), base64Symbol ((a.toNat * 16 + 0) % 64)], ?_, ?_⟩
    · simp [base64Encode, base64EncodeWith, pads]
    · intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      simp only [Nat.reducePow] at hx
      rcases hx with rfl | rfl <;> exact base64Symbol_char (by omega)
  | [] => ⟨[], by simp [base64Encode, base64EncodeWith, pads], by simp⟩

theorem pads_cases (d : Bytes) :
    pads d = [] ∨ pads d = [base64Pad] ∨ pads d = [base64Pad, base64Pad] := by
  unfold pads; split <;> (try split) <;> simp

theorem length_base64Encode (d : Bytes) : (base64Encode d).length = 4 * ((d.length + 2) / 3) :=
  length_base64EncodeWith 0 d

/-! ## Lines of 64 characters -/

/-- Split base64 text into lines of 64 characters and a last line of at most
64 (RFC 7468 2: "exactly 64 characters except for the final line"). -/
def splitLines (s : Bytes) : List Bytes × Bytes :=
  if s.length ≤ 64 then ([], s)
  else
    let r := splitLines (s.drop 64)
    (s.take 64 :: r.1, r.2)
termination_by s.length
decreasing_by simp only [List.length_drop]; omega

theorem splitLines_spec (s : Bytes) :
    (splitLines s).1.flatten ++ (splitLines s).2 = s ∧ (∀ l ∈ (splitLines s).1, l.length = 64) ∧
      (splitLines s).2.length ≤ 64 ∧ ((splitLines s).2 = [] → s = [] ∧ (splitLines s).1 = []) := by
  rw [splitLines]
  split
  · rename_i h
    exact ⟨by simp, by simp, h, fun e => ⟨e, rfl⟩⟩
  · rename_i h
    obtain ⟨h1, h2, h3, h4⟩ := splitLines_spec (s.drop 64)
    refine ⟨?_, ?_, h3, ?_⟩
    · simp only [List.flatten_cons, List.append_assoc]
      rw [h1, List.take_append_drop]
    · intro l hl
      simp only [List.mem_cons] at hl
      rcases hl with rfl | hl
      · simp only [List.length_take]; omega
      · exact h2 l hl
    · intro e
      have := congrArg List.length (h4 e).1
      simp only [List.length_drop, List.length_nil] at this
      omega
termination_by s.length
decreasing_by simp only [List.length_drop]; omega

/-- `l` with an LF after each line, as `GeneratorOk` writes it. -/
theorem zip_replicate (l : List Bytes) (e : Bytes) :
    (l.zip (List.replicate l.length e)).map (fun p => p.1 ++ p.2) = l.map (· ++ e) := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [List.replicate_succ, ih]

/-! ## The generator -/

/-- LF, the line end the generator writes. -/
def lf : Bytes := [0x0A]

/-- The textual encoding of `data` under `label`: the BEGIN line, the base64
of the data in lines of 64 characters and a last line, and the END line,
each ended by LF. -/
def pemEncode (label data : Bytes) : Bytes :=
  preeb label ++ lf ++ ((splitLines (base64Encode data)).1.map (· ++ lf)).flatten ++
    (splitLines (base64Encode data)).2 ++ lf ++ posteb label ++ lf

theorem lf_eol : Eol lf := Or.inr (Or.inr rfl)

/-- RFC 7468 2, RFC 4648 3.2, 3.5: the generator emits what a conforming
generator may emit. -/
theorem pemEncode_generatorOk {label : Bytes} (hl : Label label) (data : Bytes) :
    GeneratorOk (pemEncode label data) label data := by
  obtain ⟨h1, h2, h3, h4⟩ := splitLines_spec (base64Encode data)
  refine ⟨hl, (splitLines (base64Encode data)).1, (splitLines (base64Encode data)).2,
    List.replicate (splitLines (base64Encode data)).1.length lf, lf, lf, lf, h1, h2, h3, ?_,
    List.length_replicate, ?_, lf_eol, lf_eol, Or.inr lf_eol, ?_⟩
  · exact fun e => (h4 e).2
  · intro e he
    exact (List.eq_of_mem_replicate he) ▸ lf_eol
  · rw [zip_replicate]
    simp only [pemEncode, List.append_assoc]


/-! ## The lines the generator writes -/

theorem length_flatten_64 : ∀ (full : List Bytes), (∀ l ∈ full, l.length = 64) →
    full.flatten.length = 64 * full.length
  | [], _ => rfl
  | l :: ls, h => by
    simp only [List.flatten_cons, List.length_append, List.length_cons]
    rw [h l (by simp), length_flatten_64 ls (fun l' hl' => h l' (by simp [hl']))]
    omega

theorem base64Encode_eq_nil {d : Bytes} (h : base64Encode d = []) : d = [] := by
  have := congrArg List.length h
  rw [length_base64Encode] at this
  cases d with
  | nil => rfl
  | cons a r => simp only [List.length_cons, List.length_nil] at this; omega

/-- The generator's lines: full lines of 64 base64 characters, and a last
line of base64 characters followed by the pad characters, of a length that
is a multiple of four and empty only for empty data. -/
theorem lines_facts (d : Bytes) :
    ∃ full last lc, splitLines (base64Encode d) = (full, last) ∧ full.flatten ++ last = base64Encode d ∧
      (∀ l ∈ full, l.length = 64 ∧ ∀ c ∈ l, Base64Char c) ∧ last.length ≤ 64 ∧ last.length % 4 = 0 ∧
      last = lc ++ pads d ∧ (∀ c ∈ lc, Base64Char c) ∧ (last = [] → d = [] ∧ full = []) := by
  obtain ⟨h1, h2, h3, h4⟩ := splitLines_spec (base64Encode d)
  obtain ⟨cs, hs, hcs⟩ := base64Encode_shape d
  have hm := length_base64Encode d
  generalize splitLines (base64Encode d) = sp at *
  obtain ⟨full, last⟩ := sp
  simp only at h1 h2 h3 h4
  have hlen : last.length % 4 = 0 := by
    have e := congrArg List.length h1
    rw [List.length_append, length_flatten_64 _ h2] at e
    omega
  by_cases hlast : last = []
  · obtain ⟨hs0, hf0⟩ := h4 hlast
    have hd := base64Encode_eq_nil hs0
    subst hd hlast hf0
    exact ⟨[], [], [], rfl, h1, by simp, by simp, rfl, rfl, by simp, fun _ => ⟨rfl, rfl⟩⟩
  · have h4' : 4 ≤ last.length := by
      have : last.length ≠ 0 := fun e => hlast (List.eq_nil_of_length_eq_zero e)
      omega
    have hp2 : (pads d).length ≤ 2 := by
      rcases pads_cases d with e | e | e <;> rw [e] <;> simp
    have h1' := h1
    rw [hs] at h1'
    rcases List.append_eq_append_iff.mp h1' with ⟨a', hcs', hlast'⟩ | ⟨c', -, hpads⟩
    · refine ⟨full, last, a', rfl, h1, ?_, h3, hlen, hlast', fun c hc => hcs c (by rw [hcs']; simp [hc]),
        fun e => absurd e hlast⟩
      intro l hl
      refine ⟨h2 l hl, fun c hc => hcs c ?_⟩
      rw [hcs']
      exact List.mem_append_left _ (List.mem_flatten.mpr ⟨l, hl, hc⟩)
    · have := congrArg List.length hpads
      rw [List.length_append] at this
      omega

theorem filter_chars {l : Bytes} (h : ∀ c ∈ l, Base64Char c) :
    l.filter (fun c => decide (Base64Char c)) = l :=
  List.filter_eq_self.mpr (fun c hc => decide_eq_true (h c hc))

theorem filter_lf : lf.filter (fun c => decide (Base64Char c)) = [] := by decide

theorem filter_lines : ∀ (full : List Bytes), (∀ l ∈ full, ∀ c ∈ l, Base64Char c) →
    ((full.map (· ++ lf)).flatten).filter (fun c => decide (Base64Char c)) = full.flatten
  | [], _ => rfl
  | l :: ls, h => by
    simp only [List.map_cons, List.flatten_cons, List.filter_append]
    rw [filter_chars (h l (by simp)), filter_lf, filter_lines ls (fun l' hl' => h l' (by simp [hl']))]
    simp

theorem lf_w : ∀ c ∈ lf, W c := by
  intro c hc
  simp only [lf, List.mem_singleton] at hc
  subst hc
  exact Or.inr (Or.inr (Or.inl rfl))

theorem pads_all {d : Bytes} : ∀ c ∈ pads d, c = base64Pad := by
  intro c hc
  rcases pads_cases d with e | e | e <;> rw [e] at hc <;> simp at hc <;> simp [hc]

/-- The data decodes from its conforming encoding, whether or not the parser
checks the pad bits. -/
theorem base64Decodes_encode (check : Bool) (d : Bytes) : Base64Decodes check (base64Encode d) d :=
  ⟨0, by split <;> (try split) <;> omega, rfl, fun _ => rfl⟩

/-! ## The round trip, grammar by grammar -/

/-- RFC 7468 3, Figure 1: the generator's output is a standard textual
encoding of its base64. -/
theorem pemEncode_standard {label : Bytes} (hl : Label label) (data : Bytes) :
    StandardText (pemEncode label data) label label (base64Encode data) := by
  obtain ⟨full, last, lc, hsp, h1, hfull, -, -, hlast, hlc, -⟩ := lines_facts data
  unfold pemEncode
  rw [hsp]
  refine ⟨hl, hl, [], lf, [], (full.map (· ++ lf)).flatten ++ last ++ lf, [], lf, ?_, by simp, lf_eol,
    by simp, ?_, by simp, Or.inr lf_eol⟩
  · simp only [List.append_assoc, List.nil_append]
  · refine ⟨full.map (fun l => (l ++ lf, l)), last ++ lf, last, ?_, ?_, ?_, ?_⟩
    · intro p hp
      simp only [List.mem_map] at hp
      obtain ⟨l, hl', rfl⟩ := hp
      show Base64Line (l ++ lf) l
      refine ⟨[], lf, by simp, ?_, (hfull l hl').2, by simp, lf_eol⟩
      intro e
      have := (hfull l hl').1
      rw [e] at this
      simp at this
    · refine ⟨lc, [], lf, hlc, by simp, lf_eol, Or.inr ⟨pads data, ?_, pads_all, ?_, hlast⟩⟩
      · rcases pads_cases data with e | e | e <;> rw [e] <;> simp
      · rw [hlast]; simp
    · simp [List.map_map, Function.comp_def]
    · simp only [List.map_map, Function.comp_def, List.map_id']
      exact h1.symm

/-- RFC 7468 3, Figure 2: the generator's output is a lax textual encoding
of its base64. -/
theorem pemEncode_lax {label : Bytes} (hl : Label label) (data : Bytes) :
    LaxText (pemEncode label data) label label (base64Encode data) := by
  obtain ⟨full, last, lc, hsp, h1, hfull, -, -, hlast, hlc, -⟩ := lines_facts data
  unfold pemEncode
  rw [hsp]
  have hfull' : ∀ l ∈ full, ∀ c ∈ l, Base64Char c := fun l hl => (hfull l hl).2
  have hmain : ∀ c ∈ lf ++ (full.map (· ++ lf)).flatten ++ lc, W c ∨ Base64Char c := by
    intro c hc
    simp only [List.mem_append, List.mem_flatten, List.mem_map] at hc
    rcases hc with (hc | ⟨_, ⟨l, hl', rfl⟩, hc⟩) | hc
    · exact Or.inl (lf_w c hc)
    · rw [List.mem_append] at hc
      rcases hc with hc | hc
      · exact Or.inr (hfull' l hl' c hc)
      · exact Or.inl (lf_w c hc)
    · exact Or.inr (hlc c hc)
  have hfilter : (lf ++ (full.map (· ++ lf)).flatten ++ lc).filter (fun c => decide (Base64Char c)) =
      full.flatten ++ lc := by
    rw [List.filter_append, List.filter_append, filter_lf, filter_lines _ hfull', filter_chars hlc]
    rfl
  have hbody : base64Encode data = full.flatten ++ lc ++ pads data := by
    rw [← h1, hlast, List.append_assoc]
  refine ⟨hl, hl, [], lf ++ (full.map (· ++ lf)).flatten ++ last ++ lf, lf, ?_, by simp, ?_, lf_w⟩
  · simp only [List.append_assoc, List.nil_append]
  · rw [hlast, hbody]
    rcases pads_cases data with e | e | e <;> rw [e]
    · refine ⟨lf ++ (full.map (· ++ lf)).flatten ++ lc ++ lf, [], [], by simp, ?_, ?_, Or.inl ⟨rfl, rfl⟩⟩
      · intro c hc
        rw [List.mem_append] at hc
        rcases hc with hc | hc
        · exact hmain c hc
        · exact Or.inl (lf_w c hc)
      · rw [List.filter_append, hfilter, filter_lf]; simp
    · refine ⟨lf ++ (full.map (· ++ lf)).flatten ++ lc, [base64Pad] ++ lf, [base64Pad], by simp, hmain,
        by rw [hfilter], Or.inr (Or.inl ⟨lf, lf_w, rfl, rfl⟩)⟩
    · refine ⟨lf ++ (full.map (· ++ lf)).flatten ++ lc, [base64Pad, base64Pad] ++ lf,
        [base64Pad, base64Pad], by simp, hmain, by rw [hfilter],
        Or.inr (Or.inr ⟨[], lf, by simp, lf_w, rfl, rfl⟩)⟩

/-- The last two characters of a string of at least two. -/
theorem take_drop_two {pre t : Bytes} (h : t.length = 2) :
    (pre ++ t).take ((pre ++ t).length - 2) = pre ∧ (pre ++ t).drop ((pre ++ t).length - 2) = t := by
  have e : (pre ++ t).length - 2 = pre.length := by simp [h]
  rw [e]
  exact ⟨List.take_left' rfl, List.drop_left' rfl⟩

/-- A string of base64 characters of length at least two ends in two of
them. -/
theorem split_two {lc : Bytes} (h : 2 ≤ lc.length) : ∃ pre t, lc = pre ++ t ∧ t.length = 2 :=
  ⟨lc.take (lc.length - 2), lc.drop (lc.length - 2), (List.take_append_drop _ _).symm,
    by simp only [List.length_drop]; omega⟩

/-- A string that is not empty ends in one character. -/
theorem split_last {lc : Bytes} (h : lc ≠ []) : ∃ pre x, lc = pre ++ [x] := by
  obtain ⟨pre, x, e⟩ := (List.eq_nil_or_concat lc).resolve_left h
  exact ⟨pre, x, by rw [e, List.concat_eq_append]⟩

/-- RFC 7468 3, Figure 3: for data that is not empty, the generator's output
is a strict textual encoding of its base64 (the strict grammar has no form
for empty data: its last line holds at least four characters). -/
theorem pemEncode_strict {label : Bytes} (hl : Label label) {data : Bytes} (hd : data ≠ []) :
    StrictText (pemEncode label data) label label (base64Encode data) := by
  obtain ⟨full, last, lc, hsp, h1, hfull, h3, hmod, hlast, hlc, h4⟩ := lines_facts data
  unfold pemEncode
  rw [hsp]
  have h4' : 4 ≤ last.length := by
    have : last.length ≠ 0 := fun e => hd (h4 (List.eq_nil_of_length_eq_zero e)).1
    omega
  refine ⟨hl, hl, lf, (full.map (· ++ lf)).flatten ++ last ++ lf, lf, ?_, lf_eol, ?_, lf_eol⟩
  · simp only [List.append_assoc]
  refine ⟨full, last, List.replicate full.length lf, lf, List.length_replicate,
    fun e he => (List.eq_of_mem_replicate he) ▸ lf_eol, lf_eol, hfull, h4', h3, hmod, ?_, ?_,
    by rw [zip_replicate], h1.symm⟩
  -- The last line ends in two characters, a character and a pad, or two pads.
  · rcases pads_cases data with e | e | e <;> rw [e] at hlast <;> subst hlast
    · rw [List.append_nil] at h4' ⊢
      obtain ⟨pre, t, rfl, ht⟩ := split_two (lc := lc) (by omega)
      rw [(take_drop_two ht).1]
      exact fun c hc => hlc c (List.mem_append_left _ hc)
    · obtain ⟨pre, x, rfl⟩ := split_last (lc := lc) (by rintro rfl; simp at h4')
      rw [List.append_assoc, List.singleton_append, (take_drop_two (t := [x, base64Pad]) rfl).1]
      exact fun c hc => hlc c (List.mem_append_left _ hc)
    · rw [(take_drop_two (t := [base64Pad, base64Pad]) rfl).1]
      exact hlc
  · rcases pads_cases data with e | e | e <;> rw [e] at hlast <;> subst hlast
    · rw [List.append_nil] at h4' ⊢
      obtain ⟨pre, t, rfl, ht⟩ := split_two (lc := lc) (by omega)
      rw [(take_drop_two ht).2]
      exact Or.inl fun c hc => hlc c (List.mem_append_right _ hc)
    · obtain ⟨pre, x, rfl⟩ := split_last (lc := lc) (by rintro rfl; simp at h4')
      rw [List.append_assoc, List.singleton_append, (take_drop_two (t := [x, base64Pad]) rfl).2]
      exact Or.inr (Or.inl ⟨x, hlc x (by simp), rfl⟩)
    · rw [(take_drop_two (t := [base64Pad, base64Pad]) rfl).2]
      exact Or.inr (Or.inr rfl)

/-- RFC 7468 3: for data that is not empty, the generator emits the strict
format new implementations SHOULD emit. -/
theorem pemEncode_recommended {label : Bytes} (hl : Label label) {data : Bytes} (hd : data ≠ []) :
    GeneratorRecommended (pemEncode label data) label data :=
  ⟨pemEncode_generatorOk hl data, pemEncode_strict hl hd⟩

/-- Encoding then decoding gives back the label and the data: every parser
RFC 7468 allows reads the generator's output as `label` and `data` (the
strict grammar for data that is not empty). -/
theorem pemEncode_parses {label : Bytes} (hl : Label label) (p : ParserChoices) (data : Bytes)
    (hstrict : p.grammar = .strict → data ≠ []) :
    Parses p (pemEncode label data) label data := by
  refine ⟨label, base64Encode data, ?_, Or.inl rfl, base64Decodes_encode _ data⟩
  cases hg : p.grammar
  · exact pemEncode_standard hl data
  · exact pemEncode_lax hl data
  · exact pemEncode_strict hl (hstrict hg)

/-! ## One meaning

Under every grammar, a text is some data before the BEGIN line (none for
the standard and strict grammars), "-----BEGIN ", the label, "-----", a
region with no hyphen-minus, and "-----END ". A label has no two
hyphen-minuses in a row and does not end in one (RFC 7468 2: labels "do not
contain consecutive spaces or hyphen-minuses, nor do they contain spaces or
hyphen-minuses at either end"), so the label ends where the first "--"
after "-----BEGIN " starts; the region ends at the next hyphen-minus; and
the base64 body is the region's base64 and pad characters. `meaningOf`
computes both, so every parser reads one label and one body from a text,
and by `Base64Decodes.unique` one octet string. -/

/-- Hyphen-minus. -/
def dash : UInt8 := 0x2D

/-- A base64 character or the pad character. -/
def keep (c : UInt8) : Bool := decide (Base64Char c) || c == base64Pad

/-- The bytes before the first two hyphen-minuses in a row. -/
def beforeDD : Bytes → Bytes
  | a :: b :: r => if a = dash ∧ b = dash then [] else a :: beforeDD (b :: r)
  | [a] => [a]
  | [] => []

/-- The label and the base64 body a text carries. -/
def meaningOf (text : Bytes) : Bytes × Bytes :=
  let t := (text.dropWhile (· != dash)).drop 11
  let label := beforeDD t
  (label, ((t.drop label.length).drop 5).takeWhile (· != dash) |>.filter keep)

theorem char_keep {c : UInt8} (h : Base64Char c) : keep c = true := by
  simp [keep, h]

theorem char_ne_dash {c : UInt8} (h : Base64Char c) : c ≠ dash := by
  intro e
  subst e
  simp [dash, Base64Char] at h

theorem pad_keep : keep base64Pad = true := by decide

theorem pad_ne_dash : base64Pad ≠ dash := by decide

theorem w_blank {c : UInt8} (h : W c) : keep c = false ∧ c ≠ dash := by
  rcases h with (h | h) | h | h | h | h <;> subst h <;> decide

theorem wsp_w {c : UInt8} (h : Wsp c) : W c := Or.inl h

theorem eolWsp_w {c : UInt8} (h : EolWsp c) : W c := by
  rcases h with h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))

theorem eol_w {e : Bytes} (h : Eol e) : ∀ c ∈ e, W c := by
  intro c hc
  rcases h with rfl | rfl | rfl <;> simp at hc <;> rcases hc with rfl | rfl <;>
    first | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr (Or.inl rfl))

/-- What a region of the text may hold: whitespace, which the body leaves
out, or base64 and pad characters, which it keeps; never a hyphen-minus. -/
def Region (x body : Bytes) : Prop := (∀ c ∈ x, c ≠ dash) ∧ x.filter keep = body

theorem Region.append {x y bx by' : Bytes} (hx : Region x bx) (hy : Region y by') :
    Region (x ++ y) (bx ++ by') :=
  ⟨fun c hc => (List.mem_append.mp hc).elim (hx.1 c) (hy.1 c), by rw [List.filter_append, hx.2, hy.2]⟩

theorem Region.blank {x : Bytes} (h : ∀ c ∈ x, W c) : Region x [] :=
  ⟨fun c hc => (w_blank (h c hc)).2, List.filter_eq_nil_iff.mpr fun c hc => by simp [(w_blank (h c hc)).1]⟩

theorem Region.kept {x : Bytes} (h : ∀ c ∈ x, Base64Char c ∨ c = base64Pad) : Region x x := by
  refine ⟨fun c hc => ?_, List.filter_eq_self.mpr fun c hc => ?_⟩
  · rcases h c hc with h | h
    · exact char_ne_dash h
    · exact h ▸ pad_ne_dash
  · rcases h c hc with h | h
    · exact char_keep h
    · exact h ▸ pad_keep

theorem Region.chars {x : Bytes} (h : ∀ c ∈ x, Base64Char c) : Region x x :=
  Region.kept fun c hc => Or.inl (h c hc)

theorem Region.pads {x : Bytes} (h : ∀ c ∈ x, c = base64Pad) : Region x x :=
  Region.kept fun c hc => Or.inr (h c hc)

theorem Region.nil : Region [] [] := ⟨by simp, rfl⟩

/-! ### The body of each grammar's base64 text is its region's characters -/

theorem base64Line_region {line chars : Bytes} (h : Base64Line line chars) : Region line chars := by
  obtain ⟨blanks, eol, rfl, -, hc, hb, he⟩ := h
  have := ((Region.chars hc).append (Region.blank fun c hc => wsp_w (hb c hc))).append
    (Region.blank (eol_w he))
  simpa using this

theorem base64Finl_region {line chars : Bytes} (h : Base64Finl line chars) : Region line chars := by
  obtain ⟨cs, blanks, eol, hcs, hb, he, h⟩ := h
  have rb := Region.blank fun c hc => wsp_w (hb c hc)
  have re := Region.blank (eol_w he)
  rcases h with ⟨blanks1, eol1, hb1, he1, rfl, rfl⟩ | ⟨pads, -, hp, rfl, rfl⟩
  · have := (((((((Region.chars hcs).append (Region.pads (x := [base64Pad]) (by simp))).append
      (Region.blank fun c hc => wsp_w (hb1 c hc))).append (Region.blank (eol_w he1))).append
      (Region.pads (x := [base64Pad]) (by simp))).append rb).append re)
    simpa using this
  · have := (((Region.chars hcs).append (Region.pads hp)).append rb).append re
    simpa using this

theorem flatten_region : ∀ (ls : List (Bytes × Bytes)), (∀ l ∈ ls, Region l.1 l.2) →
    Region (ls.map Prod.fst).flatten (ls.map Prod.snd).flatten
  | [], _ => Region.nil
  | l :: ls, h => by
    simp only [List.map_cons, List.flatten_cons]
    exact (h l (by simp)).append (flatten_region ls fun l' hl' => h l' (by simp [hl']))

theorem base64Text_region {text body : Bytes} (h : Base64Text text body) : Region text body := by
  obtain ⟨lines, finl, finlChars, hl, hf, rfl, rfl⟩ := h
  exact (flatten_region lines fun l hl' => base64Line_region (hl l hl')).append (base64Finl_region hf)

theorem laxBase64Text_region {text body : Bytes} (h : LaxBase64Text text body) : Region text body := by
  obtain ⟨main, tail, pads, rfl, hm, rfl, ht⟩ := h
  have rm : Region main (main.filter fun c => decide (Base64Char c)) := by
    refine ⟨fun c hc => ?_, ?_⟩
    · rcases hm c hc with h | h
      · exact (w_blank h).2
      · exact char_ne_dash h
    · apply List.filter_congr
      intro c hc
      rcases hm c hc with h | h
      · rw [(w_blank h).1]
        have : ¬ Base64Char c := by
          intro hb
          have := char_keep hb
          rw [(w_blank h).1] at this
          cases this
        simp [this]
      · simp [char_keep h, h]
  apply rm.append
  rcases ht with ⟨rfl, rfl⟩ | ⟨w1, hw1, rfl, rfl⟩ | ⟨w1, w2, hw1, hw2, rfl, rfl⟩
  · exact Region.nil
  · have := (Region.pads (x := [base64Pad]) (by simp)).append (Region.blank hw1)
    simpa using this
  · have := (((Region.pads (x := [base64Pad]) (by simp)).append (Region.blank hw1)).append
      (Region.pads (x := [base64Pad]) (by simp))).append (Region.blank hw2)
    simpa using this

theorem zip_flatten_region : ∀ (full eols : List Bytes), eols.length = full.length →
    (∀ e ∈ eols, Eol e) → (∀ l ∈ full, ∀ c ∈ l, Base64Char c) →
    Region ((full.zip eols).map fun p => p.1 ++ p.2).flatten full.flatten
  | [], [], _, _, _ => Region.nil
  | l :: ls, e :: es, hlen, he, hl => by
    simp only [List.zip_cons_cons, List.map_cons, List.flatten_cons]
    have := ((Region.chars (hl l (by simp))).append (Region.blank (eol_w (he e (by simp))))).append
      (zip_flatten_region ls es (by simpa using hlen) (fun e' he' => he e' (by simp [he']))
        (fun l' hl' => hl l' (by simp [hl'])))
    simpa [List.append_assoc] using this
  | [], _ :: _, hlen, _, _ => by simp at hlen
  | _ :: _, [], hlen, _, _ => by simp at hlen

theorem strictBase64Text_region {text body : Bytes} (h : StrictBase64Text text body) :
    Region text body := by
  obtain ⟨full, last, eols, lastEol, hlen, he, hle, hfull, -, -, -, htake, hdrop, rfl, rfl⟩ := h
  have hlast : ∀ c ∈ last, Base64Char c ∨ c = base64Pad := by
    intro c hc
    rw [← List.take_append_drop (last.length - 2) last, List.mem_append] at hc
    rcases hc with hc | hc
    · exact Or.inl (htake c hc)
    · rcases hdrop with h | ⟨x, hx, h⟩ | h
      · exact Or.inl (h c hc)
      · rw [h] at hc
        simp at hc
        rcases hc with rfl | rfl
        · exact Or.inl hx
        · exact Or.inr rfl
      · rw [h] at hc
        simp at hc
        exact Or.inr hc
  have := ((zip_flatten_region full eols hlen he fun l hl => (hfull l hl).2).append
    (Region.kept hlast)).append (Region.blank (eol_w hle))
  simpa using this

/-! ### The label ends at the first "--" -/

theorem labelChar_ne_dash {c : UInt8} (h : LabelChar c) : c ≠ dash := by
  intro e
  subst e
  revert h
  decide

/-- After a label character and the rest of a label, "--" starts right
after the label. -/
theorem beforeDD_label : ∀ (c : UInt8) (rest r : Bytes), LabelChar c → labelTail rest = true →
    beforeDD (c :: rest ++ dash :: dash :: r) = c :: rest
  | c, [], r, hc, _ => by
    simp [beforeDD, labelChar_ne_dash hc]
  | c, [d], r, hc, ht => by
    have hd : LabelChar d := by simpa [labelTail] using ht
    have := beforeDD_label d [] r hd rfl
    simp only [List.cons_append, List.nil_append] at this ⊢
    rw [beforeDD, ite_eq_right (fun h => labelChar_ne_dash hc h.1), this]
  | c, d :: e :: rest, r, hc, ht => by
    simp only [labelTail, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at ht
    simp only [List.cons_append]
    rw [beforeDD, ite_eq_right (fun h => labelChar_ne_dash hc h.1)]
    congr 1
    rcases ht with ⟨hd, ht⟩ | ⟨⟨hd, he⟩, ht⟩
    · exact beforeDD_label d (e :: rest) r hd ht
    · have ih := beforeDD_label e rest r he ht
      simp only [List.cons_append] at ih
      rw [beforeDD, ite_eq_right (fun h => labelChar_ne_dash he h.2), ih]

theorem beforeDD_of_label {l : Bytes} (hl : Label l) (r : Bytes) :
    beforeDD (l ++ dash :: dash :: r) = l := by
  cases l with
  | nil => simp [beforeDD]
  | cons c rest => exact beforeDD_label c rest r hl.1 hl.2

/-- The bytes of "-----BEGIN ", "-----" and "-----END ". -/
theorem ascii_begin : ascii "-----BEGIN " = [dash, dash, dash, dash, dash, 66, 69, 71, 73, 78, 32] := by
  decide +kernel

theorem ascii_dashes : ascii "-----" = [dash, dash, dash, dash, dash] := by decide +kernel

theorem ascii_end : ascii "-----END " = [dash, dash, dash, dash, dash, 69, 78, 68, 32] := by
  decide +kernel

/-- The general form of a textual encoding: no hyphen-minus before the BEGIN
line, the label, and a region before the END line. -/
theorem meaningOf_form {w x body label rest : Bytes} (hw : ∀ c ∈ w, c ≠ dash) (hl : Label label)
    (hx : Region x body) :
    meaningOf (w ++ ascii "-----BEGIN " ++ label ++ ascii "-----" ++ x ++ ascii "-----END " ++ rest) =
      (label, body) := by
  have hdrop : ∀ (w : Bytes), (∀ c ∈ w, c ≠ dash) → ∀ r : Bytes,
      (w ++ dash :: r).dropWhile (· != dash) = dash :: r := by
    intro w hw r
    induction w with
    | nil => simp
    | cons a w ih =>
      simp only [List.cons_append, List.dropWhile_cons]
      have : (a != dash) = true := by simpa using hw a (by simp)
      rw [ite_eq_left this, ih fun c hc => hw c (by simp [hc])]
  have htake : ∀ (x : Bytes), (∀ c ∈ x, c ≠ dash) → ∀ r : Bytes,
      (x ++ dash :: r).takeWhile (· != dash) = x := by
    intro x hx r
    induction x with
    | nil => simp
    | cons a x ih =>
      simp only [List.cons_append, List.takeWhile_cons]
      have : (a != dash) = true := by simpa using hx a (by simp)
      rw [ite_eq_left this, ih fun c hc => hx c (by simp [hc])]
  unfold meaningOf
  rw [ascii_begin, ascii_dashes, ascii_end]
  simp only [List.append_assoc, List.cons_append, List.nil_append]
  rw [hdrop w hw]
  simp only [List.drop_succ_cons, List.drop_zero]
  rw [beforeDD_of_label hl, List.drop_left]
  simp only [List.drop_succ_cons, List.drop_zero]
  rw [htake x hx.1, hx.2]

/-- Every grammar's text has the general form, with its body as the region's
characters. -/
theorem parses_form {p : ParserChoices} {text label data : Bytes} (h : Parses p text label data) :
    ∃ w x body rest, (∀ c ∈ w, c ≠ dash) ∧ Label label ∧ Region x body ∧
      text = w ++ ascii "-----BEGIN " ++ label ++ ascii "-----" ++ x ++ ascii "-----END " ++ rest ∧
      Base64Decodes p.checkPadBits body data := by
  obtain ⟨endLabel, body, hg, -, hd⟩ := h
  revert hg
  cases p.grammar <;> intro hg
  · obtain ⟨hl, -, blanks1, eol1, space, b64, blanks2, eol2, rfl, hb1, he1, hs, hb, -, -⟩ := hg
    have := (((Region.blank fun c hc => wsp_w (hb1 c hc)).append (Region.blank (eol_w he1))).append
      (Region.blank fun c hc => eolWsp_w (hs c hc))).append (base64Text_region hb)
    refine ⟨[], blanks1 ++ eol1 ++ space ++ b64, body, endLabel ++ ascii "-----" ++ blanks2 ++ eol2,
      by simp, hl, by simpa using this, ?_, hd⟩
    simp [preeb, posteb, List.append_assoc]
  · obtain ⟨hl, -, w1, b64, w2, rfl, hw1, hb, -⟩ := hg
    refine ⟨w1, b64, body, endLabel ++ ascii "-----" ++ w2, fun c hc => (w_blank (hw1 c hc)).2, hl,
      laxBase64Text_region hb, ?_, hd⟩
    simp [preeb, posteb, List.append_assoc]
  · obtain ⟨hl, -, eol1, b64, eol2, rfl, he1, hb, -⟩ := hg
    have := (Region.blank (eol_w he1)).append (strictBase64Text_region hb)
    refine ⟨[], eol1 ++ b64, body, endLabel ++ ascii "-----" ++ eol2, by simp, hl,
      by simpa using this, ?_, hd⟩
    simp [preeb, posteb, List.append_assoc]

/-- RFC 7468 2, 3, RFC 4648 4: a text has one meaning. Any two parsers RFC
7468 allows, whatever grammar each uses, whether each checks the END label
and the pad bits, read the same label and the same data from it. -/
theorem Parses.unique {p p' : ParserChoices} {text label label' data data' : Bytes}
    (h : Parses p text label data) (h' : Parses p' text label' data') : label = label' ∧ data = data' := by
  obtain ⟨w, x, body, rest, hw, hl, hx, rfl, hd⟩ := parses_form h
  obtain ⟨w', x', body', rest', hw', hl', hx', e, hd'⟩ := parses_form h'
  have m := meaningOf_form (rest := rest) hw hl hx
  rw [e, meaningOf_form hw' hl' hx'] at m
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj m
  exact ⟨rfl, Base64Decodes.unique hd hd'⟩

end Properties
end X509Spec.Pem

end
