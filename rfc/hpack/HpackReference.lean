module

public import HpackDecodeSpec

@[expose] public section

set_option autoImplicit false

/-! # A field block decoder that decides `Decodes`

`Hpack.Reference.decodeAny L c bs` reads the representations of `bs` front
to back (RFC 7541 sections 5.1, 5.2 and 6), with the integer limits `L`, then
runs them against the context `c` (section 3.2). `decodeAny_iff` shows it
returns `some (hs, c')` exactly when `Decodes L false c bs hs c'`.
`Hpack.Reference.decode` also checks the encoder's section 4.2 rules (size
updates only before the first field representation, and the update a
lowered maximum calls for); `decode_iff` shows it returns `some (hs, c')`
exactly when `Decodes L true c bs hs c'`. Since the reading is a function, a
block has at most one parse (`decodes_unique`), and both relations are
decidable. -/

namespace Hpack.Reference

open Fictionet.Spec.Huffman (huffmanDecode huffmanDecode_iff)

/-- The prefix-int limits of one use of an integer. -/
def bound (L : Limits) (u : IntUse) : PrefixInt.Limits := ⟨L.maxValue u, L.maxOctets u⟩

/-- §5.1: the integer with an `n`-bit prefix at the front of `bs`, within the
limits of use `u`, and the octets after it; `none` when `bs` does not start
with such an integer. -/
def readInt (L : Limits) (u : IntUse) (n : Nat) : Bytes → Option (Nat × Bytes)
  | [] => none
  | b :: rest =>
    if b.toNat % 2 ^ n < 2 ^ n - 1 then
      if b.toNat % 2 ^ n ≤ L.maxValue u ∧ 1 ≤ L.maxOctets u then some (b.toNat % 2 ^ n, rest)
      else none
    else
      match PrefixInt.readCont (bound L u) (2 ^ n - 1) 0 1 rest with
      | .value v r => some (v, r)
      | _ => none

/-- §5.2: the string literal at the front of `bs`, decoded, and the octets
after it. -/
def readStr (L : Limits) : Bytes → Option (Bytes × Bytes)
  | [] => none
  | b :: tl =>
    match readInt L .stringLength 7 (b :: tl) with
    | none => none
    | some (len, rest) =>
      if len ≤ rest.length then
        if 128 ≤ b.toNat then (huffmanDecode (rest.take len)).map fun s => (s, rest.drop len)
        else some (rest.take len, rest.drop len)
      else none

/-- §6.2: a literal of kind `k` at the front of `bs`. -/
def readLiteral (L : Limits) (k : LitKind) (bs : Bytes) : Option (Rep × Bytes) :=
  match readInt L .nameIndex k.prefixBits bs with
  | none => none
  | some (i, rest) =>
    if i = 0 then
      match readStr L rest with
      | none => none
      | some (nm, after) =>
        match readStr L after with
        | none => none
        | some (v, last) => some (.literal k (.literal nm) v, last)
    else
      match readStr L rest with
      | none => none
      | some (v, last) => some (.literal k (.index i) v, last)

/-- §6: the representation at the front of `bs`. A size update after a field
representation (`started`) is refused (§4.2, the strict reading). -/
def readRep (L : Limits) (started : Bool) : Bytes → Option (Rep × Bytes)
  | [] => none
  | b :: tl =>
    if 128 ≤ b.toNat then
      match readInt L .fieldIndex 7 (b :: tl) with
      | none => none
      | some (i, rest) => if i = 0 then none else some (.indexed i, rest)
    else if 64 ≤ b.toNat then readLiteral L .incremental (b :: tl)
    else if 32 ≤ b.toNat then
      if started then none
      else
        match readInt L .maxSize 5 (b :: tl) with
        | none => none
        | some (m, rest) => some (.sizeUpdate m, rest)
    else if 16 ≤ b.toNat then readLiteral L .neverIndexed (b :: tl)
    else readLiteral L .withoutIndexing (b :: tl)

/-- §3.1: the representations of a block, read front to back (at most `fuel`
of them). -/
def readBlock (L : Limits) : Nat → Bool → Bytes → Option (List Rep)
  | _, _, [] => some []
  | 0, _, _ :: _ => none
  | f + 1, started, b :: bs =>
    match readRep L started (b :: bs) with
    | none => none
    | some (r, rest) => (readBlock L f (started || !r.isSizeUpdate) rest).map (r :: ·)

/-- §4.2 and RFC 9113 §4.3.1, as a test. -/
def pendingOk (c : Ctx) (rs : List Rep) : Bool :=
  match c.pendingMin with
  | none => true
  | some m =>
    match rs with
    | .sizeUpdate v :: _ => decide (v ≤ m)
    | _ => false

/-- The strict decoder: read the block, check the pending reduction, run the
representations, and end the block. -/
def decode (L : Limits) (c : Ctx) (bs : Bytes) : Option (List Decoded × Ctx) :=
  match readBlock L bs.length false bs with
  | none => none
  | some rs =>
    if pendingOk c rs then (run c rs).map fun p => (p.1, p.2.endBlock) else none

/-! ## Integers -/

theorem pow_pos' (n : Nat) : 0 < 2 ^ n := Nat.two_pow_pos n

theorem readInt_cons (L : Limits) (u : IntUse) (n : Nat) (b : UInt8) (tl : Bytes) :
    readInt L u n (b :: tl) =
      if b.toNat % 2 ^ n < 2 ^ n - 1 then
        if b.toNat % 2 ^ n ≤ L.maxValue u ∧ 1 ≤ L.maxOctets u then some (b.toNat % 2 ^ n, tl)
        else none
      else
        match PrefixInt.readCont (bound L u) (2 ^ n - 1) 0 1 tl with
        | .value v r => some (v, r)
        | _ => none := rfl

theorem readInt_sound (L : Limits) (u : IntUse) (N : PrefixInt.PrefixSize) :
    ∀ (bs rest : Bytes) (v : Nat), readInt L u N.n bs = some (v, rest) →
      ∃ a, bs = a ++ rest ∧ PrefixInt.Represents N a v ∧ v ≤ L.maxValue u ∧
        a.length ≤ L.maxOctets u
  | [], _, _, h => by simp [readInt] at h
  | b :: tl, rest, v, h => by
    rw [readInt_cons] at h
    by_cases small : b.toNat % 2 ^ N.n < 2 ^ N.n - 1
    · rw [ite_eq_left small] at h
      by_cases fits : b.toNat % 2 ^ N.n ≤ L.maxValue u ∧ 1 ≤ L.maxOctets u
      · rw [ite_eq_left fits] at h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        refine ⟨[b], rfl, ?_, fits.1, by simpa using fits.2⟩
        exact PrefixInt.Represents.inPrefix b small
      · rw [ite_eq_right fits] at h
        cases h
    · rw [ite_eq_right small] at h
      cases read : PrefixInt.readCont (bound L u) (2 ^ N.n - 1) 0 1 tl with
      | needMore => rw [read] at h; cases h
      | decodingError => rw [read] at h; cases h
      | value w r =>
        rw [read] at h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨cs, rfl, hc, hv, ho, hm⟩ := PrefixInt.readCont_value (bound L u) _ _ _ _ _ _ read
        have full : PrefixInt.prefixBits N b = N.maxPrefix := by
          have lt := Nat.mod_lt b.toNat (pow_pos' N.n)
          unfold PrefixInt.prefixBits PrefixInt.PrefixSize.maxPrefix
          omega
        refine ⟨b :: cs, rfl, ?_, ?_, ?_⟩
        · have rep := PrefixInt.Represents.extended b cs full hc
          simpa [hv, PrefixInt.PrefixSize.maxPrefix] using rep
        · exact hm
        · simp only [List.length_cons]; simp only [bound] at ho; omega

theorem readInt_complete (L : Limits) (u : IntUse) (N : PrefixInt.PrefixSize) {a : Bytes} {v : Nat}
    (rep : PrefixInt.Represents N a v) (hv : v ≤ L.maxValue u) (ho : a.length ≤ L.maxOctets u)
    (rest : Bytes) : readInt L u N.n (a ++ rest) = some (v, rest) := by
  cases rep with
  | inPrefix b small =>
    rw [List.singleton_append, readInt_cons]
    have small' : b.toNat % 2 ^ N.n < 2 ^ N.n - 1 := small
    rw [ite_eq_left small', ite_eq_left ⟨hv, by simpa using ho⟩]
    rfl
  | extended b cs full hc =>
    rw [List.cons_append, readInt_cons]
    have large : ¬ b.toNat % 2 ^ N.n < 2 ^ N.n - 1 := by
      have : b.toNat % 2 ^ N.n = 2 ^ N.n - 1 := full
      omega
    rw [ite_eq_right large]
    have read := PrefixInt.readCont_complete (bound L u) (2 ^ N.n - 1) 0 1 cs rest hc
      (by simp only [List.length_cons] at ho; simp only [bound]; omega)
      (by simp only [bound, Nat.pow_zero, Nat.mul_one]; exact hv)
    simp only [Nat.pow_zero, Nat.mul_one] at read
    rw [read]
    rfl

/-- `IntWire` is a representation whose first octet carries `hi`. -/
theorem intWire_iff (N : PrefixInt.PrefixSize) (hi v : Nat) (a : Bytes) :
    IntWire N.n hi v a ↔
      PrefixInt.Represents N a v ∧ ∃ b rest, a = b :: rest ∧ b.toNat / 2 ^ N.n = hi := by
  unfold IntWire
  rw [PrefixInt.encoderMayAt_iff]
  rfl

theorem readInt_wire (L : Limits) (u : IntUse) (N : PrefixInt.PrefixSize) (b : UInt8)
    (tl rest : Bytes) (v : Nat) (h : readInt L u N.n (b :: tl) = some (v, rest)) :
    ∃ a, b :: tl = a ++ rest ∧ IntIn L.policy u N.n (b.toNat / 2 ^ N.n) v a := by
  obtain ⟨a, split, rep, hv, ho⟩ := readInt_sound L u N _ _ _ h
  refine ⟨a, split, (intWire_iff N _ v a).mpr ⟨rep, ?_⟩, hv, ho⟩
  cases a with
  | nil => cases rep
  | cons c cs =>
    simp only [List.cons_append, List.cons.injEq] at split
    exact ⟨c, cs, rfl, by rw [split.1]⟩

theorem intIn_read (L : Limits) (u : IntUse) (N : PrefixInt.PrefixSize) {hi v : Nat} {a : Bytes}
    (h : IntIn L.policy u N.n hi v a) (rest : Bytes) :
    readInt L u N.n (a ++ rest) = some (v, rest) :=
  readInt_complete L u N ((intWire_iff N hi v a).mp h.1).1 h.2.1 h.2.2 rest

/-- The first octet of an integer representation carries `hi` above the
prefix. -/
theorem intWire_head {n hi v : Nat} {a : Bytes} (h : IntWire n hi v a) :
    ∃ b rest, a = b :: rest ∧ b.toNat / 2 ^ n = hi := by
  obtain ⟨_, _, b, rest, he, hf⟩ := h
  exact ⟨b, rest, he, hf⟩

/-- `readInt` reads at least one octet. -/
theorem readInt_consumes (L : Limits) (u : IntUse) (N : PrefixInt.PrefixSize) {bs rest : Bytes}
    {v : Nat} (h : readInt L u N.n bs = some (v, rest)) : rest.length < bs.length := by
  obtain ⟨a, rfl, rep, _, _⟩ := readInt_sound L u N _ _ _ h
  cases rep <;> simp <;> omega

/-- What the prefix-int decoder rule makes a reader report, in terms of
`readInt`: an outcome the rule allows is the value and length of the
integer `readInt` reads, and is no value when `readInt` reads none. -/
theorem readInt_eq_outcome (L : Limits) (u : IntUse) (N : PrefixInt.PrefixSize) (input : Bytes)
    (o : PrefixInt.Outcome) (h : PrefixInt.DecoderMust N (bound L u) input o) :
    readInt L u N.n input =
      match o with
      | .value v k => some (v, input.drop k)
      | _ => none := by
  cases read : readInt L u N.n input with
  | some p =>
    obtain ⟨v, rest⟩ := p
    obtain ⟨a, split, rep, hv, ho⟩ := readInt_sound L u N _ _ _ read
    have ho' := (h.1 a v rest split rep).1 ⟨hv, ho⟩
    subst ho'
    simp [split]
  | none =>
    have not_value : ∀ v k, o ≠ .value v k := by
      intro v k ho
      by_cases has : PrefixInt.HasRep N input
      · obtain ⟨a, w, rest, split, rep⟩ := has
        by_cases within : PrefixInt.Within (bound L u) a w
        · have := readInt_complete L u N rep within.1 within.2 rest
          rw [← split, read] at this
          cases this
        · rw [(h.1 a w rest split rep).2 within] at ho
          cases ho
      · by_cases ext : ∃ e w, PrefixInt.Represents N (input ++ e) w ∧
            PrefixInt.Within (bound L u) (input ++ e) w
        · rw [(h.2 has).1 ext] at ho
          cases ho
        · have all : ∀ e w, PrefixInt.Represents N (input ++ e) w →
              ¬ PrefixInt.Within (bound L u) (input ++ e) w :=
            fun e w r wi => ext ⟨e, w, r, wi⟩
          rw [(h.2 has).2 all] at ho
          cases ho
    cases o with
    | value v k => exact absurd rfl (not_value v k)
    | needMore => rfl
    | decodingError => rfl

/-! ## Strings -/

def N7 : PrefixInt.PrefixSize := ⟨7, by decide, by decide⟩

theorem readStr_cons (L : Limits) (b : UInt8) (tl : Bytes) :
    readStr L (b :: tl) =
      match readInt L .stringLength 7 (b :: tl) with
      | none => none
      | some (len, rest) =>
        if len ≤ rest.length then
          if 128 ≤ b.toNat then (huffmanDecode (rest.take len)).map fun s => (s, rest.drop len)
          else some (rest.take len, rest.drop len)
        else none := rfl

theorem readStr_sound (L : Limits) (bs s rest : Bytes) (h : readStr L bs = some (s, rest)) :
    ∃ a, bs = a ++ rest ∧ StrWire L.policy s a := by
  cases bs with
  | nil => simp [readStr] at h
  | cons b tl =>
    rw [readStr_cons] at h
    cases read : readInt L .stringLength 7 (b :: tl) with
    | none => rw [read] at h; cases h
    | some p =>
      obtain ⟨len, after⟩ := p
      rw [read] at h
      simp only at h
      obtain ⟨hdr, split, wire⟩ := readInt_wire L .stringLength N7 b tl after len read
      by_cases room : len ≤ after.length
      · rw [ite_eq_left room] at h
        have data_len : (after.take len).length = len := by simp [room]
        have parts : after = after.take len ++ after.drop len := (List.take_append_drop _ _).symm
        have whole : b :: tl = hdr ++ after.take len ++ after.drop len := by
          rw [split, List.append_assoc, ← parts]
        have lt := b.toNat_lt
        by_cases coded : 128 ≤ b.toNat
        · rw [ite_eq_left coded] at h
          have flag : b.toNat / 2 ^ N7.n = 1 := by show b.toNat / 2 ^ 7 = 1; omega
          rw [flag] at wire
          cases decoded : huffmanDecode (after.take len) with
          | none => rw [decoded] at h; cases h
          | some t =>
            rw [decoded] at h
            simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            exact ⟨hdr ++ after.take len, whole, true, len, hdr, after.take len, rfl, wire,
              data_len, (huffmanDecode_iff _ _).mp decoded⟩
        · rw [ite_eq_right coded] at h
          have flag : b.toNat / 2 ^ N7.n = 0 := by show b.toNat / 2 ^ 7 = 0; omega
          rw [flag] at wire
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          exact ⟨hdr ++ after.take len, whole, false, len, hdr, after.take len, rfl, wire,
            data_len, rfl⟩
      · rw [ite_eq_right room] at h
        cases h

theorem readStr_complete (L : Limits) {s a : Bytes} (h : StrWire L.policy s a) (rest : Bytes) :
    readStr L (a ++ rest) = some (s, rest) := by
  obtain ⟨coded, len, hdr, data, rfl, wire, data_len, value⟩ := h
  obtain ⟨b, tl, rfl, flag⟩ := intWire_head wire.1
  have read : readInt L .stringLength 7 (b :: (tl ++ (data ++ rest))) = some (len, data ++ rest) :=
    intIn_read L .stringLength N7 wire (data ++ rest)
  rw [List.append_assoc, List.cons_append, readStr_cons, read]
  simp only
  have room : len ≤ (data ++ rest).length := by simp [data_len]
  rw [ite_eq_left room]
  have take : (data ++ rest).take len = data := by
    rw [← data_len]; simp
  have drop : (data ++ rest).drop len = rest := by
    rw [← data_len]; simp
  rw [take, drop]
  have lt := b.toNat_lt
  cases coded with
  | true =>
    have big : 128 ≤ b.toNat := by
      have : b.toNat / 2 ^ 7 = 1 := flag
      omega
    rw [ite_eq_left big, (huffmanDecode_iff data s).mpr value]
    rfl
  | false =>
    have small : ¬ 128 ≤ b.toNat := by
      have : b.toNat / 2 ^ 7 = 0 := flag
      omega
    rw [ite_eq_right small]
    have value' : data = s := value
    rw [value']

/-! ## Representations -/

/-- The prefix size of a literal form's name index. -/
def litSize : LitKind → PrefixInt.PrefixSize
  | .incremental => ⟨6, by decide, by decide⟩
  | .withoutIndexing => ⟨4, by decide, by decide⟩
  | .neverIndexed => ⟨4, by decide, by decide⟩

theorem litSize_n (k : LitKind) : (litSize k).n = k.prefixBits := by cases k <;> rfl

def N5 : PrefixInt.PrefixSize := ⟨5, by decide, by decide⟩

/-- No integer representation is empty. -/
theorem intWire_ne_nil {n hi v : Nat} {a : Bytes} (h : IntWire n hi v a) : a ≠ [] := by
  obtain ⟨b, rest, rfl, _⟩ := intWire_head h
  simp

theorem readLiteral_eq (L : Limits) (k : LitKind) (bs : Bytes) :
    readLiteral L k bs =
      match readInt L .nameIndex k.prefixBits bs with
      | none => none
      | some (i, rest) =>
        if i = 0 then
          match readStr L rest with
          | none => none
          | some (nm, after) =>
            match readStr L after with
            | none => none
            | some (v, last) => some (.literal k (.literal nm) v, last)
        else
          match readStr L rest with
          | none => none
          | some (v, last) => some (.literal k (.index i) v, last) := rfl

/-- A literal read is a literal of its kind. -/
theorem readLiteral_kind (L : Limits) (k : LitKind) (bs r : Bytes) (rep : Rep)
    (h : readLiteral L k bs = some (rep, r)) : rep.isSizeUpdate = false := by
  rw [readLiteral_eq] at h
  cases read : readInt L .nameIndex k.prefixBits bs with
  | none => rw [read] at h; cases h
  | some p =>
    obtain ⟨i, rest⟩ := p
    rw [read] at h
    simp only at h
    by_cases zero : i = 0
    · rw [ite_eq_left zero] at h
      cases named : readStr L rest with
      | none => rw [named] at h; cases h
      | some q =>
        obtain ⟨nm, after⟩ := q
        rw [named] at h
        simp only at h
        cases valued : readStr L after with
        | none => rw [valued] at h; cases h
        | some q' =>
          rw [valued] at h
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          rw [← h.1]
          rfl
    · rw [ite_eq_right zero] at h
      cases valued : readStr L rest with
      | none => rw [valued] at h; cases h
      | some q =>
        rw [valued] at h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        rw [← h.1]
        rfl

theorem readLiteral_sound (L : Limits) (k : LitKind) (b : UInt8) (tl r : Bytes) (rep : Rep)
    (flag : b.toNat / 2 ^ k.prefixBits = k.pattern)
    (h : readLiteral L k (b :: tl) = some (rep, r)) :
    ∃ a, b :: tl = a ++ r ∧ RepWire L.policy rep a := by
  rw [readLiteral_eq] at h
  cases read : readInt L .nameIndex k.prefixBits (b :: tl) with
  | none => rw [read] at h; cases h
  | some p =>
    obtain ⟨i, rest⟩ := p
    rw [read] at h
    simp only at h
    rw [← litSize_n] at read
    obtain ⟨hdr, split, wire⟩ := readInt_wire L .nameIndex (litSize k) b tl rest i read
    rw [litSize_n, flag] at wire
    by_cases zero : i = 0
    · rw [ite_eq_left zero] at h
      subst zero
      cases named : readStr L rest with
      | none => rw [named] at h; cases h
      | some q =>
        obtain ⟨nm, after⟩ := q
        rw [named] at h
        simp only at h
        cases valued : readStr L after with
        | none => rw [valued] at h; cases h
        | some q' =>
          obtain ⟨v, last⟩ := q'
          rw [valued] at h
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          obtain ⟨a1, s1, w1⟩ := readStr_sound L _ _ _ named
          obtain ⟨a2, s2, w2⟩ := readStr_sound L _ _ _ valued
          refine ⟨hdr ++ a1 ++ a2, ?_, hdr, a1, a2, rfl, wire, w1, w2⟩
          rw [split, s1, s2]
          simp
    · rw [ite_eq_right zero] at h
      cases valued : readStr L rest with
      | none => rw [valued] at h; cases h
      | some q =>
        obtain ⟨v, last⟩ := q
        rw [valued] at h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨a1, s1, w1⟩ := readStr_sound L _ _ _ valued
        refine ⟨hdr ++ a1, ?_, zero, hdr, a1, rfl, wire, w1⟩
        rw [split, s1]
        simp

theorem readLiteral_complete (L : Limits) (k : LitKind) {name : NameSrc} {v a : Bytes}
    (h : RepWire L.policy (.literal k name v) a)
    (rest : Bytes) : readLiteral L k (a ++ rest) = some (.literal k name v, rest) := by
  cases name with
  | index i =>
    obtain ⟨nonzero, hdr, a1, rfl, wire, w1⟩ := h
    have read := intIn_read L .nameIndex (litSize k) (by rw [litSize_n]; exact wire) (a1 ++ rest)
    rw [litSize_n] at read
    rw [readLiteral_eq, List.append_assoc, read]
    simp only
    rw [ite_eq_right nonzero, readStr_complete L w1 rest]
  | literal nm =>
    obtain ⟨hdr, a1, a2, rfl, wire, w1, w2⟩ := h
    have read := intIn_read L .nameIndex (litSize k)
      (by rw [litSize_n]; exact wire) (a1 ++ (a2 ++ rest))
    rw [litSize_n] at read
    rw [readLiteral_eq, List.append_assoc, List.append_assoc, read]
    simp only
    rw [ite_eq_left trivial, readStr_complete L w1 (a2 ++ rest)]
    simp only
    rw [readStr_complete L w2 rest]

theorem readRep_cons (L : Limits) (started : Bool) (b : UInt8) (tl : Bytes) :
    readRep L started (b :: tl) =
      if 128 ≤ b.toNat then
        match readInt L .fieldIndex 7 (b :: tl) with
        | none => none
        | some (i, rest) => if i = 0 then none else some (.indexed i, rest)
      else if 64 ≤ b.toNat then readLiteral L .incremental (b :: tl)
      else if 32 ≤ b.toNat then
        if started then none
        else
          match readInt L .maxSize 5 (b :: tl) with
          | none => none
          | some (m, rest) => some (.sizeUpdate m, rest)
      else if 16 ≤ b.toNat then readLiteral L .neverIndexed (b :: tl)
      else readLiteral L .withoutIndexing (b :: tl) := rfl

theorem readRep_sound (L : Limits) (started : Bool) (bs r : Bytes) (rep : Rep)
    (h : readRep L started bs = some (rep, r)) :
    ∃ a, bs = a ++ r ∧ RepWire L.policy rep a ∧ (started = true → rep.isSizeUpdate = false) := by
  cases bs with
  | nil => simp [readRep] at h
  | cons b tl =>
    have lt := b.toNat_lt
    rw [readRep_cons] at h
    by_cases c7 : 128 ≤ b.toNat
    · rw [ite_eq_left c7] at h
      cases read : readInt L .fieldIndex 7 (b :: tl) with
      | none => rw [read] at h; cases h
      | some p =>
        obtain ⟨i, rest⟩ := p
        rw [read] at h
        simp only at h
        by_cases zero : i = 0
        · rw [ite_eq_left zero] at h; cases h
        · rw [ite_eq_right zero] at h
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          obtain ⟨a, split, wire⟩ := readInt_wire L .fieldIndex N7 b tl rest i read
          have flag : b.toNat / 2 ^ N7.n = 1 := by show b.toNat / 2 ^ 7 = 1; omega
          rw [flag] at wire
          exact ⟨a, split, ⟨zero, wire⟩, fun _ => rfl⟩
    · rw [ite_eq_right c7] at h
      by_cases c6 : 64 ≤ b.toNat
      · rw [ite_eq_left c6] at h
        obtain ⟨a, split, wire⟩ := readLiteral_sound L .incremental b tl r rep
          (by show b.toNat / 2 ^ 6 = 1; omega) h
        exact ⟨a, split, wire, fun _ => readLiteral_kind L _ _ _ _ h⟩
      · rw [ite_eq_right c6] at h
        by_cases c5 : 32 ≤ b.toNat
        · rw [ite_eq_left c5] at h
          cases started with
          | true => simp at h
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at h
            cases read : readInt L .maxSize 5 (b :: tl) with
            | none => rw [read] at h; cases h
            | some p =>
              obtain ⟨m, rest⟩ := p
              rw [read] at h
              simp only [Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl⟩ := h
              obtain ⟨a, split, wire⟩ := readInt_wire L .maxSize N5 b tl rest m read
              have flag : b.toNat / 2 ^ N5.n = 1 := by show b.toNat / 2 ^ 5 = 1; omega
              rw [flag] at wire
              exact ⟨a, split, wire, fun s => by cases s⟩
        · rw [ite_eq_right c5] at h
          by_cases c4 : 16 ≤ b.toNat
          · rw [ite_eq_left c4] at h
            obtain ⟨a, split, wire⟩ := readLiteral_sound L .neverIndexed b tl r rep
              (by show b.toNat / 2 ^ 4 = 1; omega) h
            exact ⟨a, split, wire, fun _ => readLiteral_kind L _ _ _ _ h⟩
          · rw [ite_eq_right c4] at h
            obtain ⟨a, split, wire⟩ := readLiteral_sound L .withoutIndexing b tl r rep
              (by show b.toNat / 2 ^ 4 = 0; omega) h
            exact ⟨a, split, wire, fun _ => readLiteral_kind L _ _ _ _ h⟩

/-- The first octet of a literal of kind `k`. -/
theorem literal_head (L : Limits) (k : LitKind) {name : NameSrc} {v a : Bytes}
    (h : RepWire L.policy (.literal k name v) a) :
    ∃ b rest, a = b :: rest ∧ b.toNat / 2 ^ k.prefixBits = k.pattern := by
  cases name with
  | index i =>
    obtain ⟨_, hdr, a1, rfl, wire, _⟩ := h
    obtain ⟨b, tl, rfl, flag⟩ := intWire_head wire.1
    exact ⟨b, tl ++ a1, rfl, flag⟩
  | literal nm =>
    obtain ⟨hdr, a1, a2, rfl, wire, _, _⟩ := h
    obtain ⟨b, tl, rfl, flag⟩ := intWire_head wire.1
    exact ⟨b, tl ++ a1 ++ a2, by simp, flag⟩

theorem readRep_complete (L : Limits) (started : Bool) {rep : Rep} {a : Bytes}
    (h : RepWire L.policy rep a) (placed : started = true → rep.isSizeUpdate = false)
    (rest : Bytes) :
    readRep L started (a ++ rest) = some (rep, rest) := by
  cases rep with
  | indexed i =>
    obtain ⟨nonzero, wire⟩ := h
    obtain ⟨b, tl, rfl, flag⟩ := intWire_head wire.1
    have big : 128 ≤ b.toNat := by have : b.toNat / 2 ^ 7 = 1 := flag; omega
    have read := intIn_read L .fieldIndex N7 wire rest
    rw [List.cons_append] at read ⊢
    rw [readRep_cons, ite_eq_left big]
    show (match readInt L .fieldIndex N7.n (b :: (tl ++ rest)) with
      | none => none
      | some (i, rest) => if i = 0 then none else some (Rep.indexed i, rest)) = _
    rw [read]
    simp only
    rw [ite_eq_right nonzero]
  | sizeUpdate m =>
    obtain ⟨b, tl, rfl, flag⟩ := intWire_head h.1
    have fresh : started = false := by
      cases started
      · rfl
      · exact absurd (placed rfl) (by simp [Rep.isSizeUpdate])
    subst fresh
    have flag' : b.toNat / 2 ^ 5 = 1 := flag
    have r7 : ¬ 128 ≤ b.toNat := by omega
    have r6 : ¬ 64 ≤ b.toNat := by omega
    have r5 : 32 ≤ b.toNat := by omega
    have read := intIn_read L .maxSize N5 h rest
    rw [List.cons_append] at read ⊢
    rw [readRep_cons, ite_eq_right r7, ite_eq_right r6, ite_eq_left r5]
    simp only [Bool.false_eq_true, ↓reduceIte]
    show (match readInt L .maxSize N5.n (b :: (tl ++ rest)) with
      | none => none
      | some (m, rest) => some (Rep.sizeUpdate m, rest)) = _
    rw [read]
  | literal k name v =>
    obtain ⟨b, tl, he, flag⟩ := literal_head L k h
    have full := readLiteral_complete L k h rest
    rw [he, List.cons_append] at full ⊢
    have lt := b.toNat_lt
    rw [readRep_cons]
    cases k with
    | incremental =>
      have flag' : b.toNat / 2 ^ 6 = 1 := flag
      rw [ite_eq_right (by omega), ite_eq_left (by omega)]
      exact full
    | neverIndexed =>
      have flag' : b.toNat / 2 ^ 4 = 1 := flag
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_left (by omega)]
      exact full
    | withoutIndexing =>
      have flag' : b.toNat / 2 ^ 4 = 0 := flag
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega)]
      exact full

/-- Every representation has at least one octet. -/
theorem repWire_ne_nil {P : IntPolicy} {rep : Rep} {a : Bytes} (h : RepWire P rep a) : a ≠ [] := by
  cases rep with
  | indexed i => exact intWire_ne_nil h.2.1
  | sizeUpdate m => exact intWire_ne_nil h.1
  | literal k name v =>
    cases name with
    | index i =>
      obtain ⟨_, hdr, a1, rfl, wire, _⟩ := h
      have := intWire_ne_nil wire.1
      simp_all
    | literal nm =>
      obtain ⟨hdr, a1, a2, rfl, wire, _, _⟩ := h
      have := intWire_ne_nil wire.1
      simp_all

/-! ## Blocks -/

/-- §4.2, the strict order, given whether a field representation came
before. -/
def Ordered : Bool → List Rep → Prop
  | _, [] => True
  | started, r :: rs => (started = true → r.isSizeUpdate = false) ∧
      Ordered (started || !r.isSizeUpdate) rs

theorem ordered_true : ∀ rs : List Rep, Ordered true rs ↔ ∀ r ∈ rs, r.isSizeUpdate = false
  | [] => by simp [Ordered]
  | r :: rs => by
    simp only [Ordered, Bool.true_or, forall_const, List.mem_cons, forall_eq_or_imp]
    rw [ordered_true rs]

theorem ordered_false : ∀ rs : List Rep, Ordered false rs ↔ UpdatesFirst rs
  | [] => by
    simp only [Ordered, true_iff]
    exact ⟨[], [], rfl, by simp, by simp⟩
  | r :: rs => by
    simp only [Ordered, Bool.false_eq_true, false_implies, true_and, Bool.false_or]
    cases hr : r.isSizeUpdate with
    | true =>
      simp only [Bool.not_true]
      rw [ordered_false rs]
      constructor
      · rintro ⟨us, fs, rfl, hu, hf⟩
        refine ⟨r :: us, fs, rfl, ?_, hf⟩
        intro x hx
        simp only [List.mem_cons] at hx
        rcases hx with rfl | hx
        · exact hr
        · exact hu x hx
      · rintro ⟨us, fs, he, hu, hf⟩
        cases us with
        | nil =>
          simp only [List.nil_append] at he
          have := hf r (by simp [← he])
          rw [hr] at this
          cases this
        | cons u us =>
          simp only [List.cons_append, List.cons.injEq] at he
          obtain ⟨rfl, rfl⟩ := he
          exact ⟨us, fs, rfl, fun x hx => hu x (by simp [hx]), hf⟩
    | false =>
      simp only [Bool.not_false]
      rw [ordered_true rs]
      constructor
      · intro hall
        refine ⟨[], r :: rs, rfl, by simp, ?_⟩
        intro x hx
        simp only [List.mem_cons] at hx
        rcases hx with rfl | hx
        · exact hr
        · exact hall x hx
      · rintro ⟨us, fs, he, hu, hf⟩ x hx
        cases us with
        | nil =>
          simp only [List.nil_append] at he
          exact hf x (by rw [← he]; simp [hx])
        | cons u us =>
          simp only [List.cons_append, List.cons.injEq] at he
          have := hu u (by simp)
          rw [← he.1, hr] at this
          cases this

theorem readBlock_cons (L : Limits) (f : Nat) (started : Bool) (b : UInt8) (bs : Bytes) :
    readBlock L (f + 1) started (b :: bs) =
      match readRep L started (b :: bs) with
      | none => none
      | some (r, rest) => (readBlock L f (started || !r.isSizeUpdate) rest).map (r :: ·) := rfl

theorem readBlock_sound (L : Limits) :
    ∀ (f : Nat) (started : Bool) (bs : Bytes) (rs : List Rep), readBlock L f started bs = some rs →
      BlockWire L.policy rs bs ∧ Ordered started rs
  | f, started, [], rs, h => by
    have : readBlock L f started [] = some [] := by cases f <;> rfl
    rw [this, Option.some.injEq] at h
    subst h
    exact ⟨rfl, trivial⟩
  | 0, _, _ :: _, _, h => by cases h
  | f + 1, started, b :: bs, rs, h => by
    rw [readBlock_cons] at h
    cases read : readRep L started (b :: bs) with
    | none => rw [read] at h; cases h
    | some p =>
      obtain ⟨r, rest⟩ := p
      rw [read] at h
      simp only at h
      cases tail : readBlock L f (started || !r.isSizeUpdate) rest with
      | none => rw [tail] at h; cases h
      | some rs' =>
        rw [tail] at h
        simp only [Option.map_some, Option.some.injEq] at h
        subst h
        obtain ⟨a, split, wire, placed⟩ := readRep_sound L started _ _ _ read
        obtain ⟨wire', ordered⟩ := readBlock_sound L f _ rest rs' tail
        exact ⟨⟨a, rest, split, wire, wire'⟩, placed, ordered⟩

theorem readBlock_complete (L : Limits) :
    ∀ (rs : List Rep) (bs : Bytes) (started : Bool) (f : Nat), BlockWire L.policy rs bs →
      Ordered started rs → bs.length ≤ f → readBlock L f started bs = some rs
  | [], bs, started, f, h, _, _ => by
    simp only [BlockWire] at h
    subst h
    cases f <;> rfl
  | r :: rs, bs, started, f, h, ordered, room => by
    obtain ⟨a, rest, rfl, wire, wire'⟩ := h
    obtain ⟨placed, ordered'⟩ := ordered
    have ne := repWire_ne_nil wire
    obtain ⟨b, tl, rfl⟩ := List.exists_cons_of_ne_nil ne
    have read := readRep_complete L started wire placed rest
    rw [List.cons_append] at read ⊢
    cases f with
    | zero => simp at room
    | succ f =>
      rw [readBlock_cons, read]
      simp only
      rw [readBlock_complete L rs rest _ f wire' ordered'
        (by simp only [List.cons_append, List.length_cons, List.length_append] at room; omega)]
      rfl

/-! ## The decoder -/

theorem pendingOk_iff (c : Ctx) (rs : List Rep) : pendingOk c rs = true ↔ PendingMet c rs := by
  unfold pendingOk PendingMet
  cases c.pendingMin with
  | none => simp
  | some m =>
    cases rs with
    | nil => simp
    | cons r rest =>
      cases r with
      | sizeUpdate v => simp
      | indexed i => simp
      | literal k n v => simp

theorem decode_eq (L : Limits) (c : Ctx) (bs : Bytes) :
    decode L c bs =
      match readBlock L bs.length false bs with
      | none => none
      | some rs =>
        if pendingOk c rs then (run c rs).map fun p => (p.1, p.2.endBlock) else none := rfl

/-- `decode` returns exactly the results `Decodes` allows for a block that
follows the encoder's rules. -/
theorem decode_iff (L : Limits) (c : Ctx) (bs : Bytes) (hs : List Decoded) (c' : Ctx) :
    decode L c bs = some (hs, c') ↔ Decodes L true c bs hs c' := by
  constructor
  · intro h
    rw [decode_eq] at h
    cases read : readBlock L bs.length false bs with
    | none => rw [read] at h; cases h
    | some rs =>
      rw [read] at h
      simp only at h
      obtain ⟨wire, ordered⟩ := readBlock_sound L _ _ _ _ read
      by_cases pending : pendingOk c rs = true
      · rw [ite_eq_left pending] at h
        cases ran : run c rs with
        | none => rw [ran] at h; cases h
        | some p =>
          rw [ran] at h
          simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          exact ⟨rs, wire, fun _ => ⟨(ordered_false rs).mp ordered, (pendingOk_iff c rs).mp pending⟩,
            p.2, ran, rfl⟩
      · rw [ite_eq_right pending] at h
        cases h
  · rintro ⟨rs, wire, rules, c₁, ran, rfl⟩
    obtain ⟨first, pending⟩ := rules rfl
    have read := readBlock_complete L rs bs false bs.length wire
      ((ordered_false rs).mpr first) (Nat.le_refl _)
    rw [decode_eq, read]
    simp only
    rw [ite_eq_left ((pendingOk_iff c rs).mpr pending), ran]
    rfl

/-- `decode` gives `none` exactly when the block does not decode following
the encoder's rules: `DecoderAllowed`'s decoding error. -/
theorem decode_none_iff (L : Limits) (c : Ctx) (bs : Bytes) :
    decode L c bs = none ↔ DecoderAllowed L c bs .decodingError := by
  unfold DecoderAllowed
  constructor
  · rintro h ⟨hs, c', d⟩
    rw [(decode_iff L c bs hs c').mpr d] at h
    cases h
  · intro h
    cases e : decode L c bs with
    | none => rfl
    | some p =>
      exact absurd ⟨p.1, p.2, (decode_iff L c bs p.1 p.2).mp e⟩ h

/-! ## Decoding without the encoder's rules -/

/-- §3.1: the representations of a block, read front to back (at most `fuel`
of them), with a size update allowed anywhere. -/
def readBlockAny (L : Limits) : Nat → Bytes → Option (List Rep)
  | _, [] => some []
  | 0, _ :: _ => none
  | f + 1, b :: bs =>
    match readRep L false (b :: bs) with
    | none => none
    | some (r, rest) => (readBlockAny L f rest).map (r :: ·)

/-- §3.1, §3.2: read the block, run the representations, and end the
block. -/
def decodeAny (L : Limits) (c : Ctx) (bs : Bytes) : Option (List Decoded × Ctx) :=
  match readBlockAny L bs.length bs with
  | none => none
  | some rs => (run c rs).map fun p => (p.1, p.2.endBlock)

theorem readBlockAny_cons (L : Limits) (f : Nat) (b : UInt8) (bs : Bytes) :
    readBlockAny L (f + 1) (b :: bs) =
      match readRep L false (b :: bs) with
      | none => none
      | some (r, rest) => (readBlockAny L f rest).map (r :: ·) := rfl

theorem readBlockAny_sound (L : Limits) :
    ∀ (f : Nat) (bs : Bytes) (rs : List Rep), readBlockAny L f bs = some rs →
      BlockWire L.policy rs bs
  | f, [], rs, h => by
    have : readBlockAny L f [] = some [] := by cases f <;> rfl
    rw [this, Option.some.injEq] at h
    subst h
    rfl
  | 0, _ :: _, _, h => by cases h
  | f + 1, b :: bs, rs, h => by
    rw [readBlockAny_cons] at h
    cases read : readRep L false (b :: bs) with
    | none => rw [read] at h; cases h
    | some p =>
      obtain ⟨r, rest⟩ := p
      rw [read] at h
      simp only at h
      cases tail : readBlockAny L f rest with
      | none => rw [tail] at h; cases h
      | some rs' =>
        rw [tail] at h
        simp only [Option.map_some, Option.some.injEq] at h
        subst h
        obtain ⟨a, split, wire, _⟩ := readRep_sound L false _ _ _ read
        exact ⟨a, rest, split, wire, readBlockAny_sound L f rest rs' tail⟩

theorem readBlockAny_complete (L : Limits) :
    ∀ (rs : List Rep) (bs : Bytes) (f : Nat), BlockWire L.policy rs bs →
      bs.length ≤ f → readBlockAny L f bs = some rs
  | [], bs, f, h, _ => by
    simp only [BlockWire] at h
    subst h
    cases f <;> rfl
  | r :: rs, bs, f, h, room => by
    obtain ⟨a, rest, rfl, wire, wire'⟩ := h
    have ne := repWire_ne_nil wire
    obtain ⟨b, tl, rfl⟩ := List.exists_cons_of_ne_nil ne
    have read := readRep_complete L false wire (fun h => nomatch h) rest
    rw [List.cons_append] at read ⊢
    cases f with
    | zero => simp at room
    | succ f =>
      rw [readBlockAny_cons, read]
      simp only
      rw [readBlockAny_complete L rs rest f wire'
        (by simp only [List.cons_append, List.length_cons, List.length_append] at room; omega)]
      rfl

/-- §3.1: a block is the concatenation of at most one list of
representations. -/
theorem blockWire_unique (L : Limits) {rs rs' : List Rep} {bs : Bytes}
    (h : BlockWire L.policy rs bs) (h' : BlockWire L.policy rs' bs) : rs = rs' := by
  have a := readBlockAny_complete L rs bs bs.length h (Nat.le_refl _)
  have b := readBlockAny_complete L rs' bs bs.length h' (Nat.le_refl _)
  rw [a] at b
  exact Option.some.inj b

/-- `decodeAny` returns exactly the results `Decodes` allows. -/
theorem decodeAny_iff (L : Limits) (c : Ctx) (bs : Bytes) (hs : List Decoded) (c' : Ctx) :
    decodeAny L c bs = some (hs, c') ↔ Decodes L false c bs hs c' := by
  constructor
  · intro h
    unfold decodeAny at h
    cases read : readBlockAny L bs.length bs with
    | none => rw [read] at h; cases h
    | some rs =>
      rw [read] at h
      simp only at h
      cases ran : run c rs with
      | none => rw [ran] at h; cases h
      | some p =>
        rw [ran] at h
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨rs, readBlockAny_sound L _ _ _ read, (fun h => nomatch h), p.2, ran, rfl⟩
  · rintro ⟨rs, wire, _, c₁, ran, rfl⟩
    unfold decodeAny
    rw [readBlockAny_complete L rs bs bs.length wire (Nat.le_refl _)]
    simp only
    rw [ran]
    rfl

/-- A block decodes to at most one header list and context, whether or not
it follows the encoder's rules. -/
theorem decodes_unique (L : Limits) {rules rules' : Bool} {c : Ctx} {bs : Bytes}
    {hs hs' : List Decoded} {c' c'' : Ctx} (d : Decodes L rules c bs hs c')
    (d' : Decodes L rules' c bs hs' c'') : hs = hs' ∧ c' = c'' := by
  have a := (decodeAny_iff L c bs hs c').mpr d.decodes
  have b := (decodeAny_iff L c bs hs' c'').mpr d'.decodes
  rw [a] at b
  simp only [Option.some.injEq, Prod.mk.injEq] at b
  exact b

instance decDecodes (L : Limits) (rules : Bool) (c : Ctx) (bs : Bytes) :
    Decidable (∃ hs c', Decodes L rules c bs hs c') :=
  match rules with
  | true =>
    decidable_of_iff ((decode L c bs).isSome = true) <| by
      constructor
      · intro h
        obtain ⟨p, e⟩ := Option.isSome_iff_exists.mp h
        exact ⟨p.1, p.2, (decode_iff L c bs p.1 p.2).mp e⟩
      · rintro ⟨hs, c', d⟩
        rw [(decode_iff L c bs hs c').mpr d]
        rfl
  | false =>
    decidable_of_iff ((decodeAny L c bs).isSome = true) <| by
      constructor
      · intro h
        obtain ⟨p, e⟩ := Option.isSome_iff_exists.mp h
        exact ⟨p.1, p.2, (decodeAny_iff L c bs p.1 p.2).mp e⟩
      · rintro ⟨hs, c', d⟩
        rw [(decodeAny_iff L c bs hs c').mpr d]
        rfl

instance decDecoderAllowedOk (L : Limits) (c : Ctx) (bs : Bytes) :
    Decidable (∃ hs c', DecoderAllowed L c bs (.ok hs c')) :=
  inferInstanceAs (Decidable (∃ hs c', Decodes L false c bs hs c'))

instance decDecoderAllowedError (L : Limits) (c : Ctx) (bs : Bytes) :
    Decidable (DecoderAllowed L c bs .decodingError) :=
  inferInstanceAs (Decidable (¬ ∃ hs c', Decodes L true c bs hs c'))

/-! ## The context a block leaves

What a block does to the dynamic table does not depend on the decoder's
limits, only on its representations. With limits that admit every integer
of the block, `decodeAny` gives the context any encoder that sends the block
reaches (`contextAfter_of_encoderAllowed`). -/

/-- §5.1: a continuation list of `k` octets carries a value below `128 ^ k`. -/
theorem contValue_lt : ∀ cs : Bytes, PrefixInt.contValue cs < 128 ^ cs.length
  | [] => by simp [PrefixInt.contValue]
  | c :: cs => by
    have ih := contValue_lt cs
    have low : PrefixInt.contBits c < 128 := Nat.mod_lt _ (by decide)
    simp only [PrefixInt.contValue, List.length_cons, Nat.pow_succ]
    generalize 128 ^ cs.length = z at ih ⊢
    generalize PrefixInt.contValue cs = x at ih ⊢
    generalize PrefixInt.contBits c = y at low ⊢
    rw [Nat.mul_comm z 128]
    omega

/-- §5.1: an integer representation of `k` octets carries a value below
`256 ^ k`. -/
theorem represents_lt (N : PrefixInt.PrefixSize) {a : Bytes} {v : Nat}
    (h : PrefixInt.Represents N a v) : v < 256 ^ a.length := by
  have top : 2 ^ N.n ≤ 256 := by
    have := Nat.pow_le_pow_right (by decide : 0 < 2) N.le_eight
    simpa using this
  have pos : 0 < 2 ^ N.n := Nat.two_pow_pos _
  cases h with
  | inPrefix b small =>
    have : PrefixInt.prefixBits N b < 2 ^ N.n - 1 := small
    simp only [List.length_singleton, Nat.pow_one]
    omega
  | extended b cs full hc =>
    have cv := contValue_lt cs
    have grow : 128 ^ cs.length ≤ 256 ^ cs.length := Nat.pow_le_pow_left (by decide) _
    have one : 1 ≤ 256 ^ cs.length := Nat.one_le_pow _ _ (by decide)
    simp only [List.length_cons, Nat.pow_succ, PrefixInt.PrefixSize.maxPrefix]
    generalize 256 ^ cs.length = z at grow one ⊢
    generalize 128 ^ cs.length = y at cv grow ⊢
    generalize PrefixInt.contValue cs = x at cv ⊢
    generalize 2 ^ N.n = t at top pos ⊢
    omega

/-- Limits that admit every integer of a block of `n` octets: every value
below `256 ^ n` and every length up to `n`. -/
def Limits.covering (n : Nat) : Limits := ⟨fun _ => 256 ^ n, fun _ => n⟩

theorem intIn_covering {n : Nat} {u : IntUse} {p hi v : Nat} {a : Bytes}
    (h : IntIn anyInt u p hi v a) (room : a.length ≤ n) :
    IntIn (Limits.covering n).policy u p hi v a := by
  refine ⟨h.1, ?_, room⟩
  obtain ⟨valid, _⟩ := h.1
  have rep := ((intWire_iff (PrefixInt.PrefixSize.ofValid valid) hi v a).mp h.1).1
  have lt := represents_lt _ rep
  have grow : 256 ^ a.length ≤ 256 ^ n := Nat.pow_le_pow_right (by decide) room
  show v ≤ 256 ^ n
  omega

theorem strWire_covering {n : Nat} {s a : Bytes} (h : StrWire anyInt s a)
    (room : a.length ≤ n) : StrWire (Limits.covering n).policy s a := by
  obtain ⟨coded, len, hdr, data, rfl, wire, data_len, value⟩ := h
  refine ⟨coded, len, hdr, data, rfl, intIn_covering wire ?_, data_len, value⟩
  simp only [List.length_append] at room
  omega

theorem repWire_covering {n : Nat} {r : Rep} {a : Bytes} (h : RepWire anyInt r a)
    (room : a.length ≤ n) : RepWire (Limits.covering n).policy r a := by
  cases r with
  | indexed i => exact ⟨h.1, intIn_covering h.2 room⟩
  | sizeUpdate m => exact intIn_covering h room
  | literal k name v =>
    cases name with
    | index i =>
      obtain ⟨nonzero, x, y, rfl, wire, str⟩ := h
      simp only [List.length_append] at room
      exact ⟨nonzero, x, y, rfl, intIn_covering wire (by omega), strWire_covering str (by omega)⟩
    | literal nm =>
      obtain ⟨x, y, z, rfl, wire, s1, s2⟩ := h
      simp only [List.length_append] at room
      exact ⟨x, y, z, rfl, intIn_covering wire (by omega), strWire_covering s1 (by omega),
        strWire_covering s2 (by omega)⟩

theorem blockWire_covering {n : Nat} :
    ∀ {rs : List Rep} {bs : Bytes}, BlockWire anyInt rs bs → bs.length ≤ n →
      BlockWire (Limits.covering n).policy rs bs
  | [], _, h, _ => h
  | _ :: _, _, ⟨a, b, split, wire, rest⟩, room => by
    subst split
    simp only [List.length_append] at room
    exact ⟨a, b, rfl, repWire_covering wire (by omega), blockWire_covering rest (by omega)⟩

/-- The context the block `bs` leaves when processed against `c` (§3.2), or
`none` when it is not a block. -/
def contextAfter (c : Ctx) (bs : Bytes) : Option Ctx :=
  (decodeAny (Limits.covering bs.length) c bs).map Prod.snd

/-- An encoder that may send `bs` in context `c` (§2.1, §4.2, §6) reaches the
context `contextAfter` gives. -/
theorem contextAfter_of_encoderAllowed {c c' : Ctx} {hs : List Input} {bs : Bytes}
    (h : EncoderAllowed c hs bs c') : contextAfter c bs = some c' := by
  obtain ⟨rs, wire, _, _, _, out, c₁, ran, rfl, _⟩ := h
  have d : Decodes (Limits.covering bs.length) false c bs out c₁.endBlock :=
    ⟨rs, blockWire_covering wire (Nat.le_refl _), (fun h => nomatch h), c₁, ran, rfl⟩
  unfold contextAfter
  rw [(decodeAny_iff _ c bs out _).mpr d]
  rfl

/-- What a decoder that may accept `bs` reaches is what `decodeAny` gives. -/
theorem decodeAny_of_allowed {L : Limits} {c c' : Ctx} {hs : List Decoded} {bs : Bytes}
    (h : DecoderAllowed L c bs (.ok hs c')) : decodeAny L c bs = some (hs, c') :=
  (decodeAny_iff L c bs hs c').mpr h

/-! ## Appendix C, block by block

The decoder on the RFC's complete wire blocks: the decoded fields in order and
the dynamic table after each block. Successive blocks start from the context
the previous one left, so an index shifted by insertion or eviction would
change the result. -/

namespace Examples

private def L : Limits := ⟨fun _ => 1 <<< 20, fun _ => 8⟩
private def field (name value : String) : Field := ⟨ascii name, ascii value⟩
private def decoded (name value : String) : Decoded := ⟨field name value, false⟩
private def withTable (limit : Nat) (t : List Field) : Ctx := { Ctx.initial limit with table := t }

private def authority : Field := field ":authority" "www.example.com"
private def cache : Field := field "cache-control" "no-cache"
private def request1 : Ctx := withTable 4096 [authority]
private def request2 : Ctx := withTable 4096 [cache, authority]
private def request3 : Ctx := withTable 4096 [field "custom-key" "custom-value", cache, authority]
private def firstRequest : List Decoded := [decoded ":method" "GET", decoded ":scheme" "http",
  decoded ":path" "/", decoded ":authority" "www.example.com"]
private def thirdRequest : List Decoded := [decoded ":method" "GET", decoded ":scheme" "https",
  decoded ":path" "/index.html", decoded ":authority" "www.example.com",
  decoded "custom-key" "custom-value"]

/-- C.2.1 to C.2.4: the four single representations. -/
example : decode L (Ctx.initial 4096)
    ([0x40, 0x0a] ++ ascii "custom-key" ++ [0x0d] ++ ascii "custom-header") =
    some ([decoded "custom-key" "custom-header"],
      withTable 4096 [field "custom-key" "custom-header"]) := by decide +kernel
example : decode L (Ctx.initial 4096) ([0x04, 0x0c] ++ ascii "/sample/path") =
    some ([decoded ":path" "/sample/path"], Ctx.initial 4096) := by decide +kernel
example : decode L (Ctx.initial 4096)
    ([0x10, 0x08] ++ ascii "password" ++ [0x06] ++ ascii "secret") =
    some ([⟨field "password" "secret", true⟩], Ctx.initial 4096) := by decide +kernel
example : decode L (Ctx.initial 4096) [0x82] =
    some ([decoded ":method" "GET"], Ctx.initial 4096) := by decide +kernel

/-- C.3: three requests without Huffman coding. -/
example : decode L (Ctx.initial 4096) ([0x82, 0x86, 0x84, 0x41, 0x0f] ++ ascii "www.example.com") =
    some (firstRequest, request1) := by decide +kernel
example : decode L request1 ([0x82, 0x86, 0x84, 0xbe, 0x58, 0x08] ++ ascii "no-cache") =
    some (firstRequest ++ [decoded "cache-control" "no-cache"], request2) := by decide +kernel
example : decode L request2
    ([0x82, 0x87, 0x85, 0xbf, 0x40, 0x0a] ++ ascii "custom-key" ++ [0x0c] ++ ascii "custom-value") =
    some (thirdRequest, request3) := by decide +kernel

/-- C.4: the same three requests with Huffman coding. -/
example : decode L (Ctx.initial 4096) [0x82, 0x86, 0x84, 0x41, 0x8c, 0xf1, 0xe3, 0xc2, 0xe5,
    0xf2, 0x3a, 0x6b, 0xa0, 0xab, 0x90, 0xf4, 0xff] = some (firstRequest, request1) := by
  decide +kernel
example : decode L request1
    [0x82, 0x86, 0x84, 0xbe, 0x58, 0x86, 0xa8, 0xeb, 0x10, 0x64, 0x9c, 0xbf] =
    some (firstRequest ++ [decoded "cache-control" "no-cache"], request2) := by decide +kernel
example : decode L request2
    [0x82, 0x87, 0x85, 0xbf, 0x40, 0x88, 0x25, 0xa8, 0x49, 0xe9, 0x5b, 0xa9, 0x7d,
      0x7f, 0x89, 0x25, 0xa8, 0x49, 0xe9, 0x5b, 0xb8, 0xe8, 0xb4, 0xbf] =
    some (thirdRequest, request3) := by decide +kernel

private def date1 : Field := field "date" "Mon, 21 Oct 2013 20:13:21 GMT"
private def location : Field := field "location" "https://www.example.com"
private def privateCache : Field := field "cache-control" "private"
private def response1 : Ctx := withTable 256 [location, date1, privateCache, field ":status" "302"]
private def response2 : Ctx := withTable 256 [field ":status" "307", location, date1, privateCache]
private def cookie : String := "foo=ASDJKHQKBZXOQWEOPIUAXQWEOIU; max-age=3600; version=1"
private def response3 : Ctx := withTable 256 [field "set-cookie" cookie,
  field "content-encoding" "gzip", field "date" "Mon, 21 Oct 2013 20:13:22 GMT"]
private def response (status : String) : List Decoded := [decoded ":status" status,
  decoded "cache-control" "private", decoded "date" "Mon, 21 Oct 2013 20:13:21 GMT",
  decoded "location" "https://www.example.com"]
private def finalResponse : List Decoded := [decoded ":status" "200",
  decoded "cache-control" "private", decoded "date" "Mon, 21 Oct 2013 20:13:22 GMT",
  decoded "location" "https://www.example.com", decoded "content-encoding" "gzip",
  decoded "set-cookie" cookie]

/-- C.5: three responses without Huffman coding, with a 256-octet table, so
the second and third evict. -/
example : decode L (Ctx.initial 256)
    ([0x48, 0x03] ++ ascii "302" ++ [0x58, 0x07] ++ ascii "private" ++
      [0x61, 0x1d] ++ ascii "Mon, 21 Oct 2013 20:13:21 GMT" ++
      [0x6e, 0x17] ++ ascii "https://www.example.com") =
    some (response "302", response1) := by decide +kernel
example : decode L response1 [0x48, 0x03, 0x33, 0x30, 0x37, 0xc1, 0xc0, 0xbf] =
    some (response "307", response2) := by decide +kernel
example : decode L response2
    ([0x88, 0xc1, 0x61, 0x1d] ++ ascii "Mon, 21 Oct 2013 20:13:22 GMT" ++
      [0xc0, 0x5a, 0x04] ++ ascii "gzip" ++ [0x77, 0x38] ++ ascii cookie) =
    some (finalResponse, response3) := by decide +kernel

/-- C.6: the same responses with Huffman coding. -/
example : decode L (Ctx.initial 256)
    [0x48, 0x82, 0x64, 0x02, 0x58, 0x85, 0xae, 0xc3, 0x77, 0x1a, 0x4b, 0x61,
      0x96, 0xd0, 0x7a, 0xbe, 0x94, 0x10, 0x54, 0xd4, 0x44, 0xa8, 0x20, 0x05,
      0x95, 0x04, 0x0b, 0x81, 0x66, 0xe0, 0x82, 0xa6, 0x2d, 0x1b, 0xff, 0x6e,
      0x91, 0x9d, 0x29, 0xad, 0x17, 0x18, 0x63, 0xc7, 0x8f, 0x0b, 0x97, 0xc8,
      0xe9, 0xae, 0x82, 0xae, 0x43, 0xd3] = some (response "302", response1) := by
  decide +kernel
example : decode L response1 [0x48, 0x83, 0x64, 0x0e, 0xff, 0xc1, 0xc0, 0xbf] =
    some (response "307", response2) := by decide +kernel
example : decode L response2
    [0x88, 0xc1, 0x61, 0x96, 0xd0, 0x7a, 0xbe, 0x94, 0x10, 0x54, 0xd4, 0x44, 0xa8,
      0x20, 0x05, 0x95, 0x04, 0x0b, 0x81, 0x66, 0xe0, 0x84, 0xa6, 0x2d, 0x1b, 0xff,
      0xc0, 0x5a, 0x83, 0x9b, 0xd9, 0xab, 0x77, 0xad, 0x94, 0xe7, 0x82, 0x1d, 0xd7,
      0xf2, 0xe6, 0xc7, 0xb3, 0x35, 0xdf, 0xdf, 0xcd, 0x5b, 0x39, 0x60, 0xd5, 0xaf,
      0x27, 0x08, 0x7f, 0x36, 0x72, 0xc1, 0xab, 0x27, 0x0f, 0xb5, 0x29, 0x1f, 0x95,
      0x87, 0x31, 0x60, 0x65, 0xc0, 0x03, 0xed, 0x4e, 0xe5, 0xb1, 0x06, 0x3d, 0x50,
      0x07] = some (finalResponse, response3) := by decide +kernel

/-- §6.1, §2.3.3: index 0, and an index past both tables, are decoding
errors. §5.2: EOS in a string, and padding that is not EOS bits, are
decoding errors. §5.1: a truncated string is one. -/
example : decode L (Ctx.initial 4096) [0x80] = none ∧
    decode L (Ctx.initial 4096) [0xbe] = none ∧
    decode L (Ctx.initial 4096) [0x00, 0x82, 0xff, 0xff] = none ∧
    decode L (Ctx.initial 4096) [0x00, 0x81, 0x00, 0x00] = none ∧
    decode L (Ctx.initial 4096) [0x00, 0x02, 0x61] = none := by decide +kernel

/-- §4.2: a size update after a header field breaks the encoder's rule, so
`decode` refuses it, while the block still decodes (`decodeAny`). §6.3: an
update above the protocol limit is a decoding error either way. -/
example : decode L (Ctx.initial 4096) [0x82, 0x20] = none ∧
    decodeAny L (Ctx.initial 4096) [0x82, 0x20] =
      some ([decoded ":method" "GET"], { Ctx.initial 4096 with maxSize := 0 }) ∧
    decodeAny L (Ctx.initial 4096) [0x3f, 0xe2, 0x1f] = none := by decide +kernel

/-- §4.2: after the protocol lowers the maximum to 0, a block must open with a
size update to at most 0; `decode` refuses one that does not, and accepts
one that does, evicting the table. -/
example :
    let c := { (Ctx.initial 4096).setLimit 0 with table := [field "a" "b"] }
    decode L c [0x82] = none ∧
      decode L c [0x20, 0x82] =
        some ([decoded ":method" "GET"], { Ctx.initial 0 with maxSize := 0 }) := by
  decide +kernel

/-- §6.2.1, §4.4: a new entry may name an entry its own insertion evicts; an
entry larger than the table empties it. -/
example : decode L (Ctx.initial 4096)
    [0x3f, 0x03, 0x40, 0x01, 0x61, 0x01, 0x62, 0x7e, 0x01, 0x63] =
    some ([⟨⟨[0x61], [0x62]⟩, false⟩, ⟨⟨[0x61], [0x63]⟩, false⟩],
      { Ctx.initial 4096 with maxSize := 34, table := [⟨[0x61], [0x63]⟩] }) := by decide +kernel

end Examples

end Hpack.Reference
