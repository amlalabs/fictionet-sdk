module

public import HpackDecodeSpec
public import HpackReference.Representations

@[expose] public section

set_option autoImplicit false

namespace Hpack.Reference

open Fictionet.Spec.Huffman (huffmanDecode huffmanDecode_iff)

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
