import HpackReference
import Huffman.Facts.Core

set_option autoImplicit false

/-!
# Properties of the HPACK spec (RFC 7541)

What is proved here about the rules of `HpackProtoSpec` and `HpackDecodeSpec`,
from those rules alone:

* Satisfiable, the decoder. `refDecoder`, built on the spec's reference
  decoder, meets `DecoderAllowed` on every block and context, for every
  limits (`refDecoder_allowed`). It decodes the RFC's examples. The decoder that
  rejects everything fails (`silentDecoder_fails`: the empty block decodes;
  `rejectIndexed_fails`: so does the RFC's `82`),
  and so does any decoder that accepts `0x80`, the index 0 that §6.1 says
  "MUST be treated as a decoding error" (`acceptIndexZero_fails`).
* Satisfiable, the encoder. `encBlock` sends every header list as literals
  with new names, never-indexed where the input says so, after the size
  update a pending reduction requires; it meets `EncoderAllowed` in every
  reachable context (`encBlock_allowed`). The encoder that sends nothing
  fails for any non-empty header list (`silentEncoder_fails`).
* Satisfiable, one representation. Every representation that has an encoding
  (§6) is written by `refWriter` (`refWriter_complete`), and what it writes
  is an encoding of that representation (`refWriter_sound`). A
  representation has one parse under any limits (`repWire_unique`).
* Wire format. What an encoder may send decodes, under limits its integers
  fit, to the same header fields, with every never-indexed mark kept, and to
  the same next context (`encoder_decoder_agree`). The encoder's output
  fits limits of its own length (`encBlock_decodes`).
* Never stuck. Contexts reached from the initial one by limit changes and
  blocks keep any pending reduction signalable (`Reachable.fits`); in every
  such context every header list can be sent and is decoded
  (`never_stuck`).
* Agreement with the layer below. HPACK's string literal (`StrWire`) is the
  Huffman package's string literal (`Fictionet.Spec.Huffman.StringRep`),
  with the string-length limit as the Huffman package's integer limit
  (`strWire_iff_stringRep`, `strWire_any_iff_stringRep`).
-/

namespace Hpack.Properties

open Hpack

/-! ## Policies -/

/-- A weaker integer policy keeps every wire form. -/
def Weaker (P Q : IntPolicy) : Prop := ∀ u v k, P u v k → Q u v k

theorem intIn_mono {P Q : IntPolicy} (h : Weaker P Q) {u : IntUse} {n hi v : Nat} {bs : Bytes}
    (w : IntIn P u n hi v bs) : IntIn Q u n hi v bs :=
  ⟨w.1, h _ _ _ w.2⟩

theorem strWire_mono {P Q : IntPolicy} (h : Weaker P Q) {s bs : Bytes} (w : StrWire P s bs) :
    StrWire Q s bs := by
  obtain ⟨hf, len, hdr, data, he, hi, hl, hd⟩ := w
  exact ⟨hf, len, hdr, data, he, intIn_mono h hi, hl, hd⟩

theorem repWire_mono {P Q : IntPolicy} (h : Weaker P Q) {r : Rep} {bs : Bytes}
    (w : RepWire P r bs) : RepWire Q r bs := by
  cases r with
  | indexed i => exact ⟨w.1, intIn_mono h w.2⟩
  | literal k n v =>
    cases n with
    | index i =>
      obtain ⟨hi, a, b, he, ha, hb⟩ := w
      exact ⟨hi, a, b, he, intIn_mono h ha, strWire_mono h hb⟩
    | literal nm =>
      obtain ⟨a, b, c, he, ha, hb, hc⟩ := w
      exact ⟨a, b, c, he, intIn_mono h ha, strWire_mono h hb, strWire_mono h hc⟩
  | sizeUpdate m => exact intIn_mono h w

theorem blockWire_mono {P Q : IntPolicy} (h : Weaker P Q) :
    ∀ (rs : List Rep) (bs : Bytes), BlockWire P rs bs → BlockWire Q rs bs
  | [], _, w => w
  | r :: rs, _, w => by
    obtain ⟨a, b, he, ha, hb⟩ := w
    exact ⟨a, b, he, repWire_mono h ha, blockWire_mono h rs b hb⟩

theorem weaker_any (P : IntPolicy) : Weaker P anyInt := fun _ _ _ _ => trivial

/-! ## A representation has one parse -/

/-- RFC 7541 §6, under any limits: the octets at the front of a block hold at
most one representation, and they fix where it ends. -/
theorem repWire_unique {L : Limits} {r r' : Rep} {a a' rest rest' : Bytes}
    (h : RepWire L.policy r a) (h' : RepWire L.policy r' a') (he : a ++ rest = a' ++ rest') :
    r = r' ∧ rest = rest' := by
  have x := Reference.readRep_complete L false h (fun hf => nomatch hf) rest
  have y := Reference.readRep_complete L false h' (fun hf => nomatch hf) rest'
  rw [he, y] at x
  simp only [Option.some.injEq, Prod.mk.injEq] at x
  exact ⟨x.1.symm, x.2.symm⟩

/-! ## Agreement with the Huffman package: string literals -/

theorem prefixSize7 : PrefixInt.PrefixSize.Valid 7 := ⟨by decide, by decide⟩

/-- HPACK's string literal, under any integer policy, is the Huffman
package's string literal whose String Length the policy accepts. -/
theorem strWire_iff (P : IntPolicy) (s bs : Bytes) :
    StrWire P s bs ↔ ∃ first cont data, bs = first :: (cont ++ data) ∧
      Fictionet.Spec.Huffman.StringRep s first cont data ∧
      P .stringLength data.length (first :: cont).length := by
  constructor
  · rintro ⟨h, len, hdr, data, rfl, ⟨⟨hv, hm⟩, hp⟩, rfl, hd⟩
    obtain ⟨hr, first, cont, rfl, hf⟩ := hm
    refine ⟨first, cont, data, rfl, ⟨⟨prefixSize7, hr⟩, ?_⟩, hp⟩
    have hb := first.toNat_lt
    simp only [PrefixInt.flagBits, PrefixInt.PrefixSize.ofValid] at hf
    have hH : Fictionet.Spec.Huffman.hFlag first = h := by
      simp only [Fictionet.Spec.Huffman.hFlag]
      cases h <;> simp at hf ⊢ <;> omega
    rw [hH]
    exact hd
  · rintro ⟨first, cont, data, rfl, ⟨⟨hv, hr⟩, hd⟩, hp⟩
    refine ⟨Fictionet.Spec.Huffman.hFlag first, data.length, first :: cont, data, rfl,
      ⟨⟨hv, hr, first, cont, rfl, ?_⟩, hp⟩, rfl, hd⟩
    have hb := first.toNat_lt
    simp only [PrefixInt.flagBits, PrefixInt.PrefixSize.ofValid, Fictionet.Spec.Huffman.hFlag]
    by_cases h128 : 128 ≤ first.toNat <;> simp [h128] <;> omega

/-- With the decoder's limits: the string-length limit is the Huffman
package's integer limit. -/
theorem strWire_iff_stringRep (L : Limits) (s bs : Bytes) :
    StrWire L.policy s bs ↔ ∃ first cont data, bs = first :: (cont ++ data) ∧
      Fictionet.Spec.Huffman.StringRep s first cont data ∧
      PrefixInt.Within (Reference.bound L .stringLength) (first :: cont) data.length :=
  strWire_iff L.policy s bs

/-- With no limits: HPACK's string literals are exactly the Huffman package's. -/
theorem strWire_any_iff_stringRep (s bs : Bytes) :
    StrWire anyInt s bs ↔ ∃ first cont data, bs = first :: (cont ++ data) ∧
      Fictionet.Spec.Huffman.StringRep s first cont data := by
  rw [strWire_iff]
  constructor
  · rintro ⟨first, cont, data, he, hr, -⟩
    exact ⟨first, cont, data, he, hr⟩
  · rintro ⟨first, cont, data, he, hr⟩
    exact ⟨first, cont, data, he, hr, trivial⟩

/-- So the Huffman package's string decoder, with HPACK's string-length
limits, reads exactly HPACK's string literals. -/
theorem decodeString_iff_strWire (L : Limits) (bs rest s : Bytes) :
    Fictionet.Spec.Huffman.decodeString (Reference.bound L .stringLength) bs = .ok (s, rest) ↔
      ∃ a, bs = a ++ rest ∧ StrWire L.policy s a := by
  rw [((Fictionet.Spec.Huffman.Properties.decodeString_spec _) bs).1 s rest]
  constructor
  · rintro ⟨first, cont, data, he, hr, hw⟩
    exact ⟨first :: (cont ++ data), by rw [he]; simp,
      (strWire_iff_stringRep L s _).mpr ⟨first, cont, data, rfl, hr, hw⟩⟩
  · rintro ⟨a, rfl, hw⟩
    obtain ⟨first, cont, data, rfl, hr, hw⟩ := (strWire_iff_stringRep L s _).mp hw
    exact ⟨first, cont, data, by simp, hr, hw⟩

/-! ## Satisfiable: the decoder -/

/-- A decoder built on the spec's reference decoder. -/
def refDecoder (L : Limits) (c : Ctx) (bs : Bytes) : Outcome :=
  match Reference.decode L c bs with
  | some (hs, c') => .ok hs c'
  | none => .decodingError

/-- Satisfiable, the decoder rule: `refDecoder` meets `DecoderAllowed` on every
block and context, under every limits. -/
theorem refDecoder_allowed (L : Limits) (c : Ctx) (bs : Bytes) :
    DecoderAllowed L c bs (refDecoder L c bs) := by
  unfold refDecoder
  cases hd : Reference.decode L c bs with
  | none => exact (Reference.decode_none_iff L c bs).mp hd
  | some p =>
    obtain ⟨hs, c'⟩ := p
    exact ((Reference.decode_iff L c bs hs c').mp hd).decodes

/-- Limits that admit everything in the RFC's examples. -/
def exampleLimits : Limits := ⟨fun _ => 1 <<< 20, fun _ => 8⟩

/-- The witness does real work: Appendix C.2.4, `82` is `:method: GET`. -/
example : Reference.decode exampleLimits (Ctx.initial 4096) [0x82] =
    some ([⟨⟨ascii ":method", ascii "GET"⟩, false⟩], Ctx.initial 4096) := by decide

/-- Appendix C.3.1, the first request without Huffman coding: four fields, and
`:authority` enters the dynamic table. -/
example : Reference.decode exampleLimits (Ctx.initial 4096)
    [0x82, 0x86, 0x84, 0x41, 0x0f, 0x77, 0x77, 0x77, 0x2e, 0x65, 0x78, 0x61, 0x6d, 0x70,
      0x6c, 0x65, 0x2e, 0x63, 0x6f, 0x6d] =
    some ([⟨⟨ascii ":method", ascii "GET"⟩, false⟩, ⟨⟨ascii ":scheme", ascii "http"⟩, false⟩,
      ⟨⟨ascii ":path", ascii "/"⟩, false⟩,
      ⟨⟨ascii ":authority", ascii "www.example.com"⟩, false⟩],
      { Ctx.initial 4096 with table := [⟨ascii ":authority", ascii "www.example.com"⟩] }) := by
  decide

/-- A decoder that rejects a non-empty block that follows every rule fails:
Appendix C.2.4, `82` (`:method: GET`) decodes in the initial context. -/
theorem rejectIndexed_fails :
    ¬ DecoderAllowed exampleLimits (Ctx.initial 4096) [0x82] .decodingError := by
  rw [← Reference.decode_none_iff]
  decide

/-- The decoder that rejects every block fails: the empty block decodes in
every context with no pending reduction. -/
theorem silentDecoder_fails (L : Limits) (c : Ctx) (hc : c.pendingMin = none) :
    ¬ DecoderAllowed L c [] .decodingError := by
  intro h
  apply h
  refine ⟨[], c.endBlock, [], rfl, fun _ => ⟨⟨[], [], rfl, by simp, by simp⟩, ?_⟩, c, rfl, rfl⟩
  simp [PendingMet, hc]

theorem cons_eq_append {x : UInt8} {a b : Bytes} (ha : a ≠ []) (h : [x] = a ++ b) :
    a = [x] ∧ b = [] := by
  cases a with
  | nil => exact absurd rfl ha
  | cons y a' =>
    simp only [List.cons_append, List.cons.injEq, List.nil_eq, List.append_eq_nil_iff] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨rfl, rfl⟩

/-- No representation is the single octet `0x80`: it would be the indexed
field 0. -/
theorem no_repWire_80 (P : IntPolicy) (r : Rep) : ¬ RepWire P r [0x80] := by
  intro w
  cases r with
  | indexed i =>
    obtain ⟨hi, hw, -⟩ := w
    rw [intWire_cons_iff ⟨by decide, by decide⟩] at hw
    obtain ⟨-, hw⟩ := hw
    split at hw
    · exact hi (by have := hw.1; simp at this; omega)
    · have := hw.1
      simp at this
  | literal k n v =>
    cases n with
    | index i =>
      obtain ⟨-, a, b, he, ha, -⟩ := w
      obtain ⟨rfl, -⟩ := cons_eq_append (Reference.intWire_ne_nil ha.1) he
      have := (intWire_valid ha.1)
      have h1 := ha.1
      cases k <;> simp only [LitKind.prefixBits, LitKind.pattern] at h1 <;>
        rw [intWire_cons_iff ⟨by decide, by decide⟩] at h1 <;> simp at h1
    | literal nm =>
      obtain ⟨a, b, c, he, ha, -, -⟩ := w
      rw [List.append_assoc] at he
      obtain ⟨rfl, -⟩ := cons_eq_append (Reference.intWire_ne_nil ha.1) he
      have h1 := ha.1
      cases k <;> simp only [LitKind.prefixBits, LitKind.pattern] at h1 <;>
        rw [intWire_cons_iff ⟨by decide, by decide⟩] at h1 <;> simp at h1
  | sizeUpdate m =>
    have h1 := w.1
    rw [intWire_cons_iff ⟨by decide, by decide⟩] at h1
    simp at h1

/-- A decoder that accepts `0x80` fails: §6.1 says index 0 "MUST be treated as
a decoding error", and no reading of `0x80` avoids index 0. -/
theorem acceptIndexZero_fails (L : Limits) (c : Ctx) (hs : List Decoded) (c' : Ctx) :
    ¬ DecoderAllowed L c [0x80] (.ok hs c') := by
  rintro ⟨rs, w, -⟩
  cases rs with
  | nil => cases w
  | cons r rs =>
    obtain ⟨a, b, he, ha, -⟩ := w
    obtain ⟨rfl, -⟩ := cons_eq_append (Reference.repWire_ne_nil ha) he
    exact no_repWire_80 _ r ha

/-! ## Wire format: what an encoder sends decodes back -/

theorem map_eq_of_zip {α β γ : Type} (f : α → γ) (g : β → γ) :
    ∀ (l : List α) (m : List β), l.length = m.length → (∀ p ∈ l.zip m, f p.1 = g p.2) →
      l.map f = m.map g
  | [], [], _, _ => rfl
  | a :: l, b :: m, hl, h => by
    simp only [List.map_cons, List.cons.injEq]
    refine ⟨h (a, b) (by simp), map_eq_of_zip f g l m (by simpa using hl) ?_⟩
    intro p hp
    exact h p (by simp [hp])

/-- Wire format. A block an encoder may send for header list `hs` decodes,
under any limits its integers fit, to the same header fields in order, with
every field marked never-indexed decoded as never-indexed, and to the
context the encoder moved to. -/
theorem encoder_decoder_agree {c c' : Ctx} {hs : List Input} {bs : Bytes} (L : Limits)
    (he : EncoderAllowed c hs bs c')
    (hfit : ∀ rs, BlockWire anyInt rs bs → BlockWire L.policy rs bs) :
    ∃ out, Decodes L true c bs out c' ∧ out.map Decoded.field = hs.map Input.field ∧
      ∀ p ∈ out.zip hs, p.2.neverIndexed = true → p.1.neverIndexed = true := by
  obtain ⟨rs, w, uf, pm, -, out, c₁, hr, hc, hl, hz⟩ := he
  exact ⟨out, ⟨rs, hfit rs w, fun _ => ⟨uf, pm⟩, c₁, hr, hc⟩,
    map_eq_of_zip _ _ out hs hl (fun p hp => (hz p hp).1), fun p hp => (hz p hp).2⟩

/-! ## Satisfiable: the encoder -/

def P4 : PrefixInt.PrefixSize := ⟨4, by decide, by decide⟩
def P5 : PrefixInt.PrefixSize := ⟨5, by decide, by decide⟩
def P7 : PrefixInt.PrefixSize := ⟨7, by decide, by decide⟩

/-- A raw (H = 0) string literal. -/
def encStr (s : Bytes) : Bytes := PrefixInt.rfcEncode P7 0 s.length ++ s

/-- The literal form for a field: never-indexed when marked (§6.2.3, §7.1.3),
otherwise without indexing. -/
def kindOf (never : Bool) : LitKind := if never then .neverIndexed else .withoutIndexing

/-- A literal with a new name (index 0, 4-bit prefix), then the name and the
value as raw string literals (§6.2.2, §6.2.3). -/
def encField (i : Input) : Bytes :=
  PrefixInt.rfcEncode P4 (kindOf i.neverIndexed).pattern 0 ++ encStr i.field.name ++
    encStr i.field.value

def fieldRep (i : Input) : Rep := .literal (kindOf i.neverIndexed) (.literal i.field.name) i.field.value

/-- The size updates a block must start with: the pending reduction, if any
(§4.2). -/
def sizeReps (c : Ctx) : List Rep :=
  match c.pendingMin with
  | some m => [.sizeUpdate m]
  | none => []

def sizeBytes (c : Ctx) : Bytes :=
  match c.pendingMin with
  | some m => PrefixInt.rfcEncode P5 1 m
  | none => []

/-- The encoder: the required size update, then one literal per field. -/
def encBlock (c : Ctx) (hs : List Input) : Bytes := sizeBytes c ++ (hs.map encField).flatten

def encReps (c : Ctx) (hs : List Input) : List Rep := sizeReps c ++ hs.map fieldRep

/-- The integer policy that bounds every value by `V` and every length by `K`. -/
def Bnd (V K : Nat) : IntPolicy := fun _ v k => v ≤ V ∧ k ≤ K

theorem rfcEncode_wire (N : PrefixInt.PrefixSize) (hi v : Nat) (hf : PrefixInt.FlagsFit N hi) :
    IntWire N.n hi v (PrefixInt.rfcEncode N hi v) :=
  (PrefixInt.encoderMayAt_iff N hi v _).mpr (PrefixInt.rfcEncode_allowed N hi v hf).1

theorem encStr_wire (s : Bytes) {V K : Nat} (hV : (encStr s).length ≤ V) (hK : (encStr s).length ≤ K) :
    StrWire (Bnd V K) s (encStr s) := by
  refine ⟨false, s.length, PrefixInt.rfcEncode P7 0 s.length, s, rfl,
    ⟨rfcEncode_wire P7 0 s.length (by unfold PrefixInt.FlagsFit; decide), ?_, ?_⟩, rfl, by simp⟩
  · simp only [encStr, List.length_append] at hV; omega
  · simp only [encStr, List.length_append] at hK; omega

theorem kindOf_prefixBits (b : Bool) : (kindOf b).prefixBits = 4 := by cases b <;> rfl

theorem kindOf_never (b : Bool) : decide (kindOf b = .neverIndexed) = b := by
  cases b <;> decide

theorem encField_wire (i : Input) {V K : Nat} (hV : (encField i).length ≤ V)
    (hK : (encField i).length ≤ K) : RepWire (Bnd V K) (fieldRep i) (encField i) := by
  simp only [fieldRep]
  refine ⟨_, _, _, rfl, ?_, encStr_wire _ ?_ ?_, encStr_wire _ ?_ ?_⟩
  · refine ⟨?_, Nat.zero_le _, ?_⟩
    · rw [kindOf_prefixBits]
      exact rfcEncode_wire P4 _ 0 (by cases i.neverIndexed <;> (unfold PrefixInt.FlagsFit; decide))
    · simp only [encField, List.length_append] at hK; omega
  all_goals simp only [encField, List.length_append] at hV hK; omega

theorem rfcEncode_ne_nil (N : PrefixInt.PrefixSize) (hi v : Nat) : PrefixInt.rfcEncode N hi v ≠ [] := by
  unfold PrefixInt.rfcEncode
  split <;> simp

theorem fields_wire (V K : Nat) : ∀ (hs : List Input), (hs.map encField).flatten.length ≤ V →
    (hs.map encField).flatten.length ≤ K →
    BlockWire (Bnd V K) (hs.map fieldRep) (hs.map encField).flatten
  | [], _, _ => rfl
  | i :: hs, hV, hK => by
    simp only [List.map_cons, List.flatten_cons, List.length_append] at hV hK ⊢
    exact ⟨encField i, _, rfl, encField_wire i (by omega) (by omega),
      fields_wire V K hs (by omega) (by omega)⟩

theorem mem_zip_map_self {α β : Type} (g : α → β) :
    ∀ (l : List α) (p : β × α), p ∈ (l.map g).zip l → p = (g p.2, p.2)
  | [], _, h => by simp at h
  | x :: xs, p, h => by
    simp only [List.map_cons, List.zip_cons_cons, List.mem_cons] at h
    rcases h with rfl | h
    · rfl
    · exact mem_zip_map_self g xs p h

/-- The contexts in which a pending reduction can be signaled: the reduction
is at most the protocol limit and below the current maximum. -/
def Fits (c : Ctx) : Prop := ∀ m, c.pendingMin = some m → m ≤ c.limit ∧ m < c.maxSize

theorem encBlock_wire (c : Ctx) (hc : Fits c) (hs : List Input) :
    BlockWire (Bnd ((encBlock c hs).length + c.limit) (encBlock c hs).length)
      (encReps c hs) (encBlock c hs) := by
  unfold encBlock encReps sizeReps sizeBytes
  cases hp : c.pendingMin with
  | none =>
    simp only [List.nil_append]
    exact fields_wire _ _ hs (by omega) (Nat.le_refl _)
  | some m =>
    simp only [List.singleton_append]
    refine ⟨PrefixInt.rfcEncode P5 1 m, _, rfl, ⟨rfcEncode_wire P5 1 m (by unfold PrefixInt.FlagsFit; decide), ?_, ?_⟩, ?_⟩
    · have := (hc m hp).1; omega
    · simp only [List.length_append]; omega
    · exact blockWire_mono (fun _ _ _ ⟨a, b⟩ => ⟨by simp only [List.length_append] at *; omega,
        by simp only [List.length_append] at *; omega⟩) _ _
        (fields_wire _ _ hs (Nat.le_refl _) (Nat.le_refl _))

theorem run_cons (c : Ctx) (r : Rep) (rs : List Rep) (o : Option Decoded) (c' : Ctx)
    (h : step c r = some (o, c')) :
    run c (r :: rs) = (run c' rs).map (fun p => (o.toList ++ p.1, p.2)) := by
  cases hr : run c' rs <;> simp [run, h, hr]

theorem step_field (c : Ctx) (i : Input) :
    step c (fieldRep i) = some (some ⟨i.field, i.neverIndexed⟩, c) := by
  obtain ⟨f, b⟩ := i
  cases b <;> rfl

theorem run_fields (c : Ctx) : ∀ hs : List Input,
    run c (hs.map fieldRep) = some (hs.map (fun i => (⟨i.field, i.neverIndexed⟩ : Decoded)), c)
  | [] => rfl
  | i :: hs => by
    rw [List.map_cons, run_cons c _ _ _ c (step_field c i), run_fields c hs]
    rfl

/-- What the encoder's block leaves the context at. -/
def encNext (c : Ctx) : Ctx :=
  match c.pendingMin with
  | some m => { c with maxSize := m, table := evictTo m c.table }.endBlock
  | none => c.endBlock

theorem run_encReps (c : Ctx) (hc : Fits c) (hs : List Input) :
    ∃ c₁, run c (encReps c hs) =
      some (hs.map (fun i => (⟨i.field, i.neverIndexed⟩ : Decoded)), c₁) ∧ encNext c = c₁.endBlock := by
  unfold encReps sizeReps encNext
  cases hp : c.pendingMin with
  | none => exact ⟨c, by simpa using run_fields c hs, rfl⟩
  | some m =>
    have hm := (hc m hp).1
    refine ⟨{ c with maxSize := m, table := evictTo m c.table }, ?_, rfl⟩
    have hs1 : step c (.sizeUpdate m) = some (none, { c with maxSize := m, table := evictTo m c.table }) := by
      simp only [step, ite_eq_left hm]
    rw [List.singleton_append, run_cons c _ _ _ _ hs1, run_fields]
    rfl

/-- Satisfiable, the encoder rule: in every context where a pending reduction
can be signaled, the encoder's block is one `EncoderAllowed` permits, for
every header list. -/
theorem encBlock_allowed (c : Ctx) (hc : Fits c) (hs : List Input) :
    EncoderAllowed c hs (encBlock c hs) (encNext c) := by
  obtain ⟨c₁, hr, hn⟩ := run_encReps c hc hs
  refine ⟨encReps c hs, blockWire_mono (weaker_any _) _ _ (encBlock_wire c hc hs), ?_, ?_, ?_,
    _, c₁, hr, hn, by simp, ?_⟩
  · refine ⟨sizeReps c, hs.map fieldRep, rfl, ?_, ?_⟩
    · intro r hr
      unfold sizeReps at hr
      split at hr <;> simp_all [Rep.isSizeUpdate]
    · intro r hr
      obtain ⟨i, -, rfl⟩ := List.mem_map.mp hr
      rfl
  · unfold PendingMet encReps sizeReps
    cases hp : c.pendingMin with
    | none => trivial
    | some m => exact ⟨m, _, rfl, Nat.le_refl _⟩
  · have : (hs.map fieldRep).filter Rep.isSizeUpdate = [] := by
      rw [List.filter_eq_nil_iff]
      intro r hr
      obtain ⟨i, -, rfl⟩ := List.mem_map.mp hr
      simp [fieldRep, Rep.isSizeUpdate]
    unfold encReps sizeReps
    split <;> simp [List.filter_cons, this, Rep.isSizeUpdate]
  · intro p hp
    rw [mem_zip_map_self _ hs p hp]
    exact ⟨rfl, id⟩

/-- The encoder that sends nothing fails for every non-empty header list. -/
theorem silentEncoder_fails (c c' : Ctx) (i : Input) (hs : List Input) :
    ¬ EncoderAllowed c (i :: hs) [] c' := by
  rintro ⟨rs, w, uf, -, -, out, c₁, hr, -, hl, -⟩
  cases rs with
  | nil =>
    simp only [run, Option.some.injEq, Prod.mk.injEq] at hr
    rw [← hr.1] at hl
    simp at hl
  | cons r rs =>
    obtain ⟨a, b, he, ha, -⟩ := w
    have := Reference.repWire_ne_nil ha
    cases a with
    | nil => exact this rfl
    | cons _ _ => simp at he

/-! ## Reachable contexts, and never stuck -/

/-- The contexts one side of a connection can be in: the initial context,
and whatever a protocol limit change (§4.2) or a decoded block leaves. -/
inductive Reachable : Ctx → Prop
  | initial (n : Nat) : Reachable (Ctx.initial n)
  | setLimit {c : Ctx} (n : Nat) : Reachable c → Reachable (c.setLimit n)
  | block {c c' : Ctx} {L : Limits} {strict : Bool} {bs : Bytes} {hs : List Decoded} :
      Reachable c → Decodes L strict c bs hs c' → Reachable c'

theorem Reachable.fits {c : Ctx} (h : Reachable c) : Fits c := by
  induction h with
  | initial n => intro m hm; simp [Ctx.initial] at hm
  | @setLimit c n _ ih =>
    intro m hm
    simp only [Ctx.setLimit] at hm ⊢
    split at hm
    · rename_i hlt
      simp only [Option.some.injEq] at hm
      subst hm
      cases hp : c.pendingMin with
      | none => simp; omega
      | some m' => simp; omega
    · rename_i hge
      have := ih m hm
      omega
  | block _ hd _ =>
    obtain ⟨_, _, _, c₁, _, rfl⟩ := hd
    intro m hm
    simp [Ctx.endBlock] at hm

/-- The encoder's block fits limits of its own length plus the protocol
limit, and decodes under any such limits. -/
theorem encBlock_decodes (c : Ctx) (hc : Fits c) (hs : List Input) (L : Limits)
    (hL : ∀ u, (encBlock c hs).length + c.limit ≤ L.maxValue u ∧
      (encBlock c hs).length ≤ L.maxOctets u) :
    ∃ out, Decodes L true c (encBlock c hs) out (encNext c) ∧
      out.map Decoded.field = hs.map Input.field ∧
      ∀ p ∈ out.zip hs, p.2.neverIndexed = true → p.1.neverIndexed = true := by
  have hw : BlockWire L.policy (encReps c hs) (encBlock c hs) :=
    blockWire_mono (fun u _ _ ⟨a, b⟩ => ⟨by have := (hL u).1; omega, by have := (hL u).2; omega⟩)
      _ _ (encBlock_wire c hc hs)
  obtain ⟨rs, -, uf, pm, -, out, c₁, hr, hn, hl, hz⟩ := encBlock_allowed c hc hs
  obtain ⟨c₂, hr2, hn2⟩ := run_encReps c hc hs
  refine ⟨hs.map (fun i => (⟨i.field, i.neverIndexed⟩ : Decoded)),
    ⟨encReps c hs, hw, fun _ => ⟨?_, ?_⟩, c₂, hr2, hn2⟩, by simp, ?_⟩
  · refine ⟨sizeReps c, hs.map fieldRep, rfl, ?_, ?_⟩
    · intro r hr
      unfold sizeReps at hr
      split at hr <;> simp_all [Rep.isSizeUpdate]
    · intro r hr
      obtain ⟨i, -, rfl⟩ := List.mem_map.mp hr
      rfl
  · unfold PendingMet encReps sizeReps
    cases hp : c.pendingMin with
    | none => trivial
    | some m => exact ⟨m, _, rfl, Nat.le_refl _⟩
  · intro p hp hn
    rw [mem_zip_map_self _ hs p hp]
    exact hn

/-- Never stuck. In every context reachable from the start, every header list
can be sent, and the block is decoded, under limits that admit it, to that
header list and the context the encoder moved to. -/
theorem never_stuck {c : Ctx} (hc : Reachable c) (hs : List Input) :
    ∃ bs c', EncoderAllowed c hs bs c' ∧ ∃ L : Limits, ∃ out, Decodes L true c bs out c' ∧
      out.map Decoded.field = hs.map Input.field :=
  ⟨encBlock c hs, encNext c, encBlock_allowed c hc.fits hs,
    ⟨fun _ => (encBlock c hs).length + c.limit, fun _ => (encBlock c hs).length⟩,
    by
      obtain ⟨out, hd, hf, -⟩ := encBlock_decodes c hc.fits hs
        ⟨fun _ => (encBlock c hs).length + c.limit, fun _ => (encBlock c hs).length⟩
        (fun _ => ⟨Nat.le_refl _, Nat.le_refl _⟩)
      exact ⟨out, hd, hf⟩⟩

/-! ## Satisfiable: one representation (§6) -/

/-- The writer: each representation that has an encoding, written with raw
strings and literal names as given. -/
def refWriter : Rep → Option Bytes
  | .indexed 0 => none
  | .indexed i => some (PrefixInt.rfcEncode P7 1 i)
  | .literal _ (.index 0) _ => none
  | .literal k (.index i) v =>
    some (PrefixInt.rfcEncode ⟨k.prefixBits, by cases k <;> decide, by cases k <;> decide⟩
      k.pattern i ++ encStr v)
  | .literal k (.literal nm) v =>
    some (PrefixInt.rfcEncode ⟨k.prefixBits, by cases k <;> decide, by cases k <;> decide⟩
      k.pattern 0 ++ encStr nm ++ encStr v)
  | .sizeUpdate m => some (PrefixInt.rfcEncode P5 1 m)

theorem encStr_any (s : Bytes) : StrWire anyInt s (encStr s) :=
  strWire_mono (weaker_any _) (encStr_wire s (Nat.le_refl _) (Nat.le_refl _))

theorem litFits (k : LitKind) :
    PrefixInt.FlagsFit ⟨k.prefixBits, by cases k <;> decide, by cases k <;> decide⟩ k.pattern := by
  cases k <;> (unfold PrefixInt.FlagsFit; decide)

theorem refWriter_sound (r : Rep) (bs : Bytes) (h : refWriter r = some bs) : RepWire anyInt r bs := by
  match r, h with
  | .indexed (i + 1), h =>
    simp only [refWriter, Option.some.injEq] at h
    subst h
    exact ⟨by omega, rfcEncode_wire P7 1 _ (by unfold PrefixInt.FlagsFit; decide), trivial⟩
  | .literal k (.index (i + 1)) v, h =>
    simp only [refWriter, Option.some.injEq] at h
    subst h
    exact ⟨by omega, _, _, rfl, ⟨rfcEncode_wire _ _ _ (litFits k), trivial⟩, encStr_any v⟩
  | .literal k (.literal nm) v, h =>
    simp only [refWriter, Option.some.injEq] at h
    subst h
    exact ⟨_, _, _, rfl, ⟨rfcEncode_wire _ _ _ (litFits k), trivial⟩, encStr_any nm, encStr_any v⟩
  | .sizeUpdate m, h =>
    simp only [refWriter, Option.some.injEq] at h
    subst h
    exact ⟨rfcEncode_wire P5 1 m (by unfold PrefixInt.FlagsFit; decide), trivial⟩

theorem refWriter_complete (r : Rep) (h : ∃ bs, RepWire anyInt r bs) : (refWriter r).isSome = true := by
  obtain ⟨bs, w⟩ := h
  match r, w with
  | .indexed 0, w => exact absurd rfl w.1
  | .indexed (_ + 1), _ => rfl
  | .literal _ (.index 0) _, w => exact absurd rfl w.1
  | .literal _ (.index (_ + 1)) _, _ => rfl
  | .literal _ (.literal _) _, _ => rfl
  | .sizeUpdate _, _ => rfl

end Hpack.Properties
