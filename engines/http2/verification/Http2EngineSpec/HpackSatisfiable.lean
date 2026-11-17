import Http2EngineSpec.HpackEncoding
import Http2EngineSpec.HuffmanSatisfiable

namespace Http2Spec.Interface.Satisfiable.HpackWitness

open Hpack

theorem contShape (bs : Bytes) (h : ContShape bs) : PrefixInt.isContList bs = true := by
  induction bs with
  | nil => exact False.elim h
  | cons b bs ih =>
    cases bs with
    | nil => simpa [ContShape, PrefixInt.isContList, PrefixInt.contFlag] using h
    | cons c cs =>
      simp only [ContShape] at h
      simp only [PrefixInt.isContList, Bool.and_eq_true]
      exact ⟨by simpa [PrefixInt.contFlag] using h.1, ih h.2⟩

theorem intRep (N : PrefixInt.PrefixSize) (hi v : Nat) (bs : Bytes)
    (h : IntWire N.n hi v bs) : PrefixInt.Represents N bs v := by
  cases bs with
  | nil => exact False.elim h
  | cons b bs =>
    simp only [IntWire] at h
    split at h
    · obtain ⟨_, hb, rfl⟩ := h
      have hv : PrefixInt.prefixBits N b = v := hb
      rw [← hv]
      exact .inPrefix b (by simpa [PrefixInt.PrefixSize.maxPrefix, hv] using ‹v < _›)
    · obtain ⟨_, hb, hc, hv⟩ := h
      have he : N.maxPrefix + PrefixInt.contValue bs = v := by
        dsimp [PrefixInt.PrefixSize.maxPrefix]
        dsimp [contValue] at hv
        omega
      rw [← he]
      exact .extended b bs hb (contShape bs hc)

theorem int_unique (N : PrefixInt.PrefixSize) {hi hj v w : Nat} {a b x y : Bytes}
    (ha : IntWire N.n hi v a) (hb : IntWire N.n hj w b) (he : a ++ x = b ++ y) :
    a = b ∧ v = w ∧ x = y := by
  obtain ⟨hab, hvw⟩ := PrefixInt.represents_prefix_unique N (intRep N hi v a ha)
    (intRep N hj w b hb) he
  subst b
  exact ⟨rfl, hvw, List.append_cancel_left he⟩

theorem int_head {n hi v : Nat} {bs : Bytes} (h : IntWire n hi v bs) :
    ∃ b rest, bs = b :: rest ∧ b.toNat / 2 ^ n = hi := by
  cases bs with
  | nil => exact False.elim h
  | cons b rest => exact ⟨b, rest, rfl, h.1⟩

theorem int_high {n hi hj v w : Nat} {bs : Bytes}
    (h : IntWire n hi v bs) (h' : IntWire n hj w bs) : hi = hj := by
  cases bs with
  | nil => exact False.elim h
  | cons _ _ => exact h.1.symm.trans h'.1

theorem str_unique {P Q : IntPolicy} {s t a b x y : Bytes}
    (ha : StrWire P s a) (hb : StrWire Q t b) (he : a ++ x = b ++ y) :
    a = b ∧ s = t ∧ x = y := by
  obtain ⟨h, len, hdr, data, rfl, hw, hd, hs⟩ := ha
  obtain ⟨h', len', hdr', data', rfl, hw', hd', hs'⟩ := hb
  rw [List.append_assoc, List.append_assoc] at he
  obtain ⟨hh, hl, htail⟩ := int_unique ⟨7, by decide, by decide⟩ hw.1 hw'.1 he
  subst hdr'
  have hf := int_high hw.1 hw'.1
  have hflag : h = h' := by cases h <;> cases h' <;> simp_all
  subst h'
  have hlen : data.length = data'.length := hd.trans (hl.trans hd'.symm)
  obtain ⟨hdata, hrest⟩ := List.append_inj htail hlen
  subst data'
  refine ⟨rfl, ?_, hrest⟩
  cases h with
  | false => exact hs.symm.trans hs'
  | true => exact Fictionet.Spec.Huffman.Satisfiable.decode_unique hs hs'

def tag (b : UInt8) : Nat :=
  if 128 ≤ b.toNat then 0 else if 64 ≤ b.toNat then 1
  else if 32 ≤ b.toNat then 2 else if 16 ≤ b.toNat then 3 else 4

def repTag : Rep → Nat
  | .indexed _ => 0
  | .literal .incremental _ _ => 1
  | .sizeUpdate _ => 2
  | .literal .neverIndexed _ _ => 3
  | .literal .withoutIndexing _ _ => 4

theorem int_tag {n hi : Nat} {b : UInt8}
    (hc : b.toNat / 2 ^ n = hi)
    (hn : (n = 7 ∧ hi = 1) ∨ (n = 6 ∧ hi = 1) ∨
      (n = 5 ∧ hi = 1) ∨ (n = 4 ∧ hi = 1) ∨ (n = 4 ∧ hi = 0)) :
    tag b = if n = 7 then 0 else if n = 6 then 1 else if n = 5 then 2
      else if hi = 1 then 3 else 4 := by
  rcases hn with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    simp only [tag, Nat.reducePow, Nat.reduceEqDiff, ↓reduceIte] at * <;>
    (repeat' first | omega | split)

theorem wire_tag (P : IntPolicy) (r : Rep) (a rest : Bytes) (h : RepWire P r a) :
    ∃ b tail, a ++ rest = b :: tail ∧ tag b = repTag r := by
  have fromInt (n hi v : Nat) (x y : Bytes) (hx : IntWire n hi v x)
      (hn : (n = 7 ∧ hi = 1) ∨ (n = 6 ∧ hi = 1) ∨
        (n = 5 ∧ hi = 1) ∨ (n = 4 ∧ hi = 1) ∨ (n = 4 ∧ hi = 0)) :
      ∃ b tail, x ++ y = b :: tail ∧ tag b =
        if n = 7 then 0 else if n = 6 then 1 else if n = 5 then 2 else if hi = 1 then 3 else 4 := by
    obtain ⟨b, t, rfl, hc⟩ := int_head hx
    refine ⟨b, t ++ y, rfl, ?_⟩
    exact int_tag hc hn
  cases r with
  | indexed i => exact fromInt 7 1 i a rest h.2.1 (by simp)
  | sizeUpdate m => exact fromInt 5 1 m a rest h.1 (by simp)
  | literal k src v =>
    have heq : (if k.prefixBits = 7 then 0 else if k.prefixBits = 6 then 1
        else if k.prefixBits = 5 then 2 else if k.pattern = 1 then 3 else 4) =
        repTag (.literal k src v) := by cases k <;> rfl
    cases src with
    | index i =>
      obtain ⟨_, x, y, rfl, hx, _⟩ := h
      rw [List.append_assoc]
      simpa [heq] using fromInt k.prefixBits k.pattern i x (y ++ rest) hx.1
        (by cases k <;> simp [LitKind.prefixBits, LitKind.pattern])
    | literal nm =>
      obtain ⟨x, y, z, rfl, hx, _, _⟩ := h
      rw [List.append_assoc, List.append_assoc]
      simpa [heq] using fromInt k.prefixBits k.pattern 0 x (y ++ z ++ rest) hx
        (by cases k <;> simp [LitKind.prefixBits, LitKind.pattern])

theorem literal_unique {P Q : IntPolicy} (k : LitKind) {src dst : NameSrc}
    {v w a b x y : Bytes} (ha : RepWire P (.literal k src v) a)
    (hb : RepWire Q (.literal k dst w) b) (he : a ++ x = b ++ y) :
    a = b ∧ src = dst ∧ v = w ∧ x = y := by
  let N : PrefixInt.PrefixSize := ⟨k.prefixBits, by cases k <;> decide, by cases k <;> decide⟩
  cases src with
  | index i =>
    obtain ⟨hi, ai, av, rfl, hai, hav⟩ := ha
    cases dst with
    | index j =>
      obtain ⟨hj, bi, bv, rfl, hbi, hbv⟩ := hb
      rw [List.append_assoc, List.append_assoc] at he
      obtain ⟨rfl, rfl, htail⟩ := int_unique N hai.1 hbi.1 he
      obtain ⟨rfl, rfl, rfl⟩ := str_unique hav hbv htail
      exact ⟨rfl, rfl, rfl, rfl⟩
    | literal nm =>
      obtain ⟨bi, bn, bv, rfl, hbi, _, _⟩ := hb
      simp only [List.append_assoc] at he
      have hzero := (int_unique N hai.1 hbi he).2.1
      exact False.elim (hi hzero)
  | literal nm =>
    obtain ⟨ai, an, av, rfl, hai, han, hav⟩ := ha
    cases dst with
    | index j =>
      obtain ⟨hj, bi, bv, rfl, hbi, _⟩ := hb
      simp only [List.append_assoc] at he
      have hzero := (int_unique N hai hbi.1 he).2.1
      exact False.elim (hj hzero.symm)
    | literal nm' =>
      obtain ⟨bi, bn, bv, rfl, hbi, hbn, hbv⟩ := hb
      simp only [List.append_assoc] at he
      obtain ⟨rfl, _, htail⟩ := int_unique N hai hbi he
      obtain ⟨rfl, rfl, hsuffix⟩ := str_unique han hbn htail
      obtain ⟨rfl, rfl, rfl⟩ := str_unique hav hbv hsuffix
      exact ⟨rfl, rfl, rfl, rfl⟩

theorem wire_unique {P Q : IntPolicy} {r s : Rep} {a b x y : Bytes}
    (ha : RepWire P r a) (hb : RepWire Q s b) (he : a ++ x = b ++ y) :
    a = b ∧ r = s ∧ x = y := by
  obtain ⟨c, cs, hc, ht⟩ := wire_tag P r a x ha
  obtain ⟨d, ds, hd, hu⟩ := wire_tag Q s b y hb
  have hcd : c = d := by have := hc.symm.trans (he.trans hd); exact (List.cons.inj this).1
  have htag : repTag r = repTag s := ht.symm.trans (hcd ▸ hu)
  cases r with
  | indexed i =>
    cases s with
    | indexed j =>
      obtain ⟨rfl, rfl, rfl⟩ := int_unique ⟨7, by decide, by decide⟩ ha.2.1 hb.2.1 he
      exact ⟨rfl, rfl, rfl⟩
    | sizeUpdate _ => contradiction
    | literal k _ _ => cases k <;> simp [repTag] at htag
  | sizeUpdate m =>
    cases s with
    | sizeUpdate n =>
      obtain ⟨rfl, rfl, rfl⟩ := int_unique ⟨5, by decide, by decide⟩ ha.1 hb.1 he
      exact ⟨rfl, rfl, rfl⟩
    | indexed _ => contradiction
    | literal k _ _ => cases k <;> simp [repTag] at htag
  | literal k src v =>
    cases s with
    | indexed _ => cases k <;> simp [repTag] at htag
    | sizeUpdate _ => cases k <;> simp [repTag] at htag
    | literal l dst w =>
      have hkl : k = l := by cases k <;> cases l <;> simp_all [repTag]
      subst l
      obtain ⟨rfl, rfl, rfl, rfl⟩ := literal_unique k ha hb he
      exact ⟨rfl, rfl, rfl⟩

noncomputable def readRep (L : Limits) (_started : Bool) (bs : Bytes) : Interface.ReadResult := by
  classical
  exact if h : ∃ r a rest, bs = a ++ rest ∧ RepWire L.policy r a then
    .rep h.choose h.choose_spec.choose_spec.choose
  else if ∃ ext r, RepWire L.policy r (bs ++ ext) then .more else .error .text

def repBytes : Rep → Bytes
  | .indexed i => intEnc 7 1 i
  | .literal k (.index i) v => intEnc k.prefixBits k.pattern i ++ strEnc v
  | .literal k (.literal nm) v => intEnc k.prefixBits k.pattern 0 ++ strEnc nm ++ strEnc v
  | .sizeUpdate m => intEnc 5 1 m

def writeRep (r : Rep) : Option Bytes :=
  match r with
  | .indexed 0 | .literal _ (.index 0) _ => none
  | _ => some (repBytes r)

noncomputable def codec : Interface.Codec := ⟨readRep, writeRep⟩

theorem literal_int (k : LitKind) (v : Nat) :
    IntWire k.prefixBits k.pattern v (intEnc k.prefixBits k.pattern v) := by
  apply intEnc_wire
  · cases k <;> decide
  · cases k <;> decide

theorem write_sound (r : Rep) (bs : Bytes) (h : writeRep r = some bs) :
    RepWire anyInt r bs := by
  cases r with
  | indexed i =>
    cases i with
    | zero => simp [writeRep] at h
    | succ i =>
      simp only [writeRep, Option.some.injEq] at h
      subst bs
      exact ⟨by omega, intEnc_wire 7 1 _ (by decide) (by decide), trivial⟩
  | sizeUpdate m =>
    simp only [writeRep, Option.some.injEq] at h
    subst bs
    exact ⟨intEnc_wire 5 1 _ (by decide) (by decide), trivial⟩
  | literal k src v =>
    cases src with
    | index i =>
      cases i with
      | zero => simp [writeRep] at h
      | succ i =>
        simp only [writeRep, Option.some.injEq] at h
        subst bs
        exact ⟨by omega, _, _, rfl, ⟨literal_int k _, trivial⟩, strEnc_wire v⟩
    | literal nm =>
      simp only [writeRep, Option.some.injEq] at h
      subst bs
      exact ⟨_, _, _, rfl, literal_int k _, strEnc_wire nm, strEnc_wire v⟩

theorem codec_obligations : Interface.Obligations codec where
  read L started bs := by
    classical
    simp only [codec, readRep]
    split
    · rename_i h
      exact ⟨h.choose_spec.choose, h.choose_spec.choose_spec.choose_spec⟩
    · rename_i h
      split
      · rename_i hc
        exact ⟨h, hc⟩
      · rename_i hc
        rintro ⟨ext, r, a, rest, he, hw, _⟩
        rcases List.append_eq_append_iff.mp he with ⟨z, hz, _⟩ | ⟨z, hz, _⟩
        · exact hc ⟨z, r, hz ▸ hw⟩
        · exact h ⟨r, a, z, hz, hw⟩
  readComplete L started r a rest hw _ := by
    classical
    have hx : ∃ r a' rest', a ++ rest = a' ++ rest' ∧ RepWire L.policy r a' :=
      ⟨r, a, rest, rfl, hw⟩
    simp only [codec, readRep, dite_eq_left hx]
    have hs := hx.choose_spec.choose_spec.choose_spec
    obtain ⟨_, hr, ht⟩ := wire_unique hw hs.2 hs.1
    simp only [Interface.ReadResult.rep.injEq]
    exact ⟨hr.symm, ht.symm⟩
  writeSound := write_sound
  writeComplete r h := by
    cases r with
    | indexed i =>
      cases i with
      | zero => obtain ⟨bs, hw⟩ := h; exact False.elim (hw.1 rfl)
      | succ i => rfl
    | literal k src v =>
      cases src with
      | index i =>
        cases i with
        | zero => obtain ⟨bs, hw⟩ := h; exact False.elim (hw.1 rfl)
        | succ i => rfl
      | literal _ => rfl
    | sizeUpdate _ => rfl

#print axioms codec_obligations

def exampleLimits : Limits := ⟨fun _ => 2 ^ 64 - 1, fun _ => 16⟩

theorem indexed_wire : RepWire exampleLimits.policy (.indexed 2) [0x82] := by
  unfold RepWire IntIn Limits.policy exampleLimits
  decide +kernel

theorem reads_indexed : codec.readRep exampleLimits false [0x82, 0xff] =
    .rep (.indexed 2) [0xff] :=
  codec_obligations.readComplete exampleLimits false (.indexed 2) [0x82] [0xff]
    indexed_wire (by simp [Interface.Placed])

theorem writes_literal :
    codec.writeRep (.literal .neverIndexed (.literal (ascii "secret")) (ascii "value")) =
      some ([0x10, 6] ++ ascii "secret" ++ [5] ++ ascii "value") := by
  decide +kernel

theorem reads_huffman :
    codec.readRep exampleLimits false
      [0, 0, 0x8c, 0xf1, 0xe3, 0xc2, 0xe5, 0xf2, 0x3a, 0x6b, 0xa0, 0xab, 0x90, 0xf4, 0xff] =
      .rep (.literal .withoutIndexing (.literal []) (ascii "www.example.com")) [] := by
  apply codec_obligations.readComplete exampleLimits false
    (.literal .withoutIndexing (.literal []) (ascii "www.example.com"))
    [0, 0, 0x8c, 0xf1, 0xe3, 0xc2, 0xe5, 0xf2, 0x3a, 0x6b, 0xa0, 0xab, 0x90, 0xf4, 0xff] []
  · refine ⟨[0], [0], _, rfl, by decide +kernel, ?_, ?_⟩
    · exact ⟨false, 0, [0], [], rfl,
        by unfold IntIn Limits.policy exampleLimits; decide +kernel, rfl, rfl⟩
    · refine ⟨true, 12, [0x8c], _, rfl,
        by unfold IntIn Limits.policy exampleLimits; decide +kernel, rfl, ?_⟩
      exact (Fictionet.Spec.Huffman.huffmanDecodesTo_iff_encodes _ _).2 (by decide +kernel)
  · simp [Interface.Placed]

theorem waits_at_boundary : codec.readRep exampleLimits false [] = .more := by
  classical
  have hn : ¬ ∃ r a rest, [] = a ++ rest ∧ RepWire exampleLimits.policy r a := by
    rintro ⟨r, a, rest, he, hw⟩
    obtain ⟨b, tail, h, _⟩ := wire_tag _ r a rest hw
    rw [← he] at h
    cases h
  have hc : ∃ ext r, RepWire exampleLimits.policy r ([] ++ ext) :=
    ⟨[0x82], .indexed 2, indexed_wire⟩
  simp only [codec, readRep, dite_eq_right hn, ite_eq_left hc]

#print axioms reads_indexed
#print axioms writes_literal
#print axioms reads_huffman
#print axioms waits_at_boundary

end Http2Spec.Interface.Satisfiable.HpackWitness
