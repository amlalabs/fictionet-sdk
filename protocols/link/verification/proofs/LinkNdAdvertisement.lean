import CodecMeaning.Parts
import CodecMeaning.Fields
import CodecMeaning.RecordRead
import FictionetProtoLink

open Aeneas Aeneas.Std Result
open fictionet_codec fictionet_proto_link CodecInputProofs Wire CodecMeaning
open CodecMeaning.Parts

namespace LinkNdAdvertisement

local notation "Fields" => ndp.fixed.Advertisement.Insts.Fictionet_codecLayoutFieldsFlawSeenParts
local notation "Layout" =>
  ndp.fixed.Advertisement.Insts.Fictionet_codecLayoutLayoutAAdvertisementFlawRecordAdvertisementFlawSeenPartsSeqPutUintBe1SeqPutUintBe1SeqPutUintBe2SeqPutUintBe1SeqPutUintBe1SeqPutUintBe2SeqPutUintBe4PutUintBe4Flaw
local notation "Wires" =>
  ndp.fixed.Advertisement.Insts.Fictionet_codecLayoutWritesPairU8PairU8PairIntU16BePairU8PairU8PairIntU16BePairIntU32BePairIntU32BeTupleFlawSeenPartsPairU8PairU8PairU16PairU8PairU8PairU16PairU32PairU32Tuple

abbrev Seen := ndp.fixed.Advertisement.CODEC.Seen
abbrev Parts := ndp.fixed.Advertisement.CODEC.Parts

def kind : Field error.Flaw Seen Parts :=
  u8Field (core.convert.FromSame error.Flaw) id (fun s v => { s with kind := v }) (fun _ => none)
    (fun p => p.1) (fun p v => (v, p.2))
def code : Field error.Flaw Seen Parts :=
  u8Field (core.convert.FromSame error.Flaw) id (fun s v => { s with code := v }) (fun _ => none)
    (fun p => p.2.1) (fun p v => (p.1, (v, p.2.2)))
def checksum : Field error.Flaw Seen Parts :=
  u16Field (core.convert.FromSame error.Flaw) id (fun s v => { s with checksum := v })
    (fun _ => none) (fun p => p.2.2.1) (fun p v => (p.1, (p.2.1, (v, p.2.2.2))))
def hop_limit : Field error.Flaw Seen Parts :=
  u8Field (core.convert.FromSame error.Flaw) id (fun s v => { s with hop_limit := v })
    (fun _ => none) (fun p => p.2.2.2.1)
    (fun p v => (p.1, (p.2.1, (p.2.2.1, (v, p.2.2.2.2)))))
def flags : Field error.Flaw Seen Parts :=
  u8Field (core.convert.FromSame error.Flaw) id (fun s v => { s with flags := v })
    (fun _ => none) (fun p => p.2.2.2.2.1)
    (fun p v => (p.1, (p.2.1, (p.2.2.1, (p.2.2.2.1, (v, p.2.2.2.2.2))))))
def lifetime : Field error.Flaw Seen Parts :=
  u16Field (core.convert.FromSame error.Flaw) id (fun s v => { s with lifetime := v })
    (fun _ => none) (fun p => p.2.2.2.2.2.1)
    (fun p v => (p.1, (p.2.1, (p.2.2.1, (p.2.2.2.1, (p.2.2.2.2.1,
      (v, p.2.2.2.2.2.2)))))))
def reachable : Field error.Flaw Seen Parts :=
  u32Field (core.convert.FromSame error.Flaw) id (fun s v => { s with reachable := v })
    (fun _ => none) (fun p => p.2.2.2.2.2.2.1)
    (fun p v => (p.1, (p.2.1, (p.2.2.1, (p.2.2.2.1, (p.2.2.2.2.1,
      (p.2.2.2.2.2.1, (v, p.2.2.2.2.2.2.2))))))))
def retrans : Field error.Flaw Seen Parts :=
  u32Field (core.convert.FromSame error.Flaw) id (fun s v => { s with retrans := v })
    (fun _ => none) (fun p => p.2.2.2.2.2.2.2.1)
    (fun p v => (p.1, (p.2.1, (p.2.2.1, (p.2.2.2.1, (p.2.2.2.2.1,
      (p.2.2.2.2.2.1, (p.2.2.2.2.2.2.1, (v, ())))))))))

def fields : List (Field error.Flaw Seen Parts) :=
  [kind, code, checksum, hop_limit, flags, lifetime, reachable, retrans]
def nothing : Seen := ndp.fixed.Advertisement.Insts.Fictionet_codecLayoutFieldsFlawSeenParts.NOTHING
def value (s : Seen) : ndp.fixed.Advertisement :=
  ⟨s.kind, s.code, s.checksum, s.hop_limit, s.flags, s.lifetime, s.reachable, s.retrans⟩

theorem laws_eq (i : Nat) (f : Field error.Flaw Seen Parts) (hf : fields[i]? = some f) :
    f.Laws Refusals.flaw := by
  have hl : ∀ {P : Type} (get : Parts → P) put, (∀ pt p, get (put pt p) = p) →
      (∀ pt, put pt (get pt) = pt) → (∀ pt p q, put (put pt p) q = put pt q) → Lens get put :=
    fun _ _ a b c => ⟨a, b, c⟩
  rcases i with _ | _ | _ | _ | _ | _ | _ | _ | i <;> simp [fields] at hf <;> subst hf
  · exact u8_laws _ _ (from_same _) _ _ _ _ _ (hl _ _ (fun _ _ => rfl) (fun _ => rfl) (fun _ _ _ => rfl))
  · exact u8_laws _ _ (from_same _) _ _ _ _ _ (hl _ _ (fun _ _ => rfl) (fun _ => rfl) (fun _ _ _ => rfl))
  · exact u16_laws _ _ (from_same _) _ _ _ _ _ (hl _ _ (fun _ _ => rfl) (fun _ => rfl) (fun _ _ _ => rfl))
  · exact u8_laws _ _ (from_same _) _ _ _ _ _ (hl _ _ (fun _ _ => rfl) (fun _ => rfl) (fun _ _ _ => rfl))
  · exact u8_laws _ _ (from_same _) _ _ _ _ _ (hl _ _ (fun _ _ => rfl) (fun _ => rfl) (fun _ _ _ => rfl))
  · exact u16_laws _ _ (from_same _) _ _ _ _ _ (hl _ _ (fun _ _ => rfl) (fun _ => rfl) (fun _ _ _ => rfl))
  · exact u32_laws _ _ (from_same _) _ _ _ _ _ (hl _ _ (fun _ _ => rfl) (fun _ => rfl) (fun _ _ _ => rfl))
  · exact u32_laws _ _ (from_same _) _ _ _ _ _ (hl _ _ (fun _ _ => rfl) (fun _ => rfl) (fun _ _ _ => rfl))

theorem settle_eq (i : Nat) (f : Field error.Flaw Seen Parts) (hf : fields[i]? = some f)
    (R : layout.Record ndp.fixed.Advertisement error.Flaw Seen Parts)
    (ending : Bool) (ha : R.at.val = i) :
    (Fields).settle_field R ending = settleAt f Refusals.flaw R ending := by
  obtain ⟨a, u, b, lf, sn, pt, o⟩ := R
  simp only at ha
  rcases i with _ | _ | _ | _ | _ | _ | _ | _ | i <;> simp [fields] at hf <;> subst hf <;>
    simp [ndp.fixed.Advertisement.Insts.Fictionet_codecLayoutFieldsFlawSeenParts.settle_field,
      settleAt, kind, code, checksum, hop_limit, flags, lifetime, reachable, retrans, u8Field, u16Field, u32Field,
      Role.boundary, moved, lift, ha,
      at_place a 0#isize 0 (by simp) (by omega),
      at_place a 1#isize 1 (by simp) (by omega),
      at_place a 2#isize 2 (by simp) (by omega),
      at_place a 3#isize 3 (by simp) (by omega),
      at_place a 4#isize 4 (by simp) (by omega),
      at_place a 5#isize 5 (by simp) (by omega),
      at_place a 6#isize 6 (by simp) (by omega),
      at_place a 7#isize 7 (by simp) (by omega)] <;>
    apply congrArg (Std.bind _) <;> funext x <;> obtain ⟨r, p⟩ := x <;>
    rcases r with (_ | v) | e <;> simp [uintOf_self]

theorem full_at_eq (i : Nat) (f : Field error.Flaw Seen Parts) (hf : fields[i]? = some f)
    (pt : Parts) (a : Usize) (ha : a.val = i) :
    (Fields).PartsInst.full_at pt a = f.L.parseBytewiseInst.full (f.get pt) := by
  show ndp.fixed.Advertisement.CODEC.Parts.Insts.Fictionet_codecLayoutParts.full_at pt a = _
  unfold ndp.fixed.Advertisement.CODEC.Parts.Insts.Fictionet_codecLayoutParts.full_at
  revert a
  rcases i with _ | _ | _ | _ | _ | _ | _ | _ | i <;> simp [fields] at hf <;> subst hf <;>
    repeat' first | exact full_at_here _ _ _ _ _ rfl |
      dsimp only [Pair.Insts.Fictionet_codecLayoutParts] | apply full_at_there

theorem byte_at_eq (i : Nat) (f : Field error.Flaw Seen Parts) (hf : fields[i]? = some f)
    (pt : Parts) (a : Usize) (x : U8) (ha : a.val = i) :
    (Fields).PartsInst.byte_at pt a x =
      Std.bind (f.L.parseBytewiseInst.byte (f.get pt) x) (fun p => ok (f.put pt p)) := by
  show ndp.fixed.Advertisement.CODEC.Parts.Insts.Fictionet_codecLayoutParts.byte_at pt a x = _
  unfold ndp.fixed.Advertisement.CODEC.Parts.Insts.Fictionet_codecLayoutParts.byte_at
  simp only [Std.bind_pure]
  revert a
  rcases i with _ | _ | _ | _ | _ | _ | _ | _ | i <;> simp [fields] at hf <;> subst hf <;>
    repeat' first | exact byte_at_here _ _ _ _ _ _ (fun _ => rfl) |
      (intro _; rfl) | dsimp only [Pair.Insts.Fictionet_codecLayoutParts] |
      apply byte_at_there

theorem run_at_eq (i : Nat) (f : Field error.Flaw Seen Parts) (hf : fields[i]? = some f)
    (pt : Parts) (a : Usize) (bytes : Slice U8) (used limit : Usize) (ha : a.val = i) :
    (Fields).PartsInst.run_at pt a bytes used limit =
      Std.bind (layout.run_part f.L.parseBytewiseInst (f.get pt) bytes used limit)
        (fun np => ok (np.1, f.put pt np.2)) := by
  show ndp.fixed.Advertisement.CODEC.Parts.Insts.Fictionet_codecLayoutParts.run_at pt a bytes used limit = _
  unfold ndp.fixed.Advertisement.CODEC.Parts.Insts.Fictionet_codecLayoutParts.run_at
  rw [bind_pair_ok]
  change _ = Std.bind _ (runOk _)
  revert a
  rcases i with _ | _ | _ | _ | _ | _ | _ | _ | i <;> simp [fields] at hf <;> subst hf <;>
    repeat' first | exact run_at_here _ _ _ _ _ _ _ _ (fun _ => rfl) |
      (intro _; rfl) | dsimp only [Pair.Insts.Fictionet_codecLayoutParts] |
      apply run_at_there

theorem later_eq (i : Nat) (f : Field error.Flaw Seen Parts) (j : Nat)
    (g : Field error.Flaw Seen Parts) (hf : fields[i]? = some f)
    (hg : fields[j]? = some g) (hij : i < j) (pt : Parts) (p : f.P) :
    g.get (f.put pt p) = g.get pt := by
  rcases i with _ | _ | _ | _ | _ | _ | _ | _ | i <;> simp [fields] at hf <;> subst hf <;>
    rcases j with _ | _ | _ | _ | _ | _ | _ | _ | j <;> simp [fields] at hg <;>
    first | omega | (subst hg; rfl)

theorem done_eq : (Fields).DONE = ok 8#usize := by
  simp [ndp.fixed.Advertisement.Insts.Fictionet_codecLayoutFieldsFlawSeenParts.DONE, lift]
  rfl

theorem covered_eq : (Fields).COVERED = ok 0#u64 := by
  simp [ndp.fixed.Advertisement.Insts.Fictionet_codecLayoutFieldsFlawSeenParts.COVERED,
    lift, zero_shl_u32]

theorem parts_eq : (Fields).parts = ok ((uintStart U8 1#usize,
    (uintStart U8 1#usize, (uintStart U16 2#usize,
      (uintStart U8 1#usize, (uintStart U8 1#usize,
      (uintStart U16 2#usize, (uintStart U32 4#usize,
      (uintStart U32 4#usize, ())))))))) : Parts) := by
  simp [ndp.fixed.Advertisement.Insts.Fictionet_codecLayoutFieldsFlawSeenParts.parts,
    CodecMeaning.int16_be_parser, CodecMeaning.int32_be_parser, CodecMeaning.u8_parser, uintStart]

theorem first_nothing (f : Field error.Flaw Seen Parts) (hf : fields[0]? = some f)
    (p2 p3 : f.P) (hs : f.parser.stop f.start = ok (.Ok (), p2))
    (hn : f.parser.next p2 = ok (none, p3)) :
    ∃ p4, f.parser.next p3 = ok (none, p4) := by
  simp [fields] at hf
  subst hf
  exact ⟨p3, CodecMeaning.uint_next_none_repeat 1#usize
    parse.Be.Insts.Fictionet_codecParseEndian
    U8.Insts.Fictionet_codecParseNumber p2 p3 hn⟩

theorem shape : Shape Wires fields value Refusals.flaw nothing where
  fields := laws_eq
  nonempty := by simp [fields]
  first_plain := fun f hf => by simp [fields] at hf; subst hf; rfl
  first_nothing := first_nothing
  done := ⟨8#usize, done_eq, rfl⟩
  covered := ⟨0#u64, covered_eq, covered_none (fun i f hf => by
    rcases i with _ | _ | _ | _ | _ | _ | _ | _ | i <;> simp [fields] at hf <;> subst hf <;> rfl)⟩
  nothing := rfl
  parts := ⟨_, parts_eq, fun i f hf => by
    rcases i with _ | _ | _ | _ | _ | _ | _ | _ | i <;> simp [fields] at hf <;> subst hf <;> rfl⟩
  later := later_eq
  full_at := full_at_eq
  byte_at := byte_at_eq
  run_at := run_at_eq
  settle := settle_eq
  value := fun _ => rfl
  long := rfl

def number (l : Bytes) (i n : Nat) : Nat := beNat ((l.drop i).take n)

def wireValue (l : Bytes) : ndp.fixed.Advertisement :=
  ⟨uintOf .U8 (number l 0 1), uintOf .U8 (number l 1 1),
    uintOf .U16 (number l 2 2), uintOf .U8 (number l 4 1),
    uintOf .U8 (number l 5 1), uintOf .U16 (number l 6 2),
    uintOf .U32 (number l 8 4), uintOf .U32 (number l 12 4)⟩

def wireReads (l : Bytes) : Verdict ndp.fixed.Advertisement error.Flaw :=
  if 16 ≤ l.length then .last (wireValue l) 16
  else .short (if l = [] then .nothing else .refuse .Cut)

set_option linter.unusedSimpArgs false in
theorem reads_eq (l : Bytes) :
    recordReads value Refusals.flaw fields nothing l = wireReads l := by
  have hmax : 16 ≤ Usize.max := by scalar_tac
  have bounds : ∀ i n, beNat ((l.drop i).take n) < 256 ^ n := by
    intro i n
    exact Nat.lt_of_lt_of_le (beNat_lt _)
      (Nat.pow_le_pow_right (by omega) (by simp))
  have m0 : beNat (l.take 1) ≤ 255 := by have := bounds 0 1; simp at this; omega
  have m1 : beNat ((l.drop 1).take 1) ≤ 255 := by have := bounds 1 1; omega
  have m1tail : beNat (l.tail.take 1) ≤ 255 := by simpa using m1
  have m2 : beNat ((l.drop 2).take 2) ≤ 65535 := by have := bounds 2 2; omega
  have m4 : beNat ((l.drop 4).take 1) ≤ 255 := by have := bounds 4 1; omega
  have m5 : beNat ((l.drop 5).take 1) ≤ 255 := by have := bounds 5 1; omega
  have m6 : beNat ((l.drop 6).take 2) ≤ 65535 := by have := bounds 6 2; omega
  have m8 : beNat ((l.drop 8).take 4) ≤ 4294967295 := by have := bounds 8 4; omega
  have m12 : beNat ((l.drop 12).take 4) ≤ 4294967295 := by have := bounds 12 4; omega
  have hm : ∀ k, k ≤ 16 → k ≤ Usize.max := fun _ _ => by omega
  unfold recordReads wireReads
  by_cases h16 : 16 ≤ l.length
  · simp [fields, readFields_nil, readFields_plain, Field.settle_plain, Role.covered,
      kind, code, checksum, hop_limit, flags, lifetime, reachable, retrans,
      u8Field, u16Field, u32Field, uintReads, after, capped,
      h16, hm, m0, m1, m1tail, m2, m4, m5, m6, m8, m12,
      show 1 ≤ l.length by omega, show 1 ≤ l.length - 1 by omega,
      show 2 ≤ l.length - 2 by omega, show 1 ≤ l.length - 4 by omega,
      show 1 ≤ l.length - 5 by omega, show 2 ≤ l.length - 6 by omega,
      show 4 ≤ l.length - 8 by omega, show 4 ≤ l.length - 12 by omega,
      value, wireValue, number]
  · have hlen : l.length ≤ Usize.max := by omega
    by_cases he : l = []
    · subst he
      simp [fields, readFields_nil, readFields_plain, Field.settle_plain, Role.covered,
        kind, u8Field, uintReads, capped, endWith]
    by_cases h1 : 1 ≤ l.length <;> by_cases h2 : 2 ≤ l.length <;>
      by_cases h4 : 4 ≤ l.length <;> by_cases h5 : 5 ≤ l.length <;>
      by_cases h6 : 6 ≤ l.length <;> by_cases h8 : 8 ≤ l.length <;>
      by_cases h12 : 12 ≤ l.length <;> try omega
    all_goals simp [fields, readFields_nil, readFields_plain, Field.settle_plain, Role.covered,
      kind, code, checksum, hop_limit, flags, lifetime, reachable, retrans,
      u8Field, u16Field, u32Field, uintReads, after, capped, endWith, endRest, uintFlaw,
      he, h16, h1, h2, h4, h5, h6, h8, h12, hlen, hm,
      m0, m1, m1tail, m2, m4, m5, m6, m8, m12,
      show (1 ≤ l.length - 1 ↔ 2 ≤ l.length) by omega,
      show (2 ≤ l.length - 2 ↔ 4 ≤ l.length) by omega,
      show (1 ≤ l.length - 4 ↔ 5 ≤ l.length) by omega,
      show (1 ≤ l.length - 5 ↔ 6 ≤ l.length) by omega,
      show (2 ≤ l.length - 6 ↔ 8 ≤ l.length) by omega,
      show (4 ≤ l.length - 8 ↔ 12 ≤ l.length) by omega,
      show ¬ 4 ≤ l.length - 12 by omega]
    all_goals split_ifs <;> rfl

theorem advertisement_reads (s : layout.Record ndp.fixed.Advertisement error.Flaw Seen Parts)
    (hs : (Layout).parser = ok s) :
    (layoutParser Layout).ReadsFrom s wireReads := by
  have h := record_reads Wires fields value Refusals.flaw nothing shape s hs
  rw [show recordReads value Refusals.flaw fields nothing = wireReads from funext reads_eq] at h
  exact h

local notation "Empty" =>
  ndp.fixed.Advertisement.Insts.Fictionet_codecLayoutLayoutAAdvertisementFlawRecordAdvertisementFlawSeenPartsSeqPutUintBe1SeqPutUintBe1SeqPutUintBe2SeqPutUintBe1SeqPutUintBe1SeqPutUintBe2SeqPutUintBe4PutUintBe4Flaw.EMPTY

theorem advertisement_opens :
    ndp.fixed.Advertisement.Insts.Fictionet_codecLayoutWritesPairU8PairU8PairIntU16BePairU8PairU8PairIntU16BePairIntU32BePairIntU32BeTupleFlawSeenPartsPairU8PairU8PairU16PairU8PairU8PairU16PairU32PairU32Tuple.OPENS =
      ok 0#u64 := by
  simp [ndp.fixed.Advertisement.Insts.Fictionet_codecLayoutWritesPairU8PairU8PairIntU16BePairU8PairU8PairIntU16BePairIntU32BePairIntU32BeTupleFlawSeenPartsPairU8PairU8PairU16PairU8PairU8PairU16PairU32PairU32Tuple.OPENS,
    lift, zero_shl_u32]

theorem advertisement_read_sound : ReadSound (Layout).read wireReads := by
  apply Gives.sound
  intro bytes
  show Gives
    (ndp.fixed.Advertisement.Insts.Fictionet_codecLayoutLayoutAAdvertisementFlawRecordAdvertisementFlawSeenPartsSeqPutUintBe1SeqPutUintBe1SeqPutUintBe2SeqPutUintBe1SeqPutUintBe1SeqPutUintBe2SeqPutUintBe4PutUintBe4Flaw.read bytes) _
  unfold ndp.fixed.Advertisement.Insts.Fictionet_codecLayoutLayoutAAdvertisementFlawRecordAdvertisementFlawSeenPartsSeqPutUintBe1SeqPutUintBe1SeqPutUintBe2SeqPutUintBe1SeqPutUintBe1SeqPutUintBe2SeqPutUintBe4PutUintBe4Flaw.read
  rw [advertisement_opens, bind_ok]
  simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  have hsz := record_size_of Wires
    Empty
    ((Empty).kind, ((Empty).code, ((Empty).checksum, ((Empty).hop_limit, ((Empty).flags, ((Empty).lifetime, ((Empty).reachable, ((Empty).retrans, ())))))))) _ rfl
    (wires_pair_size _ _ _ _ _ _ (u8_size (Empty).kind).1
      (wires_pair_size _ _ _ _ _ _ (u8_size (Empty).code).1
        (wires_pair_size _ _ _ _ _ _ (int16_size _ _)
          (wires_pair_size _ _ _ _ _ _ (u8_size (Empty).hop_limit).1
            (wires_pair_size _ _ _ _ _ _ (u8_size (Empty).flags).1
              (wires_pair_size _ _ _ _ _ _ (int16_size _ _)
                (wires_pair_size _ _ _ _ _ _ (int32_size _ _)
                  (wires_pair_size _ _ _ _ _ _ (int32_size _ _) wires_unit_size))))))))
  rw [show ndp.fixed.Advertisement.Insts.Fictionet_codecLayoutLayoutAAdvertisementFlawRecordAdvertisementFlawSeenPartsSeqPutUintBe1SeqPutUintBe1SeqPutUintBe2SeqPutUintBe1SeqPutUintBe1SeqPutUintBe2SeqPutUintBe4PutUintBe4Flaw.size
      Empty =
      layout.record_size Wires Empty from rfl,
    hsz, bind_ok]
  split
  · exact gives_none _
  refine gives_bind
    (pair_read_gives _ _ u8_read_sound (fun _ _ => rfl) bytes 0#usize _ fun n1 =>
      pair_read_gives _ _ u8_read_sound (fun _ _ => rfl) bytes n1 _ fun n2 =>
      pair_read_gives _ _ u16_be_read_sound (fun _ _ => rfl) bytes n2 _ fun n3 =>
      pair_read_gives _ _ u8_read_sound (fun _ _ => rfl) bytes n3 _ fun n4 =>
      pair_read_gives _ _ u8_read_sound (fun _ _ => rfl) bytes n4 _ fun n5 =>
      pair_read_gives _ _ u16_be_read_sound (fun _ _ => rfl) bytes n5 _ fun n6 =>
      pair_read_gives _ _ u32_be_read_sound (fun _ _ => rfl) bytes n6 _ fun n7 =>
      pair_read_gives _ _ u32_be_read_sound (fun _ _ => rfl) bytes n7 _ fun n8 =>
        tuple_read_gives bytes n8)
    (gives_none _) ?_
  rintro ⟨⟨v0, v1, v2, v3, v4, v5, v6, v7, ⟨⟩⟩, e⟩
    ⟨n0, a0, h0, e0, n1, a1, h1, e1,
      n2, a2, h2, e2, n3, a3, h3, e3,
      n4, a4, h4, e4, n5, a5, h5, e5,
      n6, a6, h6, e6, n7, a7, h7, e7, he⟩
  simp only at he h0 h1 h2 h3 h4 h5 h6 h7
  change Gives
    (Std.bind (ndp.fixed.Advertisement.Insts.Fictionet_codecLayoutWritesPairU8PairU8PairIntU16BePairU8PairU8PairIntU16BePairIntU32BePairIntU32BeTupleFlawSeenPartsPairU8PairU8PairU16PairU8PairU8PairU16PairU32PairU32Tuple.from_values
      (v0, (v1, (v2, (v3, (v4, (v5, (v6, (v7, ()))))))))) fun _ => _) _
  rw [show ndp.fixed.Advertisement.Insts.Fictionet_codecLayoutWritesPairU8PairU8PairIntU16BePairU8PairU8PairIntU16BePairIntU32BePairIntU32BeTupleFlawSeenPartsPairU8PairU8PairU16PairU8PairU8PairU16PairU32PairU32Tuple.from_values
      (v0, (v1, (v2, (v3, (v4, (v5, (v6, (v7, ())))))))) =
    ok ({ kind := v0, code := v1, checksum := v2, hop_limit := v3, flags := v4, lifetime := v5, reachable := v6, retrans := v7 } : ndp.fixed.Advertisement) from rfl, bind_ok]
  refine ⟨some (({ kind := v0, code := v1, checksum := v2, hop_limit := v3, flags := v4, lifetime := v5, reachable := v6, retrans := v7 } : ndp.fixed.Advertisement), e), rfl, ?_⟩
  rintro w hw
  simp only [Option.some.injEq] at hw
  subst hw
  rw [← reads_eq]
  have p0 : a0.val = n0.val + (0) := by simp at e0; omega
  have p1 : a1.val = n0.val + (n1.val + (0)) := by omega
  have p2 : a2.val = n0.val + (n1.val + (n2.val + (0))) := by omega
  have p3 : a3.val = n0.val + (n1.val + (n2.val + (n3.val + (0)))) := by omega
  have p4 : a4.val = n0.val + (n1.val + (n2.val + (n3.val + (n4.val + (0))))) := by omega
  have p5 : a5.val = n0.val + (n1.val + (n2.val + (n3.val + (n4.val + (n5.val + (0)))))) := by omega
  have p6 : a6.val = n0.val + (n1.val + (n2.val + (n3.val + (n4.val + (n5.val + (n6.val + (0))))))) := by omega
  have total :
      e.val = n0.val + (n1.val + (n2.val + (n3.val + (n4.val + (n5.val + (n6.val + (n7.val + (0)))))))) := by subst he; omega
  rw [p0] at h1
  rw [p1] at h2
  rw [p2] at h3
  rw [p3] at h4
  rw [p4] at h5
  rw [p5] at h6
  rw [p6] at h7
  have cap : e.val ≤ Usize.max := by
    simpa only [UScalar.rMax_eq_max, UScalar.max_USize_eq] using e.hrBounds
  rw [total] at cap ⊢
  apply recordReads_last _ _ _ _ _ _ _ cap
  unfold fields
  refine readFields_plain_last _ _ _ _ _ _ _ _ _ rfl (fun _ _ => rfl)
    v0 n0.val ?_ rfl _ _ ?_
  · simpa only [kind, code, checksum, hop_limit, flags, lifetime, reachable, retrans, u8Field,
      u16Field, u32Field, show (0#usize : Usize).val = 0 from rfl, List.drop_zero, List.drop_drop,
      Nat.zero_add, Nat.add_zero, Nat.add_assoc] using h0
  refine readFields_plain_last _ _ _ _ _ _ _ _ _ rfl (fun _ _ => rfl)
    v1 n1.val ?_ rfl _ _ ?_
  · simpa only [kind, code, checksum, hop_limit, flags, lifetime, reachable, retrans, u8Field,
      u16Field, u32Field, show (0#usize : Usize).val = 0 from rfl, List.drop_zero, List.drop_drop,
      Nat.zero_add, Nat.add_zero, Nat.add_assoc] using h1
  refine readFields_plain_last _ _ _ _ _ _ _ _ _ rfl (fun _ _ => rfl)
    v2 n2.val ?_ rfl _ _ ?_
  · simpa only [kind, code, checksum, hop_limit, flags, lifetime, reachable, retrans, u8Field,
      u16Field, u32Field, show (0#usize : Usize).val = 0 from rfl, List.drop_zero, List.drop_drop,
      Nat.zero_add, Nat.add_zero, Nat.add_assoc] using h2
  refine readFields_plain_last _ _ _ _ _ _ _ _ _ rfl (fun _ _ => rfl)
    v3 n3.val ?_ rfl _ _ ?_
  · simpa only [kind, code, checksum, hop_limit, flags, lifetime, reachable, retrans, u8Field,
      u16Field, u32Field, show (0#usize : Usize).val = 0 from rfl, List.drop_zero, List.drop_drop,
      Nat.zero_add, Nat.add_zero, Nat.add_assoc] using h3
  refine readFields_plain_last _ _ _ _ _ _ _ _ _ rfl (fun _ _ => rfl)
    v4 n4.val ?_ rfl _ _ ?_
  · simpa only [kind, code, checksum, hop_limit, flags, lifetime, reachable, retrans, u8Field,
      u16Field, u32Field, show (0#usize : Usize).val = 0 from rfl, List.drop_zero, List.drop_drop,
      Nat.zero_add, Nat.add_zero, Nat.add_assoc] using h4
  refine readFields_plain_last _ _ _ _ _ _ _ _ _ rfl (fun _ _ => rfl)
    v5 n5.val ?_ rfl _ _ ?_
  · simpa only [kind, code, checksum, hop_limit, flags, lifetime, reachable, retrans, u8Field,
      u16Field, u32Field, show (0#usize : Usize).val = 0 from rfl, List.drop_zero, List.drop_drop,
      Nat.zero_add, Nat.add_zero, Nat.add_assoc] using h5
  refine readFields_plain_last _ _ _ _ _ _ _ _ _ rfl (fun _ _ => rfl)
    v6 n6.val ?_ rfl _ _ ?_
  · simpa only [kind, code, checksum, hop_limit, flags, lifetime, reachable, retrans, u8Field,
      u16Field, u32Field, show (0#usize : Usize).val = 0 from rfl, List.drop_zero, List.drop_drop,
      Nat.zero_add, Nat.add_zero, Nat.add_assoc] using h6
  refine readFields_plain_last _ _ _ _ _ _ _ _ _ rfl (fun _ _ => rfl)
    v7 n7.val ?_ rfl _ _ ?_
  · simpa only [kind, code, checksum, hop_limit, flags, lifetime, reachable, retrans, u8Field,
      u16Field, u32Field, show (0#usize : Usize).val = 0 from rfl, List.drop_zero, List.drop_drop,
      Nat.zero_add, Nat.add_zero, Nat.add_assoc] using h7
  simp [readFields_nil, value, kind, code, checksum, hop_limit, flags, lifetime, reachable, retrans, u8Field, u16Field, u32Field]

#print axioms advertisement_read_sound

#print axioms shape
#print axioms advertisement_reads

end LinkNdAdvertisement

