import CodecMeaning.Parts
import FictionetProtoLink
import CodecMeaning.Fields
import CodecMeaning.RecordRead

open Aeneas Aeneas.Std Result
open fictionet_codec fictionet_proto_link CodecInputProofs Wire CodecMeaning
open CodecMeaning.Parts

namespace LinkEthTag

local notation "Fields" => ethernet.Tag.Insts.Fictionet_codecLayoutFieldsFlawSeenParts
local notation "Layout" =>
  ethernet.Tag.Insts.Fictionet_codecLayoutLayoutATagFlawRecordTagFlawSeenPartsSeqPutUintBe2PutUintBe2Flaw
local notation "Wires" =>
  ethernet.Tag.Insts.Fictionet_codecLayoutWritesPairIntU16BePairIntU16BeTupleFlawSeenPartsPairU16PairU16Tuple

local notation "TagEmpty" => ethernet.Tag.Insts.Fictionet_codecLayoutLayoutATagFlawRecordTagFlawSeenPartsSeqPutUintBe2PutUintBe2Flaw.EMPTY

abbrev Seen := ethernet.Tag.CODEC.Seen
abbrev Parts := ethernet.Tag.CODEC.Parts

def control : Field error.Flaw Seen Parts :=
  u16Field (core.convert.FromSame error.Flaw) id (fun s v => { s with control := v }) (fun _ => none)
    (fun p => p.1) (fun p v => (v, p.2))
def lengthType : Field error.Flaw Seen Parts :=
  u16Field (core.convert.FromSame error.Flaw) id (fun s v => { s with length_type := v }) (fun _ => none)
    (fun p => p.2.1) (fun p v => (p.1, (v, ())))
def fields : List (Field error.Flaw Seen Parts) := [control, lengthType]
def nothing : Seen := ethernet.Tag.Insts.Fictionet_codecLayoutFieldsFlawSeenParts.NOTHING
def value (s : Seen) : ethernet.Tag := ⟨s.control, s.length_type⟩

theorem laws_eq (i : Nat) (f : Field error.Flaw Seen Parts) (hf : fields[i]? = some f) :
    f.Laws Refusals.flaw := by
  have hl : ∀ {P : Type} (get : Parts → P) put, (∀ pt p, get (put pt p) = p) →
      (∀ pt, put pt (get pt) = pt) → (∀ pt p q, put (put pt p) q = put pt q) → Lens get put :=
    fun _ _ a b c => ⟨a, b, c⟩
  rcases i with _ | _ | i <;> simp [fields] at hf <;> subst hf
  · exact u16_laws _ _ (from_same _) _ _ _ _ _ (hl _ _ (fun _ _ => rfl) (fun _ => rfl) (fun _ _ _ => rfl))
  · exact u16_laws _ _ (from_same _) _ _ _ _ _ (hl _ _ (fun _ _ => rfl) (fun _ => rfl) (fun _ _ _ => rfl))

theorem settle_eq (i : Nat) (f : Field error.Flaw Seen Parts) (hf : fields[i]? = some f)
    (R : layout.Record ethernet.Tag error.Flaw Seen Parts) (ending : Bool) (ha : R.at.val = i) :
    (Fields).settle_field R ending = settleAt f Refusals.flaw R ending := by
  obtain ⟨a, u, b, lf, sn, pt, o⟩ := R
  simp only at ha
  rcases i with _ | _ | i <;> simp [fields] at hf <;> subst hf <;>
    simp [ethernet.Tag.Insts.Fictionet_codecLayoutFieldsFlawSeenParts.settle_field, settleAt,
      control, lengthType, u16Field, Role.boundary, moved, lift, ha,
      at_place a 0#isize 0 (by simp) (by omega), at_place a 1#isize 1 (by simp) (by omega)] <;>
    apply congrArg (Std.bind _) <;> funext x <;> obtain ⟨r, p⟩ := x <;>
    rcases r with (_ | v) | e <;> simp [uintOf_self]

theorem full_at_eq (i : Nat) (f : Field error.Flaw Seen Parts) (hf : fields[i]? = some f)
    (pt : Parts) (a : Usize) (ha : a.val = i) :
    (Fields).PartsInst.full_at pt a = f.L.parseBytewiseInst.full (f.get pt) := by
  show ethernet.Tag.CODEC.Parts.Insts.Fictionet_codecLayoutParts.full_at pt a = _
  unfold ethernet.Tag.CODEC.Parts.Insts.Fictionet_codecLayoutParts.full_at
  revert a
  rcases i with _ | _ | i <;> simp [fields] at hf <;> subst hf <;>
    repeat' first | exact full_at_here _ _ _ _ _ rfl | dsimp only [Pair.Insts.Fictionet_codecLayoutParts] |
      apply full_at_there

theorem byte_at_eq (i : Nat) (f : Field error.Flaw Seen Parts) (hf : fields[i]? = some f)
    (pt : Parts) (a : Usize) (x : U8) (ha : a.val = i) :
    (Fields).PartsInst.byte_at pt a x =
      Std.bind (f.L.parseBytewiseInst.byte (f.get pt) x) (fun p => ok (f.put pt p)) := by
  show ethernet.Tag.CODEC.Parts.Insts.Fictionet_codecLayoutParts.byte_at pt a x = _
  unfold ethernet.Tag.CODEC.Parts.Insts.Fictionet_codecLayoutParts.byte_at
  simp only [Std.bind_pure]
  revert a
  rcases i with _ | _ | i <;> simp [fields] at hf <;> subst hf <;>
    repeat' first | exact byte_at_here _ _ _ _ _ _ (fun _ => rfl) | (intro _; rfl) |
      dsimp only [Pair.Insts.Fictionet_codecLayoutParts] | apply byte_at_there

theorem run_at_eq (i : Nat) (f : Field error.Flaw Seen Parts) (hf : fields[i]? = some f)
    (pt : Parts) (a : Usize) (bytes : Slice U8) (used limit : Usize) (ha : a.val = i) :
    (Fields).PartsInst.run_at pt a bytes used limit =
      Std.bind (layout.run_part f.L.parseBytewiseInst (f.get pt) bytes used limit)
        (fun np => ok (np.1, f.put pt np.2)) := by
  show ethernet.Tag.CODEC.Parts.Insts.Fictionet_codecLayoutParts.run_at pt a bytes used limit = _
  unfold ethernet.Tag.CODEC.Parts.Insts.Fictionet_codecLayoutParts.run_at
  rw [bind_pair_ok]
  change _ = Std.bind _ (runOk _)
  revert a
  rcases i with _ | _ | i <;> simp [fields] at hf <;> subst hf <;>
    repeat' first | exact run_at_here _ _ _ _ _ _ _ _ (fun _ => rfl) | (intro _; rfl) |
      dsimp only [Pair.Insts.Fictionet_codecLayoutParts] | apply run_at_there

theorem later_eq (i : Nat) (f : Field error.Flaw Seen Parts) (j : Nat) (g : Field error.Flaw Seen Parts)
    (hf : fields[i]? = some f) (hg : fields[j]? = some g) (hij : i < j) (pt : Parts) (p : f.P) :
    g.get (f.put pt p) = g.get pt := by
  rcases i with _ | _ | i <;> simp [fields] at hf <;> subst hf <;>
    rcases j with _ | _ | j <;> simp [fields] at hg <;>
    first | omega | (subst hg; rfl)

theorem tag_done : (Fields).DONE = ok 2#usize := by
  simp [ethernet.Tag.Insts.Fictionet_codecLayoutFieldsFlawSeenParts.DONE, lift]
  rfl

theorem tag_covered : (Fields).COVERED = ok 0#u64 := by
  simp [ethernet.Tag.Insts.Fictionet_codecLayoutFieldsFlawSeenParts.COVERED, lift, zero_shl_u32]

theorem tag_parts : (Fields).parts =
    ok ((uintStart U16 2#usize, (uintStart U16 2#usize, ())) : Parts) := by
  simp [ethernet.Tag.Insts.Fictionet_codecLayoutFieldsFlawSeenParts.parts,
    layout.IntU16E.Insts.Fictionet_codecLayoutLayoutAU16FlawUintEU162PutUintE2UintError.parser,
    parse.Uint.new, uintStart]

theorem first_nothing (f : Field error.Flaw Seen Parts) (hf : fields[0]? = some f) (p2 p3 : f.P)
    (hs : f.parser.stop f.start = ok (.Ok (), p2)) (hn : f.parser.next p2 = ok (none, p3)) :
    ∃ p4, f.parser.next p3 = ok (none, p4) := by
  simp [fields] at hf
  subst hf
  simp [Field.parser, layoutParser, control, u16Field, uintStart,
    parse.Uint.Insts.Fictionet_codecParseParseTUintError.end] at hs
  obtain ⟨_, hp⟩ := Prod.mk.inj hs
  subst hp
  simp [Field.parser, layoutParser, control, u16Field,
    parse.Uint.Insts.Fictionet_coreSourceResultFedUintError.next,
    core.option.Option.take] at hn ⊢
  obtain ⟨_, hp⟩ := Prod.mk.inj hn
  subst hp
  simp

theorem tag_shape : Shape Wires fields value Refusals.flaw nothing where
  fields := laws_eq
  nonempty := by simp [fields]
  first_plain := fun f hf => by simp [fields] at hf; subst hf; rfl
  first_nothing := first_nothing
  done := ⟨2#usize, tag_done, rfl⟩
  covered := ⟨0#u64, tag_covered, covered_none (fun i f hf => by
    rcases i with _ | _ | i <;> simp [fields] at hf <;> subst hf <;> rfl)⟩
  nothing := rfl
  parts := ⟨_, tag_parts, fun i f hf => by
    rcases i with _ | _ | i <;> simp [fields] at hf <;> subst hf <;> rfl⟩
  later := later_eq
  full_at := full_at_eq
  byte_at := byte_at_eq
  run_at := run_at_eq
  settle := settle_eq
  value := fun _ => rfl
  long := rfl

def tagValue (l : Bytes) : ethernet.Tag :=
  ⟨uintOf .U16 (beNat (l.take 2)), uintOf .U16 (beNat ((l.drop 2).take 2))⟩

def tagReads (l : Bytes) : Verdict ethernet.Tag error.Flaw :=
  if 4 ≤ l.length then .last (tagValue l) 4
  else .short (if l = [] then .nothing else .refuse .Cut)

theorem reads_eq (l : Bytes) : recordReads value Refusals.flaw fields nothing l = tagReads l := by
  have hmax : 4 ≤ Usize.max := by scalar_tac
  have m0 : beNat (l.take 2) ≤ 65535 := by
    have := Nat.lt_of_lt_of_le (beNat_lt (l.take 2))
      (Nat.pow_le_pow_right (show 1 ≤ 256 by omega) (show (l.take 2).length ≤ 2 by simp))
    omega
  have m2 : beNat ((l.drop 2).take 2) ≤ 65535 := by
    have := Nat.lt_of_lt_of_le (beNat_lt ((l.drop 2).take 2))
      (Nat.pow_le_pow_right (show 1 ≤ 256 by omega) (show ((l.drop 2).take 2).length ≤ 2 by simp))
    omega
  by_cases h4 : 4 ≤ l.length
  · simp [recordReads, fields, readFields_nil, readFields_plain,
      control, lengthType, u16Field, uintReads, after, capped, tagReads, h4,
      show 2 ≤ l.length by omega, show 2 ≤ l.length - 2 by omega,
      hmax, m0, m2, value, tagValue]
  · by_cases h2 : 2 ≤ l.length <;> by_cases he : l = [] <;>
      simp [recordReads, fields, readFields_plain, control, lengthType,
        u16Field, uintReads, after, capped, endWith, endRest, tagReads, h4, h2, he, m0,
        show l.length ≤ Usize.max by omega, show ¬ 2 ≤ l.length - 2 by omega, uintFlaw]
    all_goals split_ifs <;> rfl

theorem tag_reads (s : layout.Record ethernet.Tag error.Flaw Seen Parts)
    (hs : (Layout).parser = ok s) : (layoutParser Layout).ReadsFrom s tagReads := by
  have h := record_reads Wires fields value Refusals.flaw nothing tag_shape s hs
  rw [show recordReads value Refusals.flaw fields nothing = tagReads from funext reads_eq] at h
  exact h

theorem tag_opens : ethernet.Tag.Insts.Fictionet_codecLayoutWritesPairIntU16BePairIntU16BeTupleFlawSeenPartsPairU16PairU16Tuple.OPENS = ok 0#u64 := by
  simp [ethernet.Tag.Insts.Fictionet_codecLayoutWritesPairIntU16BePairIntU16BeTupleFlawSeenPartsPairU16PairU16Tuple.OPENS, lift, zero_shl_u32]

theorem tag_read_sound : ReadSound (Layout).read tagReads := by
  apply Gives.sound
  intro bytes
  show Gives (ethernet.Tag.Insts.Fictionet_codecLayoutLayoutATagFlawRecordTagFlawSeenPartsSeqPutUintBe2PutUintBe2Flaw.read bytes) _
  unfold ethernet.Tag.Insts.Fictionet_codecLayoutLayoutATagFlawRecordTagFlawSeenPartsSeqPutUintBe2PutUintBe2Flaw.read
  rw [tag_opens, bind_ok]
  simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  have hsz := record_size_of Wires
    TagEmpty
    ((TagEmpty).control,
      ((TagEmpty).length_type, ())) _ rfl
    (wires_pair_size _ _ _ _ _ _ (int16_size _ _)
      (wires_pair_size _ _ _ _ _ _ (int16_size _ _) wires_unit_size))
  rw [show ethernet.Tag.Insts.Fictionet_codecLayoutLayoutATagFlawRecordTagFlawSeenPartsSeqPutUintBe2PutUintBe2Flaw.size
      TagEmpty =
      layout.record_size Wires TagEmpty from rfl,
    hsz, bind_ok]
  split
  · exact gives_none _
  refine gives_bind
    (pair_read_gives _ _ u16_be_read_sound (fun _ _ => rfl) bytes 0#usize _ fun n1 =>
      pair_read_gives _ _ u16_be_read_sound (fun _ _ => rfl) bytes n1 _ fun n2 =>
        tuple_read_gives bytes n2)
    (gives_none _) ?_
  rintro ⟨⟨v0, v1, ⟨⟩⟩, e⟩ ⟨n0, a0, h0, e0, n1, a1, h1, e1, he⟩
  simp only at he h0 h1
  change Gives (Std.bind (ethernet.Tag.Insts.Fictionet_codecLayoutWritesPairIntU16BePairIntU16BeTupleFlawSeenPartsPairU16PairU16Tuple.from_values (v0, (v1, ()))) fun _ => _) _
  rw [show ethernet.Tag.Insts.Fictionet_codecLayoutWritesPairIntU16BePairIntU16BeTupleFlawSeenPartsPairU16PairU16Tuple.from_values (v0, (v1, ())) =
    ok ({ control := v0, length_type := v1 } : ethernet.Tag) from rfl, bind_ok]
  refine ⟨some (({ control := v0, length_type := v1 } : ethernet.Tag), e), rfl, ?_⟩
  rintro w hw
  simp only [Option.some.injEq] at hw
  subst hw
  rw [← reads_eq]
  have p0 : a0.val = n0.val := by simp at e0; omega
  have total : e.val = n0.val + (n1.val + 0) := by subst he; omega
  rw [p0] at h1
  rw [total]
  apply recordReads_last _ _ _ _ _ _ _ (by scalar_tac)
  unfold fields
  refine readFields_plain_last _ _ _ _ _ _ _ _ _ rfl (fun _ _ => rfl)
    v0 n0.val ?_ rfl _ _ ?_
  · simpa only [control, lengthType, u16Field, show (0#usize : Usize).val = 0 from rfl, List.drop_zero] using h0
  refine readFields_plain_last _ _ _ _ _ _ _ _ _ rfl (fun _ _ => rfl)
    v1 n1.val ?_ rfl _ _ ?_
  · simpa only [control, lengthType, u16Field, show (0#usize : Usize).val = 0 from rfl, List.drop_drop, Nat.zero_add] using h1
  simp [readFields_nil, value, control, lengthType, u16Field]

def tagBytes (v : ethernet.Tag) : Bytes :=
  beBytes 2 v.control.val ++ beBytes 2 v.length_type.val

theorem tag_emitter (v : ethernet.Tag) (bytes : Slice U8) :
    EmitsAs (Layout).emitEmitInst ((Layout).emitter v bytes) (.Ok (tagBytes v)) := by
  have h := emits_cons _ id (from_same _) _ _ v.control _ bytes _ _
    (int16_be_emitter v.control bytes)
    (emits_last _ id (from_same _) _ v.length_type bytes _ (int16_be_emitter v.length_type bytes))
  simp only [mapRefusal, thenOutcome] at h
  show EmitsAs _ (ethernet.Tag.Insts.Fictionet_codecLayoutLayoutATagFlawRecordTagFlawSeenPartsSeqPutUintBe2PutUintBe2Flaw.emitter v bytes) _
  unfold ethernet.Tag.Insts.Fictionet_codecLayoutLayoutATagFlawRecordTagFlawSeenPartsSeqPutUintBe2PutUintBe2Flaw.emitter
  simp only [ethernet.Tag.Insts.Fictionet_codecLayoutWritesPairIntU16BePairIntU16BeTupleFlawSeenPartsPairU16PairU16Tuple.values, bind_ok]
  exact h

#print axioms tag_read_sound
#print axioms tag_reads
#print axioms tag_emitter

end LinkEthTag
