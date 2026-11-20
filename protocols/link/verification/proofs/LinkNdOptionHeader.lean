import CodecMeaning.Parts
import FictionetProtoLink
import CodecMeaning.Fields
import CodecMeaning.RecordRead

open Aeneas Aeneas.Std Result
open fictionet_codec fictionet_proto_link CodecInputProofs Wire CodecMeaning
open CodecMeaning.Parts

namespace LinkNdOptionHeader

local notation "Fields" => ndp.option_fixed.OptionHeader.Insts.Fictionet_codecLayoutFieldsFlawSeenParts
local notation "Layout" =>
  ndp.option_fixed.OptionHeader.Insts.Fictionet_codecLayoutLayoutAOptionHeaderFlawRecordOptionHeaderFlawSeenPartsSeqPutUintBe1PutUintBe1Flaw
local notation "Wires" =>
  ndp.option_fixed.OptionHeader.Insts.Fictionet_codecLayoutWritesPairU8PairU8TupleFlawSeenPartsPairU8PairU8Tuple

local notation "HeaderEmpty" => ndp.option_fixed.OptionHeader.Insts.Fictionet_codecLayoutLayoutAOptionHeaderFlawRecordOptionHeaderFlawSeenPartsSeqPutUintBe1PutUintBe1Flaw.EMPTY

abbrev Seen := ndp.option_fixed.OptionHeader.CODEC.Seen
abbrev Parts := ndp.option_fixed.OptionHeader.CODEC.Parts

def kind : Field error.Flaw Seen Parts :=
  u8Field (core.convert.FromSame error.Flaw) id (fun s v => { s with kind := v }) (fun _ => none)
    (fun p => p.1) (fun p v => (v, p.2))
def units : Field error.Flaw Seen Parts :=
  u8Field (core.convert.FromSame error.Flaw) id (fun s v => { s with units := v }) (fun _ => none)
    (fun p => p.2.1) (fun p v => (p.1, (v, ())))
def fields : List (Field error.Flaw Seen Parts) := [kind, units]
def nothing : Seen := ndp.option_fixed.OptionHeader.Insts.Fictionet_codecLayoutFieldsFlawSeenParts.NOTHING
def value (seen : Seen) : ndp.option_fixed.OptionHeader := ⟨seen.kind, seen.units⟩

theorem laws_eq (i : Nat) (f : Field error.Flaw Seen Parts) (hf : fields[i]? = some f) :
    f.Laws Refusals.flaw := by
  have lens : ∀ {P : Type} (get : Parts → P) put, (∀ parts part, get (put parts part) = part) →
      (∀ parts, put parts (get parts) = parts) →
      (∀ parts part other, put (put parts part) other = put parts other) → Lens get put :=
    fun _ _ a b c => ⟨a, b, c⟩
  rcases i with _ | _ | i <;> simp [fields] at hf <;> subst hf
  · exact u8_laws _ _ (from_same _) _ _ _ _ _ (lens _ _ (fun _ _ => rfl) (fun _ => rfl) (fun _ _ _ => rfl))
  · exact u8_laws _ _ (from_same _) _ _ _ _ _ (lens _ _ (fun _ _ => rfl) (fun _ => rfl) (fun _ _ _ => rfl))

theorem settle_eq (i : Nat) (f : Field error.Flaw Seen Parts) (hf : fields[i]? = some f)
    (record : layout.Record ndp.option_fixed.OptionHeader error.Flaw Seen Parts)
    (ending : Bool) (place : record.at.val = i) :
    (Fields).settle_field record ending = settleAt f Refusals.flaw record ending := by
  obtain ⟨a, used, base, left, seen, parts, out⟩ := record
  simp only at place
  rcases i with _ | _ | i <;> simp [fields] at hf <;> subst hf <;>
    simp [ndp.option_fixed.OptionHeader.Insts.Fictionet_codecLayoutFieldsFlawSeenParts.settle_field,
      settleAt, kind, units, u8Field, Role.boundary, moved, lift, place,
      at_place a 0#isize 0 (by simp) (by omega),
      at_place a 1#isize 1 (by simp) (by omega)] <;>
    apply congrArg (Std.bind _) <;> funext pair <;> obtain ⟨result, part⟩ := pair <;>
    rcases result with (_ | v) | e <;> simp [uintOf_self]

theorem full_at_eq (i : Nat) (f : Field error.Flaw Seen Parts) (hf : fields[i]? = some f)
    (parts : Parts) (a : Usize) (place : a.val = i) :
    (Fields).PartsInst.full_at parts a = f.L.parseBytewiseInst.full (f.get parts) := by
  show ndp.option_fixed.OptionHeader.CODEC.Parts.Insts.Fictionet_codecLayoutParts.full_at parts a = _
  unfold ndp.option_fixed.OptionHeader.CODEC.Parts.Insts.Fictionet_codecLayoutParts.full_at
  revert a
  rcases i with _ | _ | i <;> simp [fields] at hf <;> subst hf <;>
    repeat' first | exact full_at_here _ _ _ _ _ rfl |
      dsimp only [Pair.Insts.Fictionet_codecLayoutParts] | apply full_at_there

theorem byte_at_eq (i : Nat) (f : Field error.Flaw Seen Parts) (hf : fields[i]? = some f)
    (parts : Parts) (a : Usize) (byte : U8) (place : a.val = i) :
    (Fields).PartsInst.byte_at parts a byte =
      Std.bind (f.L.parseBytewiseInst.byte (f.get parts) byte) (fun p => ok (f.put parts p)) := by
  show ndp.option_fixed.OptionHeader.CODEC.Parts.Insts.Fictionet_codecLayoutParts.byte_at parts a byte = _
  unfold ndp.option_fixed.OptionHeader.CODEC.Parts.Insts.Fictionet_codecLayoutParts.byte_at
  simp only [Std.bind_pure]
  revert a
  rcases i with _ | _ | i <;> simp [fields] at hf <;> subst hf <;>
    repeat' first | exact byte_at_here _ _ _ _ _ _ (fun _ => rfl) |
      (intro _; rfl) | dsimp only [Pair.Insts.Fictionet_codecLayoutParts] | apply byte_at_there

theorem run_at_eq (i : Nat) (f : Field error.Flaw Seen Parts) (hf : fields[i]? = some f)
    (parts : Parts) (a : Usize) (bytes : Slice U8) (used limit : Usize) (place : a.val = i) :
    (Fields).PartsInst.run_at parts a bytes used limit =
      Std.bind (layout.run_part f.L.parseBytewiseInst (f.get parts) bytes used limit)
        (fun next => ok (next.1, f.put parts next.2)) := by
  show ndp.option_fixed.OptionHeader.CODEC.Parts.Insts.Fictionet_codecLayoutParts.run_at parts a bytes used limit = _
  unfold ndp.option_fixed.OptionHeader.CODEC.Parts.Insts.Fictionet_codecLayoutParts.run_at
  rw [bind_pair_ok]
  change _ = Std.bind _ (runOk _)
  revert a
  rcases i with _ | _ | i <;> simp [fields] at hf <;> subst hf <;>
    repeat' first | exact run_at_here _ _ _ _ _ _ _ _ (fun _ => rfl) |
      (intro _; rfl) | dsimp only [Pair.Insts.Fictionet_codecLayoutParts] | apply run_at_there

theorem later_eq (i : Nat) (f : Field error.Flaw Seen Parts) (j : Nat)
    (g : Field error.Flaw Seen Parts) (hf : fields[i]? = some f)
    (hg : fields[j]? = some g) (before : i < j) (parts : Parts) (p : f.P) :
    g.get (f.put parts p) = g.get parts := by
  rcases i with _ | _ | i <;> simp [fields] at hf <;> subst hf <;>
    rcases j with _ | _ | j <;> simp [fields] at hg <;>
    first | omega | (subst hg; rfl)

theorem done_eq : (Fields).DONE = ok 2#usize := by
  simp [ndp.option_fixed.OptionHeader.Insts.Fictionet_codecLayoutFieldsFlawSeenParts.DONE, lift]
  rfl

theorem covered_eq : (Fields).COVERED = ok 0#u64 := by
  simp [ndp.option_fixed.OptionHeader.Insts.Fictionet_codecLayoutFieldsFlawSeenParts.COVERED,
    lift, zero_shl_u32]

theorem parts_eq : (Fields).parts = ok ((uintStart U8 1#usize, (uintStart U8 1#usize, ())) : Parts) := by
  simp [ndp.option_fixed.OptionHeader.Insts.Fictionet_codecLayoutFieldsFlawSeenParts.parts,
    CodecMeaning.u8_parser, uintStart]

theorem first_nothing (f : Field error.Flaw Seen Parts) (hf : fields[0]? = some f)
    (p2 p3 : f.P) (stopped : f.parser.stop f.start = ok (.Ok (), p2))
    (next : f.parser.next p2 = ok (none, p3)) :
    ∃ p4, f.parser.next p3 = ok (none, p4) := by
  simp [fields] at hf
  subst hf
  exact ⟨p3, CodecMeaning.uint_next_none_repeat 1#usize
    parse.Be.Insts.Fictionet_codecParseEndian U8.Insts.Fictionet_codecParseNumber p2 p3 next⟩

theorem shape : Shape Wires fields value Refusals.flaw nothing where
  fields := laws_eq
  nonempty := by simp [fields]
  first_plain := fun f hf => by simp [fields] at hf; subst hf; rfl
  first_nothing := first_nothing
  done := ⟨2#usize, done_eq, rfl⟩
  covered := ⟨0#u64, covered_eq, covered_none (fun i f hf => by
    rcases i with _ | _ | i <;> simp [fields] at hf <;> subst hf <;> rfl)⟩
  nothing := rfl
  parts := ⟨_, parts_eq, fun i f hf => by
    rcases i with _ | _ | i <;> simp [fields] at hf <;> subst hf <;> rfl⟩
  later := later_eq
  full_at := full_at_eq
  byte_at := byte_at_eq
  run_at := run_at_eq
  settle := settle_eq
  value := fun _ => rfl
  long := rfl

def wireValue (bytes : Bytes) : ndp.option_fixed.OptionHeader :=
  ⟨uintOf .U8 (beNat (bytes.take 1)), uintOf .U8 (beNat (bytes.drop 1 |>.take 1))⟩

def wireReads (bytes : Bytes) : Verdict ndp.option_fixed.OptionHeader error.Flaw :=
  if 2 ≤ bytes.length then .last (wireValue bytes) 2
  else .short (if bytes = [] then .nothing else .refuse .Cut)

set_option linter.unusedSimpArgs false in
theorem reads_eq (bytes : Bytes) :
    recordReads value Refusals.flaw fields nothing bytes = wireReads bytes := by
  have bounds : ∀ i n, beNat ((bytes.drop i).take n) < 256 ^ n := by
    intro i n
    exact Nat.lt_of_lt_of_le (beNat_lt _)
      (Nat.pow_le_pow_right (by omega) (by simp))
  have firstBound : beNat (bytes.take 1) ≤ 255 := by have := bounds 0 1; simp at this; omega
  have secondBound : beNat ((bytes.drop 1).take 1) ≤ 255 := by have := bounds 1 1; omega
  have tailBound : beNat (bytes.tail.take 1) ≤ 255 := by simpa using secondBound
  have native : ∀ n, n ≤ 2 → n ≤ Usize.max := by intro n _; scalar_tac
  unfold recordReads wireReads
  by_cases full : 2 ≤ bytes.length
  · simp [fields, readFields_nil, readFields_plain, Field.settle_plain, Role.covered,
      kind, units, u8Field, uintReads, after, capped, full, native,
      firstBound, secondBound, tailBound, show 1 ≤ bytes.length by omega,
      show 1 ≤ bytes.length - 1 by omega, value, wireValue]
  · have short : bytes.length ≤ Usize.max := by scalar_tac
    by_cases empty : bytes = []
    · subst empty
      simp [fields, readFields_nil, readFields_plain, Field.settle_plain, Role.covered,
        kind, u8Field, uintReads, capped, endWith]
    have one : 1 ≤ bytes.length := by
      cases bytes with
      | nil => exact absurd rfl empty
      | cons _ _ => simp
    simp [fields, readFields_nil, readFields_plain, Field.settle_plain, Role.covered,
      kind, units, u8Field, uintReads, after, capped, endWith, endRest, uintFlaw,
      empty, full, one, short, native, firstBound, secondBound, tailBound,
      show ¬ 1 ≤ bytes.length - 1 by omega]
    all_goals split_ifs <;> rfl

theorem header_reads (state : layout.Record ndp.option_fixed.OptionHeader error.Flaw Seen Parts)
    (start : (Layout).parser = ok state) :
    (layoutParser Layout).ReadsFrom state wireReads := by
  have reads := record_reads Wires fields value Refusals.flaw nothing shape state start
  rw [show recordReads value Refusals.flaw fields nothing = wireReads from funext reads_eq] at reads
  exact reads

#print axioms shape
theorem header_opens : ndp.option_fixed.OptionHeader.Insts.Fictionet_codecLayoutWritesPairU8PairU8TupleFlawSeenPartsPairU8PairU8Tuple.OPENS = ok 0#u64 := by
  simp [ndp.option_fixed.OptionHeader.Insts.Fictionet_codecLayoutWritesPairU8PairU8TupleFlawSeenPartsPairU8PairU8Tuple.OPENS, lift, zero_shl_u32]

theorem header_read_sound : ReadSound (Layout).read wireReads := by
  apply Gives.sound
  intro bytes
  show Gives (ndp.option_fixed.OptionHeader.Insts.Fictionet_codecLayoutLayoutAOptionHeaderFlawRecordOptionHeaderFlawSeenPartsSeqPutUintBe1PutUintBe1Flaw.read bytes) _
  unfold ndp.option_fixed.OptionHeader.Insts.Fictionet_codecLayoutLayoutAOptionHeaderFlawRecordOptionHeaderFlawSeenPartsSeqPutUintBe1PutUintBe1Flaw.read
  rw [header_opens, bind_ok]
  simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  have hsz := record_size_of Wires HeaderEmpty
    ((HeaderEmpty).kind, ((HeaderEmpty).units, ())) _ rfl
    (wires_pair_size _ _ _ _ _ _ (u8_size (HeaderEmpty).kind).1
      (wires_pair_size _ _ _ _ _ _ (u8_size (HeaderEmpty).units).1
      wires_unit_size))
  rw [show ndp.option_fixed.OptionHeader.Insts.Fictionet_codecLayoutLayoutAOptionHeaderFlawRecordOptionHeaderFlawSeenPartsSeqPutUintBe1PutUintBe1Flaw.size
      HeaderEmpty =
      layout.record_size Wires HeaderEmpty from rfl,
    hsz, bind_ok]
  split
  · exact gives_none _
  refine gives_bind
    (pair_read_gives _ _ u8_read_sound (fun _ _ => rfl) bytes 0#usize _ fun a0 =>
        pair_read_gives _ _ u8_read_sound (fun _ _ => rfl) bytes a0 _ fun a1 =>
          tuple_read_gives bytes a1)
    (gives_none _) ?_
  rintro ⟨⟨v0, v1, ⟨⟩⟩, e⟩
    ⟨n0, a0, h0, e0, n1, a1, h1, e1, he⟩
  simp only at he h0 h1
  change Gives (Std.bind (ndp.option_fixed.OptionHeader.Insts.Fictionet_codecLayoutWritesPairU8PairU8TupleFlawSeenPartsPairU8PairU8Tuple.from_values (v0, (v1, ()))) fun _ => _) _
  rw [show ndp.option_fixed.OptionHeader.Insts.Fictionet_codecLayoutWritesPairU8PairU8TupleFlawSeenPartsPairU8PairU8Tuple.from_values (v0, (v1, ())) = ok ({ kind := v0, units := v1 } : ndp.option_fixed.OptionHeader) from rfl, bind_ok]
  refine ⟨some (({ kind := v0, units := v1 } : ndp.option_fixed.OptionHeader), e), rfl, ?_⟩
  rintro w hw
  simp only [Option.some.injEq] at hw
  subst hw
  rw [← reads_eq]
  have p0 : a0.val = n0.val := by simp at e0; omega
  have total : e.val = n0.val + (n1.val + (0)) := by subst he; omega
  rw [p0] at h1
  rw [total]
  apply recordReads_last _ _ _ _ _ _ _ (by scalar_tac)
  unfold fields
  refine readFields_plain_last _ _ _ _ _ _ _ _ _ rfl (fun _ _ => rfl)
    v0 n0.val ?_ rfl _ _ ?_
  · simpa only [kind, units, u8Field, show (0#usize : Usize).val = 0 from rfl, List.drop_drop, Nat.zero_add, Nat.add_assoc, List.drop_zero] using h0
  refine readFields_plain_last _ _ _ _ _ _ _ _ _ rfl (fun _ _ => rfl)
    v1 n1.val ?_ rfl _ _ ?_
  · simpa only [kind, units, u8Field, show (0#usize : Usize).val = 0 from rfl, List.drop_drop, Nat.zero_add, Nat.add_assoc, List.drop_zero] using h1
  simp [readFields_nil, value, kind, units, u8Field]

#print axioms header_read_sound

#print axioms header_reads

end LinkNdOptionHeader
