import CodecMeaning.Parts
import FictionetProtoLink
import CodecMeaning.Fields
import CodecMeaning.RecordRead

open Aeneas Aeneas.Std Result
open fictionet_codec fictionet_proto_link CodecInputProofs Wire CodecMeaning
open CodecMeaning.Parts

namespace LinkArpHeader

local notation "HeaderFields" => arp.Header.Insts.Fictionet_codecLayoutFieldsFlawSeenParts
local notation "HeaderLayout" =>
  arp.Header.Insts.Fictionet_codecLayoutLayoutAHeaderFlawRecordHeaderFlawSeenPartsSeqPutUintBe2SeqPutUintBe2SeqPutUintBe1SeqPutUintBe1PutUintBe2Flaw
local notation "HeaderWrites" =>
  arp.Header.Insts.Fictionet_codecLayoutWritesPairIntU16BePairIntU16BePairU8PairU8PairIntU16BeTupleFlawSeenPartsPairU16PairU16PairU8PairU8PairU16Tuple

local notation "HeaderEmpty" => arp.Header.Insts.Fictionet_codecLayoutLayoutAHeaderFlawRecordHeaderFlawSeenPartsSeqPutUintBe2SeqPutUintBe2SeqPutUintBe1SeqPutUintBe1PutUintBe2Flaw.EMPTY

abbrev Seen := arp.Header.CODEC.Seen
abbrev Parts := arp.Header.CODEC.Parts

def hardware : Field error.Flaw Seen Parts :=
  u16Field (core.convert.FromSame error.Flaw) id (fun s v => { s with hardware := v }) (fun _ => none)
    (fun p => p.1) (fun p v => (v, p.2))
def protocol : Field error.Flaw Seen Parts :=
  u16Field (core.convert.FromSame error.Flaw) id (fun s v => { s with protocol := v }) (fun _ => none)
    (fun p => p.2.1) (fun p v => (p.1, (v, p.2.2)))
def hardwareLen : Field error.Flaw Seen Parts :=
  u8Field (core.convert.FromSame error.Flaw) id (fun s v => { s with hardware_len := v }) (fun _ => none)
    (fun p => p.2.2.1) (fun p v => (p.1, (p.2.1, (v, p.2.2.2))))
def protocolLen : Field error.Flaw Seen Parts :=
  u8Field (core.convert.FromSame error.Flaw) id (fun s v => { s with protocol_len := v }) (fun _ => none)
    (fun p => p.2.2.2.1) (fun p v => (p.1, (p.2.1, (p.2.2.1, (v, p.2.2.2.2)))))
def operation : Field error.Flaw Seen Parts :=
  u16Field (core.convert.FromSame error.Flaw) id (fun s v => { s with operation := v }) (fun _ => none)
    (fun p => p.2.2.2.2.1)
    (fun p v => (p.1, (p.2.1, (p.2.2.1, (p.2.2.2.1, (v, ()))))))

def fields : List (Field error.Flaw Seen Parts) :=
  [hardware, protocol, hardwareLen, protocolLen, operation]
def nothing : Seen := arp.Header.Insts.Fictionet_codecLayoutFieldsFlawSeenParts.NOTHING
def value (s : Seen) : arp.Header :=
  ⟨s.hardware, s.protocol, s.hardware_len, s.protocol_len, s.operation⟩

theorem laws_eq (i : Nat) (f : Field error.Flaw Seen Parts) (hf : fields[i]? = some f) :
    f.Laws Refusals.flaw := by
  have hl : ∀ {P : Type} (get : Parts → P) put, (∀ pt p, get (put pt p) = p) →
      (∀ pt, put pt (get pt) = pt) → (∀ pt p q, put (put pt p) q = put pt q) → Lens get put :=
    fun _ _ a b c => ⟨a, b, c⟩
  rcases i with _ | _ | _ | _ | _ | i <;> simp [fields] at hf <;> subst hf
  · exact u16_laws _ _ (from_same _) _ _ _ _ _ (hl _ _ (fun _ _ => rfl) (fun _ => rfl) (fun _ _ _ => rfl))
  · exact u16_laws _ _ (from_same _) _ _ _ _ _ (hl _ _ (fun _ _ => rfl) (fun _ => rfl) (fun _ _ _ => rfl))
  · exact u8_laws _ _ (from_same _) _ _ _ _ _ (hl _ _ (fun _ _ => rfl) (fun _ => rfl) (fun _ _ _ => rfl))
  · exact u8_laws _ _ (from_same _) _ _ _ _ _ (hl _ _ (fun _ _ => rfl) (fun _ => rfl) (fun _ _ _ => rfl))
  · exact u16_laws _ _ (from_same _) _ _ _ _ _ (hl _ _ (fun _ _ => rfl) (fun _ => rfl) (fun _ _ _ => rfl))

theorem settle_eq (i : Nat) (f : Field error.Flaw Seen Parts) (hf : fields[i]? = some f)
    (R : layout.Record arp.Header error.Flaw Seen Parts) (ending : Bool) (ha : R.at.val = i) :
    (HeaderFields).settle_field R ending = settleAt f Refusals.flaw R ending := by
  obtain ⟨a, u, b, lf, sn, pt, o⟩ := R
  simp only at ha
  rcases i with _ | _ | _ | _ | _ | i <;> simp [fields] at hf <;> subst hf <;>
    simp [arp.Header.Insts.Fictionet_codecLayoutFieldsFlawSeenParts.settle_field, settleAt,
      hardware, protocol, hardwareLen, protocolLen, operation, u16Field, u8Field,
      Role.boundary, moved, lift, ha,
      at_place a 0#isize 0 (by simp) (by omega), at_place a 1#isize 1 (by simp) (by omega),
      at_place a 2#isize 2 (by simp) (by omega), at_place a 3#isize 3 (by simp) (by omega),
      at_place a 4#isize 4 (by simp) (by omega)] <;>
    apply congrArg (Std.bind _) <;> funext x <;> obtain ⟨r, p⟩ := x <;>
    rcases r with (_ | v) | e <;> simp [uintOf_self]

theorem full_at_eq (i : Nat) (f : Field error.Flaw Seen Parts) (hf : fields[i]? = some f)
    (pt : Parts) (a : Usize) (ha : a.val = i) :
    (HeaderFields).PartsInst.full_at pt a = f.L.parseBytewiseInst.full (f.get pt) := by
  show arp.Header.CODEC.Parts.Insts.Fictionet_codecLayoutParts.full_at pt a = _
  unfold arp.Header.CODEC.Parts.Insts.Fictionet_codecLayoutParts.full_at
  revert a
  rcases i with _ | _ | _ | _ | _ | i <;> simp [fields] at hf <;> subst hf <;>
    repeat' first | exact full_at_here _ _ _ _ _ rfl | dsimp only [Pair.Insts.Fictionet_codecLayoutParts] |
      apply full_at_there

theorem byte_at_eq (i : Nat) (f : Field error.Flaw Seen Parts) (hf : fields[i]? = some f)
    (pt : Parts) (a : Usize) (x : U8) (ha : a.val = i) :
    (HeaderFields).PartsInst.byte_at pt a x =
      Std.bind (f.L.parseBytewiseInst.byte (f.get pt) x) (fun p => ok (f.put pt p)) := by
  show arp.Header.CODEC.Parts.Insts.Fictionet_codecLayoutParts.byte_at pt a x = _
  unfold arp.Header.CODEC.Parts.Insts.Fictionet_codecLayoutParts.byte_at
  simp only [Std.bind_pure]
  revert a
  rcases i with _ | _ | _ | _ | _ | i <;> simp [fields] at hf <;> subst hf <;>
    repeat' first | exact byte_at_here _ _ _ _ _ _ (fun _ => rfl) | (intro _; rfl) |
      dsimp only [Pair.Insts.Fictionet_codecLayoutParts] | apply byte_at_there

theorem run_at_eq (i : Nat) (f : Field error.Flaw Seen Parts) (hf : fields[i]? = some f)
    (pt : Parts) (a : Usize) (bytes : Slice U8) (used limit : Usize) (ha : a.val = i) :
    (HeaderFields).PartsInst.run_at pt a bytes used limit =
      Std.bind (layout.run_part f.L.parseBytewiseInst (f.get pt) bytes used limit)
        (fun np => ok (np.1, f.put pt np.2)) := by
  show arp.Header.CODEC.Parts.Insts.Fictionet_codecLayoutParts.run_at pt a bytes used limit = _
  unfold arp.Header.CODEC.Parts.Insts.Fictionet_codecLayoutParts.run_at
  rw [bind_pair_ok]
  change _ = Std.bind _ (runOk _)
  revert a
  rcases i with _ | _ | _ | _ | _ | i <;> simp [fields] at hf <;> subst hf <;>
    repeat' first | exact run_at_here _ _ _ _ _ _ _ _ (fun _ => rfl) | (intro _; rfl) |
      dsimp only [Pair.Insts.Fictionet_codecLayoutParts] | apply run_at_there

theorem later_eq (i : Nat) (f : Field error.Flaw Seen Parts) (j : Nat) (g : Field error.Flaw Seen Parts)
    (hf : fields[i]? = some f) (hg : fields[j]? = some g) (hij : i < j) (pt : Parts) (p : f.P) :
    g.get (f.put pt p) = g.get pt := by
  rcases i with _ | _ | _ | _ | _ | i <;> simp [fields] at hf <;> subst hf <;>
    rcases j with _ | _ | _ | _ | _ | j <;> simp [fields] at hg <;>
    first | omega | (subst hg; rfl)

theorem header_done : (HeaderFields).DONE = ok 5#usize := by
  simp [arp.Header.Insts.Fictionet_codecLayoutFieldsFlawSeenParts.DONE, lift]
  rfl

theorem header_covered : (HeaderFields).COVERED = ok 0#u64 := by
  simp [arp.Header.Insts.Fictionet_codecLayoutFieldsFlawSeenParts.COVERED, lift, zero_shl_u32]

theorem header_parts : (HeaderFields).parts = ok ((uintStart U16 2#usize, (uintStart U16 2#usize,
    (uintStart U8 1#usize, (uintStart U8 1#usize, (uintStart U16 2#usize, ()))))) : Parts) := by
  simp [arp.Header.Insts.Fictionet_codecLayoutFieldsFlawSeenParts.parts,
    layout.IntU16E.Insts.Fictionet_codecLayoutLayoutAU16FlawUintEU162PutUintE2UintError.parser,
    U8.Insts.Fictionet_codecLayoutLayoutAU8FlawUintBeU81PutUintBe1UintError.parser,
    parse.Uint.new, uintStart]

theorem first_nothing (f : Field error.Flaw Seen Parts) (hf : fields[0]? = some f) (p2 p3 : f.P)
    (hs : f.parser.stop f.start = ok (.Ok (), p2)) (hn : f.parser.next p2 = ok (none, p3)) :
    ∃ p4, f.parser.next p3 = ok (none, p4) := by
  simp [fields] at hf
  subst hf
  simp [Field.parser, layoutParser, hardware, u16Field, uintStart,
    parse.Uint.Insts.Fictionet_codecParseParseTUintError.end] at hs
  obtain ⟨_, hp⟩ := Prod.mk.inj hs
  subst hp
  simp [Field.parser, layoutParser, hardware, u16Field,
    parse.Uint.Insts.Fictionet_coreSourceResultFedUintError.next,
    core.option.Option.take] at hn ⊢
  obtain ⟨_, hp⟩ := Prod.mk.inj hn
  subst hp
  simp

theorem header_shape :
    Shape HeaderWrites fields value Refusals.flaw nothing where
  fields := laws_eq
  nonempty := by simp [fields]
  first_plain := fun f hf => by simp [fields] at hf; subst hf; rfl
  first_nothing := first_nothing
  done := ⟨5#usize, header_done, rfl⟩
  covered := ⟨0#u64, header_covered, covered_none (fun i f hf => by
    rcases i with _ | _ | _ | _ | _ | i <;> simp [fields] at hf <;> subst hf <;> rfl)⟩
  nothing := rfl
  parts := ⟨_, header_parts, fun i f hf => by
    rcases i with _ | _ | _ | _ | _ | i <;> simp [fields] at hf <;> subst hf <;> rfl⟩
  later := later_eq
  full_at := full_at_eq
  byte_at := byte_at_eq
  run_at := run_at_eq
  settle := settle_eq
  value := fun _ => rfl
  long := rfl

def num (l : Bytes) (i n : Nat) : Nat := beNat ((l.drop i).take n)

def headerValue (l : Bytes) : arp.Header :=
  ⟨uintOf .U16 (num l 0 2), uintOf .U16 (num l 2 2),
    uintOf .U8 (num l 4 1), uintOf .U8 (num l 5 1), uintOf .U16 (num l 6 2)⟩

def headerReads (l : Bytes) : Verdict arp.Header error.Flaw :=
  if 8 ≤ l.length then .last (headerValue l) 8
  else .short (if l = [] then .nothing else .refuse .Cut)

set_option linter.unusedSimpArgs false in
theorem reads_eq (l : Bytes) :
    recordReads value Refusals.flaw fields nothing l = headerReads l := by
  have hmax : 8 ≤ Usize.max := by scalar_tac
  have bounds : ∀ i n, n ≤ 2 → beNat ((l.drop i).take n) < 256 ^ n := by
    intro i n _
    exact Nat.lt_of_lt_of_le (beNat_lt _) (Nat.pow_le_pow_right (by omega) (by simp))
  have m0 : beNat (l.take 2) ≤ 65535 := by have := bounds 0 2 (by omega); simp at this; omega
  have m2 : beNat ((l.drop 2).take 2) ≤ 65535 := by have := bounds 2 2 (by omega); omega
  have m4 : beNat ((l.drop 4).take 1) ≤ 255 := by have := bounds 4 1 (by omega); omega
  have m5 : beNat ((l.drop 5).take 1) ≤ 255 := by have := bounds 5 1 (by omega); omega
  have m6 : beNat ((l.drop 6).take 2) ≤ 65535 := by have := bounds 6 2 (by omega); omega
  have hm : ∀ k, k ≤ 8 → k ≤ Usize.max := fun _ _ => by omega
  unfold recordReads headerReads
  by_cases h8 : 8 ≤ l.length
  · simp [fields, readFields_nil, readFields_plain, Field.settle_plain, Role.covered,
      hardware, protocol, hardwareLen, protocolLen, operation,
      u16Field, u8Field, uintReads, after, capped, h8, hm, m0, m2, m4, m5, m6,
      show 2 ≤ l.length by omega, show 2 ≤ l.length - 2 by omega,
      show 1 ≤ l.length - 4 by omega, show 1 ≤ l.length - 5 by omega,
      show 2 ≤ l.length - 6 by omega, value, headerValue, num]
  · have hlen : l.length ≤ Usize.max := by omega
    by_cases he : l = []
    · subst he
      simp [fields, readFields_nil, readFields_plain, Field.settle_plain, Role.covered,
        hardware, u16Field, uintReads, capped, endWith]
    by_cases h2 : 2 ≤ l.length <;> by_cases h4 : 4 ≤ l.length <;>
      by_cases h5 : 5 ≤ l.length <;> by_cases h6 : 6 ≤ l.length <;>
      try omega
    all_goals simp [fields, readFields_nil, readFields_plain, Field.settle_plain, Role.covered,
      hardware, protocol, hardwareLen, protocolLen,
      operation, u16Field, u8Field, uintReads, after, capped, endWith, endRest,
      uintFlaw, he, h8, h2, h4, h5, h6, hlen, hm, m0, m2, m4, m5, m6,
      show (2 ≤ l.length - 2 ↔ 4 ≤ l.length) by omega,
      show (1 ≤ l.length - 4 ↔ 5 ≤ l.length) by omega,
      show (1 ≤ l.length - 5 ↔ 6 ≤ l.length) by omega,
      show ¬ 2 ≤ l.length - 6 by omega]
    all_goals split_ifs <;> rfl

theorem header_reads (s : layout.Record arp.Header error.Flaw Seen Parts)
    (hs : (HeaderLayout).parser = ok s) :
    (layoutParser HeaderLayout).ReadsFrom s headerReads := by
  have h := record_reads HeaderWrites fields value Refusals.flaw nothing
    header_shape s hs
  have he : recordReads value Refusals.flaw fields nothing = headerReads :=
    funext reads_eq
  rw [he] at h
  exact h

theorem header_opens : arp.Header.Insts.Fictionet_codecLayoutWritesPairIntU16BePairIntU16BePairU8PairU8PairIntU16BeTupleFlawSeenPartsPairU16PairU16PairU8PairU8PairU16Tuple.OPENS = ok 0#u64 := by
  simp [arp.Header.Insts.Fictionet_codecLayoutWritesPairIntU16BePairIntU16BePairU8PairU8PairIntU16BeTupleFlawSeenPartsPairU16PairU16PairU8PairU8PairU16Tuple.OPENS, lift, zero_shl_u32]

theorem header_read_sound : ReadSound (HeaderLayout).read headerReads := by
  apply Gives.sound
  intro bytes
  show Gives (arp.Header.Insts.Fictionet_codecLayoutLayoutAHeaderFlawRecordHeaderFlawSeenPartsSeqPutUintBe2SeqPutUintBe2SeqPutUintBe1SeqPutUintBe1PutUintBe2Flaw.read bytes) _
  unfold arp.Header.Insts.Fictionet_codecLayoutLayoutAHeaderFlawRecordHeaderFlawSeenPartsSeqPutUintBe2SeqPutUintBe2SeqPutUintBe1SeqPutUintBe1PutUintBe2Flaw.read
  rw [header_opens, bind_ok]
  simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  have hsz := record_size_of HeaderWrites HeaderEmpty
    ((HeaderEmpty).hardware, ((HeaderEmpty).protocol, ((HeaderEmpty).hardware_len, ((HeaderEmpty).protocol_len, ((HeaderEmpty).operation, ()))))) _ rfl
    (wires_pair_size _ _ _ _ _ _ (int16_size _ _)
      (wires_pair_size _ _ _ _ _ _ (int16_size _ _)
      (wires_pair_size _ _ _ _ _ _ (u8_size (HeaderEmpty).hardware_len).1
      (wires_pair_size _ _ _ _ _ _ (u8_size (HeaderEmpty).protocol_len).1
      (wires_pair_size _ _ _ _ _ _ (int16_size _ _)
      wires_unit_size)))))
  rw [show arp.Header.Insts.Fictionet_codecLayoutLayoutAHeaderFlawRecordHeaderFlawSeenPartsSeqPutUintBe2SeqPutUintBe2SeqPutUintBe1SeqPutUintBe1PutUintBe2Flaw.size
      HeaderEmpty =
      layout.record_size HeaderWrites HeaderEmpty from rfl,
    hsz, bind_ok]
  split
  · exact gives_none _
  refine gives_bind
    (pair_read_gives _ _ u16_be_read_sound (fun _ _ => rfl) bytes 0#usize _ fun a0 =>
        pair_read_gives _ _ u16_be_read_sound (fun _ _ => rfl) bytes a0 _ fun a1 =>
          pair_read_gives _ _ u8_read_sound (fun _ _ => rfl) bytes a1 _ fun a2 =>
            pair_read_gives _ _ u8_read_sound (fun _ _ => rfl) bytes a2 _ fun a3 =>
              pair_read_gives _ _ u16_be_read_sound (fun _ _ => rfl) bytes a3 _ fun a4 =>
                tuple_read_gives bytes a4)
    (gives_none _) ?_
  rintro ⟨⟨v0, v1, v2, v3, v4, ⟨⟩⟩, e⟩
    ⟨n0, a0, h0, e0, n1, a1, h1, e1, n2, a2, h2, e2, n3, a3, h3, e3, n4, a4, h4, e4, he⟩
  simp only at he h0 h1 h2 h3 h4
  change Gives (Std.bind (arp.Header.Insts.Fictionet_codecLayoutWritesPairIntU16BePairIntU16BePairU8PairU8PairIntU16BeTupleFlawSeenPartsPairU16PairU16PairU8PairU8PairU16Tuple.from_values (v0, (v1, (v2, (v3, (v4, ())))))) fun _ => _) _
  rw [show arp.Header.Insts.Fictionet_codecLayoutWritesPairIntU16BePairIntU16BePairU8PairU8PairIntU16BeTupleFlawSeenPartsPairU16PairU16PairU8PairU8PairU16Tuple.from_values (v0, (v1, (v2, (v3, (v4, ()))))) = ok ({ hardware := v0, protocol := v1, hardware_len := v2, protocol_len := v3, operation := v4 } : arp.Header) from rfl, bind_ok]
  refine ⟨some (({ hardware := v0, protocol := v1, hardware_len := v2, protocol_len := v3, operation := v4 } : arp.Header), e), rfl, ?_⟩
  rintro w hw
  simp only [Option.some.injEq] at hw
  subst hw
  rw [← reads_eq]
  have p0 : a0.val = n0.val := by simp at e0; omega
  have p1 : a1.val = n0.val + n1.val := by omega
  have p2 : a2.val = n0.val + n1.val + n2.val := by omega
  have p3 : a3.val = n0.val + n1.val + n2.val + n3.val := by omega
  have total : e.val = n0.val + (n1.val + (n2.val + (n3.val + (n4.val + (0))))) := by subst he; omega
  rw [p0] at h1
  rw [p1] at h2
  rw [p2] at h3
  rw [p3] at h4
  rw [total]
  apply recordReads_last _ _ _ _ _ _ _ (by scalar_tac)
  unfold fields
  refine readFields_plain_last _ _ _ _ _ _ _ _ _ rfl (fun _ _ => rfl)
    v0 n0.val ?_ rfl _ _ ?_
  · simpa only [hardware, protocol, hardwareLen, protocolLen, operation, u16Field, u8Field, show (0#usize : Usize).val = 0 from rfl, List.drop_drop, Nat.zero_add, Nat.add_assoc, List.drop_zero] using h0
  refine readFields_plain_last _ _ _ _ _ _ _ _ _ rfl (fun _ _ => rfl)
    v1 n1.val ?_ rfl _ _ ?_
  · simpa only [hardware, protocol, hardwareLen, protocolLen, operation, u16Field, u8Field, show (0#usize : Usize).val = 0 from rfl, List.drop_drop, Nat.zero_add, Nat.add_assoc, List.drop_zero] using h1
  refine readFields_plain_last _ _ _ _ _ _ _ _ _ rfl (fun _ _ => rfl)
    v2 n2.val ?_ rfl _ _ ?_
  · simpa only [hardware, protocol, hardwareLen, protocolLen, operation, u16Field, u8Field, show (0#usize : Usize).val = 0 from rfl, List.drop_drop, Nat.zero_add, Nat.add_assoc, List.drop_zero] using h2
  refine readFields_plain_last _ _ _ _ _ _ _ _ _ rfl (fun _ _ => rfl)
    v3 n3.val ?_ rfl _ _ ?_
  · simpa only [hardware, protocol, hardwareLen, protocolLen, operation, u16Field, u8Field, show (0#usize : Usize).val = 0 from rfl, List.drop_drop, Nat.zero_add, Nat.add_assoc, List.drop_zero] using h3
  refine readFields_plain_last _ _ _ _ _ _ _ _ _ rfl (fun _ _ => rfl)
    v4 n4.val ?_ rfl _ _ ?_
  · simpa only [hardware, protocol, hardwareLen, protocolLen, operation, u16Field, u8Field, show (0#usize : Usize).val = 0 from rfl, List.drop_drop, Nat.zero_add, Nat.add_assoc, List.drop_zero] using h4
  simp [readFields_nil, value, hardware, protocol, hardwareLen, protocolLen, operation, u16Field, u8Field]

#print axioms header_read_sound

#print axioms header_reads

def headerBytes (v : arp.Header) : Bytes :=
  beBytes 2 v.hardware.val ++ (beBytes 2 v.protocol.val ++
    (beBytes 1 v.hardware_len.val ++ (beBytes 1 v.protocol_len.val ++ beBytes 2 v.operation.val)))

theorem header_emitter (v : arp.Header) (bytes : Slice U8) :
    EmitsAs (HeaderLayout).emitEmitInst ((HeaderLayout).emitter v bytes)
      (.Ok (headerBytes v)) := by
  have hc := emits_cons _ id (from_same _) _ _ v.hardware _ bytes _ _
    (int16_be_emitter v.hardware bytes)
    (emits_cons _ id (from_same _) _ _ v.protocol _ bytes _ _
      (int16_be_emitter v.protocol bytes)
      (emits_cons _ id (from_same _) _ _ v.hardware_len _ bytes _ _
        (u8_emitter v.hardware_len bytes)
        (emits_cons _ id (from_same _) _ _ v.protocol_len _ bytes _ _
          (u8_emitter v.protocol_len bytes)
          (emits_last _ id (from_same _) _ v.operation bytes _
            (int16_be_emitter v.operation bytes)))))
  simp only [mapRefusal, thenOutcome] at hc
  show EmitsAs _ (arp.Header.Insts.Fictionet_codecLayoutLayoutAHeaderFlawRecordHeaderFlawSeenPartsSeqPutUintBe2SeqPutUintBe2SeqPutUintBe1SeqPutUintBe1PutUintBe2Flaw.emitter v bytes) _
  unfold arp.Header.Insts.Fictionet_codecLayoutLayoutAHeaderFlawRecordHeaderFlawSeenPartsSeqPutUintBe2SeqPutUintBe2SeqPutUintBe1SeqPutUintBe1PutUintBe2Flaw.emitter
  simp only [arp.Header.Insts.Fictionet_codecLayoutWritesPairIntU16BePairIntU16BePairU8PairU8PairIntU16BeTupleFlawSeenPartsPairU16PairU16PairU8PairU8PairU16Tuple.values,
    bind_ok]
  exact hc

#print axioms header_emitter

theorem header_clone (h : arp.Header) : arp.Header.Insts.CoreCloneClone.clone h = ok h := rfl

theorem seen_clone (s : Seen) : arp.Header.CODEC.Seen.Insts.CoreCloneClone.clone s = ok s := rfl

theorem header_assert_fields (h : arp.Header) :
    arp.Header.Insts.CoreCmpEq.assert_fields_are_eq h = ok () := rfl

theorem header_eq (a b : arp.Header) :
    ∃ same, arp.Header.Insts.CoreCmpPartialEqHeader.eq a b = ok same ∧ (same = true ↔ a = b) := by
  obtain ⟨ah, ap, al, aq, ao⟩ := a
  obtain ⟨bh, bp, bl, bq, bo⟩ := b
  unfold arp.Header.Insts.CoreCmpPartialEqHeader.eq
  repeat' split
  all_goals refine ⟨_, rfl, ?_⟩
  all_goals simp_all

#print axioms header_eq

end LinkArpHeader
