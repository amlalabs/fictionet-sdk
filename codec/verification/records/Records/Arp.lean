import Records.Parts
import FictionetProtoLink

/-! # The ARP packet

`protocols/link/src/arp.rs` declares the packet with `layout!`:

```
pub struct Packet {
    hardware: u16 be where (HARDWARE_ETHERNET, else Flaw::Tag),
    protocol: u16 be where (PROTOCOL_IPV4, else Flaw::Tag),
    hardware_len: u8 where (6, else Flaw::Size),
    protocol_len: u8 where (4, else Flaw::Size),
    operation: u16 be where (1 | 2, else Flaw::Tag),
    sender_mac: [u8; 6],
    sender_ip: [u8; 4],
    target_mac: [u8; 6],
    target_ip: [u8; 4],
}
```

with `HARDWARE_ETHERNET = 1` and `PROTOCOL_IPV4 = 0x0800`. Its proof is its
field list, discharged place by place. -/

open Aeneas Aeneas.Std Result
open fictionet_codec fictionet_proto_link CodecInputProofs Wire CodecMeaning.Parts

namespace CodecMeaning.Arp

local notation "PacketFields" => arp.Packet.Insts.Fictionet_codecLayoutFieldsFlawSeenParts
local notation "PacketLayout" =>
  arp.Packet.Insts.Fictionet_codecLayoutLayoutAPacketFlawRecordPacketFlawSeenPartsSeqPutUintBe2SeqPutUintBe2SeqPutUintBe1SeqPutUintBe1SeqPutUintBe2SeqPutArray6SeqPutArray4SeqPutArray6PutArray4Flaw
local notation "PacketWrites" =>
  arp.Packet.Insts.Fictionet_codecLayoutWritesPairIntU16BePairIntU16BePairU8PairU8PairIntU16BePairArrayU86PairArrayU84PairArrayU86PairArrayU84TupleFlawSeenPartsPairU16PairU16PairU8PairU8PairU16PairArrayU86PairArrayU84PairArrayU86PairArrayU84Tuple
local notation "PartsDef" => arp.Packet.CODEC.Parts.Insts.Fictionet_codecLayoutParts

abbrev Seen := arp.Packet.CODEC.Seen
abbrev Parts := arp.Packet.CODEC.Parts

def hardware : Field error.Flaw Seen Parts :=
  u16Field (core.convert.FromSame error.Flaw) id (fun s v => { s with hardware := v })
    (fun s => if s.hardware = 1#u16 then none else some .Tag)
    (fun pt => pt.1) (fun pt p => (p, pt.2))
def protocol : Field error.Flaw Seen Parts :=
  u16Field (core.convert.FromSame error.Flaw) id (fun s v => { s with protocol := v })
    (fun s => if s.protocol = 2048#u16 then none else some .Tag)
    (fun pt => pt.2.1) (fun pt p => (pt.1, (p, pt.2.2)))
def hardwareLen : Field error.Flaw Seen Parts :=
  u8Field (core.convert.FromSame error.Flaw) id (fun s v => { s with hardware_len := v })
    (fun s => if s.hardware_len = 6#u8 then none else some .Size)
    (fun pt => pt.2.2.1) (fun pt p => (pt.1, (pt.2.1, (p, pt.2.2.2))))
def protocolLen : Field error.Flaw Seen Parts :=
  u8Field (core.convert.FromSame error.Flaw) id (fun s v => { s with protocol_len := v })
    (fun s => if s.protocol_len = 4#u8 then none else some .Size)
    (fun pt => pt.2.2.2.1) (fun pt p => (pt.1, (pt.2.1, (pt.2.2.1, (p, pt.2.2.2.2)))))
def operation : Field error.Flaw Seen Parts :=
  u16Field (core.convert.FromSame error.Flaw) id (fun s v => { s with operation := v })
    (fun s => if s.operation = 1#u16 ∨ s.operation = 2#u16 then none else some .Tag)
    (fun pt => pt.2.2.2.2.1)
    (fun pt p => (pt.1, (pt.2.1, (pt.2.2.1, (pt.2.2.2.1, (p, pt.2.2.2.2.2))))))
def senderMac : Field error.Flaw Seen Parts :=
  arrayField 6#usize (fun s v => { s with sender_mac := v }) (fun _ => none)
    (fun pt => pt.2.2.2.2.2.1)
    (fun pt p => (pt.1, (pt.2.1, (pt.2.2.1, (pt.2.2.2.1, (pt.2.2.2.2.1, (p, pt.2.2.2.2.2.2)))))))
def senderIp : Field error.Flaw Seen Parts :=
  arrayField 4#usize (fun s v => { s with sender_ip := v }) (fun _ => none)
    (fun pt => pt.2.2.2.2.2.2.1)
    (fun pt p => (pt.1, (pt.2.1, (pt.2.2.1, (pt.2.2.2.1, (pt.2.2.2.2.1, (pt.2.2.2.2.2.1,
      (p, pt.2.2.2.2.2.2.2))))))))
def targetMac : Field error.Flaw Seen Parts :=
  arrayField 6#usize (fun s v => { s with target_mac := v }) (fun _ => none)
    (fun pt => pt.2.2.2.2.2.2.2.1)
    (fun pt p => (pt.1, (pt.2.1, (pt.2.2.1, (pt.2.2.2.1, (pt.2.2.2.2.1, (pt.2.2.2.2.2.1,
      (pt.2.2.2.2.2.2.1, (p, pt.2.2.2.2.2.2.2.2)))))))))
def targetIp : Field error.Flaw Seen Parts :=
  arrayField 4#usize (fun s v => { s with target_ip := v }) (fun _ => none)
    (fun pt => pt.2.2.2.2.2.2.2.2.1)
    (fun pt p => (pt.1, (pt.2.1, (pt.2.2.1, (pt.2.2.2.1, (pt.2.2.2.2.1, (pt.2.2.2.2.2.1,
      (pt.2.2.2.2.2.2.1, (pt.2.2.2.2.2.2.2.1, (p, ()))))))))))

/-- The packet's fields, in order. -/
def fields : List (Field error.Flaw Seen Parts) :=
  [hardware, protocol, hardwareLen, protocolLen, operation, senderMac, senderIp, targetMac,
    targetIp]

def nothing : Seen := arp.Packet.Insts.Fictionet_codecLayoutFieldsFlawSeenParts.NOTHING

def value (s : Seen) : arp.Packet :=
  { hardware := s.hardware, protocol := s.protocol, hardware_len := s.hardware_len,
    protocol_len := s.protocol_len, operation := s.operation, sender_mac := s.sender_mac,
    sender_ip := s.sender_ip, target_mac := s.target_mac, target_ip := s.target_ip }

/-! ## Each field's laws -/

theorem laws_eq (i : Nat) (f : Field error.Flaw Seen Parts) (hf : fields[i]? = some f) :
    f.Laws Refusals.flaw := by
  have hl : ∀ {P : Type} (get : Parts → P) put, (∀ pt p, get (put pt p) = p) →
      (∀ pt, put pt (get pt) = pt) → (∀ pt p q, put (put pt p) q = put pt q) → Lens get put :=
    fun _ _ h1 h2 h3 => ⟨h1, h2, h3⟩
  rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | i <;> simp [fields] at hf <;> subst hf
  · exact u16_laws _ _ (from_same _) _ _ _ _ _ (hl _ _ (fun _ _ => rfl) (fun _ => rfl) (fun _ _ _ => rfl))
  · exact u16_laws _ _ (from_same _) _ _ _ _ _ (hl _ _ (fun _ _ => rfl) (fun _ => rfl) (fun _ _ _ => rfl))
  · exact u8_laws _ _ (from_same _) _ _ _ _ _ (hl _ _ (fun _ _ => rfl) (fun _ => rfl) (fun _ _ _ => rfl))
  · exact u8_laws _ _ (from_same _) _ _ _ _ _ (hl _ _ (fun _ _ => rfl) (fun _ => rfl) (fun _ _ _ => rfl))
  · exact u16_laws _ _ (from_same _) _ _ _ _ _ (hl _ _ (fun _ _ => rfl) (fun _ => rfl) (fun _ _ _ => rfl))
  · exact array_laws _ (by simp) _ _ _ _ _ (hl _ _ (fun _ _ => rfl) (fun _ => rfl) (fun _ _ _ => rfl))
  · exact array_laws _ (by simp) _ _ _ _ _ (hl _ _ (fun _ _ => rfl) (fun _ => rfl) (fun _ _ _ => rfl))
  · exact array_laws _ (by simp) _ _ _ _ _ (hl _ _ (fun _ _ => rfl) (fun _ => rfl) (fun _ _ _ => rfl))
  · exact array_laws _ (by simp) _ _ _ _ _ (hl _ _ (fun _ _ => rfl) (fun _ => rfl) (fun _ _ _ => rfl))

/-! ## The code `layout!` wrote, place by place -/

theorem settle_eq (i : Nat) (f : Field error.Flaw Seen Parts) (hf : fields[i]? = some f)
    (R : layout.Record arp.Packet error.Flaw Seen Parts) (ending : Bool) (ha : R.at.val = i) :
    (PacketFields).settle_field R ending = settleAt f Refusals.flaw R ending := by
  obtain ⟨a, u, b, lf, sn, pt, o⟩ := R
  simp only at ha
  rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | i <;> simp [fields] at hf <;> subst hf <;>
    simp [arp.Packet.Insts.Fictionet_codecLayoutFieldsFlawSeenParts.settle_field, settleAt,
      hardware, protocol, hardwareLen, protocolLen, operation, senderMac, senderIp, targetMac,
      targetIp, u16Field, u8Field, arrayField, lift, ha, Role.boundary,
      at_place a 0#isize 0 (by simp) (by omega), at_place a 1#isize 1 (by simp) (by omega),
      at_place a 2#isize 2 (by simp) (by omega), at_place a 3#isize 3 (by simp) (by omega),
      at_place a 4#isize 4 (by simp) (by omega), at_place a 5#isize 5 (by simp) (by omega),
      at_place a 6#isize 6 (by simp) (by omega), at_place a 7#isize 7 (by simp) (by omega),
      at_place a 8#isize 8 (by simp) (by omega)] <;>
    apply congrArg (Std.bind _) <;> funext x <;> obtain ⟨r, p⟩ := x <;>
    rcases r with (_ | v) | e <;> first | rfl | (simp [uintOf_self]; done) | (simp; split <;> simp_all (config := {decide := true}) [UScalar.eq_equiv, uscalar_mk_val, uintOf_self])


theorem full_at_eq (i : Nat) (f : Field error.Flaw Seen Parts) (hf : fields[i]? = some f)
    (pt : Parts) (a : Usize) (ha : a.val = i) :
    (PacketFields).PartsInst.full_at pt a = f.L.parseBytewiseInst.full (f.get pt) := by
  show arp.Packet.CODEC.Parts.Insts.Fictionet_codecLayoutParts.full_at pt a = _
  unfold arp.Packet.CODEC.Parts.Insts.Fictionet_codecLayoutParts.full_at
  revert a
  rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | i <;> simp [fields] at hf <;> subst hf <;>
    repeat' first | exact full_at_here _ _ _ _ _ rfl | dsimp only [Pair.Insts.Fictionet_codecLayoutParts] |
      apply full_at_there

theorem byte_at_eq (i : Nat) (f : Field error.Flaw Seen Parts) (hf : fields[i]? = some f)
    (pt : Parts) (a : Usize) (x : U8) (ha : a.val = i) :
    (PacketFields).PartsInst.byte_at pt a x =
      Std.bind (f.L.parseBytewiseInst.byte (f.get pt) x) (fun p => ok (f.put pt p)) := by
  show arp.Packet.CODEC.Parts.Insts.Fictionet_codecLayoutParts.byte_at pt a x = _
  unfold arp.Packet.CODEC.Parts.Insts.Fictionet_codecLayoutParts.byte_at
  simp only [Std.bind_pure]
  revert a
  rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | i <;> simp [fields] at hf <;> subst hf <;>
    repeat' first | exact byte_at_here _ _ _ _ _ _ (fun _ => rfl) | (intro _; rfl) | dsimp only [Pair.Insts.Fictionet_codecLayoutParts] |
      apply byte_at_there

theorem run_at_eq (i : Nat) (f : Field error.Flaw Seen Parts) (hf : fields[i]? = some f)
    (pt : Parts) (a : Usize) (bytes : Slice U8) (used limit : Usize) (ha : a.val = i) :
    (PacketFields).PartsInst.run_at pt a bytes used limit =
      Std.bind (layout.run_part f.L.parseBytewiseInst (f.get pt) bytes used limit)
        (fun np => ok (np.1, f.put pt np.2)) := by
  show arp.Packet.CODEC.Parts.Insts.Fictionet_codecLayoutParts.run_at pt a bytes used limit = _
  unfold arp.Packet.CODEC.Parts.Insts.Fictionet_codecLayoutParts.run_at
  rw [bind_pair_ok]
  change _ = Std.bind _ (runOk _)
  revert a
  rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | i <;> simp [fields] at hf <;> subst hf <;>
    repeat' first | exact run_at_here _ _ _ _ _ _ _ _ (fun _ => rfl) | (intro _; rfl) | dsimp only [Pair.Insts.Fictionet_codecLayoutParts] |
      apply run_at_there

theorem later_eq (i : Nat) (f : Field error.Flaw Seen Parts) (j : Nat) (g : Field error.Flaw Seen Parts)
    (hf : fields[i]? = some f) (hg : fields[j]? = some g) (hij : i < j) (pt : Parts) (p : f.P) :
    g.get (f.put pt p) = g.get pt := by
  rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | i <;> simp [fields] at hf <;> subst hf <;>
    rcases j with _ | _ | _ | _ | _ | _ | _ | _ | _ | j <;> simp [fields] at hg <;>
    first | omega | (subst hg; rfl)

theorem packet_done : (PacketFields).DONE = ok 9#usize := by
  simp [arp.Packet.Insts.Fictionet_codecLayoutFieldsFlawSeenParts.DONE, lift]
  rfl

theorem packet_covered : (PacketFields).COVERED = ok 0#u64 := by
  simp [arp.Packet.Insts.Fictionet_codecLayoutFieldsFlawSeenParts.COVERED, lift, zero_shl_u32]

theorem packet_parts : (PacketFields).parts = ok ((uintStart U16 2#usize, (uintStart U16 2#usize,
    (uintStart U8 1#usize, (uintStart U8 1#usize, (uintStart U16 2#usize, (arrayStart 6#usize,
    (arrayStart 4#usize, (arrayStart 6#usize, (arrayStart 4#usize, ()))))))))) : Parts) := by
  simp [arp.Packet.Insts.Fictionet_codecLayoutFieldsFlawSeenParts.parts,
    ArrayU8N.Insts.Fictionet_codecLayoutLayoutAArrayU8NFlawReadArrayPutArrayCut.parser,
    parse.ReadArray.new,
    layout.IntU16E.Insts.Fictionet_codecLayoutLayoutAU16FlawUintEU162PutUintE2UintError.parser,
    U8.Insts.Fictionet_codecLayoutLayoutAU8FlawUintBeU81PutUintBe1UintError.parser,
    parse.Uint.new, arrayStart, uintStart]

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

/-- The packet's `Shape`: its field list and the code `layout!` wrote for it. -/
theorem packet_shape :
    Shape PacketWrites fields value Refusals.flaw nothing where
  fields := laws_eq
  nonempty := by simp [fields]
  first_plain := fun f hf => by simp [fields] at hf; subst hf; rfl
  first_nothing := first_nothing
  done := ⟨9#usize, packet_done, rfl⟩
  covered := ⟨0#u64, packet_covered, covered_none (fun i f hf => by
    rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | i <;> simp [fields] at hf <;> subst hf <;> rfl)⟩
  nothing := rfl
  parts := ⟨_, packet_parts, fun i f hf => by
    rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | i <;> simp [fields] at hf <;> subst hf <;> rfl⟩
  later := later_eq
  full_at := full_at_eq
  byte_at := byte_at_eq
  run_at := run_at_eq
  settle := settle_eq
  value := fun _ => rfl
  long := rfl


/-! ## What the packet reads -/

/-- The big-endian number of the `n` bytes from offset `i`. -/
def num (l : Bytes) (i n : Nat) : Nat := beNat ((l.drop i).take n)

/-- The `n` bytes from offset `i`, as an array. -/
def bytesAt (l : Bytes) (i : Nat) (N : Usize) (h : i + N.val ≤ l.length) : Array U8 N :=
  Array.from ((l.drop i).take N.val) (by simp; omega)

/-- The packet in the first 28 bytes. -/
def packetValue (l : Bytes) (h : 28 ≤ l.length) : arp.Packet :=
  { hardware := uintOf .U16 (num l 0 2), protocol := uintOf .U16 (num l 2 2),
    hardware_len := uintOf .U8 (num l 4 1), protocol_len := uintOf .U8 (num l 5 1),
    operation := uintOf .U16 (num l 6 2),
    sender_mac := bytesAt l 8 6#usize (by simp; omega),
    sender_ip := bytesAt l 14 4#usize (by simp; omega),
    target_mac := bytesAt l 18 6#usize (by simp; omega),
    target_ip := bytesAt l 24 4#usize (by simp; omega) }

/-- What the ARP packet reads: hardware type 1 (else `Tag` after 2
bytes), protocol type 0x0800 (else `Tag` after 4), hardware address
length 6 (else `Size` after 5), protocol address length 4 (else `Size`
after 6), operation 1 or 2 (else `Tag` after 8), then the sender's and
target's addresses; the packet is its first 28 bytes. On fewer bytes it
takes them all and wants more; ending there refuses with `Cut`, unless no
byte came. -/
def packetReads (l : Bytes) : Verdict arp.Packet error.Flaw :=
  if 2 ≤ l.length ∧ num l 0 2 ≠ 1 then .refuse .Tag 2
  else if 4 ≤ l.length ∧ num l 2 2 ≠ 2048 then .refuse .Tag 4
  else if 5 ≤ l.length ∧ num l 4 1 ≠ 6 then .refuse .Size 5
  else if 6 ≤ l.length ∧ num l 5 1 ≠ 4 then .refuse .Size 6
  else if 8 ≤ l.length ∧ num l 6 2 ≠ 1 ∧ num l 6 2 ≠ 2 then .refuse .Tag 8
  else if h : 28 ≤ l.length then .last (packetValue l h) 28
  else .short (if l = [] then .nothing else .refuse .Cut)

theorem uintOf_eq {ty : UScalarTy} (n : Nat) (c : UScalar ty) (h : n < 2 ^ ty.numBits) :
    uintOf ty n = c ↔ n = c.val := by
  rw [UScalar.eq_equiv, uintOf_val, Nat.mod_eq_of_lt h]

theorem num_lt (l : Bytes) (i n : Nat) : num l i n < 256 ^ n := by
  have := beNat_lt ((l.drop i).take n)
  have hl : ((l.drop i).take n).length ≤ n := by simp
  exact Nat.lt_of_lt_of_le this (Nat.pow_le_pow_right (by omega) hl)

set_option linter.unusedSimpArgs false in
set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
theorem reads_eq (l : Bytes) :
    recordReads value Refusals.flaw fields nothing l = packetReads l := by
  have hmax : 28 ≤ Usize.max := by scalar_tac
  have n0 := num_lt l 0 2
  have n2 := num_lt l 2 2
  have n4 := num_lt l 4 1
  have n5 := num_lt l 5 1
  have n6 := num_lt l 6 2
  simp only [num, List.drop_zero] at n0 n2 n4 n5 n6
  have m0 : beNat (l.take 2) ≤ 65535 := by omega
  have m2 : beNat ((l.drop 2).take 2) ≤ 65535 := by omega
  have m4 : beNat ((l.drop 4).take 1) ≤ 255 := by omega
  have m5 : beNat ((l.drop 5).take 1) ≤ 255 := by omega
  have m6 : beNat ((l.drop 6).take 2) ≤ 65535 := by omega
  have e16 : ∀ (n : Nat) (c : U16), n < 256 ^ 2 → (uintOf .U16 n = c ↔ n = c.val) :=
    fun n c h => uintOf_eq n c (by simp [UScalarTy.numBits]; omega)
  have e8 : ∀ (n : Nat) (c : U8), n < 256 ^ 1 → (uintOf .U8 n = c ↔ n = c.val) :=
    fun n c h => uintOf_eq n c (by simp [UScalarTy.numBits]; omega)
  have hne : ∀ k, 0 < k → k ≤ l.length → l ≠ [] := fun k hk h he => by subst he; simp at h; omega
  have u1 : uintOf .U16 1 = 1#u16 := (e16 1 _ (by norm_num)).mpr rfl
  have u2048 : uintOf .U16 2048 = 2048#u16 := (e16 2048 _ (by norm_num)).mpr rfl
  have u6 : uintOf .U8 6 = 6#u8 := (e8 6 _ (by norm_num)).mpr rfl
  have u4 : uintOf .U8 4 = 4#u8 := (e8 4 _ (by norm_num)).mpr rfl
  simp only [recordReads, fields, packetReads, num]
  by_cases he : l = []
  · subst he
    simp [readFields_nil, readFields_plain, Field.settle_plain, Role.covered, hardware, u16Field, uintReads, capped, endWith]
  by_cases h28 : 28 ≤ l.length
  · simp [readFields_nil, readFields_plain, Field.settle_plain, Role.covered, hardware, protocol, hardwareLen, protocolLen, operation, senderMac,
      senderIp, targetMac, targetIp, u16Field, u8Field, arrayField, uintReads, arrayReads, after,
      capped, h28, show 2 ≤ l.length by omega, show 2 ≤ l.length - 2 by omega,
      show 1 ≤ l.length - 4 by omega, show 1 ≤ l.length - 5 by omega,
      show 2 ≤ l.length - 6 by omega, show 6 ≤ l.length - 8 by omega,
      show 4 ≤ l.length - 14 by omega, show 6 ≤ l.length - 18 by omega,
      show 4 ≤ l.length - 24 by omega, e16 _ _ n0, e16 _ _ n2, e8 _ _ n4, e8 _ _ n5, e16 _ _ n6,
      m0, m2, m4, m5, m6]
    have hm : ∀ k, k ≤ 28 → k ≤ Usize.max := fun k hk => by omega
    have hl : ∀ k, k ≤ 28 → k ≤ l.length := fun k hk => by omega
    by_cases r0 : beNat (l.take 2) = 1
    · by_cases r1 : beNat ((l.drop 2).take 2) = 2048
      · by_cases r2 : beNat ((l.drop 4).take 1) = 6
        · by_cases r3 : beNat ((l.drop 5).take 1) = 4
          · by_cases r4 : beNat ((l.drop 6).take 2) = 1 ∨ beNat ((l.drop 6).take 2) = 2
            · simp only [r0, r1, r2, r3, r4, ↓reduceIte]
              simp [h28, hm, hl, packetValue, bytesAt, num, r0, r1, r2, r3]
              simp [show ¬ (beNat ((l.drop 6).take 2) ≠ 1 ∧ beNat ((l.drop 6).take 2) ≠ 2) by omega]
              rfl
            · simp only [r0, r1, r2, r3, r4, ↓reduceIte]
              simp [h28, hm, hl]
              omega
          · simp [r0, r1, r2, r3, h28, hm, hl]
        · simp [r0, r1, r2, h28, hm, hl]
      · simp [r0, r1, h28, hm, hl]
    · simp [r0, h28, hm, hl]
      all_goals (try split_ifs) <;> first | rfl | omega | simp_all
  · have hlen : l.length ≤ Usize.max := by omega
    have hm : ∀ k, k ≤ 28 → k ≤ Usize.max := fun k hk => by omega
    have hn : ¬ 28 ≤ l.length := h28
    by_cases h2 : 2 ≤ l.length
    swap
    · simp [readFields_nil, readFields_plain, Field.settle_plain, Role.covered, hardware, u16Field, uintReads, capped, endWith, uintFlaw, he, hlen, h2]
      all_goals (try split_ifs) <;> first | rfl | omega | simp_all
    by_cases r0 : beNat (l.take 2) = 1
    swap
    · simp [readFields_nil, readFields_plain, Field.settle_plain, Role.covered, hardware, u16Field, uintReads, capped, after, h2, hm, m0, r0,
        e16 _ _ n0]
      all_goals (try split_ifs) <;> first | rfl | omega | simp_all
    by_cases h4 : 4 ≤ l.length
    swap
    · simp [readFields_nil, readFields_plain, Field.settle_plain, Role.covered, hardware, protocol, u16Field, uintReads, capped, after, endWith, endRest,
        uintFlaw, he, hlen, h2, h4, hm, m0, r0, e16 _ _ n0, show ¬ 2 ≤ l.length - 2 by omega,
        show ¬ l.length ≤ 2 → True from fun _ => trivial]
      all_goals (try split_ifs) <;> first | rfl | omega | simp_all
    by_cases r1 : beNat ((l.drop 2).take 2) = 2048
    swap
    · simp [readFields_nil, readFields_plain, Field.settle_plain, Role.covered, hardware, protocol, u16Field, uintReads, capped, after, h2, h4, hm, m0,
        m2, r0, r1, e16 _ _ n0, e16 _ _ n2, show 2 ≤ l.length - 2 by omega]
      all_goals (try split_ifs) <;> first | rfl | omega | simp_all
    by_cases h5 : 5 ≤ l.length
    swap
    · simp [readFields_nil, readFields_plain, Field.settle_plain, Role.covered, hardware, protocol, hardwareLen, u16Field, u8Field, uintReads, capped,
        after, endWith, endRest, uintFlaw, he, hlen, h2, h4, h5, hm, m0, m2, r0, r1, e16 _ _ n0,
        e16 _ _ n2, show 2 ≤ l.length - 2 by omega, show ¬ 1 ≤ l.length - 4 by omega,
        show l.length ≤ 4 by omega]
      all_goals (try split_ifs) <;> first | rfl | omega | simp_all
    by_cases r2 : beNat ((l.drop 4).take 1) = 6
    swap
    · simp [readFields_nil, readFields_plain, Field.settle_plain, Role.covered, hardware, protocol, hardwareLen, u16Field, u8Field, uintReads, capped,
        after, h2, h4, h5, hm, m0, m2, m4, r0, r1, r2, e16 _ _ n0, e16 _ _ n2, e8 _ _ n4,
        show 2 ≤ l.length - 2 by omega, show 1 ≤ l.length - 4 by omega]
      all_goals (try split_ifs) <;> first | rfl | omega | simp_all
    by_cases h6 : 6 ≤ l.length
    swap
    · simp [readFields_nil, readFields_plain, Field.settle_plain, Role.covered, hardware, protocol, hardwareLen, protocolLen, u16Field, u8Field, uintReads,
        capped, after, endWith, endRest, uintFlaw, he, hlen, h2, h4, h5, h6, hm, m0, m2, m4, r0,
        r1, r2, e16 _ _ n0, e16 _ _ n2, e8 _ _ n4, show 2 ≤ l.length - 2 by omega,
        show 1 ≤ l.length - 4 by omega, show ¬ 1 ≤ l.length - 5 by omega,
        show l.length ≤ 5 by omega]
      all_goals (try split_ifs) <;> first | rfl | omega | simp_all
    by_cases r3 : beNat ((l.drop 5).take 1) = 4
    swap
    · simp [readFields_nil, readFields_plain, Field.settle_plain, Role.covered, hardware, protocol, hardwareLen, protocolLen, u16Field, u8Field, uintReads,
        capped, after, h2, h4, h5, h6, hm, m0, m2, m4, m5, r0, r1, r2, r3, e16 _ _ n0, e16 _ _ n2,
        e8 _ _ n4, e8 _ _ n5, show 2 ≤ l.length - 2 by omega, show 1 ≤ l.length - 4 by omega,
        show 1 ≤ l.length - 5 by omega]
      all_goals (try split_ifs) <;> first | rfl | omega | simp_all
    by_cases h8 : 8 ≤ l.length
    swap
    · simp [readFields_nil, readFields_plain, Field.settle_plain, Role.covered, hardware, protocol, hardwareLen, protocolLen, operation, u16Field, u8Field,
        uintReads, capped, after, endWith, endRest, uintFlaw, he, hlen, h2, h4, h5, h6, h8, hm, m0,
        m2, m4, m5, r0, r1, r2, r3, e16 _ _ n0, e16 _ _ n2, e8 _ _ n4, e8 _ _ n5,
        show 2 ≤ l.length - 2 by omega, show 1 ≤ l.length - 4 by omega,
        show 1 ≤ l.length - 5 by omega, show ¬ 2 ≤ l.length - 6 by omega]
      all_goals (by_cases h7 : l.length ≤ 6 <;> simp [h7, u1, u2048, u6, u4] <;> (try split_ifs) <;> first | rfl | omega)
    by_cases r4 : beNat ((l.drop 6).take 2) = 1 ∨ beNat ((l.drop 6).take 2) = 2
    swap
    · simp [readFields_nil, readFields_plain, Field.settle_plain, Role.covered, hardware, protocol, hardwareLen, protocolLen, operation, u16Field, u8Field,
        uintReads, capped, after, h2, h4, h5, h6, h8, hm, m0, m2, m4, m5, m6, r0, r1, r2, r3,
        e16 _ _ n0, e16 _ _ n2, e8 _ _ n4, e8 _ _ n5, e16 _ _ n6, show 2 ≤ l.length - 2 by omega,
        show 1 ≤ l.length - 4 by omega, show 1 ≤ l.length - 5 by omega,
        show 2 ≤ l.length - 6 by omega]
      all_goals (try split_ifs) <;> first | rfl | omega | simp_all
    have hr4 : ¬ (beNat ((l.drop 6).take 2) ≠ 1 ∧ beNat ((l.drop 6).take 2) ≠ 2) := by omega
    by_cases h14 : 14 ≤ l.length
    · by_cases h18 : 18 ≤ l.length
      · by_cases h24 : 24 ≤ l.length
        · simp [readFields_nil, readFields_plain, Field.settle_plain, Role.covered, hardware, protocol, hardwareLen, protocolLen, operation, senderMac,
            senderIp, targetMac, targetIp, u16Field, u8Field, arrayField, uintReads, arrayReads,
            capped, after, endWith, endRest, he, hlen, h2, h4, h5, h6, h8, hn, m0, m2, m4, m5, m6,
            r0, r1, r2, r3, r4, hr4, e16 _ _ n0, e16 _ _ n2, e8 _ _ n4, e8 _ _ n5, e16 _ _ n6,
            show 2 ≤ l.length - 2 by omega, show 1 ≤ l.length - 4 by omega,
            show 1 ≤ l.length - 5 by omega, show 2 ≤ l.length - 6 by omega,
            show 6 ≤ l.length - 8 by omega, show 4 ≤ l.length - 14 by omega,
            show 6 ≤ l.length - 18 by omega, show ¬ 4 ≤ l.length - 24 by omega]
          all_goals (try split_ifs) <;> first | rfl | omega | simp_all
        · simp [readFields_nil, readFields_plain, Field.settle_plain, Role.covered, hardware, protocol, hardwareLen, protocolLen, operation, senderMac,
            senderIp, targetMac, u16Field, u8Field, arrayField, uintReads, arrayReads,
            capped, after, endWith, endRest, he, hlen, h2, h4, h5, h6, h8, hn, m0, m2, m4, m5, m6,
            r0, r1, r2, r3, r4, hr4, e16 _ _ n0, e16 _ _ n2, e8 _ _ n4, e8 _ _ n5, e16 _ _ n6,
            show 2 ≤ l.length - 2 by omega, show 1 ≤ l.length - 4 by omega,
            show 1 ≤ l.length - 5 by omega, show 2 ≤ l.length - 6 by omega,
            show 6 ≤ l.length - 8 by omega, show 4 ≤ l.length - 14 by omega,
            show ¬ 6 ≤ l.length - 18 by omega]
          all_goals (try split_ifs) <;> first | rfl | omega | simp_all
      · simp [readFields_nil, readFields_plain, Field.settle_plain, Role.covered, hardware, protocol, hardwareLen, protocolLen, operation, senderMac,
          senderIp, u16Field, u8Field, arrayField, uintReads, arrayReads,
          capped, after, endWith, endRest, he, hlen, h2, h4, h5, h6, h8, hn, m0, m2, m4, m5, m6,
          r0, r1, r2, r3, r4, hr4, e16 _ _ n0, e16 _ _ n2, e8 _ _ n4, e8 _ _ n5, e16 _ _ n6,
          show 2 ≤ l.length - 2 by omega, show 1 ≤ l.length - 4 by omega,
          show 1 ≤ l.length - 5 by omega, show 2 ≤ l.length - 6 by omega,
          show 6 ≤ l.length - 8 by omega, show ¬ 4 ≤ l.length - 14 by omega]
        all_goals (try split_ifs) <;> first | rfl | omega | simp_all
    · simp [readFields_nil, readFields_plain, Field.settle_plain, Role.covered, hardware, protocol, hardwareLen, protocolLen, operation, senderMac,
        u16Field, u8Field, arrayField, uintReads, arrayReads,
        capped, after, endWith, endRest, he, hlen, h2, h4, h5, h6, h8, hn, m0, m2, m4, m5, m6,
        r0, r1, r2, r3, r4, hr4, e16 _ _ n0, e16 _ _ n2, e8 _ _ n4, e8 _ _ n5, e16 _ _ n6,
        show 2 ≤ l.length - 2 by omega, show 1 ≤ l.length - 4 by omega,
        show 1 ≤ l.length - 5 by omega, show 2 ≤ l.length - 6 by omega,
        show ¬ 6 ≤ l.length - 8 by omega]
      all_goals (try split_ifs) <;> first | rfl | omega | simp_all


/-- From its parser's start, the ARP `Packet` reads `packetReads`, on every
input: 28 bytes as its nine fields, refusing exactly when a rule fails, and
wanting more on shorter input. -/
theorem packet_reads (s : layout.Record arp.Packet error.Flaw Seen Parts)
    (hs : (PacketLayout).parser = ok s) :
    (layoutParser PacketLayout).ReadsFrom s packetReads := by
  have h := record_reads PacketWrites fields value Refusals.flaw nothing
    packet_shape s hs
  have he : recordReads value Refusals.flaw fields nothing = packetReads :=
    funext reads_eq
  rw [he] at h
  exact h

#print axioms packet_reads

end CodecMeaning.Arp
