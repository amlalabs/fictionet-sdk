import FictionetLayerIp
import RfcFormIpHost
import StorageLaws
import Ipv6Write
import IpLayer.Lemmas.SpecFields.Storage

/-! # Wire octets, boundary records and arena laws for `crates/layers/ip`

Bridges Aeneas's `U8`/`U32`/`U128`/`Slice`/`Array` values and
`fictionet_layer_ip::memory::Memory` arenas to `rfc/ip`'s `List UInt8`
(`CodecRfc.Checksum.wire`) and `StackBoundary` records. Reuses `wire` from
`crates/protocols/ip/verification` so every codec proof (`Ipv4Decode`, `Ipv4Write`,
`Ipv6Walk`, `Ipv6Write`, `IcmpHeaderRfc`, `IcmpChecksum`, `IcmpWrite`) composes
directly with no conversion layer. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip
open FictionetSpec.Ip FictionetSpec.Ip.Host
set_option autoImplicit false

namespace IpLayerWire

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

theorem ok_of_spec {α : Type} {m : Result α} {P : α → Prop} (h : m ⦃ P ⦄) :
    ∃ v, m = ok v ∧ P v := by
  cases m <;> simp_all

/-! ## `wire` and integer bounds -/

/-- The octets of translated bytes, as `rfc/ip` reads them. Definitionally equal
to the local `wire` notation in `crates/protocols/ip/verification`. -/
def wire (l : List U8) : List UInt8 := l.map (fun x : U8 => UInt8.ofBitVec x.bv)

theorem wire_eq (l : List U8) : wire l = l.map (fun x : U8 => UInt8.ofBitVec x.bv) := rfl

@[simp] theorem wire_length (l : List U8) : (wire l).length = l.length := by
  simp [wire]

@[simp] theorem wire_nil : wire [] = [] := rfl

@[simp] theorem wire_cons (x : U8) (xs : List U8) :
    wire (x :: xs) = UInt8.ofBitVec x.bv :: wire xs := rfl

@[simp] theorem wire_append (a b : List U8) : wire (a ++ b) = wire a ++ wire b := by
  simp [wire]

@[simp] theorem wire_take (l : List U8) (n : Nat) : wire (l.take n) = (wire l).take n := by
  simp [wire, List.map_take]

@[simp] theorem wire_drop (l : List U8) (n : Nat) : wire (l.drop n) = (wire l).drop n := by
  simp [wire, List.map_drop]

theorem toNat_ofBitVec (x : U8) : (UInt8.ofBitVec x.bv).toNat = x.val := rfl

theorem byteAt_wire (l : List U8) (i : Nat) (h : i < l.length) :
    byteAt (wire l) i = l[i].val := by
  simp [byteAt, wire, List.getElem?_map, List.getElem?_eq_getElem h]

/-- An octet read from a slice is that octet of its wire form. -/
theorem byteAt_wire_index {p : Slice U8} {i : Usize} {byte : U8}
    (read : p.index_usize i = ok byte) : byteAt (wire p.val) i.val = byte.val := by
  unfold Slice.index_usize at read
  cases found : p.val[i.val]? with
  | none => simp [found] at read
  | some value =>
    have equal : value = byte := by simpa [found] using read
    simp only [byteAt, wire, List.getElem?_map, found, Option.map_some, Option.getD_some, UInt8.toNat_ofBitVec]
    rw [equal]
    rfl

theorem byteAt_wire_ge (l : List U8) (i : Nat) (h : l.length ≤ i) :
    byteAt (wire l) i = 0 := by
  simp [byteAt, wire, List.getElem?_eq_none (by simpa using h)]

theorem u8_lt (x : U8) : x.val < 256 := by scalar_tac

theorem u16_lt (x : U16) : x.val < 65536 := by scalar_tac

theorem u32_lt (x : U32) : x.val < 2 ^ 32 := by scalar_tac

theorem u128_lt (x : U128) : x.val < 2 ^ 128 := by scalar_tac

/-! ## Big-endian octet lists (`natBytes`, `beNat`, `to_be_bytes`, `from_be_bytes`) -/

theorem beNat_succ (b : List UInt8) (i n : Nat) :
    beNat b i (n + 1) = beNat b i n * 256 + byteAt b (i + n) := by
  simp [beNat, List.range_succ, List.foldl_append]

theorem beNat_lt (b : List UInt8) (i : Nat) : ∀ n, beNat b i n < 256 ^ n := by
  intro n
  induction n with
  | zero => simp [beNat]
  | succ n ih =>
    rw [beNat_succ, Nat.pow_succ]
    have hlt : byteAt b (i + n) < 256 := by
      unfold byteAt
      cases h : b[i + n]? with
      | none => simp
      | some v => exact v.toNat_lt
    have : beNat b i n * 256 + 256 ≤ 256 ^ n * 256 := by
      have := Nat.mul_le_mul_right 256 (Nat.succ_le_of_lt ih)
      omega
    omega

theorem natBytes_succ (n x : Nat) :
    natBytes (n + 1) x = natBytes n (x / 256) ++ [UInt8.ofNat (x % 256)] := by
  simp only [natBytes, List.range_succ, List.map_append, List.map_cons, List.map_nil]
  congr 1
  · apply List.map_congr_left
    intro k hk
    have hk' : k < n := List.mem_range.mp hk
    have e : n + 1 - 1 - k = (n - 1 - k) + 1 := by omega
    rw [e, Nat.pow_succ, Nat.mul_comm, ← Nat.div_div_eq_div_mul]
  · simp

@[simp] theorem length_natBytes (n x : Nat) : (natBytes n x).length = n := by
  simp [natBytes]

theorem byteAt_append_left (a b : List UInt8) (i : Nat) (h : i < a.length) :
    byteAt (a ++ b) i = byteAt a i := by
  simp [byteAt, List.getElem?_append_left h]

theorem beNat_append (a : List UInt8) (b : UInt8) (n : Nat) (h : a.length = n) :
    beNat (a ++ [b]) 0 (n + 1) = beNat a 0 n * 256 + b.toNat := by
  rw [beNat_succ]
  have e : beNat (a ++ [b]) 0 n = beNat a 0 n := by
    unfold beNat
    apply List.foldl_ext
    intro acc k hk
    rw [byteAt_append_left _ _ _ (by rw [h]; have := List.mem_range.mp hk; omega)]
  rw [e]
  simp [byteAt, h]

theorem beNat_natBytes : ∀ (n x : Nat), beNat (natBytes n x) 0 n = x % 256 ^ n := by
  intro n
  induction n with
  | zero => intro x; simp [beNat, Nat.mod_one]
  | succ n ih =>
    intro x
    rw [natBytes_succ, beNat_append _ _ _ (length_natBytes n _), ih]
    simp only [UInt8.toNat_ofNat', Nat.reducePow]
    rw [Nat.pow_succ, Nat.mul_comm (256 ^ n) 256, Nat.mod_mul, Nat.mod_mod]
    ring

theorem natBytes_inj (n a b : Nat) (ha : a < 256 ^ n) (hb : b < 256 ^ n)
    (h : natBytes n a = natBytes n b) : a = b := by
  have e := congrArg (fun l => beNat l 0 n) h
  simp only [beNat_natBytes, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at e
  exact e

theorem natBytes4_inj (a b : Nat) (ha : a < 2 ^ 32) (hb : b < 2 ^ 32)
    (h : natBytes 4 a = natBytes 4 b) : a = b :=
  natBytes_inj 4 a b (by simpa using ha) (by simpa using hb) h

theorem natBytes16_inj (a b : Nat) (ha : a < 2 ^ 128) (hb : b < 2 ^ 128)
    (h : natBytes 16 a = natBytes 16 b) : a = b :=
  natBytes_inj 16 a b (by simpa using ha) (by simpa using hb) h

theorem byteAt_natBytes (n x i : Nat) (h : i < n) :
    byteAt (natBytes n x) i = x / 256 ^ (n - 1 - i) % 256 := by
  simp [byteAt, natBytes, h]

theorem byte0_natBytes4 (x : Nat) (hx : x < 2 ^ 32) :
    byteAt (natBytes 4 x) 0 = x / 16777216 := by
  rw [byteAt_natBytes 4 x 0 (by omega)]
  have : x / 16777216 < 256 := by omega
  simpa using Nat.mod_eq_of_lt this

theorem byte0_natBytes16 (x : Nat) (hx : x < 2 ^ 128) :
    byteAt (natBytes 16 x) 0 = x / 2 ^ 120 := by
  rw [byteAt_natBytes 16 x 0 (by omega)]
  have hpow : (256 : Nat) ^ 15 = 2 ^ 120 := by norm_num
  rw [show 16 - 1 - 0 = 15 by omega, hpow]
  have : x / 2 ^ 120 < 256 := by omega
  exact Nat.mod_eq_of_lt this

theorem byte1_natBytes16 (x : Nat) (_hx : x < 2 ^ 128) :
    byteAt (natBytes 16 x) 1 = x / 2 ^ 112 % 256 := by
  rw [byteAt_natBytes 16 x 1 (by omega)]
  have hpow : (256 : Nat) ^ 14 = 2 ^ 112 := by norm_num
  rw [show 16 - 1 - 1 = 14 by omega, hpow]

theorem beNat_of_wire_length_aux : ∀ (n : Nat) (b : List UInt8), b.length = n →
    natBytes n (beNat b 0 n) = b
  | 0, [], _ => rfl
  | 0, _ :: _, h => by simp at h
  | n + 1, b, hl => by
    have hne : b ≠ [] := by intro e; subst e; simp at hl
    have hsplit : b = b.dropLast ++ [b.getLast hne] := (List.dropLast_append_getLast hne).symm
    have hdl : b.dropLast.length = n := by rw [List.length_dropLast, hl]; omega
    have hbe : beNat b 0 (n + 1) = beNat b.dropLast 0 n * 256 + (b.getLast hne).toNat := by
      conv_lhs => rw [hsplit]
      exact beNat_append b.dropLast (b.getLast hne) n hdl
    have hlt : (b.getLast hne).toNat < 256 := (b.getLast hne).toNat_lt
    rw [natBytes_succ, hbe,
      show (beNat b.dropLast 0 n * 256 + (b.getLast hne).toNat) / 256 =
        beNat b.dropLast 0 n by omega,
      show (beNat b.dropLast 0 n * 256 + (b.getLast hne).toNat) % 256 =
        (b.getLast hne).toNat by omega,
      UInt8.ofNat_toNat, beNat_of_wire_length_aux n b.dropLast hdl]
    exact hsplit.symm

theorem beNat_of_wire_length (b : List UInt8) (n : Nat) (hl : b.length = n) :
    natBytes n (beNat b 0 n) = b :=
  beNat_of_wire_length_aux n b hl

theorem wire_beNat_eq (l : List U8) : Wire.beNat l = beNat (wire l) 0 l.length := by
  have h : ∀ k (hk : k ≤ l.length),
      (l.take k).foldl (fun acc (x : U8) => acc * 256 + x.val) 0 = beNat (wire l) 0 k := by
    intro k
    induction k with
    | zero => intro _; simp [beNat]
    | succ k ih =>
      intro hk
      rw [List.take_succ_eq_append_getElem (by omega), List.foldl_append, List.foldl_cons,
        List.foldl_nil, ih (by omega), beNat_succ, Nat.zero_add, byteAt_wire _ k (by omega)]
  have hfull := h l.length (le_refl _)
  rw [List.take_length] at hfull
  exact hfull

theorem u32_to_be_bytes_wire (x : U32) :
    wire (core.num.U32.to_be_bytes x).val = natBytes 4 x.val := by
  rw [CodecMeaning.u32_to_be_bytes x, IcmpChecksum.natBytes_wire]
  rfl

theorem u128_to_be_bytes_wire (x : U128) :
    wire (core.num.U128.to_be_bytes x).val = natBytes 16 x.val := by
  rw [CodecMeaning.u128_to_be_bytes x, IcmpChecksum.natBytes_wire]
  rfl

theorem u32_from_be_bytes_val (a : Std.Array U8 4#usize) :
    (core.num.U32.from_be_bytes a).val = beNat (wire a.val) 0 4 := by
  rw [CodecMeaning.u32_from_be_bytes a, wire_beNat_eq]
  simp

theorem u32_from_be_bytes_wire (a : Std.Array U8 4#usize) :
    natBytes 4 (core.num.U32.from_be_bytes a).val = wire a.val := by
  rw [u32_from_be_bytes_val]
  exact beNat_of_wire_length (wire a.val) 4 (by simp)

theorem u128_from_be_bytes_val (a : Std.Array U8 16#usize) :
    (core.num.U128.from_be_bytes a).val = beNat (wire a.val) 0 16 := by
  rw [CodecMeaning.u128_from_be_bytes a, wire_beNat_eq]
  simp

theorem u128_from_be_bytes_wire (a : Std.Array U8 16#usize) :
    natBytes 16 (core.num.U128.from_be_bytes a).val = wire a.val := by
  rw [u128_from_be_bytes_val]
  exact beNat_of_wire_length (wire a.val) 16 (by simp)

theorem addr4_natBytes (x : U32) : addr4 (natBytes 4 x.val) = x.bv := by
  unfold addr4
  rw [beNat_natBytes]
  have hlt : x.val < 256 ^ 4 := by have := u32_lt x; omega
  rw [Nat.mod_eq_of_lt hlt]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (u32_lt x)]
  rfl

/-- The first octet of a 32-bit address holds its top eight bits. -/
theorem natBytes4_head_toNat (x : U32) : ((natBytes 4 x.val).headD 0).toNat = x.val >>> 24 := by
  have hlt := u32_lt x
  simp [natBytes, List.range_succ, Nat.shiftRight_eq_div_pow]
  omega

theorem addr6_natBytes (x : U128) : addr6 (natBytes 16 x.val) = x.bv := by
  unfold addr6
  rw [beNat_natBytes]
  have hlt : x.val < 256 ^ 16 := by have := u128_lt x; norm_num at *; omega
  rw [Nat.mod_eq_of_lt hlt]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (u128_lt x)]
  rfl

/-! ## Boundary value maps -/

/-- A translated `Address` as `rfc/ip` reads it: its 4 or 16 octets. -/
def addrOf : fictionet_core.addresses.Address → List UInt8
  | .V4 a => wire a.val
  | .V6 a => wire a.val

theorem addrOf_v4 (x : U32) :
    fictionet_core.addresses.Address.v4 x = ok (.V4 (core.num.U32.to_be_bytes x)) ∧
      addrOf (.V4 (core.num.U32.to_be_bytes x)) = natBytes 4 x.val := by
  refine ⟨by unfold fictionet_core.addresses.Address.v4; simp [lift], ?_⟩
  exact u32_to_be_bytes_wire x

theorem addrOf_v6 (x : U128) :
    fictionet_core.addresses.Address.v6 x = ok (.V6 (core.num.U128.to_be_bytes x)) ∧
      addrOf (.V6 (core.num.U128.to_be_bytes x)) = natBytes 16 x.val := by
  refine ⟨by unfold fictionet_core.addresses.Address.v6; simp [lift], ?_⟩
  exact u128_to_be_bytes_wire x

/-- A translated `LinkCast` as `StackBoundary.LinkCast`. -/
def linkOf : fictionet_interface_packets.LinkCast → StackBoundary.LinkCast
  | .Unicast => .unicast
  | .Multicast => .multicast
  | .Broadcast => .broadcast

/-- A translated `SendRefusal` as `StackBoundary.SendRefusal`. -/
def sendRefusalOf : fictionet_interface_datagrams.SendRefusal → StackBoundary.SendRefusal
  | .Arguments => .arguments
  | .NoRoute => .noRoute
  | .TooLarge _ => .tooLarge
  | .LocalNetwork => .localNetwork
  | .AddressUnreachable6 => .addressUnreachable6

theorem cast6_spec (m : Bool) :
    cast6 m = ok (if m then fictionet_interface_packets.LinkCast.Multicast
      else fictionet_interface_packets.LinkCast.Unicast) := by
  unfold cast6; cases m <;> rfl

/-! ## Arena lens laws for `memory.Memory` -/

/-- The caller's `Memory` arenas behave as slices (`Machines.Storage.SliceLawful`
for every arena of `memory.Memory`). -/
structure MemLaws
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) : Prop where
  law4 : Machines.Storage.SliceLawful
    mem.coreconvertAsRefSelf_Addresses4SliceCidr4Inst
    mem.coreconvertAsMutSelf_Addresses4SliceCidr4Inst
  law6 : Machines.Storage.SliceLawful
    mem.coreconvertAsRefSelf_Addresses6SliceCidr6Inst
    mem.coreconvertAsMutSelf_Addresses6SliceCidr6Inst
  lawR4 : Machines.Storage.SliceLawful
    mem.coreconvertAsRefSelf_Routes4SliceRoute4Inst
    mem.coreconvertAsMutSelf_Routes4SliceRoute4Inst
  lawR6 : Machines.Storage.SliceLawful
    mem.coreconvertAsRefSelf_Routes6SliceRoute6Inst
    mem.coreconvertAsMutSelf_Routes6SliceRoute6Inst
  lawSl : Machines.Storage.SliceLawful
    mem.coreconvertAsRefSelf_SlotsSliceSlotInst
    mem.coreconvertAsMutSelf_SlotsSliceSlotInst
  lawRe : Machines.Storage.SliceLawful
    mem.coreconvertAsRefSelf_ReassemblySliceU8Inst
    mem.coreconvertAsMutSelf_ReassemblySliceU8Inst
  lawM : Machines.Storage.SliceLawful
    mem.coreconvertAsRefSelf_MessagesSliceMessageInst
    mem.coreconvertAsMutSelf_MessagesSliceMessageInst
  lawB : Machines.Storage.SliceLawful
    mem.coreconvertAsRefSelf_MessageBytesSliceU8Inst
    mem.coreconvertAsMutSelf_MessageBytesSliceU8Inst
  growsB : Machines.Storage.GrowsLawful mem.MESSAGE_BYTES_GROW mem.coreconvertAsRefSelf_MessageBytesSliceU8Inst
    mem.more_message_bytes
  lawP4 : Machines.Storage.SliceLawful
    mem.coreconvertAsRefSelf_PathMtu4SlicePathMtu4Inst
    mem.coreconvertAsMutSelf_PathMtu4SlicePathMtu4Inst
  lawP6 : Machines.Storage.SliceLawful
    mem.coreconvertAsRefSelf_PathMtu6SlicePmtu6Inst
    mem.coreconvertAsMutSelf_PathMtu6SlicePmtu6Inst

theorem MemLaws.ref4
    {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} (h : MemLaws mem) (a : A4) :
    ∃ s, mem.coreconvertAsRefSelf_Addresses4SliceCidr4Inst.as_ref a = ok s := by
  obtain ⟨s, _, hr, _⟩ := h.law4 a; exact ⟨s, hr⟩

theorem MemLaws.mut4
    {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} (h : MemLaws mem) (a : A4) (s : Slice Cidr4)
    (href : mem.coreconvertAsRefSelf_Addresses4SliceCidr4Inst.as_ref a = ok s) :
    ∃ back, mem.coreconvertAsMutSelf_Addresses4SliceCidr4Inst.as_mut a = ok (s, back) ∧
      ∀ s', s'.length = s.length →
        mem.coreconvertAsRefSelf_Addresses4SliceCidr4Inst.as_ref (back s') = ok s' := by
  obtain ⟨s0, back, law⟩ := h.law4.fields_at a
  have hs := law.ref_eq
  rw [href, ok.injEq] at hs; subst hs; exact ⟨back, law.mut_eq, law.back_ref⟩

theorem MemLaws.ref6
    {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} (h : MemLaws mem) (a : A6) :
    ∃ s, mem.coreconvertAsRefSelf_Addresses6SliceCidr6Inst.as_ref a = ok s := by
  obtain ⟨s, _, hr, _⟩ := h.law6 a; exact ⟨s, hr⟩

theorem MemLaws.mut6
    {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} (h : MemLaws mem) (a : A6) (s : Slice Cidr6)
    (href : mem.coreconvertAsRefSelf_Addresses6SliceCidr6Inst.as_ref a = ok s) :
    ∃ back, mem.coreconvertAsMutSelf_Addresses6SliceCidr6Inst.as_mut a = ok (s, back) ∧
      ∀ s', s'.length = s.length →
        mem.coreconvertAsRefSelf_Addresses6SliceCidr6Inst.as_ref (back s') = ok s' := by
  obtain ⟨s0, back, law⟩ := h.law6.fields_at a
  have hs := law.ref_eq
  rw [href, ok.injEq] at hs; subst hs; exact ⟨back, law.mut_eq, law.back_ref⟩

theorem MemLaws.refSl
    {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} (h : MemLaws mem) (a : Sl) :
    ∃ s, mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref a = ok s := by
  obtain ⟨s, _, hr, _⟩ := h.lawSl a; exact ⟨s, hr⟩

theorem MemLaws.refRe
    {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} (h : MemLaws mem) (a : Re) :
    ∃ s, mem.coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref a = ok s := by
  obtain ⟨s, _, hr, _⟩ := h.lawRe a; exact ⟨s, hr⟩

theorem MemLaws.refM
    {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} (h : MemLaws mem) (a : Ms) :
    ∃ s, mem.coreconvertAsRefSelf_MessagesSliceMessageInst.as_ref a = ok s := by
  obtain ⟨s, _, hr, _⟩ := h.lawM a; exact ⟨s, hr⟩

theorem MemLaws.mutM
    {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} (h : MemLaws mem) (a : Ms) (s : Slice icmp.Message)
    (href : mem.coreconvertAsRefSelf_MessagesSliceMessageInst.as_ref a = ok s) :
    ∃ back, mem.coreconvertAsMutSelf_MessagesSliceMessageInst.as_mut a = ok (s, back) ∧
      ∀ s', s'.length = s.length →
        mem.coreconvertAsRefSelf_MessagesSliceMessageInst.as_ref (back s') = ok s' := by
  obtain ⟨s0, back, law⟩ := h.lawM.fields_at a
  have hs := law.ref_eq
  rw [href, ok.injEq] at hs; subst hs; exact ⟨back, law.mut_eq, law.back_ref⟩

theorem MemLaws.refB
    {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} (h : MemLaws mem) (a : Mb) :
    ∃ s, mem.coreconvertAsRefSelf_MessageBytesSliceU8Inst.as_ref a = ok s := by
  obtain ⟨s, _, hr, _⟩ := h.lawB a; exact ⟨s, hr⟩

theorem MemLaws.mutB
    {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} (h : MemLaws mem) (a : Mb) (s : Slice U8)
    (href : mem.coreconvertAsRefSelf_MessageBytesSliceU8Inst.as_ref a = ok s) :
    ∃ back, mem.coreconvertAsMutSelf_MessageBytesSliceU8Inst.as_mut a = ok (s, back) ∧
      ∀ s', s'.length = s.length →
        mem.coreconvertAsRefSelf_MessageBytesSliceU8Inst.as_ref (back s') = ok s' := by
  obtain ⟨s0, back, law⟩ := h.lawB.fields_at a
  have hs := law.ref_eq
  rw [href, ok.injEq] at hs; subst hs; exact ⟨back, law.mut_eq, law.back_ref⟩

end IpLayerWire
