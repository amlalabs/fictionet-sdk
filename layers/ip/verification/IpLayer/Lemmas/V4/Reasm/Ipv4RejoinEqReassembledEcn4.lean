import Ipv4Rejoin
import IpLayer.Lemmas.Redirect
import IpLayer.Lemmas.V4.Base.Taken

/-! # IP layer proofs: V4 Reasm

This file: `step_bind`, `overwrite_take10`, `overwrite_drop12`, `withChecksum_set1`, `ipv4_rejoin_eq_reassembledEcn4`, `V4HeldData`, and more. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerQueue IpLayerSend IpLayerReassemble IpLayerRedirect
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
set_option autoImplicit false

namespace IpLayerV4

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
open scoped Classical

private theorem step_bind {α β : Type} {x : Result α} {a : α} {f : α → Result β} {r : Result β}
    (hx : x = ok a) (hf : f a = r) : (do let y ← x; f y) = r := by
  rw [hx, bind_ok, hf]

/-! ## Bridging `ipv4.rejoin` to `reassembledEcn4` -/

private theorem overwrite_take10 (l x : Bytes) (h10 : 10 ≤ l.length) :
    (overwrite l 10 x).take 10 = l.take 10 := by
  unfold overwrite
  rw [List.append_assoc, List.take_append_of_le_length (by simp; omega), List.take_take]
  simp

private theorem overwrite_drop12 (l x : Bytes) (hx : x.length = 2) (h12 : 12 ≤ l.length) :
    (overwrite l 10 x).drop 12 = l.drop 12 := by
  unfold overwrite
  rw [List.drop_append_of_le_length (by simp [hx]; omega)]
  simp [hx]

theorem withChecksum_set1 (raw : Bytes) (b : UInt8) (h12 : 12 ≤ raw.length) :
    withChecksum ((withChecksum raw 10).set 1 b) 10 = withChecksum (raw.set 1 b) 10 := by
  have hnat_len : ∀ l : Bytes, (natBytes 2 (Wire.internetChecksum (toWire (overwrite l 10 [0, 0])))).length = 2 := by
    intro _; unfold natBytes; rfl
  have hov0_len : (overwrite raw 10 [0, 0]).length = raw.length := by
    unfold overwrite; simp; omega
  have htake10 : ((withChecksum raw 10).set 1 b).take 10 = (raw.set 1 b).take 10 := by
    rw [List.take_set, List.take_set]
    unfold withChecksum
    rw [overwrite_take10 _ _ (by omega), overwrite_take10 _ _ (by omega)]
  have hdrop12 : ((withChecksum raw 10).set 1 b).drop 12 = (raw.set 1 b).drop 12 := by
    rw [List.drop_set_of_lt (by omega), List.drop_set_of_lt (by omega)]
    unfold withChecksum
    rw [overwrite_drop12 _ _ (hnat_len _) (by omega), overwrite_drop12 _ _ rfl h12]
  have hov : overwrite ((withChecksum raw 10).set 1 b) 10 [0, 0] =
      overwrite (raw.set 1 b) 10 [0, 0] := by
    unfold overwrite
    rw [htake10, show (10 + ([0, 0] : Bytes).length) = 12 from rfl, hdrop12]
  show (let z := overwrite ((withChecksum raw 10).set 1 b) 10 [0, 0]
        overwrite z 10 (natBytes 2 (Wire.internetChecksum (toWire z)))) =
       (let z := overwrite (raw.set 1 b) 10 [0, 0]
        overwrite z 10 (natBytes 2 (Wire.internetChecksum (toWire z))))
  rw [hov]

/-- What `ipv4.rejoin` makes of the reassembled `unit` (header `hdr`, data `body`): the whole
datagram `unit1` with the ECN field `ecn` and its total length set. -/
structure Rejoin4Post (unit : Slice U8) (hl : Usize) (ecn : U8) (hdr body : Bytes)
    (unit1 : Slice U8) : Prop where
  run : fictionet_proto_ip.ipv4.rejoin unit hl ecn = ok (true, unit1)
  length_eq : unit1.length = unit.length
  bytes : wire unit1.val = reassembledEcn4 hdr body.length ecn.val ++ body
  whole : Whole4 (wire unit1.val)
  options_eq : options4 (wire unit1.val) = options4 (wire unit.val)
  total_len : v4TotalLength (wire unit1.val) = unit1.length

/-- `ipv4.rejoin` preserves both the IPv4 reserved flag bit and DF (`& 0xc000`),
producing the exact byte sequence `reassembledEcn4 hdr body.length ecn.val ++ body`
and a whole datagram (`Whole4`). -/
theorem ipv4_rejoin_eq_reassembledEcn4 (unit : Slice U8) (hl : Usize) (ecn : U8)
    (hdr body : Bytes)
    (hunit : wire unit.val = hdr ++ body)
    (hhl_len : hdr.length = hl.val)
    (h20 : 20 ≤ hl.val) (h60 : hl.val ≤ 60) (hmax : unit.length ≤ 65535)
    (hecn : ecn.val < 4) :
    ∃ unit1, Rejoin4Post unit hl ecn hdr body unit1 := by
  have hun_len : unit.length = hl.val + body.length := by
    have := congrArg List.length hunit
    rw [wire_length, List.length_append, hhl_len] at this; exact this
  have h12 : 12 ≤ unit.val.length := by show 12 ≤ unit.length; omega
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, rest, hu⟩ :=
    Ipv4Rejoin.split12 unit.val h12
  obtain ⟨⟨rb, unit1⟩, hrej, hrb, hlen1, t, T1, T0, F1, F0, S1, S0, hu1, ht, hT, hF, hS⟩ :=
    ok_of_spec (Ipv4Rejoin.rejoin_true unit hl ecn h20 h60 (by omega) hmax
      a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 rest hu)
  dsimp only at hrb hlen1 hu1
  subst hrb
  -- Relate `hdr` and `body` to `rest`!
  have hrest_hdr : wire (([a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11] ++ rest).take hl.val) = hdr := by
    rw [← hu, wire_take, hunit, ← hhl_len, List.take_left]
  have hrest_drop : wire (rest.drop (hl.val - 12)) = body := by
    have h1 := congrArg (List.drop hl.val) hunit
    rw [← hhl_len, List.drop_left, hu, wire_append, List.drop_append] at h1
    have h12l : (wire [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11]).length = 12 := rfl
    rw [List.drop_eq_nil_of_le (by omega), List.nil_append, h12l, ← wire_drop, hhl_len] at h1
    exact h1
  have hpre_take0 : ([a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11] ++ rest).take hl.val =
      [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11] ++ rest.take (hl.val - 12) := by
    rw [List.take_append, List.take_of_length_le (by simp; omega)]; rfl
  have h12_hdr : 12 ≤ hdr.length := by omega
  have hba1 : byteAt hdr 1 = a1.val := by
    have := congrArg (fun b => byteAt b 1) hrest_hdr
    rw [← this, hpre_take0]; simp [byteAt, wire]
  have hba6 : byteAt hdr 6 = a6.val := by
    have := congrArg (fun b => byteAt b 6) hrest_hdr
    rw [← this, hpre_take0]; simp [byteAt, wire]
  have hF0 : F0.val = 0 := by have := u8_lt F0; have := u8_lt F1; have := u8_lt a6; omega
  have hF1 : F1.val = a6.val / 64 * 64 := by
    have := u8_lt F0; have := u8_lt F1; have := u8_lt a6; omega
  have hT1 : T1.val = unit.length / 256 := by have := u8_lt T0; have := u8_lt T1; omega
  have hT0 : T0.val = unit.length % 256 := by have := u8_lt T0; have := u8_lt T1; omega
  have hu8_eq : ∀ (x : U8) (n : Nat), x.val = n % 256 → UInt8.ofBitVec x.bv = UInt8.ofNat n := by
    intro x n hx; apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
    change (UInt8.ofBitVec x.bv).toNat = (UInt8.ofNat n).toNat
    simp only [UInt8.toNat_ofBitVec, UScalar.bv_toNat, UInt8.toNat_ofNat']; exact hx
  -- Show the zeroed header equals `overwrite (raw.set 1 ...) 10 [0, 0]`:
  let raw := (((hdr.set 2 (UInt8.ofNat ((hdr.length + body.length) / 256))).set 3
      (UInt8.ofNat (hdr.length + body.length))).set 6 (UInt8.ofNat (byteAt hdr 6 / 64 * 64))).set 7 0
  have hraw_len : raw.length = hl.val := by simp [raw, hhl_len]
  let raw1 := raw.set 1 (UInt8.ofNat (byteAt hdr 1 / 4 * 4 + ecn.val))
  have hraw1_len : raw1.length = hl.val := by simp [raw1, hraw_len]
  have hzero_hdr : wire (([a0, t, T1, T0, a4, a5, F1, F0, a8, a9, 0#u8, 0#u8] ++ rest).take hl.val) =
      overwrite raw1 10 [0, 0] := by
    have hpre_take : ([a0, t, T1, T0, a4, a5, F1, F0, a8, a9, 0#u8, 0#u8] ++ rest).take hl.val =
        [a0, t, T1, T0, a4, a5, F1, F0, a8, a9, 0#u8, 0#u8] ++ rest.take (hl.val - 12) := by
      rw [List.take_append, List.take_of_length_le (by simp; omega)]; rfl
    have hhdr_split : hdr =
        UInt8.ofBitVec a0.bv :: UInt8.ofBitVec a1.bv :: UInt8.ofBitVec a2.bv ::
        UInt8.ofBitVec a3.bv :: UInt8.ofBitVec a4.bv :: UInt8.ofBitVec a5.bv ::
        UInt8.ofBitVec a6.bv :: UInt8.ofBitVec a7.bv :: UInt8.ofBitVec a8.bv ::
        UInt8.ofBitVec a9.bv :: UInt8.ofBitVec a10.bv :: UInt8.ofBitVec a11.bv ::
        wire (rest.take (hl.val - 12)) := by
      rw [← hrest_hdr, hpre_take0, wire_append]; rfl
    have ht_eq : UInt8.ofBitVec t.bv = UInt8.ofNat (byteAt hdr 1 / 4 * 4 + ecn.val) :=
      hu8_eq t _ (by rw [ht, hba1, Nat.mod_eq_of_lt hecn, Nat.mod_eq_of_lt (by have := u8_lt a1; omega)])
    have hT1_eq : UInt8.ofBitVec T1.bv = UInt8.ofNat ((hdr.length + body.length) / 256) :=
      hu8_eq T1 _ (by rw [hT1, hhl_len, ← hun_len, Nat.mod_eq_of_lt (by omega)])
    have hT0_eq : UInt8.ofBitVec T0.bv = UInt8.ofNat (hdr.length + body.length) :=
      hu8_eq T0 _ (by rw [hT0, hhl_len, ← hun_len])
    have hF1_eq : UInt8.ofBitVec F1.bv = UInt8.ofNat (byteAt hdr 6 / 64 * 64) :=
      hu8_eq F1 _ (by rw [hF1, hba6, Nat.mod_eq_of_lt (by have := u8_lt a6; omega)])
    have hF0_eq : UInt8.ofBitVec F0.bv = 0 :=
      hu8_eq F0 0 (by simpa using hF0)
    have hraw1_eq : raw1 =
        UInt8.ofBitVec a0.bv :: UInt8.ofBitVec t.bv :: UInt8.ofBitVec T1.bv ::
        UInt8.ofBitVec T0.bv :: UInt8.ofBitVec a4.bv :: UInt8.ofBitVec a5.bv ::
        UInt8.ofBitVec F1.bv :: UInt8.ofBitVec F0.bv :: UInt8.ofBitVec a8.bv ::
        UInt8.ofBitVec a9.bv :: UInt8.ofBitVec a10.bv :: UInt8.ofBitVec a11.bv ::
        wire (rest.take (hl.val - 12)) := by
      dsimp only [raw1, raw]
      rw [← ht_eq, ← hT1_eq, ← hT0_eq, ← hF1_eq, ← hF0_eq]
      conv_lhs => rw [hhdr_split]
      rfl
    rw [hpre_take, wire_append, hraw1_eq]
    rfl
  have hcsum_eq : S1.val * 256 + S0.val = Wire.internetChecksum (toWire (overwrite raw1 10 [0, 0])) := by
    rw [hS, ← hzero_hdr]
    change Wire.internetChecksum _ = Wire.internetChecksum (toWire (IpCodecWire.octets _))
    rw [IpCodecWire.toWire_octets]
  have hS1 : S1.val = Wire.internetChecksum (toWire (overwrite raw1 10 [0, 0])) / 256 := by
    have := u8_lt S0; have := u8_lt S1; omega
  have hS0 : S0.val = Wire.internetChecksum (toWire (overwrite raw1 10 [0, 0])) % 256 := by
    have := u8_lt S0; have := u8_lt S1; omega
  have hcsum_lt : Wire.internetChecksum (toWire (overwrite raw1 10 [0, 0])) < 65536 := by
    unfold Wire.internetChecksum; have := Wire.foldCarries_lt (Wire.onesSum (toWire (overwrite raw1 10 [0, 0]))); omega
  have hhdr_final : wire (([a0, t, T1, T0, a4, a5, F1, F0, a8, a9, S1, S0] ++ rest).take hl.val) =
      reassembledEcn4 hdr body.length ecn.val := by
    unfold reassembledEcn4 reassembled4
    change _ = withChecksum ((withChecksum raw 10).set 1 (UInt8.ofNat (byteAt hdr 1 / 4 * 4 + ecn.val))) 10
    rw [withChecksum_set1 raw _ (by omega)]
    change _ = withChecksum raw1 10
    unfold withChecksum; dsimp only
    have hnat2 : natBytes 2 (Wire.internetChecksum (toWire (overwrite raw1 10 [0, 0]))) =
        [UInt8.ofBitVec S1.bv, UInt8.ofBitVec S0.bv] := by
      unfold natBytes; rw [show List.range 2 = [0, 1] from rfl]
      simp only [List.map_cons, List.map_nil, Nat.reduceSub, Nat.pow_one, Nat.pow_zero, Nat.div_one]
      congr 1
      · exact (hu8_eq S1 (Wire.internetChecksum (toWire (overwrite raw1 10 [0, 0])) / 256 % 256)
          (by rw [hS1, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)])).symm
      · congr 1
        exact (hu8_eq S0 (Wire.internetChecksum (toWire (overwrite raw1 10 [0, 0])) % 256)
          (by rw [hS0, Nat.mod_mod])).symm
    rw [hnat2, ← hzero_hdr]
    have hpre1 : ([a0, t, T1, T0, a4, a5, F1, F0, a8, a9, S1, S0] ++ rest).take hl.val =
        [a0, t, T1, T0, a4, a5, F1, F0, a8, a9, S1, S0] ++ rest.take (hl.val - 12) := by
      rw [List.take_append, List.take_of_length_le (by simp; omega)]; rfl
    have hpre0 : ([a0, t, T1, T0, a4, a5, F1, F0, a8, a9, 0#u8, 0#u8] ++ rest).take hl.val =
        [a0, t, T1, T0, a4, a5, F1, F0, a8, a9, 0#u8, 0#u8] ++ rest.take (hl.val - 12) := by
      rw [List.take_append, List.take_of_length_le (by simp; omega)]; rfl
    rw [hpre1, hpre0]
    simp [overwrite, wire]
  have hfull_eq : wire unit1.val = reassembledEcn4 hdr body.length ecn.val ++ body := by
    rw [← hhdr_final, ← hrest_drop, hu1]
    have h1 : ([a0, t, T1, T0, a4, a5, F1, F0, a8, a9, S1, S0] ++ rest).take hl.val ++
        rest.drop (hl.val - 12) = [a0, t, T1, T0, a4, a5, F1, F0, a8, a9, S1, S0] ++ rest := by
      rw [List.take_append, List.take_of_length_le (by simp; omega), List.append_assoc]
      congr 1
      exact List.take_append_drop (hl.val - 12) rest
    rw [← wire_append, h1]
  have hwhole : Whole4 (wire unit1.val) := by
    have hb6 : byteAt (wire unit1.val) 6 = F1.val := by rw [hu1]; simp [byteAt, wire]
    have hb7 : byteAt (wire unit1.val) 7 = F0.val := by rw [hu1]; simp [byteAt, wire]
    have hmf : v4MF (wire unit1.val) = false := by
      unfold v4MF; rw [hb6, hF1]; simp; omega
    have hfo : v4FragmentOffset (wire unit1.val) = 0 := by
      unfold v4FragmentOffset be16 beNat; simp [List.range_succ, hb6, hb7, hF1, hF0]; omega
    exact ⟨hmf, hfo⟩
  have htl1 : v4TotalLength (wire unit1.val) = unit1.length := by
    have hb2 : byteAt (wire unit1.val) 2 = T1.val := by rw [hu1]; simp [byteAt, wire]
    have hb3 : byteAt (wire unit1.val) 3 = T0.val := by rw [hu1]; simp [byteAt, wire]
    have hbe : v4TotalLength (wire unit1.val) = byteAt (wire unit1.val) 2 * 256 + byteAt (wire unit1.val) 3 := by
      unfold v4TotalLength be16 beNat
      rw [show List.range 2 = [0, 1] from rfl]
      simp
    rw [hbe, hb2, hb3, hT1, hT0, hlen1, Nat.mul_comm]
    exact Nat.div_add_mod unit.length 256
  have options_eq : options4 (wire unit1.val) = options4 (wire unit.val) := by
    have ihl : v4Ihl (wire unit1.val) = v4Ihl (wire unit.val) := by
      rw [hu1, hu]
      rfl
    have tail : (wire unit1.val).drop 20 = (wire unit.val).drop 20 := by
      rw [← wire_drop, ← wire_drop, hu1, hu]
      rfl
    unfold options4 header4
    rw [ihl, List.drop_take, List.drop_take, tail]
  exact ⟨unit1, {
    run := hrej
    length_eq := hlen1
    bytes := hfull_eq
    whole := hwhole
    options_eq := options_eq
    total_len := htl1 }⟩

/-! ## `V4HeldData` and `v4_reassembled_spec` -/

/-- All invariants and RFC proof data carried when `v4.reassembled` returns
`Arrival.Held` — lets `IpLayerTop` discharge `HeldThen` (`drop`, `held`,
`release none`, `release (some k)`) in a few lines. -/
structure V4HeldData
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (q : Whole.State) where
  idx : Usize
  k : FictionetSpec.Ip.Host.Key
  r : FictionetSpec.Ip.Host.Reassembly
  n : Nat
  z : FictionetSpec.Ip.Host.Zero
  body : Bytes
  code : Nat
  cast : fictionet_interface_packets.LinkCast
  unit : Slice U8
  u : fictionet_interface_datagrams.Up
        (fictionet_interface_datagrams.Datagram (Slice U8))
        (fictionet_interface_datagrams.Errored (Slice U8))
  heldInv : ReasmHeldInv mem (hostOf c e4 e6 g4 g6) s.reasm
    (q.reasm.filter (fun e => decide (e.1 ≠ k))) idx k
  idxLt : idx.val < s.reasm.count.val
  holdingEq : s.reasm.holding = idx
  slotV4 : ∀ ss, mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref s.reasm.slots = ok ss →
    ∃ (h : idx.val < ss.val.length), (ss.val[idx.val]'h).key.version = .V4 ∧ (ss.val[idx.val]'h).cast = cast
  unitOk : reasm.Reassembly.unit mem s.reasm idx = ok unit
  heldOk : v4.held mem s.host cast unit = ok (some u)
  memQ : (k, r) ∈ q.reasm
  heldEq : q.held = some k
  kV4 : ∃ sv dv pr i, k = .v4 sv dv pr i
  finished : Finished r n z
  fitLimit : FitsReassembly4 (hostOf c e4 e6 g4 g6) q.reassembly_data4 z.header.length n
  reasmBody : Reassembles r.fragments n body
  reasmEcn : ReassemblyEcn r.fragments code
  fullEq : wire unit.val = reassembledEcn4 z.header n code ++ body
  linkEq : (castOf cast != .unicast) = z.linkGroup
  whole : Whole4 (wire unit.val)
  outcome :
    (v4Protocol (wire unit.val) ≠ 1 ∧
      ∃ out, Recv4 (hostOf c e4 e6 g4 g6) (wire unit.val) (castOf cast) out ∧
        ∃ pr d, out = .transport pr d ∧ ReadUp4 u (.upward (.transport pr d))) ∨
    (v4Protocol (wire unit.val) = 1 ∧
      IcmpAccepted4 (hostOf c e4 e6 g4 g6) (wire unit.val) (castOf cast) ∧
      ∃ out, RecvIcmp4 (hostOf c e4 e6 g4 g6) (wire unit.val) (castOf cast) out ∧
        (∃ pr e, out = .error pr e ∧ ReadUp4 u (.upward (.error pr e))) ∧
        ∀ t st, ∃ act, Answer4 (hostOf c e4 e6 g4 g6) ipChoices t st (wire unit.val) (castOf cast) act [] st)
  transportEq : ∀ pr dg, u = .Upward (.Transport pr dg) →
    wire dg.packet.val = wire unit.val ∧ dg.link = cast
  hostInv : IpInv0 mem c e4 e6 g4 g6 s { q with reasm := q.reasm.filter (fun e => decide (e.1 ≠ k)), held := none }

theorem destination_bytes (packet : List UInt8) (destination : U32)
    (length : 20 ≤ packet.length) (dst : destination.val = v4Dst packet) :
    destination4 packet = natBytes 4 destination.val := by
  have width : (destination4 packet).length = 4 := by
    unfold destination4 slice
    simp only [List.length_take, List.length_drop]
    omega
  have read : beNat (destination4 packet) 0 4 = destination.val := by
    rw [dst]; unfold destination4 v4Dst be32
    simp only [beNat, slice, byteAt, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    simp [List.getElem?_take, List.getElem?_drop]
  calc
    _ = natBytes 4 (addr4 (destination4 packet)).toNat :=
      (natBytes_addr4 (destination4 packet) width).symm
    _ = _ := congrArg (natBytes 4) (by
      rw [addr4, BitVec.toNat_ofNat, read, Nat.mod_eq_of_lt (u32_lt destination)])

/-- The state after a held IPv4 datagram leaves its reassembly slot. -/
def V4HeldData.releasedState
    {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6} {g4 : List U32} {g6 : List U128}
    {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {q : Whole.State}
    (hd : V4HeldData mem c e4 e6 g4 g6 s q) : Whole.State :=
  { q with
    reasm := q.reasm.filter (fun e => decide (e.1 ≠ hd.k)), held := none
    pmtu4 := if v4Protocol (wire hd.unit.val) = 1 then
      q.pmtu4.observeIcmp (hostOf c e4 e6 g4 g6) (wire hd.unit.val) (castOf hd.cast) else q.pmtu4 }

end IpLayerV4
