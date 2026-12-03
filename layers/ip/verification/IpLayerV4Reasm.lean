import IpLayerV4Timeout
import IpLayerRedirect
import Ipv4Rejoin

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerQueue IpLayerSend IpLayerReassemble IpLayerRedirect
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace IpLayerV4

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
  simp [hx, show 12 - (min 10 l.length + 2) = 0 by omega]

private theorem withChecksum_set1 (raw : Bytes) (b : UInt8) (h12 : 12 ≤ raw.length) :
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

/-- `ipv4.rejoin` preserves both the IPv4 reserved flag bit and DF (`& 0xc000`),
producing the exact byte sequence `reassembledEcn4 hdr body.length ecn.val ++ body`
and a whole datagram (`Whole4`). -/
theorem ipv4_rejoin_eq_reassembledEcn4 (unit : Slice U8) (hl : Usize) (ecn : U8)
    (hdr body : Bytes)
    (hunit : wire unit.val = hdr ++ body)
    (hhl_len : hdr.length = hl.val)
    (h20 : 20 ≤ hl.val) (h60 : hl.val ≤ 60) (hmax : unit.length ≤ 65535)
    (hecn : ecn.val < 4) :
    ∃ unit1, fictionet_proto_ip.ipv4.rejoin unit hl ecn = ok (true, unit1) ∧
      unit1.length = unit.length ∧
      wire unit1.val = reassembledEcn4 hdr body.length ecn.val ++ body ∧
      Whole4 (wire unit1.val) ∧
      v4TotalLength (wire unit1.val) = unit1.length := by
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
  exact ⟨unit1, hrej, hlen1, hfull_eq, hwhole, htl1⟩

/-! ## `V4HeldData` and `v4_reassembled_spec` -/

/-- All invariants and RFC proof data carried when `v4.reassembled` returns
`Arrival.Held` — lets `IpLayerTop` discharge `HeldThen` (`drop`, `held`,
`release none`, `release (some k)`) in a few lines. -/
structure V4HeldData {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe) (q : Whole.State) where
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
  fitLimit : z.header.length + n ≤ limit4 (hostOf c e4 e6 g4 g6)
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

private theorem destination_bytes (packet : List UInt8) (destination : U32)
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

/-- The held IPv4 release changes only the observed cache, and only for ICMP. -/
theorem V4HeldData.released_cache {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe : Type}
    {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe}
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6} {g4 : List U32} {g6 : List U128}
    {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe} {q : Whole.State}
    (hd : V4HeldData mem c e4 e6 g4 g6 s q) :
    ∃ slots : Std.Array PathMtu4 61#usize,
      v4.released mem s.host hd.cast hd.unit = ok { s.host with pmtu4 := slots } ∧
      IpLayerPmtu.ipv4CacheOf slots =
        (if v4Protocol (wire hd.unit.val) = 1 then
          q.pmtu4.observeIcmp (hostOf c e4 e6 g4 g6) (wire hd.unit.val) (castOf hd.cast)
         else q.pmtu4) ∧
      (∀ row ∈ slots.val, row.mtu ≠ 0#u16 → 68 ≤ row.mtu.val) ∧
      (v4Protocol (wire hd.unit.val) ≠ 1 → slots = s.host.pmtu4) := by
  let cfg := hostOf c e4 e6 g4 g6
  let packet := wire hd.unit.val
  let link := hd.cast
  obtain ⟨accepted, valid⟩ : Accepted4 cfg packet (castOf link) ∧
      (v4Protocol packet = 1 → IcmpAccepted4 cfg packet (castOf link)) := by
    rcases hd.outcome with ⟨notIcmp, out, received, pr, d, rfl, _⟩ | ⟨isIcmp, h, _⟩
    · exact ⟨received.1, fun hp => False.elim (notIcmp hp)⟩
    · exact ⟨h.1, fun _ => h⟩
  have preCache : q.pmtu4 = IpLayerPmtu.ipv4CacheOf s.host.pmtu4 := hd.hostInv.pmtu4.1
  obtain ⟨ot, taken, spec⟩ := ok_of_spec (taken_spec hd.unit)
  cases ot with
  | none => exact False.elim (spec ⟨accepted.1, accepted.2.2.2⟩)
  | some h =>
    obtain ⟨wf, _, _, _, head, total, _, _, _, _, _, _, protocol, src, dst⟩ := spec
    have hicmp : v4.ICMP = 1#u8 := by unfold v4.ICMP; rfl
    by_cases hp : v4Protocol packet = 1
    · have hp' : h.protocol = v4.ICMP := by
        apply UScalar.eq_of_val_eq
        rw [protocol, hicmp]
        exact hp
      obtain ⟨as4, as4Read, as4Len, as4Eq⟩ := hd.hostInv.addr4
      obtain ⟨ac, addressed, castEq⟩ := ok_of_spec
        (addressed4_spec mem c e4 e6 g4 g6 hd.hostInv.cfgOk s.host as4 as4Read as4Len as4Eq
          hd.hostInv.groups4.1 hd.hostInv.groups4.2
          (by rw [hd.hostInv.cfgEq]; exact hd.hostInv.defaults.1) h.source h.destination hd.cast)
      have matched := addressed4_iff_spec c e4 e6 g4 g6 hd.hostInv.cfgOk packet wf.1
        h.source h.destination src dst link
      rw [← castEq] at matched
      have ours := matched.2.1
      have dest := destination_bytes packet h.destination wf.1 dst
      have localEq : cfg.local4 (destination4 packet) = true ↔ IsLocal4 e4 h.destination := by
        rw [dest]
        exact local4_hostOf_iff c e4 e6 g4 g6 h.destination
      have linkEq : castOf link ≠ .broadcast ↔ link ≠ .Broadcast := by
        cases link <;> simp [castOf]
      by_cases hOurs : ac = .Ours
      · have headTotal : h.header_len.val ≤ h.total_len.val := by rw [head, total]; exact wf.2.2.2.1
        have totalLength : h.total_len.val ≤ hd.unit.length := by
          have bound := wf.2.2.2.2.1
          rw [wire_length] at bound; rw [total]; exact bound
        obtain ⟨msg, msgRun, msgEq, msgLen⟩ := ok_of_spec (show
            core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) hd.unit
              { start := h.header_len, «end» := h.total_len } ⦃ m =>
              m.val = hd.unit.val.slice h.header_len.val h.total_len.val ∧
              m.length = h.total_len.val - h.header_len.val ⦄ by
          step as ⟨m, eq, len⟩; exact ⟨eq, len⟩)
        have wireMsg : wire msg.val = payload4 packet := by
          change wire msg.val = payload4 (wire hd.unit.val)
          rw [msgEq, head, total]; unfold payload4 slice v4HeaderLen
          simp only [List.slice, wire_take, wire_drop]
        obtain ⟨checksum, long, _⟩ := (valid hp).2.2 none
        unfold control4 at checksum long
        have checked : ChecksumVerifies (payload4 packet) := checksum
        have checkedSum : Wire.onesSum (FictionetSpec.Ip.toWire (payload4 packet)) = 65535 := checked
        have longMsg : 8 ≤ msg.length := by rw [← wireMsg, wire_length] at long; exact long
        have minMsg : Slice.len msg ≥ 8#usize := longMsg
        obtain ⟨csum, readCsum, csumIff⟩ := ok_of_spec (IpCodecWire.checksum_verifies msg)
        have csumZero : csum = 0#u16 := by
          apply UScalar.eq_of_val_eq
          exact csumIff.mpr (by change ChecksumVerifies (wire msg.val); rw [wireMsg]; exact checked)
        obtain ⟨kind, readKind, kindEq⟩ := slice_idx_ok msg 0#usize 0 rfl (by omega)
        obtain ⟨code, readCode, codeEq⟩ := slice_idx_ok msg 1#usize 1 rfl (by omega)
        have kindV : icmpType (payload4 packet) = kind.val := by
          unfold icmpType; rw [← wireMsg, kindEq]; unfold byteAt wire
          simp [List.getElem?_eq_getElem (show 0 < msg.val.length by simpa [Slice.length] using (show 0 < msg.length by omega))]
        have codeV : icmpCode (payload4 packet) = code.val := by
          unfold icmpCode; rw [← wireMsg, codeEq]; unfold byteAt wire
          simp [List.getElem?_eq_getElem (show 1 < msg.val.length by simpa [Slice.length] using (show 1 < msg.length by omega))]
        have localHost := localEq.mpr (ours.mp hOurs).2.1
        have localLink := linkEq.mpr (ours.mp hOurs).2.2
        have mtuFloor : 68 ≤ cfg.mtu4 := by
          change 68 ≤ c.mtu.val
          have bound := hd.hostInv.cfgOk.1
          split at bound <;> omega
        by_cases enable : kind = 3#u8 ∧ code = 4#u8
        · obtain ⟨slots, run, read, floor⟩ :=
            fragmentation_needed_observed mem s.host h.destination msg longMsg cfg.mtu4 mtuFloor
              hd.hostInv.cfgOk.2.1 hd.hostInv.pmax.1 hd.hostInv.pmtu4.2
          refine ⟨slots, ?_, ?_, floor, fun no => False.elim (no hp)⟩
          · unfold v4.released
            simp only [taken, bind_ok, hp', bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
              addressed, hOurs, msgRun, minMsg, readCsum, csumZero, readKind, enable.1,
              readCode, enable.2, run]
          · rw [ite_eq_left hp, read, wireMsg, ← preCache, ← dest]
            have typeThree : icmpType (payload4 packet) = 3 := kindV.trans (congrArg UScalar.val enable.1)
            have codeFour : icmpCode (payload4 packet) = 4 := codeV.trans (congrArg UScalar.val enable.2)
            change _ = q.pmtu4.observeIcmp cfg packet (castOf link)
            simp [Pmtu4Cache.observeIcmp, localHost, localLink, checkedSum, typeThree, codeFour]
        · refine ⟨s.host.pmtu4, ?_, ?_, hd.hostInv.pmtu4.2, fun _ => rfl⟩
          · unfold v4.released
            by_cases k : kind = 3#u8
            · have nc : code ≠ 4#u8 := fun hc => enable ⟨k, hc⟩
              simp only [taken, bind_ok, hp', bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
                addressed, hOurs, msgRun, minMsg, readCsum, csumZero, readKind, k, readCode, nc]
            · simp only [taken, bind_ok, hp', bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
                addressed, hOurs, msgRun, minMsg, readCsum, csumZero, readKind, k]
          · rw [ite_eq_left hp]
            change _ = q.pmtu4.observeIcmp cfg packet (castOf link)
            unfold Pmtu4Cache.observeIcmp
            dsimp only
            split
            · rename_i qualifies
              exact False.elim (enable ⟨UScalar.eq_of_val_eq (kindV.symm.trans qualifies.2.2.2.1),
                UScalar.eq_of_val_eq (codeV.symm.trans qualifies.2.2.2.2.1)⟩)
            · exact preCache.symm
      · refine ⟨s.host.pmtu4, ?_, ?_, hd.hostInv.pmtu4.2, fun _ => rfl⟩
        · unfold v4.released
          simp only [taken, bind_ok, hp', bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
            addressed]
          cases ac <;> first | exact (hOurs rfl).elim | simp only [bind_ok, Bool.false_eq_true, ↓reduceIte]
        · rw [ite_eq_left hp]
          change _ = q.pmtu4.observeIcmp cfg packet (castOf link)
          unfold Pmtu4Cache.observeIcmp
          dsimp only
          split
          · rename_i qualifies
            exact False.elim (hOurs (ours.mpr ⟨accepted.2.2.1, localEq.mp qualifies.1, linkEq.mp qualifies.2.1⟩))
          · exact preCache.symm
    · have hp' : h.protocol ≠ v4.ICMP := by
        intro e; apply hp; rw [← protocol, e, hicmp]; rfl
      refine ⟨s.host.pmtu4, ?_, by rw [ite_eq_right hp]; exact preCache.symm,
        hd.hostInv.pmtu4.2, fun _ => rfl⟩
      unfold v4.released
      have notIcmp : (h.protocol != v4.ICMP) = true := bne_iff_ne.mpr hp'
      simp only [taken, bind_ok, notIcmp, ↓reduceIte]

/-- The state after a held IPv4 datagram leaves its reassembly slot. -/
def V4HeldData.releasedState {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe : Type}
    {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe}
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6} {g4 : List U32} {g6 : List U128}
    {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe} {q : Whole.State}
    (hd : V4HeldData mem c e4 e6 g4 g6 s q) : Whole.State :=
  { q with
    reasm := q.reasm.filter (fun e => decide (e.1 ≠ hd.k)), held := none
    pmtu4 := if v4Protocol (wire hd.unit.val) = 1 then
      q.pmtu4.observeIcmp (hostOf c e4 e6 g4 g6) (wire hd.unit.val) (castOf hd.cast) else q.pmtu4 }

/-- Letting the held datagram go observes its notice at release. -/
theorem V4HeldData.released_step {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe : Type}
    {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe}
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6} {g4 : List U32} {g6 : List U128}
    {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe} {q : Whole.State}
    (hd : V4HeldData mem c e4 e6 g4 g6 s q) (now : Nat) :
    Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q
      (.releaseHeld now hd.k (some (wire hd.unit.val, castOf hd.cast))) hd.releasedState := by
  obtain ⟨_, _, _, _, hk⟩ := hd.kV4
  refine ⟨hd.heldEq, hd.r, hd.n, hd.z, q.paths, hd.releasedState.pmtu4,
    hd.memQ, hd.finished, ?_, ?_, rfl⟩
  · rw [hk]; rfl
  · rw [hk, HeldReleasedCache4]
    refine ⟨⟨hd.body, hd.code, hd.reasmBody, hd.reasmEcn, hd.fullEq⟩, hd.linkEq, ?_, ?_⟩
    · intro eligible
      simp [releasedState, eligible.2]
    · intro ineligible
      rcases hd.outcome with ⟨notIcmp, _⟩ | ⟨icmp, accepted, _⟩
      · simp [releasedState, notIcmp]
      · exact False.elim (ineligible ⟨accepted.1, icmp⟩)

/-- Passing up the held record observes the same notice at completion. -/
theorem V4HeldData.completed_step {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe : Type}
    {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe}
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6} {g4 : List U32} {g6 : List U128}
    {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe} {q : Whole.State}
    (hd : V4HeldData mem c e4 e6 g4 g6 s q) (now : Nat) :
    let r := Whole.whole (hostOf c e4 e6 g4 g6) ipChoices
    ∃ ev u, Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q ev hd.releasedState ∧
      r.below ev = [] ∧ r.above ev = [] ∧ r.up ev = [u] ∧ r.down ev = [] ∧
      (r.time ev = none ∨ r.time ev = some now) ∧ ReadUp4 hd.u u := by
  rcases hd.outcome with ⟨notIcmp, out, received, pr, d, rfl, up⟩ |
    ⟨icmp, accepted, out, received, ⟨pr, e, rfl, up⟩, answer⟩
  · refine ⟨.completeReasm4 hd.k (wire hd.unit.val) (castOf hd.cast) (.transport pr d),
      .upward (.transport pr d), ?_, rfl, rfl, rfl, rfl, Or.inl rfl, up⟩
    exact ⟨hd.r, hd.n, hd.z, hd.body, hd.code, hd.memQ, hd.kV4, hd.finished, hd.fitLimit,
      hd.reasmBody, hd.reasmEcn, hd.fullEq, hd.linkEq, received, fun h => notIcmp h.1,
      by simp [releasedState, hd.heldEq, notIcmp]⟩
  · obtain ⟨act, response⟩ := answer now q.paths
    refine ⟨.completeReasmIcmp4 now hd.k (wire hd.unit.val) (castOf hd.cast) (.error pr e) act [],
      .upward (.error pr e), ?_, rfl, rfl, rfl, rfl, Or.inr rfl, up⟩
    exact ⟨hd.r, hd.n, hd.z, hd.body, hd.code, hd.memQ, hd.kV4, hd.finished, hd.fitLimit,
      hd.reasmBody, hd.reasmEcn, hd.fullEq, hd.linkEq, icmp, accepted.1, received,
      q.paths, q.owed, response, rerouted_refl _ _ _, by simp [releasedState, hd.heldEq, icmp]⟩

/-- Unconditional specification of `v4.reassembled` on a completed IPv4 reassembly slot. -/
theorem v4_reassembled_spec {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe) (q : Whole.State)
    (hinv : IpInv mem c e4 e6 g4 g6 s q)
    (hcnt_pos : 0 < s.host.icmp.count.val)
    (now : U64) (t : Nat) (atIdx : Usize)
    (hat : atIdx.val < s.reasm.count.val)
    (ss : Slice reasm.Slot) (bs : Slice U8)
    (hss : mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref s.reasm.slots = ok ss)
    (hbs : mem.coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref s.reasm.memory = ok bs)
    (hvl : atIdx.val < ss.val.length)
    (hgath : (ss.val[atIdx.val]'hvl).phase = .Gathering)
    (hv4 : (ss.val[atIdx.val]'hvl).key.version = .V4)
    (k : FictionetSpec.Ip.Host.Key) (r : FictionetSpec.Ip.Host.Reassembly)
    (z : FictionetSpec.Ip.Host.Zero)
    (hmem : (k, r) ∈ q.reasm)
    (hmatch : SlotMatches (hostOf c e4 e6 g4 g6) s.reasm.data_max.val bs atIdx.val
      (ss.val[atIdx.val]'hvl) k r)
    (htot_ne : (ss.val[atIdx.val]'hvl).total ≠ reasm.UNKNOWN)
    (hfin : Finished r (ss.val[atIdx.val]'hvl).total.val z)
    (hreasm : Reassembles r.fragments (ss.val[atIdx.val]'hvl).total.val
      (wire (slotDataBytes bs s.reasm.data_max.val atIdx.val (ss.val[atIdx.val]'hvl).total.val))) :
    ∃ a s', v4.reassembled mem s now atIdx = ok (a, s') ∧
      s'.host.limit.last = s.host.limit.last ∧
      s'.host.now = s.host.now ∧
      ((a = .Held ∧ Nonempty (V4HeldData mem c e4 e6 g4 g6 s' { q with held := some k })) ∨
       (a = .Done ∧ ∃ ev q',
         Whole.Step (hostOf c e4 e6 g4 g6) ipChoices { q with held := some k } ev q' ∧
         (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).below ev = [] ∧
         (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).above ev = [] ∧
         (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).up ev = [] ∧
         (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).down ev = [] ∧
         ((Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).time ev = none ∨
          (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).time ev = some t) ∧
         IpInv mem c e4 e6 g4 g6 s' q' ∧
         q'.sent4 = q.sent4 ∧ q'.errors6 = q.errors6)) := by
  let sl := ss.val[atIdx.val]'hvl
  let qrRest := q.reasm.filter (fun e => decide (e.1 ≠ k))
  obtain ⟨s4, hs4, hs4le, hs4eq⟩ := hinv.addr4
  obtain ⟨hvl0, hslot⟩ := reasm_slot_spec mem s.reasm atIdx hinv.reasm.wf hat ss hss
  have hsl0 : ss.val[atIdx.val]'hvl0 = sl := rfl
  rw [hsl0] at hslot
  have hnf_sl : ∀ ss0, mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref s.reasm.slots = ok ss0 →
      ∀ (h : atIdx.val < ss0.val.length), (ss0.val[atIdx.val]'h).phase ≠ .Free := by
    intro ss0 hss0 h0; rw [hss, Result.ok.injEq] at hss0; subst hss0
    change sl.phase ≠ .Free; rw [hgath]; intro hc; cases hc
  obtain ⟨hvl1, unit, backU, humut, hu_val, hu_len, hbackU⟩ :=
    reasm_unit_mut_spec mem s.reasm atIdx hinv.reasm.wf hat hnf_sl ss bs hss hbs
  have hsl1 : ss.val[atIdx.val]'hvl1 = sl := rfl
  have htot_sl : sl.total ≠ reasm.UNKNOWN := htot_ne
  rw [hsl1] at hu_val hu_len
  simp only [htot_sl, ↓reduceIte] at hu_val hu_len
  have hk_v4 : ∃ sv dv pr i, k = .v4 sv dv pr i := by
    have hk := hmatch.keyEq; unfold keyOf at hk; rw [hv4] at hk; exact ⟨_, _, _, _, hk⟩
  obtain ⟨_, _, _, _, _, hecn_fold, hecn_nmix, _, hzero_m⟩ := hmatch.gathering hgath
  change sl.ecn.val = List.foldl (fun acc c => acc ||| 2 ^ c) 0 (r.fragments.map Fragment.ecn) at hecn_fold
  change sl.ecn.val &&& 9 ≠ 9 at hecn_nmix
  obtain ⟨_, _, hlg_eq, hv4_m⟩ := hzero_m z hfin.2.2
  rw [hv4] at hv4_m
  obtain ⟨hsh_w, h20, h60, _, _, _, _, _, _, _, _, _, _, _, _, hecn_first⟩ := hv4_m
  change wire (slotHeadBytes bs s.reasm.data_max.val atIdx.val sl.head.val) = z.header at hsh_w
  change 20 ≤ sl.head.val at h20
  change sl.head.val ≤ 60 at h60
  have hwf_s := hinv.reasm.wf
  obtain ⟨ss0, bs0, hss0, hbs0, hcnt_le, hblen, hswfs, hheld_iff, huniq⟩ := hwf_s.memSlices
  rw [hss, Result.ok.injEq] at hss0; subst hss0
  rw [hbs, Result.ok.injEq] at hbs0; subst hbs0
  have hhold_ne : s.reasm.holding.val ≠ atIdx.val := by
    intro heq
    have hh := (hheld_iff atIdx.val hat).mpr heq.symm
    change sl.phase = .Held at hh; rw [hgath] at hh; cases hh
  obtain ⟨_, hact_qr, hqr_act⟩ := hinv.reasm.matchSlices ss bs hss hbs
  have hpw_rest : qrRest.Pairwise (fun a b => a.1 ≠ b.1) := pairwise_filter hinv.reasm.pairwise k
  have hnot_in_rest : ∀ q0, (k, q0) ∉ qrRest := by
    intro q0 hm; simp only [qrRest, List.mem_filter, decide_eq_true_eq] at hm; exact hm.2 rfl
  -- Helper: build `ReasmInv` after `unit_mut_back u' + free` for ANY `u'` of length `unit.length`!
  have hfree_after : ∀ (u' : Slice U8), u'.length = unit.length →
      ∃ r1, reasm.Reassembly.free mem (backU u') atIdx = ok r1 ∧
        ReasmInv mem (hostOf c e4 e6 g4 g6) r1 qrRest ∧ r1.count = s.reasm.count ∧
          r1.data_max = s.reasm.data_max ∧ r1.holding = s.reasm.holding := by
    intro u' hu'l
    obtain ⟨hwf', hslots', hcnt', hdm', hhold', _, _, bs', hbs', hbs'l, _, hother'⟩ := hbackU u' hu'l
    obtain ⟨ss', bs'0, hss', hbs'0, hcnt'le, hblen', hswfs', hheld', huniq'⟩ := hwf'.memSlices
    rw [hslots', hss, Result.ok.injEq] at hss'; subst hss'
    rw [hbs', Result.ok.injEq] at hbs'0; subst hbs'0
    have hslices : ∃ (ss1 : Slice reasm.Slot) (bs1 : Slice U8),
        mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref (backU u').slots = ok ss1 ∧
        mem.coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref (backU u').memory = ok bs1 ∧
        ∃ (hcnt1 : (backU u').count.val ≤ ss1.length),
          (backU u').count.val * slotBytesNat (backU u').data_max.val ≤ bs1.length ∧
          (∀ (i : Nat) (hi : i < (backU u').count.val),
            SlotWf (backU u').data_max.val bs1 i (ss1.val[i]'(by simp only [Slice.length] at hcnt1; omega))) ∧
          (∀ (i : Nat) (hi : i < (backU u').count.val), i ≠ atIdx.val →
            ((ss1.val[i]'(by simp only [Slice.length] at hcnt1; omega)).phase = .Held ↔ i = (backU u').holding.val)) ∧
          (∀ (i j : Nat) (hi : i < (backU u').count.val) (hj : j < (backU u').count.val),
            i ≠ j →
            (ss1.val[i]'(by simp only [Slice.length] at hcnt1; omega)).phase.isActive = true →
            (ss1.val[j]'(by simp only [Slice.length] at hcnt1; omega)).phase.isActive = true →
            (ss1.val[i]'(by simp only [Slice.length] at hcnt1; omega)).key ≠
              (ss1.val[j]'(by simp only [Slice.length] at hcnt1; omega)).key) ∧
          (∀ (i : Nat), i < (backU u').count.val → ∀ (hilen : i < ss1.val.length), i ≠ atIdx.val →
            (ss1.val[i]'hilen).phase.isActive = true →
              ∃ q0, (keyOf (ss1.val[i]'hilen).key, q0) ∈ qrRest ∧
                SlotMatches (hostOf c e4 e6 g4 g6) (backU u').data_max.val bs1 i (ss1.val[i]'hilen)
                  (keyOf (ss1.val[i]'hilen).key) q0) ∧
          (∀ k0 q0, (k0, q0) ∈ qrRest →
            ∃ (i : Nat), i < (backU u').count.val ∧ ∃ (hilen : i < ss1.val.length), i ≠ atIdx.val ∧
              (ss1.val[i]'hilen).phase.isActive = true ∧
              SlotMatches (hostOf c e4 e6 g4 g6) (backU u').data_max.val bs1 i (ss1.val[i]'hilen) k0 q0) := by
      refine ⟨ss, bs', by rw [hslots']; exact hss, hbs', hcnt'le, hblen', hswfs',
        fun i hi _ => hheld' i hi, huniq', ?_, ?_⟩
      · intro i hi hilen hne hact
        rw [hcnt'] at hi
        obtain ⟨q0, hm0, hmt0⟩ := hact_qr i hi hilen hact
        have hkne : keyOf (ss.val[i]'hilen).key ≠ k := by
          intro heq
          have hk_eq := keyOf_inj hmt0.keyCanon hmatch.keyCanon (heq.trans hmatch.keyEq)
          exact huniq i atIdx.val hi hat hne hact (by change sl.phase.isActive = true; rw [hgath]; rfl) hk_eq
        refine ⟨q0, List.mem_filter.mpr ⟨hm0, decide_eq_true hkne⟩, ?_⟩
        rw [hdm']
        have hblen_i : slotBase s.reasm.data_max.val (i + 1) ≤ bs.val.length := by
          simp only [Slice.length] at hblen; exact Nat.le_trans (Nat.mul_le_mul_right _ hi) hblen
        exact slotMatches_of_mem_eq hwf_s.dataMaxAligned hblen_i hbs'l (hother' i hne) hmt0
      · intro k0 q0 hm0
        simp only [qrRest, List.mem_filter, decide_eq_true_eq] at hm0
        obtain ⟨i, hi, hilen, hact, hmt0⟩ := hqr_act k0 q0 hm0.1
        have hne : i ≠ atIdx.val := by
          intro heq; subst heq
          have : k0 = k := hmt0.keyEq.trans hmatch.keyEq.symm
          exact hm0.2 this
        refine ⟨i, by rw [hcnt']; exact hi, hilen, hne, hact, ?_⟩
        rw [hdm']
        have hblen_i : slotBase s.reasm.data_max.val (i + 1) ≤ bs.val.length := by
          simp only [Slice.length] at hblen; exact Nat.le_trans (Nat.mul_le_mul_right _ hi) hblen
        exact slotMatches_of_mem_eq hwf_s.dataMaxAligned hblen_i hbs'l (hother' i hne) hmt0
    obtain ⟨r1, hfree, hrinv1, hc1, hd1, hh1⟩ :=
      reasm_free_other_spec mem (hostOf c e4 e6 g4 g6) (backU u') qrRest atIdx hwf'.laws
        hwf'.dataMaxBound hwf'.dataMaxAligned hwf'.holdingBound (by rw [hcnt']; exact hat)
        (by rw [hhold']; exact hhold_ne) hpw_rest hslices
    exact ⟨r1, hfree, hrinv1, hc1.trans hcnt', hd1.trans hdm', hh1.trans hhold'⟩
  have hinv_drop0 : ∀ (r1 : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe),
      ReasmInv mem (hostOf c e4 e6 g4 g6) r1 qrRest → r1.count = s.reasm.count →
      r1.data_max = s.reasm.data_max →
      IpInv0 mem c e4 e6 g4 g6 { s with reasm := r1 } { q with reasm := qrRest } := fun r1 hr1 hc1 hd1 =>
    { memLaws := hinv.memLaws, cfgEq := hinv.cfgEq, cfgOk := hinv.cfgOk, pmax := hinv.pmax,
      addr4 := hinv.addr4, addr6 := hinv.addr6, groups4 := hinv.groups4, groups6 := hinv.groups6,
      last4 := hinv.last4, last4Redir := hinv.last4Redir, last6 := hinv.last6,
      reasm := hr1,
      reasmV4Ok := fun k0 r0 hm0 hv40 => hinv.reasmV4Ok k0 r0 (List.mem_filter.mp hm0).1 hv40,
      owed := hinv.owed, icmpCountHalf := hinv.icmpCountHalf, icmpSize := hinv.icmpSize,
      owedOk := hinv.owedOk, limit := hinv.limit, limit4 := hinv.limit4, limitNow := hinv.limitNow,
      paths := hinv.paths, sent4Atomic := hinv.sent4Atomic, heldNone := hinv.heldNone, defaults := hinv.defaults, frozen := hinv.frozen_of rfl rfl hc1 rfl hd1,
      sound := fun k0 r0 hm0 => hinv.sound k0 r0 (List.mem_filter.mp hm0).1,
      v4Live := fun s0 d0 p0 i0 r0 hm0 => hinv.v4Live s0 d0 p0 i0 r0 (List.mem_filter.mp hm0).1,
      pmtu := hinv.pmtu, pmtu4 := hinv.pmtu4, acquiring4 := hinv.acquiring4 }
  have hinv_drop : ∀ (r1 : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe),
      ReasmInv mem (hostOf c e4 e6 g4 g6) r1 qrRest → r1.count = s.reasm.count →
      r1.data_max = s.reasm.data_max → r1.holding = s.reasm.holding →
      IpInv mem c e4 e6 g4 g6 { s with reasm := r1 } { q with reasm := qrRest } :=
    fun r1 hr1 hc1 hd1 hh1 =>
      { hinv_drop0 r1 hr1 hc1 hd1 with
        holdNone := by show r1.holding = r1.count; rw [hh1, hc1]; exact hinv.holdNone }
  -- Unit bytes = `z.header ++ body`!
  let body := wire (slotDataBytes bs s.reasm.data_max.val atIdx.val sl.total.val)
  have hunit_app : wire unit.val = z.header ++ body := by
    have hlen_bs : slotBase s.reasm.data_max.val atIdx.val + 128 + sl.total.val ≤ bs.val.length := by
      have htot_le : sl.total.val ≤ s.reasm.data_max.val := by
        rcases (hswfs atIdx.val hat).totalBound (by change sl.phase ≠ .Free; rw [hgath]; intro hc; cases hc) with hu | ⟨_, hle⟩
        · exact absurd hu htot_ne
        · exact hle
      have hsb : (atIdx.val + 1) * slotBytesNat s.reasm.data_max.val ≤ bs.length :=
        Nat.le_trans (Nat.mul_le_mul_right _ hat) hblen
      have hceil : ceilDiv8 s.reasm.data_max.val = s.reasm.data_max.val / 8 := by
        unfold ceilDiv8; have := hwf_s.dataMaxAligned; omega
      unfold slotBase slotBytesNat at hsb ⊢; rw [Nat.add_mul, Nat.one_mul, hceil] at hsb; rw [hceil]
      simpa [Slice.length] using (show _ ≤ bs.length by omega)
    rw [hu_val, slotUnitBytes_eq_append bs s.reasm.data_max.val atIdx.val sl.head.val sl.total.val (by omega) hlen_bs,
      wire_append, hsh_w]
  have hzh_len : z.header.length = sl.head.val := by
    have := congrArg List.length hsh_w; rw [wire_length] at this
    have hsb : (atIdx.val + 1) * slotBytesNat s.reasm.data_max.val ≤ bs.length :=
      Nat.le_trans (Nat.mul_le_mul_right _ hat) hblen
    have hceil : ceilDiv8 s.reasm.data_max.val = s.reasm.data_max.val / 8 := by
      unfold ceilDiv8; have := hwf_s.dataMaxAligned; omega
    unfold slotHeadBytes at this; rw [List.slice_length] at this
    unfold slotBase slotBytesNat at hsb this; rw [Nat.add_mul, Nat.one_mul, hceil] at hsb; rw [hceil] at this
    simp only [Slice.length] at hsb; omega
  have hbody_len : body.length = sl.total.val := hreasm.1
  have hmtu_b := hostOf_mtu4_ge_576 hinv.cfgOk
  by_cases hgt_mtu : Slice.len unit > s.host.config.mtu
  · obtain ⟨r1, hfree, hr1⟩ := hfree_after unit rfl
    have hrun : v4.reassembled mem s now atIdx = ok (.Done, { s with reasm := r1 }) := by
      unfold v4.reassembled
      refine step_bind hslot ?_; refine step_bind humut ?_
      change (if Slice.len unit > s.host.config.mtu then _ else _) = _
      simp only [hgt_mtu, ↓reduceIte]; exact step_bind hfree rfl
    have hgt_lim : limit4 (hostOf c e4 e6 g4 g6) < z.header.length + sl.total.val := by
      have hgt_u : c.mtu.val < unit.length := by
        have h1 : s.host.config.mtu.val < unit.length := hgt_mtu
        rw [hinv.cfgEq] at h1; exact h1
      unfold limit4 hostOf RfcFormIpReading.ipHostOf; dsimp only [ipv4MinReassembly]
      omega
    have hstep_ov : Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q (.dropReasm4 k) { q with reasm := qrRest } :=
      ⟨r, hmem, hk_v4, Or.inl ⟨sl.total.val, z, hfin, Or.inl hgt_lim⟩, by have hhn := hinv.heldNone; cases q; dsimp at hhn; simp [qrRest, hhn]⟩
    exact ⟨.Done, { s with reasm := r1 }, hrun, rfl, rfl,
      Or.inr ⟨rfl, .dropReasm4 k, { q with reasm := qrRest }, IpLayerRuns.step_dropReasm4_held hinv.heldNone hstep_ov,
        rfl, rfl, rfl, rfl, Or.inl rfl, hinv_drop r1 hr1.1 hr1.2.1 hr1.2.2.1 hr1.2.2.2, rfl, rfl⟩⟩
  · have hle_mtu : unit.length ≤ c.mtu.val := by
      have : ¬ (s.host.config.mtu.val < unit.length) := by
        intro hc; exact hgt_mtu (by scalar_tac)
      rw [hinv.cfgEq] at this; omega
    -- ECN codepoint via `ecn_rfc`!
    obtain ⟨b1, hb1, hb1v⟩ := slice_idx_ok unit 1#usize 1 rfl (by omega)
    have hfirst_in : b1.val % 4 ∈ r.fragments.map Fragment.ecn := by
      have hba1 : byteAt z.header 1 = b1.val := by
        have h1 : byteAt (wire unit.val) 1 = b1.val := by
          rw [hb1v]; unfold byteAt wire
          simp [List.getElem?_eq_getElem (show 1 < unit.val.length by show 1 < unit.length; omega)]
        rw [← h1, hunit_app]; unfold byteAt
        rw [List.getElem?_append_left (by omega)]
      rw [← hba1]; exact hecn_first
    obtain ⟨ecn, hecn_op, hecn_rfc⟩ := ecn_rfc (r.fragments.map Fragment.ecn) sl.ecn b1 hecn_fold hfirst_in
      (by
        intro ⟨h0, h3⟩
        have hbit0 : (sl.ecn.val).testBit 0 = true := by rw [hecn_fold, testBit_fold]; simp [h0]
        have hbit3 : (sl.ecn.val).testBit 3 = true := by rw [hecn_fold, testBit_fold]; simp [h3]
        have h9 : sl.ecn.val &&& 9 = 9 := by
          apply Nat.eq_of_testBit_eq
          intro k
          rw [Nat.testBit_and]
          match k with
          | 0 => simp [hbit0]
          | 1 => simp [show (9 : Nat).testBit 1 = false by decide]
          | 2 => simp [show (9 : Nat).testBit 2 = false by decide]
          | 3 => simp [hbit3]
          | k + 4 =>
            have hlt : 9 < 2 ^ (k + 4) := by
              have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) (show 4 ≤ k + 4 by omega)
              omega
            have h9k : (9 : Nat).testBit (k + 4) = false := by
              rw [Nat.testBit_eq_decide_div_mod_eq, Nat.div_eq_of_lt hlt]; rfl
            simp [h9k]
        exact hecn_nmix h9)
    have hecn_lt4 : ecn.val < 4 := hecn_rfc.1
    obtain ⟨unit1, hrej, hlen1, hfull_eq, hwhole1, htl1⟩ :=
      ipv4_rejoin_eq_reassembledEcn4 unit sl.head ecn z.header body hunit_app hzh_len h20 h60
        (by omega) hecn_lt4
    rw [hbody_len] at hfull_eq
    have hfit_lim : z.header.length + sl.total.val ≤ limit4 (hostOf c e4 e6 g4 g6) := by
      unfold limit4 hostOf RfcFormIpReading.ipHostOf; dsimp only [ipv4MinReassembly]
      omega
    let r_mut := backU unit1
    obtain ⟨hwf_m, hslots_m, hcnt_m, hdm_m, hhold_m, _, hunit_m, bs_m, hbs_m, hbs_ml, _, hother_m⟩ :=
      hbackU unit1 hlen1
    obtain ⟨ou, hheld_op, hheld_post⟩ :=
      v4_held_spec mem c e4 e6 g4 g6 s.host hinv.cfgEq hinv.cfgOk hinv.defaults.1 s4 hs4 hs4le hs4eq
        hinv.groups4.1 hinv.groups4.2 sl.cast unit1 hwhole1
    have hprefix : v4.reassembled mem s now atIdx =
        (if core.option.Option.is_some ou then do
           let r1 ← reasm.Reassembly.hold mem r_mut atIdx
           ok (.Held, { s with reasm := r1 })
         else do
           let o1 ← v4.taken unit1
           let h ← match o1 with
             | none => ok s.host
             | some h1 =>
               if h1.protocol = v4.ICMP then do
                 let cast ← v4.Host.addressed4 mem s.host h1.source h1.destination sl.cast
                 let b2 ← match cast with | .Ours => ok false | .Broadcast => ok false | .Multicast => ok false | .Not => ok true | .Acquiring => ok false
                 if b2 then ok s.host
                 else do
                   let message ← core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)
                     unit1 { start := h1.header_len, «end» := h1.total_len }
                   let i4 := Slice.len message
                   let i5 ← fictionet_codec.checksum.internet message
                   if (i4 >= 8#usize) && (i5 = 0#u16) then do
                     let kind ← Slice.index_usize message 0#usize
                     let i6 ← Slice.index_usize message 1#usize
                     let b3 ← match cast with | .Ours => ok true | .Broadcast => ok false | .Multicast => ok false | .Not => ok false | .Acquiring => ok false
                     if ((kind = 8#u8) && (i6 = 0#u8)) && b3 then do
                       let i7 ← Slice.index_usize message 4#usize
                       let i8 ← Slice.index_usize message 5#usize
                       let i9 ← lift (core.num.U16.from_be_bytes (Array.make 2#usize [i7, i8]))
                       let i10 ← Slice.index_usize message 6#usize
                       let i11 ← Slice.index_usize message 7#usize
                       let i12 ← lift (core.num.U16.from_be_bytes (Array.make 2#usize [i10, i11]))
                       v4.echo mem s.host h1 { identifier := i9, sequence := i12 } unit1
                     else if kind = 5#u8 then v4.handle_redirect mem s.host h1.source message
                     else if kind = 3#u8 then
                       if i6 = 4#u8 then do
                         let isLocal ← match cast with
                           | .Ours => ok true | .Broadcast => ok false | .Multicast => ok false
                           | .Not => ok false | .Acquiring => ok false
                         if isLocal then v4.fragmentation_needed mem s.host h1.destination message else ok s.host
                       else ok s.host
                     else ok s.host
                   else ok s.host
               else ok s.host
           let r1 ← reasm.Reassembly.free mem r_mut atIdx
           ok (.Done, { host := h, reasm := r1 })) := by
      unfold v4.reassembled
      refine step_bind hslot ?_; refine step_bind humut ?_
      change (if Slice.len unit > s.host.config.mtu then _ else _) = _
      simp only [hgt_mtu, ↓reduceIte]
      refine step_bind hb1 ?_; refine step_bind hecn_op ?_; refine step_bind hrej ?_
      change (if true = true then _ else _) = _
      simp only [↓reduceIte]
      refine step_bind hunit_m ?_; refine step_bind hheld_op ?_; rfl
    cases ou with
    | some u =>
      obtain ⟨_, _, _, htr_u, hout_u⟩ := hheld_post
      have hdat4_u1 : datagram4 (wire unit1.val) = wire unit1.val := by
        unfold datagram4
        have hwl : (wire unit1.val).length = unit1.length := by simp [Slice.length]
        rw [htl1, ← hwl, List.take_length]
      have hother_hold : ∀ ss1 bs1,
          mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r_mut.slots = ok ss1 →
          mem.coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref r_mut.memory = ok bs1 →
          (∀ (h : atIdx.val < ss1.val.length), (ss1.val[atIdx.val]'h).phase ≠ .Free ∧ keyOf (ss1.val[atIdx.val]'h).key = k) ∧
          (∀ (i : Nat), i < r_mut.count.val → ∀ (hilen : i < ss1.val.length), i ≠ atIdx.val →
            (ss1.val[i]'hilen).phase.isActive = true →
              ∃ q0, (keyOf (ss1.val[i]'hilen).key, q0) ∈ qrRest ∧
                SlotMatches (hostOf c e4 e6 g4 g6) r_mut.data_max.val bs1 i (ss1.val[i]'hilen)
                  (keyOf (ss1.val[i]'hilen).key) q0) ∧
          (∀ k0 q0, (k0, q0) ∈ qrRest →
            ∃ (i : Nat), i < r_mut.count.val ∧ ∃ (hilen : i < ss1.val.length), i ≠ atIdx.val ∧
              (ss1.val[i]'hilen).phase.isActive = true ∧
              SlotMatches (hostOf c e4 e6 g4 g6) r_mut.data_max.val bs1 i (ss1.val[i]'hilen) k0 q0) := by
        intro ss1 bs1 hss1 hbs1
        rw [hslots_m, hss, Result.ok.injEq] at hss1; subst hss1
        rw [hbs_m, Result.ok.injEq] at hbs1; subst hbs1
        refine ⟨fun h => ⟨(by change sl.phase ≠ .Free; rw [hgath]; intro hc; cases hc), hmatch.keyEq.symm⟩, ?_, ?_⟩
        · intro i hi hilen hne hact
          rw [hcnt_m] at hi
          obtain ⟨q0, hm0, hmt0⟩ := hact_qr i hi hilen hact
          have hkne : keyOf (ss.val[i]'hilen).key ≠ k := by
            intro heq
            have hk_eq := keyOf_inj hmt0.keyCanon hmatch.keyCanon (heq.trans hmatch.keyEq)
            exact huniq i atIdx.val hi hat hne hact (by change sl.phase.isActive = true; rw [hgath]; rfl) hk_eq
          refine ⟨q0, List.mem_filter.mpr ⟨hm0, decide_eq_true hkne⟩, ?_⟩
          rw [hdm_m]
          have hblen_i : slotBase s.reasm.data_max.val (i + 1) ≤ bs.val.length := by
            simp only [Slice.length] at hblen; exact Nat.le_trans (Nat.mul_le_mul_right _ hi) hblen
          exact slotMatches_of_mem_eq hwf_s.dataMaxAligned hblen_i hbs_ml (hother_m i hne) hmt0
        · intro k0 q0 hm0
          simp only [qrRest, List.mem_filter, decide_eq_true_eq] at hm0
          obtain ⟨i, hi, hilen, hact, hmt0⟩ := hqr_act k0 q0 hm0.1
          have hne : i ≠ atIdx.val := by
            intro heq; subst heq; exact hm0.2 (hmt0.keyEq.trans hmatch.keyEq.symm)
          refine ⟨i, by rw [hcnt_m]; exact hi, hilen, hne, hact, ?_⟩
          rw [hdm_m]
          have hblen_i : slotBase s.reasm.data_max.val (i + 1) ≤ bs.val.length := by
            simp only [Slice.length] at hblen; exact Nat.le_trans (Nat.mul_le_mul_right _ hi) hblen
          exact slotMatches_of_mem_eq hwf_s.dataMaxAligned hblen_i hbs_ml (hother_m i hne) hmt0
      obtain ⟨r1, hhold_op, hheldInv1, hcnt1, hdm1, hheld_eq, hkc1⟩ :=
        reasm_hold_other_spec mem (hostOf c e4 e6 g4 g6) r_mut qrRest atIdx k hwf_m
          (by rw [hcnt_m]; exact hat) (by rw [hhold_m]; exact hhold_ne) hnot_in_rest hpw_rest hother_hold
      have hrun : v4.reassembled mem s now atIdx = ok (.Held, { s with reasm := r1 }) := by
        rw [hprefix]; simp only [core.option.Option.is_some, Option.isSome_some, ↓reduceIte, hhold_op, bind_ok]
      have hunit1_r1 : reasm.Reassembly.unit mem r1 atIdx = ok unit1 := by
        have := hheld_eq.trans hunit_m
        have hhi_eq : r1.holding = atIdx := hheldInv1.holdingEq
        have hge1 : ¬ (atIdx ≥ r1.count) := by rw [hcnt1, hcnt_m]; scalar_tac
        unfold reasm.Reassembly.held at this
        simp only [hhi_eq, hge1, ↓reduceIte] at this
        exact this
      have hslot_v4 : ∀ ss1, mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r1.slots = ok ss1 →
          ∃ (h : atIdx.val < ss1.val.length), (ss1.val[atIdx.val]'h).key.version = .V4 ∧
            (ss1.val[atIdx.val]'h).cast = sl.cast := by
        intro ss1 hss1
        obtain ⟨ss1', _, hss1', _, hcnt1_le, _⟩ := hheldInv1.wf.memSlices
        rw [hss1, Result.ok.injEq] at hss1'; subst hss1'
        have hvl_r1 : atIdx.val < ss1.val.length := by
          simp only [Slice.length] at hcnt1_le; rw [hcnt1, hcnt_m] at hcnt1_le; omega
        obtain ⟨hk_eq, hc_eq⟩ := hkc1 ss ss1 (by rw [hslots_m]; exact hss) hss1 hvl hvl_r1
        exact ⟨hvl_r1, by rw [hk_eq]; exact hv4, hc_eq⟩
      refine ⟨.Held, { s with reasm := r1 }, hrun, rfl, rfl, Or.inl ⟨rfl, ⟨?_⟩⟩⟩
      exact
        { idx := atIdx, k := k, r := r, n := sl.total.val, z := z, body := body, code := ecn.val,
          cast := sl.cast, unit := unit1, u := u,
          heldInv := hheldInv1,
          idxLt := by rw [hcnt1, hcnt_m]; exact hat,
          holdingEq := hheldInv1.holdingEq,
          slotV4 := hslot_v4,
          unitOk := hunit1_r1,
          heldOk := hheld_op,
          memQ := hmem, heldEq := rfl, kV4 := hk_v4, finished := hfin, fitLimit := hfit_lim,
          reasmBody := hreasm, reasmEcn := hecn_rfc, fullEq := hfull_eq, linkEq := hlg_eq.symm,
          whole := hwhole1, outcome := hout_u,
          transportEq := fun pr dg heq => by
            obtain ⟨hp, hl⟩ := htr_u pr dg heq
            exact ⟨hp.trans hdat4_u1, hl⟩,
          hostInv := by
            have hq0 : ({ q with reasm := qrRest, held := none } : Whole.State) = { q with reasm := qrRest } := by
              have hhn := hinv.heldNone; cases q; dsimp at hhn; simp [hhn]
            rw [hq0]; exact hinv_drop0 r1 hheldInv1.toReasmInv (hcnt1.trans hcnt_m) (hdm1.trans hdm_m) }
    | none =>
      obtain ⟨r1, hfree, hr1⟩ := hfree_after unit1 hlen1
      -- Exact RFC helpers for `v4.held = none`: `.completeReasm4 ... .none` (unaccepted),
      -- `.completeReasmIcmp4 ... .none act []` (accepted ICMPv4), and `.dropReasm4` (ICMP queue non-empty).
      have hcomp4_none :
          ¬ Accepted4 (hostOf c e4 e6 g4 g6) (wire unit1.val) (castOf sl.cast) →
          (v4.reassembled mem s now atIdx = ok (.Done, { host := s.host, reasm := r1 })) →
          ∃ a s', v4.reassembled mem s now atIdx = ok (a, s') ∧
            s'.host.limit.last = s.host.limit.last ∧ s'.host.now = s.host.now ∧
            ((a = .Held ∧ Nonempty (V4HeldData mem c e4 e6 g4 g6 s' { q with held := some k })) ∨
             (a = .Done ∧ ∃ ev q',
               Whole.Step (hostOf c e4 e6 g4 g6) ipChoices { q with held := some k } ev q' ∧
               (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).below ev = [] ∧
               (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).above ev = [] ∧
               (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).up ev = [] ∧
               (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).down ev = [] ∧
               ((Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).time ev = none ∨
                (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).time ev = some t) ∧
               IpInv mem c e4 e6 g4 g6 s' q' ∧ q'.sent4 = q.sent4 ∧ q'.errors6 = q.errors6)) := by
        intro hnacc hrun
        have hstep_c4 : Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q
            (.completeReasm4 k (wire unit1.val) (castOf sl.cast) .none) { q with reasm := qrRest } :=
          ⟨r, sl.total.val, z, body, ecn.val, hmem, hk_v4, hfin, hfit_lim, hreasm, hecn_rfc,
            hfull_eq, hlg_eq.symm, fun h => hnacc h.1, fun h => hnacc h.2,
            by have hhn := hinv.heldNone; cases q; dsimp at hhn; simp [qrRest, hhn]⟩
        exact ⟨.Done, { host := s.host, reasm := r1 }, hrun, rfl, rfl,
          Or.inr ⟨rfl, .completeReasm4 k (wire unit1.val) (castOf sl.cast) .none, { q with reasm := qrRest }, IpLayerRuns.step_completeReasm4_held hinv.heldNone hstep_c4,
            rfl, rfl, rfl, rfl, Or.inl rfl, hinv_drop r1 hr1.1 hr1.2.1 hr1.2.2.1 hr1.2.2.2, rfl, rfl⟩⟩
      let nextCache := q.pmtu4.observeIcmp (hostOf c e4 e6 g4 g6) (wire unit1.val) (castOf sl.cast)
      let qNext := { q with reasm := qrRest, pmtu4 := nextCache }
      have hcomp4_icmp : ∀ (act : Icmp4Action) (slots : Std.Array PathMtu4 61#usize),
          v4Protocol (wire unit1.val) = 1 →
          Accepted4 (hostOf c e4 e6 g4 g6) (wire unit1.val) (castOf sl.cast) →
          RecvIcmp4 (hostOf c e4 e6 g4 g6) (wire unit1.val) (castOf sl.cast) .none →
          Answer4 (hostOf c e4 e6 g4 g6) ipChoices t q.paths (wire unit1.val) (castOf sl.cast) act [] q.paths →
          IpLayerPmtu.ipv4CacheOf slots = nextCache →
          (∀ row ∈ slots.val, row.mtu ≠ 0#u16 → 68 ≤ row.mtu.val) →
          (v4.reassembled mem s now atIdx = ok (.Done, { host := { s.host with pmtu4 := slots }, reasm := r1 })) →
          ∃ a s', v4.reassembled mem s now atIdx = ok (a, s') ∧
            s'.host.limit.last = s.host.limit.last ∧ s'.host.now = s.host.now ∧
            ((a = .Held ∧ Nonempty (V4HeldData mem c e4 e6 g4 g6 s' { q with held := some k })) ∨
             (a = .Done ∧ ∃ ev q',
               Whole.Step (hostOf c e4 e6 g4 g6) ipChoices { q with held := some k } ev q' ∧
               (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).below ev = [] ∧
               (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).above ev = [] ∧
               (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).up ev = [] ∧
               (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).down ev = [] ∧
               ((Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).time ev = none ∨
                (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).time ev = some t) ∧
               IpInv mem c e4 e6 g4 g6 s' q' ∧ q'.sent4 = q.sent4 ∧ q'.errors6 = q.errors6)) := by
        intro act slots hp1v hacc1 hri_none hans cacheRead floor hrun
        have hstep_ic : Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q
            (.completeReasmIcmp4 t k (wire unit1.val) (castOf sl.cast) .none act []) qNext :=
          ⟨r, sl.total.val, z, body, ecn.val, hmem, hk_v4, hfin, hfit_lim, hreasm, hecn_rfc,
            hfull_eq, hlg_eq.symm, hp1v, hacc1, hri_none, q.paths, q.owed, hans, rerouted_refl _ _ _, by
              have hhn := hinv.heldNone; cases q; dsimp at hhn; simp [qNext, nextCache, qrRest, hhn]⟩
        have inv : IpInv mem c e4 e6 g4 g6 { host := { s.host with pmtu4 := slots }, reasm := r1 } qNext :=
          { hinv_drop r1 hr1.1 hr1.2.1 hr1.2.2.1 hr1.2.2.2 with pmtu4 := ⟨cacheRead.symm, floor⟩ }
        exact ⟨.Done, { host := { s.host with pmtu4 := slots }, reasm := r1 }, hrun, rfl, rfl,
          Or.inr ⟨rfl, .completeReasmIcmp4 t k (wire unit1.val) (castOf sl.cast) .none act [], qNext, IpLayerRuns.step_completeReasmIcmp4_held hinv.heldNone hstep_ic,
            rfl, rfl, rfl, rfl, Or.inr rfl, inv, rfl, rfl⟩⟩
      have hdrop_icmp_busy : ∀ (h' : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe),
          v4Protocol (wire unit1.val) = 1 →
          s.host.icmp.len.val = s.host.icmp.count.val →
          h'.limit.last = s.host.limit.last → h'.now = s.host.now →
          IpInv mem c e4 e6 g4 g6 { host := h', reasm := r1 } { q with reasm := qrRest } →
          (v4.reassembled mem s now atIdx = ok (.Done, { host := h', reasm := r1 })) →
          ∃ a s', v4.reassembled mem s now atIdx = ok (a, s') ∧
            s'.host.limit.last = s.host.limit.last ∧ s'.host.now = s.host.now ∧
            ((a = .Held ∧ Nonempty (V4HeldData mem c e4 e6 g4 g6 s' { q with held := some k })) ∨
             (a = .Done ∧ ∃ ev q',
               Whole.Step (hostOf c e4 e6 g4 g6) ipChoices { q with held := some k } ev q' ∧
               (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).below ev = [] ∧
               (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).above ev = [] ∧
               (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).up ev = [] ∧
               (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).down ev = [] ∧
               ((Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).time ev = none ∨
                (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).time ev = some t) ∧
               IpInv mem c e4 e6 g4 g6 s' q' ∧ q'.sent4 = q.sent4 ∧ q'.errors6 = q.errors6)) := by
        intro h' hp1v hpos hlim' hnow' hinv' hrun
        have hq_ne : q.ring ≤ q.owed.length := by
          have hl := hinv.owed.2.2.2.2.2.1
          have hr := hinv.frozen.2.1
          omega
        have hstep_b : Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q (.dropReasm4 k) { q with reasm := qrRest } :=
          ⟨r, hmem, hk_v4, Or.inl ⟨sl.total.val, z, hfin,
            Or.inr ⟨hq_ne, hfit_lim, body, ecn.val, hreasm, hecn_rfc, by rw [← hfull_eq]; exact hp1v⟩⟩,
            by have hhn := hinv.heldNone; cases q; dsimp at hhn; simp [qrRest, hhn]⟩
        exact ⟨.Done, { host := h', reasm := r1 }, hrun, hlim', hnow',
          Or.inr ⟨rfl, .dropReasm4 k, { q with reasm := qrRest }, IpLayerRuns.step_dropReasm4_held hinv.heldNone hstep_b,
            rfl, rfl, rfl, rfl, Or.inl rfl, hinv', rfl, rfl⟩⟩
      obtain ⟨ot, hot, htaken⟩ := ok_of_spec (taken_spec unit1)
      cases ot with
      | none =>
        exact hcomp4_none (fun hacc => htaken ⟨hacc.1, hacc.2.2.2⟩)
          (by rw [hprefix]; simp only [core.option.Option.is_some, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, hot, bind_ok, r_mut, hfree])
      | some h1 =>
        obtain ⟨hwf1, hclean1, _, hmean1_ex, hhl1, htl1, _, _, _, _, _, _, hpr1, hsrc1, hdst1⟩ := htaken
        have hicmp_n : v4.ICMP = 1#u8 := by unfold v4.ICMP; rfl
        by_cases hp1 : h1.protocol = 1#u8
        · have hp1v : v4Protocol (wire unit1.val) = 1 := by rw [← hpr1, hp1]; rfl
          obtain ⟨ac, hac, hac_eq⟩ := ok_of_spec
            (addressed4_spec mem c e4 e6 g4 g6 hinv.cfgOk s.host s4 hs4 hs4le hs4eq
              hinv.groups4.1 hinv.groups4.2 (by rw [hinv.cfgEq]; exact hinv.defaults.1)
              h1.source h1.destination sl.cast)
          have haddr_iff := addressed4_iff_spec c e4 e6 g4 g6 hinv.cfgOk (wire unit1.val) hwf1.1
            h1.source h1.destination hsrc1 hdst1 sl.cast
          rw [← hac_eq] at haddr_iff
          obtain ⟨hne_not, hours, hbc1, hmc1⟩ := haddr_iff
          by_cases hac_not : ac = .Not
          · exact hcomp4_none (fun hacc => hne_not.mpr hacc.2.2.1 hac_not) (by
              rw [hprefix]; simp only [core.option.Option.is_some, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
                hot, bind_ok, hicmp_n, hp1, hac, hac_not, r_mut, hfree])
          · have hac_acq : ac ≠ .Acquiring := by
              rw [hac_eq]; split_ifs <;> cases sl.cast <;> nofun
            have haddr1 : Addressed4 (hostOf c e4 e6 g4 g6) (wire unit1.val) (castOf sl.cast) := hne_not.mp hac_not
            have hacc1 : Accepted4 (hostOf c e4 e6 g4 g6) (wire unit1.val) (castOf sl.cast) :=
              ⟨hwf1, hwhole1, haddr1, hclean1⟩
            have hhl_tl1 : h1.header_len.val ≤ h1.total_len.val := by rw [hhl1, htl1]; exact hwf1.2.2.2.1
            have htl_le1 : h1.total_len.val ≤ unit1.length := by
              have := hwf1.2.2.2.2.1; rw [wire_length] at this; rw [htl1]; exact this
            obtain ⟨msg, hmsg_op, hmsg_eq, hmsg_len⟩ := ok_of_spec (show
                core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) unit1
                  { start := h1.header_len, «end» := h1.total_len } ⦃ sl0 =>
                  sl0.val = unit1.val.slice h1.header_len.val h1.total_len.val ∧
                  sl0.length = h1.total_len.val - h1.header_len.val ⦄ by
              step as ⟨sl0, h1s, h2s⟩; exact ⟨h1s, h2s⟩)
            have hmsg_w : wire msg.val = payload4 (wire unit1.val) := by
              rw [hmsg_eq, hhl1, htl1]; unfold payload4 slice v4HeaderLen
              simp only [List.slice, wire_take, wire_drop]
            have hmsg_wlen : (payload4 (wire unit1.val)).length = msg.length := by
              rw [← hmsg_w, wire_length]
            obtain ⟨csum, hcsum_op, hcsum_iff⟩ := ok_of_spec (IpCodecWire.checksum_verifies msg)
            have hcsum_cv : csum.val = 0 ↔ ChecksumVerifies (payload4 (wire unit1.val)) := by
              rw [← hmsg_w]; exact hcsum_iff
            have hmatch_not_all : ∀ x : v4.Cast4, x ≠ .Not →
                (match x with | .Ours => ok false | .Broadcast => ok false | .Multicast => ok false | .Not => ok true | .Acquiring => ok false) = ok false :=
              fun x hx => by cases x <;> first | exact absurd rfl hx | rfl
            have hmatch_not := hmatch_not_all ac hac_not
            by_cases hok_mc : ((Slice.len msg >= 8#usize) && (csum = 0#u16)) = false
            · have hnia : ¬ IcmpAccepted4 (hostOf c e4 e6 g4 g6) (wire unit1.val) (castOf sl.cast) := by
                intro hia
                obtain ⟨hcv, h8, _⟩ := hia.2.2 none
                unfold control4 at hcv h8; rw [hmsg_wlen] at h8
                have hge8 : Slice.len msg >= 8#usize := by show 8 ≤ msg.length; omega
                have hcs0 : csum = 0#u16 := UScalar.eq_of_val_eq (hcsum_cv.mpr hcv)
                simp [hge8, hcs0] at hok_mc
              have cacheUnchanged : q.pmtu4.observeIcmp (hostOf c e4 e6 g4 g6)
                  (wire unit1.val) (castOf sl.cast) = q.pmtu4 := by
                unfold Pmtu4Cache.observeIcmp
                dsimp only
                split
                · rename_i learn
                  have valid : ChecksumVerifies (payload4 (wire unit1.val)) := learn.2.2.1
                  have quote := learn.2.2.2.2.2.1
                  have long : 20 ≤ ((payload4 (wire unit1.val)).drop 8).length := by
                    by_contra short
                    simp [quotedProtocol4, short] at quote
                    exact short (by simpa only [List.length_drop] using quote.1)
                  rw [List.length_drop, hmsg_wlen] at long
                  have enough : Slice.len msg >= 8#usize := by show 8 ≤ msg.length; omega
                  have checksum : csum = 0#u16 := UScalar.eq_of_val_eq (hcsum_cv.mpr valid)
                  simp [enough, checksum] at hok_mc
                · rfl
              exact hcomp4_icmp .discard s.host.pmtu4 hp1v hacc1 (fun h => hnia h.1)
                ⟨fun h => absurd h hnia, fun _ => ⟨rfl, rfl, rfl⟩⟩
                (hinv.pmtu4.1.symm.trans cacheUnchanged.symm) hinv.pmtu4.2 (by
                rw [hprefix]; simp only [core.option.Option.is_some, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
                  hot, bind_ok, hicmp_n, hp1, hac, hmatch_not, hmsg_op, hcsum_op, hok_mc, r_mut, hfree])
            · have hok_mc_t : ((Slice.len msg >= 8#usize) && (csum = 0#u16)) = true :=
                Bool.eq_true_of_not_eq_false hok_mc
              have hok_p := hok_mc_t
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hok_p
              have h8m : 8 ≤ msg.length := by scalar_tac
              have h8 : 8 ≤ (payload4 (wire unit1.val)).length := by omega
              have hcv : ChecksumVerifies (payload4 (wire unit1.val)) := hcsum_cv.mp (by rw [hok_p.2]; rfl)
              obtain ⟨kind, hkind_op, hkind_eq⟩ := slice_idx_ok msg 0#usize 0 rfl (by omega)
              obtain ⟨code, hcode_op, hcode_eq⟩ := slice_idx_ok msg 1#usize 1 rfl (by omega)
              have hbt0 : byteAt (payload4 (wire unit1.val)) 0 = kind.val := by
                rw [← hmsg_w, hkind_eq]; unfold byteAt wire
                simp [List.getElem?_eq_getElem (show 0 < msg.val.length by simpa [Slice.length] using (show 0 < msg.length by omega))]
              have hbt1 : byteAt (payload4 (wire unit1.val)) 1 = code.val := by
                rw [← hmsg_w, hcode_eq]; unfold byteAt wire
                simp [List.getElem?_eq_getElem (show 1 < msg.val.length by simpa [Slice.length] using (show 1 < msg.length by omega))]
              obtain ⟨d_m, hdm, hdm_pay⟩ := hmean1_ex
              by_cases hcond8 : ((kind = 8#u8) ∧ (code = 0#u8)) ∧ ac = .Ours
              · obtain ⟨⟨hk8, hc0_u⟩, hac_ours⟩ := hcond8
                have ht8 : byteAt (payload4 (wire unit1.val)) 0 = 8 := by rw [hbt0, hk8]; rfl
                have hc0 : byteAt (payload4 (wire unit1.val)) 1 = 0 := by rw [hbt1, hc0_u]; rfl
                obtain ⟨_, hloc_d, hnl_b⟩ := hours.mp hac_ours
                have hnl_c : castOf sl.cast ≠ .broadcast := by
                  have hcb : ∀ x : fictionet_interface_packets.LinkCast, castOf x = .broadcast → x = .Broadcast :=
                    fun x hx => by cases x <;> first | rfl | cases hx
                  exact fun hc => hnl_b (hcb sl.cast hc)
                obtain ⟨i7, hi7, hi7v⟩ := slice_idx_ok msg 4#usize 4 rfl (by omega)
                obtain ⟨i8, hi8, hi8v⟩ := slice_idx_ok msg 5#usize 5 rfl (by omega)
                obtain ⟨i10, hi10, hi10v⟩ := slice_idx_ok msg 6#usize 6 rfl (by omega)
                obtain ⟨i11, hi11, hi11v⟩ := slice_idx_ok msg 7#usize 7 rfl (by omega)
                let idU : U16 := core.num.U16.from_be_bytes (Array.make 2#usize [i7, i8])
                let sqU : U16 := core.num.U16.from_be_bytes (Array.make 2#usize [i10, i11])
                have hid_eq : idU.bv = BitVec.ofNat 16 (be16 (payload4 (wire unit1.val)) 4) := by
                  apply BitVec.eq_of_toNat_eq; simp only [UScalar.bv_toNat, BitVec.toNat_ofNat]
                  have hval : idU.val = i7.val * 256 + i8.val := by
                    dsimp only [idU]; rw [CodecMeaning.u16_from_be_bytes, Array.make_val]; simp [Wire.beNat]
                  have hbe : be16 (payload4 (wire unit1.val)) 4 = i7.val * 256 + i8.val := by
                    rw [← hmsg_w]; unfold be16 beNat byteAt wire
                    simp [List.range_succ, hi7v, hi8v,
                      List.getElem?_eq_getElem (show 4 < msg.val.length by simpa [Slice.length] using (show 4 < msg.length by omega)),
                      List.getElem?_eq_getElem (show 5 < msg.val.length by simpa [Slice.length] using (show 5 < msg.length by omega))]
                  rw [hval, hbe, Nat.mod_eq_of_lt (by have := u8_lt i7; have := u8_lt i8; omega)]
                have hsq_eq : sqU.bv = BitVec.ofNat 16 (be16 (payload4 (wire unit1.val)) 6) := by
                  apply BitVec.eq_of_toNat_eq; simp only [UScalar.bv_toNat, BitVec.toNat_ofNat]
                  have hval : sqU.val = i10.val * 256 + i11.val := by
                    dsimp only [sqU]; rw [CodecMeaning.u16_from_be_bytes, Array.make_val]; simp [Wire.beNat]
                  have hbe : be16 (payload4 (wire unit1.val)) 6 = i10.val * 256 + i11.val := by
                    rw [← hmsg_w]; unfold be16 beNat byteAt wire
                    simp [List.range_succ, hi10v, hi11v,
                      List.getElem?_eq_getElem (show 6 < msg.val.length by simpa [Slice.length] using (show 6 < msg.length by omega)),
                      List.getElem?_eq_getElem (show 7 < msg.val.length by simpa [Slice.length] using (show 7 < msg.length by omega))]
                  rw [hval, hbe, Nat.mod_eq_of_lt (by have := u8_lt i10; have := u8_lt i11; omega)]
                have hmean_echo : icmp4Meaning (payload4 (wire unit1.val)) =
                    some (.echo 0 idU.bv sqU.bv ((payload4 (wire unit1.val)).drop 8)) := by
                  unfold icmp4Meaning icmp4MinLength icmpType icmpCode
                  rw [ht8, hc0, ← hid_eq, ← hsq_eq]
                  simp [show ¬ (payload4 (wire unit1.val)).length < 8 by omega]
                obtain ⟨h', hecho, hlim', hnow', hres⟩ :=
                  v4_echo_spec mem c e4 e6 g4 g6 { s with reasm := r1 } { q with reasm := qrRest }
                    (hinv_drop r1 hr1.1 hr1.2.1 hr1.2.2.1 hr1.2.2.2) hcnt_pos h1 { identifier := idU, sequence := sqU } unit1
                    (wire unit1.val) rfl hwf1 hwhole1 hclean1 hp1v (castOf sl.cast) hnl_c haddr1 hloc_d
                    hhl1 htl1 hsrc1 hdst1 d_m hdm hdm_pay h8 hcv ht8 hc0 hmean_echo t
                have hrun_echo : v4.reassembled mem s now atIdx = ok (.Done, { host := h', reasm := r1 }) := by
                  rw [hprefix]; simp only [core.option.Option.is_some, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
                    hot, bind_ok, hicmp_n, hp1, hac, hmatch_not, hmsg_op, hcsum_op, hok_mc_t,
                    hkind_op, hcode_op, hac_ours, hk8, hc0_u, decide_true, Bool.and_self,
                    hi7, hi8, hi10, hi11, lift, idU, sqU, hecho, r_mut, hfree]
                rcases hres with ⟨hpos, hinv'⟩ | ⟨act, owe, hans, hinv'⟩
                · exact hdrop_icmp_busy h' hp1v hpos hlim' hnow' hinv' hrun_echo
                · have hri_none : RecvIcmp4 (hostOf c e4 e6 g4 g6) (wire unit1.val) (castOf sl.cast) .none := by
                    rintro ⟨_, q0, pr0, heq4, _, _⟩
                    rw [errorQuote4_icmp4Message_ne _ (by omega) (by omega) (by omega)] at heq4; cases heq4
                  have hstep_ic : Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q
                      (.completeReasmIcmp4 t k (wire unit1.val) (castOf sl.cast) .none act owe)
                      { q with owed := q.owed ++ owe, reasm := qrRest } :=
                    ⟨r, sl.total.val, z, body, ecn.val, hmem, hk_v4, hfin, hfit_lim, hreasm, hecn_rfc,
                      hfull_eq, hlg_eq.symm, hp1v, hacc1, hri_none, q.paths, q.owed, hans, rerouted_refl _ _ _, by
                          have notUnreachable : icmpType (payload4 (wire unit1.val)) ≠ 3 := by
                            unfold icmpType; rw [ht8]; decide
                          simp only [Pmtu4Cache.observeIcmp, notUnreachable, false_and, and_false, ↓reduceIte]
                          have hhn := hinv.heldNone; cases q; dsimp at hhn; simp [qrRest, hhn]⟩
                  exact ⟨.Done, { host := h', reasm := r1 }, hrun_echo, hlim', hnow',
                    Or.inr ⟨rfl, .completeReasmIcmp4 t k (wire unit1.val) (castOf sl.cast) .none act owe,
                      { q with owed := q.owed ++ owe, reasm := qrRest }, IpLayerRuns.step_completeReasmIcmp4_held hinv.heldNone hstep_ic,
                      rfl, rfl, rfl, rfl, Or.inr rfl, hinv', rfl, rfl⟩⟩
              · have hb3_all : ∀ x : v4.Cast4,
                    (match x with | .Ours => ok true | .Broadcast => ok false | .Multicast => ok false | .Not => ok false | .Acquiring => ok false) =
                    ok (decide (x = .Ours)) := fun x => by cases x <;> simp
                have hb3_eval := hb3_all ac
                have hcond8_f : (((kind = 8#u8) && (code = 0#u8)) && decide (ac = .Ours)) = false := by
                  by_cases h1 : kind = 8#u8
                  · by_cases h2 : code = 0#u8
                    · by_cases h3 : ac = .Ours
                      · exact absurd ⟨⟨h1, h2⟩, h3⟩ hcond8
                      · simp [h1, h2, h3]
                    · simp [h1, h2]
                  · simp [h1]
                by_cases hk5 : kind = 5#u8
                · have ht5 : byteAt (payload4 (wire unit1.val)) 0 = 5 := by rw [hbt0, hk5]; rfl
                  obtain ⟨h', hred_run, hred_res⟩ :=
                    handle_redirect_spec mem c e4 e6 g4 g6 { s with reasm := r1 } { q with reasm := qrRest }
                      (hinv_drop r1 hr1.1 hr1.2.1 hr1.2.2.1 hr1.2.2.2) (wire unit1.val) hwf1 hwhole1 hclean1 hp1v (castOf sl.cast) haddr1
                      d_m hdm hdm_pay h1.source hsrc1 msg hmsg_w h8m hcv ht5 t
                  have hrun_red : v4.reassembled mem s now atIdx = ok (.Done, { host := h', reasm := r1 }) := by
                    rw [hprefix]; simp only [core.option.Option.is_some, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
                      hot, bind_ok, hicmp_n, hp1, hac, hmatch_not, hmsg_op, hcsum_op, hok_mc_t,
                      hkind_op, hcode_op, hb3_eval, hcond8_f]
                    simp only [hk5, ↓reduceIte, hred_run, bind_ok, r_mut, hfree]
                  obtain ⟨act, st', owed', hans, hrer, hinv', hlim', hnow'⟩ := hred_res
                  · have hri_none : RecvIcmp4 (hostOf c e4 e6 g4 g6) (wire unit1.val) (castOf sl.cast) .none := by
                      rintro ⟨_, q0, pr0, heq4, _, _⟩
                      rw [errorQuote4_icmp4Message_ne _ (by omega) (by omega) (by omega)] at heq4; cases heq4
                    have hstep_ic : Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q
                        (.completeReasmIcmp4 t k (wire unit1.val) (castOf sl.cast) .none act [])
                        { q with paths := st', owed := owed', reasm := qrRest } :=
                      ⟨r, sl.total.val, z, body, ecn.val, hmem, hk_v4, hfin, hfit_lim, hreasm, hecn_rfc,
                        hfull_eq, hlg_eq.symm, hp1v, hacc1, hri_none, st', owed', hans, hrer, by
                          have notUnreachable : icmpType (payload4 (wire unit1.val)) ≠ 3 := by
                            unfold icmpType; rw [ht5]; decide
                          simp only [Pmtu4Cache.observeIcmp, notUnreachable, false_and, and_false, ↓reduceIte]
                          have hhn := hinv.heldNone; cases q; dsimp at hhn; simp [qrRest, hhn]⟩
                    exact ⟨.Done, { host := h', reasm := r1 }, hrun_red, hlim', hnow',
                      Or.inr ⟨rfl, .completeReasmIcmp4 t k (wire unit1.val) (castOf sl.cast) .none act [],
                        { q with paths := st', owed := owed', reasm := qrRest }, IpLayerRuns.step_completeReasmIcmp4_held hinv.heldNone hstep_ic,
                        rfl, rfl, rfl, rfl, Or.inr rfl, hinv', rfl, rfl⟩⟩
                · let packet := wire unit1.val
                  let cfg := hostOf c e4 e6 g4 g6
                  have destination := destination_bytes packet h1.destination hwf1.1 hdst1
                  have localEq : cfg.local4 (destination4 packet) = true ↔ IsLocal4 e4 h1.destination := by
                    rw [destination]
                    exact local4_hostOf_iff c e4 e6 g4 g6 h1.destination
                  have linkEq : castOf sl.cast ≠ .broadcast ↔ sl.cast ≠ .Broadcast := by
                    cases sl.cast <;> simp [castOf]
                  have typeEq : icmpType (payload4 packet) = 3 ↔ kind = 3#u8 := by
                    change byteAt (payload4 (wire unit1.val)) 0 = 3 ↔ _
                    rw [hbt0]
                    exact ⟨fun v => UScalar.eq_of_val_eq v, fun v => congrArg UScalar.val v⟩
                  have codeEq : icmpCode (payload4 packet) = 4 ↔ code = 4#u8 := by
                    change byteAt (payload4 (wire unit1.val)) 1 = 4 ↔ _
                    rw [hbt1]
                    exact ⟨fun v => UScalar.eq_of_val_eq v, fun v => congrArg UScalar.val v⟩
                  have mtuFloor : 68 ≤ cfg.mtu4 := by
                    change 68 ≤ c.mtu.val
                    have bound := hinv.cfgOk.1
                    split at bound <;> omega
                  obtain ⟨slots, run, cache, floor⟩ : ∃ slots : Std.Array PathMtu4 61#usize,
                      (if kind = 3#u8 then
                        if code = 4#u8 then do
                          let isLocal ← match ac with
                            | .Ours => ok true | .Broadcast => ok false | .Multicast => ok false
                            | .Not => ok false | .Acquiring => ok false
                          if isLocal then v4.fragmentation_needed mem s.host h1.destination msg else ok s.host
                        else ok s.host
                      else ok s.host) = ok { s.host with pmtu4 := slots } ∧
                      IpLayerPmtu.ipv4CacheOf slots = nextCache ∧
                      ∀ row ∈ slots.val, row.mtu ≠ 0#u16 → 68 ≤ row.mtu.val := by
                    by_cases enable : kind = 3#u8 ∧ code = 4#u8 ∧ ac = .Ours
                    · obtain ⟨slots, native, cache, floor⟩ :=
                        fragmentation_needed_observed mem s.host h1.destination msg h8m cfg.mtu4 mtuFloor
                          hinv.cfgOk.2.1 hinv.pmax.1 hinv.pmtu4.2
                      refine ⟨slots, by simp only [enable.1, enable.2.1, enable.2.2, ↓reduceIte, bind_ok, native], ?_, floor⟩
                      have isLocal := localEq.mpr (hours.mp enable.2.2).2.1
                      have unicast := linkEq.mpr (hours.mp enable.2.2).2.2
                      have checksum : Wire.onesSum (FictionetSpec.Ip.toWire (payload4 packet)) = 65535 := hcv
                      rw [cache, hmsg_w, ← hinv.pmtu4.1, ← destination]
                      simp [nextCache, packet, cfg, Pmtu4Cache.observeIcmp, isLocal, unicast, checksum,
                        typeEq.mpr enable.1, codeEq.mpr enable.2.1]
                    · refine ⟨s.host.pmtu4, ?_, ?_, hinv.pmtu4.2⟩
                      · by_cases k : kind = 3#u8
                        · by_cases c : code = 4#u8
                          · have notOurs : ac ≠ .Ours := fun eq => enable ⟨k, c, eq⟩
                            simp [k, c, hb3_eval, notOurs]
                          · simp [k, c]
                        · simp [k]
                      · unfold nextCache Pmtu4Cache.observeIcmp
                        dsimp only
                        split
                        · rename_i valid
                          exact False.elim (enable ⟨typeEq.mp valid.2.2.2.1, codeEq.mp valid.2.2.2.2.1,
                            hours.mpr ⟨haddr1, localEq.mp valid.1, linkEq.mp valid.2.1⟩⟩)
                        · exact hinv.pmtu4.1.symm
                  have hrun_oth : v4.reassembled mem s now atIdx =
                      ok (.Done, { host := { s.host with pmtu4 := slots }, reasm := r1 }) := by
                    rw [hprefix]; simp only [core.option.Option.is_some, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
                      hot, bind_ok, hicmp_n, hp1, hac, hmatch_not, hmsg_op, hcsum_op, hok_mc_t,
                      hkind_op, hcode_op, hb3_eval, hcond8_f, hk5]
                    simp only [hb3_eval, bind_ok] at run
                    rw [run]
                    simp only [bind_ok, r_mut, hfree]
                  have hri_none : RecvIcmp4 (hostOf c e4 e6 g4 g6) (wire unit1.val) (castOf sl.cast) .none :=
                    (hheld_post.resolve_left (fun hn => hn hacc1)).2
                  obtain ⟨spec_c, hspec_c, hown_c, hdst_c⟩ :=
                    specDest_choice c e4 e6 g4 g6 hinv.cfgOk (wire unit1.val) hwf1.1 (castOf sl.cast) haddr1 d_m hdm
                  obtain ⟨act, hans⟩ : ∃ act, Answer4 (hostOf c e4 e6 g4 g6) ipChoices t q.paths
                      (wire unit1.val) (castOf sl.cast) act [] q.paths := by
                    by_cases hk8 : kind = 8#u8
                    · have ht8 : byteAt (payload4 (wire unit1.val)) 0 = 8 := by rw [hbt0, hk8]; rfl
                      refine ⟨.discard, ⟨fun hia => ⟨d_m, hdm, fun hnoerr => ?_, fun _ => ⟨rfl, rfl, rfl⟩⟩, fun _ => ⟨rfl, rfl, rfl⟩⟩⟩
                      by_cases hc0_u : code = 0#u8
                      · have hac_no : ac ≠ .Ours := fun e => hcond8 ⟨⟨hk8, hc0_u⟩, e⟩
                        have hc0 : byteAt (payload4 (wire unit1.val)) 1 = 0 := by rw [hbt1, hc0_u]; rfl
                        have hme : icmp4Meaning d_m.payload = some (.echo 0
                            (BitVec.ofNat 16 (be16 (payload4 (wire unit1.val)) 4))
                            (BitVec.ofNat 16 (be16 (payload4 (wire unit1.val)) 6))
                            ((payload4 (wire unit1.val)).drop 8)) := by
                          rw [hdm_pay]; unfold icmp4Meaning icmp4MinLength icmpType icmpCode
                          rw [ht8, hc0]; simp [show ¬ (payload4 (wire unit1.val)).length < 8 by omega]
                        have hdm_dst : d_m.header.dst = h1.destination.bv := by
                          unfold ipv4Meaning at hdm; dsimp only at hdm
                          split at hdm
                          · split at hdm
                            · cases hdm; exact BitVec.eq_of_toNat_eq (by simp [← hdst1, Nat.mod_eq_of_lt (u32_lt h1.destination)])
                            · cases hdm
                          · cases hdm
                        refine ⟨_, spec_c, hme, hspec_c, false, none, none, 0, 0,
                          ⟨hown_c, hdst_c, hme, Or.inr ⟨rfl, Or.inl ?_⟩⟩, rfl, rfl⟩
                        rw [hdm_dst]
                        cases hcc : ac with
                        | Not => exact absurd hcc hac_not
                        | Ours => exact absurd hcc hac_no
                        | Acquiring => exact absurd hcc hac_acq
                        | Broadcast =>
                          obtain ⟨_, hbi, _⟩ := hbc1.mp hcc
                          rcases hbi with h1b | h2b | ⟨e, he, hp, hd⟩
                          · left; unfold v4IsLimitedBroadcast; simpa using h1b
                          · right; left; unfold v4IsZeroBroadcast; simpa using h2b
                          · right; right; left
                            show (hostOf c e4 e6 g4 g6).broadcast4 (natBytes 4 h1.destination.val) = true
                            rw [broadcast4_hostOf_iff]; exact ⟨e, he, hp, hd⟩
                        | Multicast =>
                          obtain ⟨_, hgrp, _, _⟩ := hmc1.mp hcc
                          have hmc_d : h1.destination.val / 2 ^ 28 = 14 := by
                            rcases hgrp with h | hm
                            · omega
                            · exact (hinv.cfgOk.2.2.2.2.2.2.2.1 h1.destination hm).1
                          right; right; right; unfold v4IsMulticast
                          simp only [UScalar.bv_toNat, hmc_d]
                      · exfalso; apply hnoerr .undefinedCode
                        rw [hdm_pay]; unfold Icmp4HasError icmpType icmpCode icmp4CodeZeroTypes
                        rw [ht8, hbt1]
                        exact ⟨by omega, by decide, fun e => hc0_u (UScalar.eq_of_val_eq e)⟩
                    · by_cases hkerr : kind = 3#u8 ∨ kind = 11#u8 ∨ kind = 12#u8
                      · have htk : byteAt (payload4 (wire unit1.val)) 0 = 3 ∨
                            byteAt (payload4 (wire unit1.val)) 0 = 11 ∨ byteAt (payload4 (wire unit1.val)) 0 = 12 := by
                          rcases hkerr with e | e | e <;> [left; (right; left); (right; right)] <;> rw [hbt0, e] <;> rfl
                        exact answer4_of_error_kind c e4 e6 g4 g6 t q.paths (wire unit1.val) (castOf sl.cast)
                          d_m hdm hdm_pay spec_c hspec_c hown_c hdst_c h8 htk
                      · have hne3v : byteAt (payload4 (wire unit1.val)) 0 ≠ 3 := fun e => hkerr (Or.inl (UScalar.eq_of_val_eq (by rw [← hbt0, e]; rfl)))
                        have hne5v : byteAt (payload4 (wire unit1.val)) 0 ≠ 5 := fun e => hk5 (UScalar.eq_of_val_eq (by rw [← hbt0, e]; rfl))
                        have hne8v : byteAt (payload4 (wire unit1.val)) 0 ≠ 8 := fun e => hk8 (UScalar.eq_of_val_eq (by rw [← hbt0, e]; rfl))
                        have hne11v : byteAt (payload4 (wire unit1.val)) 0 ≠ 11 := fun e => hkerr (Or.inr (Or.inl (UScalar.eq_of_val_eq (by rw [← hbt0, e]; rfl))))
                        have hne12v : byteAt (payload4 (wire unit1.val)) 0 ≠ 12 := fun e => hkerr (Or.inr (Or.inr (UScalar.eq_of_val_eq (by rw [← hbt0, e]; rfl))))
                        by_cases hia : IcmpAccepted4 (hostOf c e4 e6 g4 g6) (wire unit1.val) (castOf sl.cast)
                        · by_cases herr : ∃ e, Icmp4HasError d_m.payload e
                          · exact ⟨.discard, ⟨fun _ => ⟨d_m, hdm, fun hne => False.elim (let ⟨e, he⟩ := herr; hne e he),
                              fun _ => ⟨rfl, rfl, rfl⟩⟩, fun h => absurd hia h⟩⟩
                          · obtain ⟨_, _, hkind⟩ := hia.2.2 none
                            obtain ⟨x, hx⟩ := valid_icmp4_meaning (payload4 (wire unit1.val)) h8 hkind
                            rw [← hdm_pay] at hx
                            cases hx_case : x with
                            | echo _ _ _ _ => rw [hx_case, hdm_pay] at hx; exact absurd (icmp4Meaning_cases _ _ hx).2.2.1 hne8v
                            | destinationUnreachable _ _ _ => rw [hx_case, hdm_pay] at hx; exact absurd (icmp4Meaning_cases _ _ hx).2.2.1 hne3v
                            | timeExceeded _ _ => rw [hx_case, hdm_pay] at hx; exact absurd (icmp4Meaning_cases _ _ hx).2.2.1 hne11v
                            | parameterProblem _ _ _ => rw [hx_case, hdm_pay] at hx; exact absurd (icmp4Meaning_cases _ _ hx).2.2.1 hne12v
                            | redirect _ _ _ => rw [hx_case, hdm_pay] at hx; exact absurd (icmp4Meaning_cases _ _ hx).2.2.1 hne5v
                            | echoReply c0 id0 sq0 data0 =>
                              rw [hx_case] at hx
                              exact ⟨.toIcmpUser (.echoReply c0 id0 sq0 data0), ⟨fun _ => ⟨d_m, hdm, fun _ =>
                                ⟨_, spec_c, hx, hspec_c, false, none, none, 0, 0,
                                  ⟨hown_c, hdst_c, hx, Or.inl rfl⟩, rfl, rfl⟩, fun h => absurd h herr⟩, fun h => absurd hia h⟩⟩
                            | sourceQuench c0 q0 =>
                              rw [hx_case] at hx
                              exact ⟨.discard, ⟨fun _ => ⟨d_m, hdm, fun _ =>
                                ⟨_, spec_c, hx, hspec_c, false, none, none, 0, 0,
                                  ⟨hown_c, hdst_c, hx, Or.inl rfl⟩, rfl, rfl⟩, fun h => absurd h herr⟩, fun h => absurd hia h⟩⟩
                            | timestamp c0 id0 sq0 o0 r0 t0 =>
                              rw [hx_case] at hx
                              exact ⟨.discard, ⟨fun _ => ⟨d_m, hdm, fun _ =>
                                ⟨_, spec_c, hx, hspec_c, false, none, none, 0, 0,
                                  ⟨hown_c, hdst_c, hx, Or.inr ⟨rfl, Or.inl rfl⟩⟩, rfl, rfl⟩, fun h => absurd h herr⟩, fun h => absurd hia h⟩⟩
                            | timestampReply c0 id0 sq0 o0 r0 t0 =>
                              rw [hx_case] at hx
                              exact ⟨.toIcmpUser (.timestampReply c0 id0 sq0 o0 r0 t0), ⟨fun _ => ⟨d_m, hdm, fun _ =>
                                ⟨_, spec_c, hx, hspec_c, false, none, none, 0, 0,
                                  ⟨hown_c, hdst_c, hx, rfl⟩, rfl, rfl⟩, fun h => absurd h herr⟩, fun h => absurd hia h⟩⟩
                            | informationRequest c0 id0 sq0 =>
                              rw [hx_case] at hx
                              exact ⟨.discard, ⟨fun _ => ⟨d_m, hdm, fun _ =>
                                ⟨_, spec_c, hx, hspec_c, false, none, none, 0, 0,
                                  ⟨hown_c, hdst_c, hx, Or.inl rfl⟩, rfl, rfl⟩, fun h => absurd h herr⟩, fun h => absurd hia h⟩⟩
                            | informationReply c0 id0 sq0 =>
                              rw [hx_case] at hx
                              exact ⟨.discard, ⟨fun _ => ⟨d_m, hdm, fun _ =>
                                ⟨_, spec_c, hx, hspec_c, false, none, none, 0, 0,
                                  ⟨hown_c, hdst_c, hx, Or.inl rfl⟩, rfl, rfl⟩, fun h => absurd h herr⟩, fun h => absurd hia h⟩⟩
                            | unknown t0 c0 rest0 =>
                              rw [hx_case] at hx
                              exact ⟨.discard, ⟨fun _ => ⟨d_m, hdm, fun _ =>
                                ⟨_, spec_c, hx, hspec_c, false, none, none, 0, 0,
                                  ⟨hown_c, hdst_c, hx, rfl⟩, rfl, rfl⟩, fun h => absurd h herr⟩, fun h => absurd hia h⟩⟩
                        · exact ⟨.discard, ⟨fun h => absurd h hia, fun _ => ⟨rfl, rfl, rfl⟩⟩⟩
                  exact hcomp4_icmp act slots hp1v hacc1 hri_none hans cache floor hrun_oth
        · have hp1_ne : v4Protocol (wire unit1.val) ≠ 1 := fun e => hp1 (UScalar.eq_of_val_eq (by rw [hpr1, e]; rfl))
          exact hcomp4_none (hheld_post.resolve_right (fun h => hp1_ne h.1)) (by
            rw [hprefix]; simp only [core.option.Option.is_some, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
              hot, bind_ok, hicmp_n, hp1, r_mut, hfree])

/-! ## Direct RFC reassembly delivery (`reasm_hold_unit`, `reasm4_delivers_rfc`) -/

/-- Holding slot `idx` when no slot is currently held (`r.holding = r.count`) marks
slot `idx` as `.Held` without altering its key, cast, header/total lengths, or data bytes,
so `reasm.Reassembly.unit` returns the exact same slice. -/
theorem reasm_hold_unit {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe)
    (r : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe) (idx : Usize) (unit : Slice U8)
    (hSl : Machines.Storage.SliceLawful mem.coreconvertAsRefSelf_SlotsSliceSlotInst
      mem.coreconvertAsMutSelf_SlotsSliceSlotInst)
    (hidx : idx.val < r.count.val)
    (hhold : r.holding = r.count)
    (ss : Slice reasm.Slot)
    (hss : mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r.slots = ok ss)
    (hcnt_le : r.count.val ≤ ss.length)
    (hvl : idx.val < ss.val.length)
    (hunit : reasm.Reassembly.unit mem r idx = ok unit) :
    ∃ r' ss', ∃ (hvl' : idx.val < ss'.val.length),
      reasm.Reassembly.hold mem r idx = ok r' ∧
      r'.count = r.count ∧
      r'.holding = idx ∧
      mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r'.slots = ok ss' ∧
      (ss'.val[idx.val]'hvl').key = (ss.val[idx.val]'hvl).key ∧
      (ss'.val[idx.val]'hvl').cast = (ss.val[idx.val]'hvl).cast ∧
      reasm.Reassembly.unit mem r' idx = ok unit := by
  have hnotlt : ¬ (r.holding < r.count) := by
    rw [hhold]; intro h; have : r.count.val < r.count.val := h; omega
  obtain ⟨sm, backS, hrefS, hmutS, hbackS⟩ := hSl r.slots
  rw [hss, Result.ok.injEq] at hrefS; subst hrefS
  obtain ⟨⟨sl0, backI⟩, himut, hsl0, hbackI⟩ :=
    ok_of_spec (Slice.index_mut_usize_spec ss idx (by simpa [Slice.length] using hvl))
  let ss' := backI { sl0 with phase := .Held }
  have hss'_val : ss'.val = ss.val.set idx.val { sl0 with phase := .Held } := by
    show (backI { sl0 with phase := .Held }).val = _
    rw [hbackI]; simp only [Slice.set, Slice.setAtNat, Slice.from_val]
  have hss'_len : ss'.length = ss.length := by
    show ss'.val.length = ss.val.length; rw [hss'_val, List.length_set]
  have hvl' : idx.val < ss'.val.length := by rw [hss'_val, List.length_set]; exact hvl
  have hss'_at : ss'.val[idx.val]'hvl' = { sl0 with phase := .Held } := by
    simp only [hss'_val, List.getElem_set_self]
  let t := backS ss'
  have ht_ref : mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref t = ok ss' :=
    hbackS ss' hss'_len
  obtain ⟨e, hrec, _⟩ := reasm_recount_spec mem { r with slots := t, holding := idx } ss' ht_ref
    (by rw [hss'_len]; exact hcnt_le)
  have hhold_ok : reasm.Reassembly.hold mem r idx = ok { r with slots := t, holding := idx, earliest := e } := by
    unfold reasm.Reassembly.hold
    simp only [hnotlt, ↓reduceIte, bind_ok]
    refine step_bind hmutS ?_
    exact step_bind himut hrec
  have hidx_old : Slice.index_usize ss idx = ok sl0 := by
    obtain ⟨x, hx, hxv⟩ := ok_of_spec (Slice.index_usize_spec ss idx (by simpa [Slice.length] using hvl))
    rw [hx, hxv, hsl0]
  have hidx_new : Slice.index_usize ss' idx = ok { sl0 with phase := .Held } := by
    obtain ⟨x, hx, hxv⟩ := ok_of_spec (Slice.index_usize_spec ss' idx (by simpa [Slice.length] using hvl'))
    rw [hx, hxv, hss'_at]
  have hunit' : reasm.Reassembly.unit mem { r with slots := t, holding := idx, earliest := e } idx = ok unit := by
    rw [← hunit]
    unfold reasm.Reassembly.unit reasm.Reassembly.base
    simp only [ht_ref, hss, bind_ok, hidx_new, hidx_old]
  refine ⟨{ r with slots := t, holding := idx, earliest := e }, ss', hvl',
    hhold_ok, rfl, rfl, ht_ref, ?_, ?_, hunit'⟩
  · rw [hss'_at, hsl0]
  · rw [hss'_at, hsl0]

/-- Local `slot` / `unit_mut` / write-back `unit` spec for a single slot `idx` with known `total`,
requiring only `SliceLawful` on `memory` and local arena bounds (no full `ReasmWf`). -/
theorem reasm_unit_mut_local {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe)
    (r : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe) (idx : Usize)
    (ss : Slice reasm.Slot) (bs : Slice U8)
    (hRe : Machines.Storage.SliceLawful mem.coreconvertAsRefSelf_ReassemblySliceU8Inst
      mem.coreconvertAsMutSelf_ReassemblySliceU8Inst)
    (hdm_le : r.data_max.val ≤ 65472)
    (hdm_mod : r.data_max.val % 8 = 0)
    (hidx : idx.val < r.count.val)
    (hss : mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r.slots = ok ss)
    (hbs : mem.coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref r.memory = ok bs)
    (hcnt_le : r.count.val ≤ ss.length)
    (hblen : r.count.val * (128 + r.data_max.val + r.data_max.val / 8) ≤ bs.length)
    (hvl : idx.val < ss.val.length)
    (hhd_le : (ss.val[idx.val]'hvl).head.val ≤ 128)
    (htot_ne : (ss.val[idx.val]'hvl).total ≠ reasm.UNKNOWN)
    (htot_le : (ss.val[idx.val]'hvl).total.val ≤ r.data_max.val) :
    ∃ (u : Slice U8) (back : Slice U8 → reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe),
      let sl := ss.val[idx.val]'hvl
      reasm.Reassembly.slot mem r idx = ok sl ∧
      reasm.Reassembly.unit_mut mem r idx = ok (u, back) ∧
      u.val = slotUnitBytes bs r.data_max.val idx.val sl.head.val sl.total.val ∧
      u.length = sl.head.val + sl.total.val ∧
      ∀ (u' : Slice U8), u'.length = u.length →
        let r' := back u'
        r'.slots = r.slots ∧ r'.count = r.count ∧ r'.data_max = r.data_max ∧
        r'.holding = r.holding ∧
        reasm.Reassembly.unit mem r' idx = ok u' := by
  let sl := ss.val[idx.val]'hvl
  have hhd_sl : sl.head.val ≤ 128 := hhd_le
  have htot_sl : sl.total ≠ reasm.UNKNOWN := htot_ne
  have htot_le_sl : sl.total.val ≤ r.data_max.val := htot_le
  have hidx_sl : idx.val < ss.length := by simpa [Slice.length] using hvl
  obtain ⟨sl0, hsl, hslv⟩ := ok_of_spec (Slice.index_usize_spec ss idx hidx_sl)
  have hsl_eq : sl0 = sl := hslv
  subst hsl_eq
  have hslot_ok : reasm.Reassembly.slot mem r idx = ok sl := by
    unfold reasm.Reassembly.slot; rw [hss, bind_ok, hsl]
  have hceil_dm : ceilDiv8 r.data_max.val = r.data_max.val / 8 := by unfold ceilDiv8; omega
  have hsb_eq : slotBytesNat r.data_max.val = 128 + r.data_max.val + r.data_max.val / 8 := by
    unfold slotBytesNat; rw [hceil_dm]
  have hsb_bound : (idx.val + 1) * slotBytesNat r.data_max.val ≤ bs.length := by
    rw [hsb_eq]; exact Nat.le_trans (Nat.mul_le_mul_right _ hidx) hblen
  have hbs_max : bs.length ≤ Usize.max := bs.property
  have hmul_eq : (idx.val + 1) * slotBytesNat r.data_max.val =
      slotBase r.data_max.val idx.val + 128 + r.data_max.val + r.data_max.val / 8 := by
    unfold slotBase; rw [Nat.add_mul, Nat.one_mul, hsb_eq]; omega
  obtain ⟨bi, hbi, hbiv⟩ := base_spec mem r idx hdm_le (by unfold slotBase at hmul_eq; omega)
  obtain ⟨bm0, backB, hbm0, hmutB, hrefB⟩ := hRe r.memory
  rw [hbs, Result.ok.injEq] at hbm0; subst hbm0
  have head_v : reasm.HEAD.val = 128 := by simp [reasm.HEAD]
  obtain ⟨i, hi, hiv⟩ := ok_of_spec (Usize.add_spec (x := bi) (y := reasm.HEAD) (by rw [hbiv, head_v]; omega))
  obtain ⟨i1, hi1, hi1v, _⟩ := ok_of_spec (Usize.sub_spec (x := i) (y := sl.head) (by rw [hiv, hbiv, head_v]; omega))
  obtain ⟨i2, hi2, hi2v⟩ := ok_of_spec (Usize.add_spec (x := i) (y := sl.total) (by rw [hiv, hbiv, head_v]; omega))
  have hlenU_ok : (if sl.total = reasm.UNKNOWN then ok sl.reach else ok sl.total) = ok sl.total := by
    simp only [htot_sl, ↓reduceIte]
  obtain ⟨⟨u, idxBackB⟩, hidxB0, huv, hul, hidxBackB⟩ := ok_of_spec
    (core.slice.index.SliceIndexRangeUsizeSlice.index_mut.step_spec
      { start := i1, «end» := i2 } bs (by scalar_tac) (by rw [hi2v, hiv, hbiv, head_v]; omega))
  have hidxB : core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeUsizeSlice U8)
      bs { start := i1, «end» := i2 } = ok (u, idxBackB) := by
    rw [Slice.index_mut_SliceIndexRangeUsizeSliceInst]; exact hidxB0
  have hi1v' : i1.val = slotBase r.data_max.val idx.val + 128 - sl.head.val := by
    rw [hi1v, hiv, hbiv, head_v]
  have hi2v' : i2.val = slotBase r.data_max.val idx.val + 128 + sl.total.val := by
    rw [hi2v, hiv, hbiv, head_v]
  have hul' : u.length = sl.head.val + sl.total.val := by rw [hul, hi2v', hi1v']; omega
  let back : Slice U8 → reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe :=
    fun s3 => { r with memory := backB (idxBackB s3) }
  refine ⟨u, back, hslot_ok, ?_, ?_, hul', ?_⟩
  · unfold reasm.Reassembly.unit_mut
    rw [hss, bind_ok, hsl, bind_ok, hbi, bind_ok, hlenU_ok, bind_ok, hmutB, bind_ok]
    show (Std.bind (bi + reasm.HEAD) _) = _
    rw [hi, bind_ok, hi1, bind_ok, hi2, bind_ok, hidxB, bind_ok]
    rfl
  · unfold slotUnitBytes; rw [huv, hi1v', hi2v']
  · intro u' hu'len
    let bs' := idxBackB u'
    have hbs'_eq : bs' = bs.setSlice! i1.val u'.val := hidxBackB u'
    have hbs'_len : bs'.length = bs.length := by
      simp only [Slice.length, hbs'_eq, Slice.setSlice!_val, List.length_setSlice!]
    have hbs'_ref : mem.coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref (backB bs') = ok bs' :=
      hrefB bs' hbs'_len
    obtain ⟨uRes, hidxR0, huRes_val, _⟩ := ok_of_spec
      (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec
        { start := i1, «end» := i2 } bs' (by scalar_tac) (by rw [hbs'_len, hi2v, hiv, hbiv, head_v]; omega))
    have hidxR : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8)
        bs' { start := i1, «end» := i2 } = ok uRes := by
      rw [Slice.index_SliceIndexRangeUsizeSliceInst]; exact hidxR0
    have hunit_eq : reasm.Reassembly.unit mem (back u') idx = ok u' := by
      have hbi' : reasm.Reassembly.base mem (back u') idx = ok bi := hbi
      have hrun_u : reasm.Reassembly.unit mem (back u') idx = ok uRes := by
        unfold reasm.Reassembly.unit
        dsimp only [back]
        rw [hss, bind_ok, hsl, bind_ok, hbi', bind_ok]
        show (Std.bind (bi + reasm.HEAD) _) = _
        rw [hi, bind_ok, hi1, bind_ok, hlenU_ok, bind_ok, hbs'_ref, bind_ok]
        simp only [bind_ok, hi2, hidxR]
      rw [hrun_u]; congr 1; apply Aeneas.Std.Slice.ext
      rw [huRes_val]
      have hbs'_vlen : bs'.val.length = bs.length := hbs'_len
      apply List.ext_getElem
      · dsimp only; rw [List.slice_length]; show min (bs'.val.length - _) (_ - _) = u'.length
        rw [hu'len, hul', hi2v', hi1v']; omega
      · intro k hk1 hk2
        dsimp only at hk1 ⊢
        have h1_le : i2.val ≤ bs'.val.length := by rw [hbs'_vlen, hi2v']; omega
        have hk_len : i1.val + k < i2.val := by
          have : k < u'.length := hk2
          rw [hu'len, hul'] at this; rw [hi2v', hi1v']; omega
        have hget := List.getElem?_slice i1.val i2.val k bs'.val ⟨h1_le, hk_len⟩
        rw [hbs'_eq, Slice.setSlice!_val] at hget
        have hmid : i1.val ≤ i1.val + k ∧ i1.val + k - i1.val < u'.val.length ∧ i1.val + k < bs.val.length := by
          show i1.val ≤ i1.val + k ∧ i1.val + k - i1.val < u'.length ∧ i1.val + k < bs.length
          rw [hi1v', hu'len, hul'] at *; omega
        rw [List.setSlice!_getElem?_middle bs.val u'.val i1.val _ hmid,
            Nat.add_sub_cancel_left, List.getElem?_eq_getElem hk2] at hget
        rw [← Slice.setSlice!_val, ← hbs'_eq] at hget
        rw [List.getElem?_eq_getElem hk1] at hget
        exact Option.some.inj hget
    exact ⟨rfl, rfl, rfl, rfl, hunit_eq⟩

private theorem ipv4_reassembled_header_eq (hdr body : Bytes) (code : Nat)
    (first d : Ipv4Datagram)
    (h20 : 20 ≤ hdr.length) (h60 : hdr.length ≤ 60)
    (hmax : hdr.length + body.length ≤ 65535)
    (hcode : code < 4)
    (hihl : v4Ihl hdr * 4 = hdr.length)
    (hfirst_m : ipv4Meaning (hdr ++ first.payload) = some first)
    (hfull_m : ipv4Meaning (reassembledEcn4 hdr body.length code ++ body) = some d) :
    d.header.tos.toNat % 4 = code ∧
    d.header.tos.toNat / 4 = first.header.tos.toNat / 4 ∧
    d.header = { first.header with
      mf := false, fragmentOffset := 0, tos := d.header.tos,
      totalLength := BitVec.ofNat 16 (first.header.ihl.toNat * 4 + body.length),
      checksum := d.header.checksum } ∧
    d.payload = body := by
  let raw := (((hdr.set 2 (UInt8.ofNat ((hdr.length + body.length) / 256))).set 3
      (UInt8.ofNat (hdr.length + body.length))).set 6 (UInt8.ofNat (byteAt hdr 6 / 64 * 64))).set 7 0
  let raw1 := raw.set 1 (UInt8.ofNat (byteAt hdr 1 / 4 * 4 + code))
  have hre_eq : reassembledEcn4 hdr body.length code = withChecksum raw1 10 := by
    unfold reassembledEcn4 reassembled4
    change withChecksum ((withChecksum raw 10).set 1 (UInt8.ofNat (byteAt hdr 1 / 4 * 4 + code))) 10 = _
    exact withChecksum_set1 raw _ (by simp [raw]; omega)
  have hraw1_len : raw1.length = hdr.length := by simp [raw1, raw]
  have hwc_len : (withChecksum raw1 10).length = hdr.length := by
    unfold withChecksum overwrite
    have hnl : (natBytes 2 (Wire.internetChecksum (toWire (overwrite raw1 10 [0, 0])))).length = 2 := rfl
    simp [hraw1_len, hnl]; omega
  have hre_len : (reassembledEcn4 hdr body.length code).length = hdr.length := by rw [hre_eq, hwc_len]
  have hov_get : ∀ (l x : Bytes) (off i : Nat), off + x.length ≤ l.length →
      (i < off ∨ off + x.length ≤ i) → (overwrite l off x)[i]? = l[i]? := by
    intro l x off i hfit hor
    unfold overwrite
    rcases hor with hlt | hge
    · rw [List.getElem?_append_left (by simp; omega),
          List.getElem?_append_left (by simp; omega),
          List.getElem?_take_of_lt hlt]
    · have hplen : (l.take off ++ x).length = off + x.length := by simp; omega
      rw [List.getElem?_append_right (by omega), hplen, List.getElem?_drop,
          Nat.add_sub_cancel' hge]
  have hwc_get : ∀ i, i < hdr.length → i ≠ 10 → i ≠ 11 →
      byteAt (withChecksum raw1 10) i = byteAt raw1 i := by
    intro i hi h10 h11
    have hor : i < 10 ∨ 10 + 2 ≤ i := by omega
    have hnl : (natBytes 2 (Wire.internetChecksum (toWire (overwrite raw1 10 [0, 0])))).length = 2 := rfl
    have hov0_len : (overwrite raw1 10 [0, 0]).length = hdr.length := by
      unfold overwrite; simp [hraw1_len]; omega
    unfold withChecksum byteAt
    dsimp only
    rw [hov_get _ _ 10 i (by rw [hnl, hov0_len]; omega) (by rw [hnl]; exact hor),
        hov_get _ _ 10 i (by simp [hraw1_len]; omega) (by simpa using hor)]
  have hba_lt256 : ∀ (l : Bytes) (i : Nat), byteAt l i < 256 := by
    intro l i; unfold byteAt
    cases h : l[i]? with
    | none => simp
    | some b => simp; exact UInt8.toNat_lt b
  have hba_re : ∀ i, i < hdr.length →
      i ≠ 1 → i ≠ 2 → i ≠ 3 → i ≠ 6 → i ≠ 7 → i ≠ 10 → i ≠ 11 →
      byteAt (reassembledEcn4 hdr body.length code ++ body) i = byteAt (hdr ++ first.payload) i := by
    intro i hi h1 h2 h3 h6 h7 h10 h11
    unfold byteAt
    rw [List.getElem?_append_left (by rw [hre_len]; exact hi),
        List.getElem?_append_left hi]
    change byteAt (reassembledEcn4 hdr body.length code) i = byteAt hdr i
    rw [hre_eq, hwc_get i hi h10 h11]
    unfold byteAt raw1 raw
    rw [List.getElem?_set_ne h1.symm, List.getElem?_set_ne h7.symm, List.getElem?_set_ne h6.symm,
        List.getElem?_set_ne h3.symm, List.getElem?_set_ne h2.symm]
  have hba_re1 : byteAt (reassembledEcn4 hdr body.length code ++ body) 1 =
      byteAt hdr 1 / 4 * 4 + code := by
    unfold byteAt
    rw [List.getElem?_append_left (by rw [hre_len]; omega)]
    change byteAt (reassembledEcn4 hdr body.length code) 1 = _
    rw [hre_eq, hwc_get 1 (by omega) (by decide) (by decide)]
    unfold byteAt raw1
    rw [List.getElem?_set_self (by simp [raw]; omega)]
    have hlt256 := hba_lt256 hdr 1
    simp only [Option.map_some, Option.getD_some, UInt8.toNat_ofNat']
    exact Nat.mod_eq_of_lt (by omega)
  have hba_re2 : byteAt (reassembledEcn4 hdr body.length code ++ body) 2 =
      (hdr.length + body.length) / 256 := by
    unfold byteAt
    rw [List.getElem?_append_left (by rw [hre_len]; omega)]
    change byteAt (reassembledEcn4 hdr body.length code) 2 = _
    rw [hre_eq, hwc_get 2 (by omega) (by decide) (by decide)]
    unfold byteAt raw1 raw
    rw [List.getElem?_set_ne (by decide), List.getElem?_set_ne (by decide), List.getElem?_set_ne (by decide),
        List.getElem?_set_ne (by decide), List.getElem?_set_self (by omega)]
    simp only [Option.map_some, Option.getD_some, UInt8.toNat_ofNat']
    exact Nat.mod_eq_of_lt (by omega)
  have hba_re3 : byteAt (reassembledEcn4 hdr body.length code ++ body) 3 =
      (hdr.length + body.length) % 256 := by
    unfold byteAt
    rw [List.getElem?_append_left (by rw [hre_len]; omega)]
    change byteAt (reassembledEcn4 hdr body.length code) 3 = _
    rw [hre_eq, hwc_get 3 (by omega) (by decide) (by decide)]
    unfold byteAt raw1 raw
    rw [List.getElem?_set_ne (by decide), List.getElem?_set_ne (by decide), List.getElem?_set_ne (by decide),
        List.getElem?_set_self (by simp; omega)]
    simp only [Option.map_some, Option.getD_some, UInt8.toNat_ofNat']
  have hba_re6 : byteAt (reassembledEcn4 hdr body.length code ++ body) 6 =
      byteAt hdr 6 / 64 * 64 := by
    unfold byteAt
    rw [List.getElem?_append_left (by rw [hre_len]; omega)]
    change byteAt (reassembledEcn4 hdr body.length code) 6 = _
    rw [hre_eq, hwc_get 6 (by omega) (by decide) (by decide)]
    unfold byteAt raw1 raw
    rw [List.getElem?_set_ne (by decide), List.getElem?_set_ne (by decide),
        List.getElem?_set_self (by simp; omega)]
    have hlt256 := hba_lt256 hdr 6
    simp only [Option.map_some, Option.getD_some, UInt8.toNat_ofNat']
    exact Nat.mod_eq_of_lt (by omega)
  have hba_re7 : byteAt (reassembledEcn4 hdr body.length code ++ body) 7 = 0 := by
    unfold byteAt
    rw [List.getElem?_append_left (by rw [hre_len]; omega)]
    change byteAt (reassembledEcn4 hdr body.length code) 7 = _
    rw [hre_eq, hwc_get 7 (by omega) (by decide) (by decide)]
    unfold byteAt raw1 raw
    rw [List.getElem?_set_ne (by decide), List.getElem?_set_self (by simp; omega)]
    rfl
  have hba_first : ∀ i, i < hdr.length → byteAt (hdr ++ first.payload) i = byteAt hdr i := by
    intro i hi; unfold byteAt; rw [List.getElem?_append_left hi]
  have hslice_opts : slice (reassembledEcn4 hdr body.length code ++ body) 20 (hdr.length - 20) =
      slice (hdr ++ first.payload) 20 (hdr.length - 20) := by
    apply List.ext_getElem
    · simp only [slice, List.length_take, List.length_drop, List.length_append, hre_len]; omega
    · intro i hi1 hi2
      have hi_lt : i < hdr.length - 20 := by
        simp only [slice, List.length_take, List.length_drop, List.length_append, hre_len] at hi1; omega
      have hba := hba_re (20 + i) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      simp only [slice, List.getElem_take, List.getElem_drop]
      unfold byteAt at hba
      rw [List.getElem?_eq_getElem (by simp [hre_len]; omega),
          List.getElem?_eq_getElem (by simp; omega)] at hba
      simp only [Option.map_some, Option.getD_some] at hba
      exact UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq hba)
  set full := reassembledEcn4 hdr body.length code ++ body
  have hihl_full : v4Ihl full = v4Ihl hdr := by
    unfold v4Ihl; rw [hba_re 0 (by omega) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      hba_first 0 (by omega)]
  have hihl_first : v4Ihl (hdr ++ first.payload) = v4Ihl hdr := by
    unfold v4Ihl; rw [hba_first 0 (by omega)]
  have htl_full : v4TotalLength full = hdr.length + body.length := by
    unfold v4TotalLength be16 beNat
    rw [show List.range 2 = [0, 1] from rfl]
    simp only [List.foldl_cons, List.foldl_nil, Nat.zero_mul, Nat.zero_add, Nat.add_zero]
    rw [hba_re2, hba_re3]; omega
  unfold ipv4Meaning at hfirst_m hfull_m
  dsimp only at hfirst_m hfull_m
  split at hfirst_m; swap; · cases hfirst_m
  split at hfull_m; swap; · cases hfull_m
  rename_i hc_f hc_d
  have hhl_f : v4HeaderLen (hdr ++ first.payload) = hdr.length := by
    unfold v4HeaderLen; rw [hihl_first]; exact hihl
  have hhl_d : v4HeaderLen full = hdr.length := by
    unfold v4HeaderLen; rw [hihl_full]; exact hihl
  rw [hhl_f] at hfirst_m
  rw [hhl_d, hslice_opts] at hfull_m
  cases hopt : interpretAll (frameIpv4Options 20 (slice (hdr ++ first.payload) 20 (hdr.length - 20))).items false true with
  | error _ => rw [hopt] at hfirst_m; cases hfirst_m
  | ok opts =>
    rw [hopt] at hfirst_m hfull_m
    simp only [Option.some.injEq] at hfirst_m hfull_m
    have hfirst_hdr : first.header =
        { ihl := BitVec.ofNat 4 (v4Ihl (hdr ++ first.payload)), tos := BitVec.ofNat 8 (v4Tos (hdr ++ first.payload)),
          totalLength := BitVec.ofNat 16 (v4TotalLength (hdr ++ first.payload)),
          identification := BitVec.ofNat 16 (v4Identification (hdr ++ first.payload)),
          reservedFlag := v4ReservedFlag (hdr ++ first.payload), df := v4DF (hdr ++ first.payload),
          mf := v4MF (hdr ++ first.payload), fragmentOffset := BitVec.ofNat 13 (v4FragmentOffset (hdr ++ first.payload)),
          ttl := BitVec.ofNat 8 (v4Ttl (hdr ++ first.payload)), protocol := BitVec.ofNat 8 (v4Protocol (hdr ++ first.payload)),
          checksum := BitVec.ofNat 16 (v4Checksum (hdr ++ first.payload)),
          src := BitVec.ofNat 32 (v4Src (hdr ++ first.payload)), dst := BitVec.ofNat 32 (v4Dst (hdr ++ first.payload)),
          options := opts.map Prod.snd } := (congrArg Ipv4Datagram.header hfirst_m).symm
    subst hfull_m
    have hihl_nat : (BitVec.ofNat 4 (v4Ihl (hdr ++ first.payload))).toNat * 4 = hdr.length := by
      rw [BitVec.toNat_ofNat, hihl_first, Nat.mod_eq_of_lt (by unfold v4Ihl; omega)]; exact hihl
    have htos_d : (BitVec.ofNat 8 (v4Tos full)).toNat = byteAt hdr 1 / 4 * 4 + code := by
      unfold v4Tos; rw [hba_re1, BitVec.toNat_ofNat]
      have hlt256 := hba_lt256 hdr 1
      exact Nat.mod_eq_of_lt (by omega)
    have htos_f : (BitVec.ofNat 8 (v4Tos (hdr ++ first.payload))).toNat = byteAt hdr 1 := by
      unfold v4Tos; rw [hba_first 1 (by omega), BitVec.toNat_ofNat]
      exact Nat.mod_eq_of_lt (hba_lt256 hdr 1)
    have h_id : v4Identification full = v4Identification (hdr ++ first.payload) := by
      unfold v4Identification be16 beNat
      rw [show List.range 2 = [0, 1] from rfl]
      simp only [List.foldl_cons, List.foldl_nil, Nat.zero_mul, Nat.zero_add, Nat.add_zero]
      rw [hba_re 4 (by omega) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
          hba_re 5 (by omega) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    have h_res : v4ReservedFlag full = v4ReservedFlag (hdr ++ first.payload) := by
      unfold v4ReservedFlag; rw [hba_re6, hba_first 6 (by omega)]
      have : (byteAt hdr 6 / 64 * 64) / 128 % 2 = byteAt hdr 6 / 128 % 2 := by omega
      rw [this]
    have h_df : v4DF full = v4DF (hdr ++ first.payload) := by
      unfold v4DF; rw [hba_re6, hba_first 6 (by omega)]
      have : (byteAt hdr 6 / 64 * 64) / 64 = byteAt hdr 6 / 64 := by omega
      rw [this]
    have h_mf : v4MF full = false := by
      unfold v4MF; rw [hba_re6]; simp; omega
    have h_fo : BitVec.ofNat 13 (v4FragmentOffset full) = 0 := by
      unfold v4FragmentOffset be16 beNat
      rw [show List.range 2 = [0, 1] from rfl]
      simp only [List.foldl_cons, List.foldl_nil, Nat.zero_mul, Nat.zero_add, Nat.add_zero]
      rw [hba_re6, hba_re7]
      have : (byteAt hdr 6 / 64 * 64 * 256 + 0) % 8192 = 0 := by omega
      rw [this]; rfl
    have h_ttl : v4Ttl full = v4Ttl (hdr ++ first.payload) := by
      unfold v4Ttl
      rw [hba_re 8 (by omega) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    have h_pr : v4Protocol full = v4Protocol (hdr ++ first.payload) := by
      unfold v4Protocol
      rw [hba_re 9 (by omega) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    have h_src : v4Src full = v4Src (hdr ++ first.payload) := by
      unfold v4Src be32 beNat
      rw [show List.range 4 = [0, 1, 2, 3] from rfl]
      simp only [List.foldl_cons, List.foldl_nil, Nat.zero_mul, Nat.zero_add, Nat.add_zero]
      rw [hba_re 12 (by omega) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
          hba_re 13 (by omega) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
          hba_re 14 (by omega) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
          hba_re 15 (by omega) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    have h_dst : v4Dst full = v4Dst (hdr ++ first.payload) := by
      unfold v4Dst be32 beNat
      rw [show List.range 4 = [0, 1, 2, 3] from rfl]
      simp only [List.foldl_cons, List.foldl_nil, Nat.zero_mul, Nat.zero_add, Nat.add_zero]
      rw [hba_re 16 (by omega) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
          hba_re 17 (by omega) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
          hba_re 18 (by omega) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
          hba_re 19 (by omega) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    rw [hfirst_hdr]; dsimp only
    refine ⟨by rw [htos_d]; omega, by rw [htos_d, htos_f]; omega, ?_, ?_⟩
    · rw [hihl_full, ← hihl_first, htl_full, hihl_nat, h_id, h_res, h_df, h_mf, h_fo, h_ttl, h_pr, h_src, h_dst]
    · show slice full hdr.length (v4TotalLength full - hdr.length) = body
      rw [htl_full, Nat.add_sub_cancel_left]
      unfold slice full
      rw [← hre_len, List.drop_left, List.take_length]

/-- Internal RFC 791 / RFC 3168 IPv4 reassembly delivery theorem (wrapped by
`IpLayerTop.reasm4_delivers_rfc` with zero `layers/ip/verification` terms in the statement). -/
theorem reasm4_delivers_internal {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe) (now : U64) (atIdx : Usize)
    (s4 : Slice Cidr4) (ss : Slice reasm.Slot) (bs : Slice U8)
    (fs : List Ipv4Datagram) (first last : Ipv4Datagram) (hdr : Bytes)
    (hcfg : s.host.config = c) (hok : ConfigOk c e4 e6 g4 g6)
    (hs4 : mem.coreconvertAsRefSelf_Addresses4SliceCidr4Inst.as_ref s.host.v4 = ok s4)
    (hs4le : s.host.v4_len.val ≤ s4.length) (hs4eq : s4.val.take s.host.v4_len.val = e4)
    (hg4le : s.host.groups4_len.val ≤ 8) (hg4eq : s.host.groups4.val.take s.host.groups4_len.val = g4)
    (hSl : Machines.Storage.SliceLawful mem.coreconvertAsRefSelf_SlotsSliceSlotInst
      mem.coreconvertAsMutSelf_SlotsSliceSlotInst)
    (hRe : Machines.Storage.SliceLawful mem.coreconvertAsRefSelf_ReassemblySliceU8Inst
      mem.coreconvertAsMutSelf_ReassemblySliceU8Inst)
    (hdm_le : s.reasm.data_max.val ≤ 65472)
    (hdm_mod : s.reasm.data_max.val % 8 = 0)
    (hhold_none : s.reasm.holding = s.reasm.count)
    (hat : atIdx.val < s.reasm.count.val)
    (hss : mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref s.reasm.slots = ok ss)
    (hbs : mem.coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref s.reasm.memory = ok bs)
    (hcnt_le : s.reasm.count.val ≤ ss.length)
    (hblen : s.reasm.count.val * (128 + s.reasm.data_max.val + s.reasm.data_max.val / 8) ≤ bs.length)
    (hvl : atIdx.val < ss.val.length)
    (hgath : (ss.val[atIdx.val]'hvl).phase = .Gathering)
    (hv4 : (ss.val[atIdx.val]'hvl).key.version = .V4)
    (htot_ne : (ss.val[atIdx.val]'hvl).total ≠ reasm.UNKNOWN)
    (htot_le : (ss.val[atIdx.val]'hvl).total.val ≤ s.reasm.data_max.val)
    (h20 : 20 ≤ (ss.val[atIdx.val]'hvl).head.val)
    (h60 : (ss.val[atIdx.val]'hvl).head.val ≤ 60)
    (hfit_mtu : (ss.val[atIdx.val]'hvl).head.val + (ss.val[atIdx.val]'hvl).total.val ≤ c.mtu.val)
    (hhdr_eq : wire (slotHeadBytes bs s.reasm.data_max.val atIdx.val (ss.val[atIdx.val]'hvl).head.val) = hdr)
    (hihl : v4Ihl hdr * 4 = hdr.length)
    (hecn_fold : (ss.val[atIdx.val]'hvl).ecn.val =
      (fs.map (fun f => f.header.tos.toNat % 4)).foldl (fun acc x => acc ||| 2 ^ x) 0)
    (hecn_nomix : ¬ (0 ∈ fs.map (fun f => f.header.tos.toNat % 4) ∧
      3 ∈ fs.map (fun f => f.header.tos.toNat % 4)))
    (hfs_valid : ∀ f ∈ fs, ¬ Ipv4Whole f ∧ ∃ b, ¬ Ipv4MustReject b ∧ ipv4Meaning b = some f)
    (hfs_same : ∀ a ∈ fs, ∀ b ∈ fs, SameIpv4Datagram a b)
    (hfirst_in : first ∈ fs) (hfirst0 : fragStart first = 0)
    (hfirst_m : ipv4Meaning (hdr ++ first.payload) = some first)
    (hlast_in : last ∈ fs) (hlast_mf : last.header.mf = false)
    (hlast_end : fragEnd last = (ss.val[atIdx.val]'hvl).total.val)
    (hbody_cov : ∀ k < (ss.val[atIdx.val]'hvl).total.val, ∃ f ∈ fs,
      fragStart f ≤ k ∧ k < fragEnd f ∧
      (wire (slotDataBytes bs s.reasm.data_max.val atIdx.val (ss.val[atIdx.val]'hvl).total.val))[k]? =
        f.payload[k - fragStart f]?)
    (hdeliver : ∀ code < 4,
      let full := reassembledEcn4 hdr (ss.val[atIdx.val]'hvl).total.val code ++
        wire (slotDataBytes bs s.reasm.data_max.val atIdx.val (ss.val[atIdx.val]'hvl).total.val)
      Accepted4 (hostOf c e4 e6 g4 g6) full (castOf (ss.val[atIdx.val]'hvl).cast) ∧
      v4Protocol full ≠ 1 ∧
      (hostOf c e4 e6 g4 g6).upper4 (v4Protocol full) = true) :
    ∃ s' pr dg d,
      v4.reassembled mem s now atIdx = ok (.Held, s') ∧
      Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.held mem s' =
        ok (some (.Upward (.Transport pr dg))) ∧
      ipv4Meaning (wire dg.packet.val) = some d ∧
      Ipv4Reassembly fs d := by
  let sl := ss.val[atIdx.val]'hvl
  have h20_sl : 20 ≤ sl.head.val := h20
  have h60_sl : sl.head.val ≤ 60 := h60
  have hmtu_sl : sl.head.val + sl.total.val ≤ c.mtu.val := hfit_mtu
  have htot_le_sl : sl.total.val ≤ s.reasm.data_max.val := htot_le
  obtain ⟨unit, backU, hslot, humut, hu_val, hu_len, hbackU⟩ :=
    reasm_unit_mut_local mem s.reasm atIdx ss bs hRe hdm_le hdm_mod hat hss hbs hcnt_le hblen hvl
      (by omega) htot_ne htot_le
  have hceil : ceilDiv8 s.reasm.data_max.val = s.reasm.data_max.val / 8 := by unfold ceilDiv8; omega
  have hsb : (atIdx.val + 1) * slotBytesNat s.reasm.data_max.val ≤ bs.length := by
    unfold slotBytesNat; rw [hceil]; exact Nat.le_trans (Nat.mul_le_mul_right _ hat) hblen
  have hlen_bs : slotBase s.reasm.data_max.val atIdx.val + 128 + sl.total.val ≤ bs.val.length := by
    unfold slotBase slotBytesNat at hsb ⊢; rw [Nat.add_mul, Nat.one_mul, hceil] at hsb; rw [hceil]
    simpa [Slice.length] using (show _ ≤ bs.length by omega)
  let body := wire (slotDataBytes bs s.reasm.data_max.val atIdx.val sl.total.val)
  have hunit_app : wire unit.val = hdr ++ body := by
    rw [hu_val, slotUnitBytes_eq_append bs s.reasm.data_max.val atIdx.val sl.head.val sl.total.val (by omega) hlen_bs,
      wire_append, hhdr_eq]
  have hhdr_len : hdr.length = sl.head.val := by
    have h1 : wire (slotHeadBytes bs s.reasm.data_max.val atIdx.val sl.head.val) = hdr := hhdr_eq
    have := congrArg List.length h1; rw [wire_length] at this
    unfold slotHeadBytes at this; rw [List.slice_length] at this
    unfold slotBase slotBytesNat at hsb this; rw [Nat.add_mul, Nat.one_mul, hceil] at hsb; rw [hceil] at this
    simp only [Slice.length] at hsb; omega
  have hbody_len : body.length = sl.total.val := by
    unfold body slotDataBytes; rw [wire_length, List.slice_length]; omega
  have hng_mtu : ¬ (Slice.len unit > s.host.config.mtu) := by
    intro hgt; have : s.host.config.mtu.val < unit.length := hgt
    rw [hcfg] at this; omega
  obtain ⟨b1, hb1, hb1v⟩ := slice_idx_ok unit 1#usize 1 rfl (by omega)
  have hba1_eq : byteAt hdr 1 = b1.val := by
    have h1 : byteAt (wire unit.val) 1 = b1.val := by
      rw [hb1v]; unfold byteAt wire
      simp [List.getElem?_eq_getElem (show 1 < unit.val.length by show 1 < unit.length; omega)]
    rw [← h1, hunit_app]; unfold byteAt; rw [List.getElem?_append_left (by omega)]
  have hfirst_tos : first.header.tos.toNat = byteAt hdr 1 := by
    have hm := hfirst_m; unfold ipv4Meaning at hm; dsimp only at hm
    split at hm; swap; · cases hm
    cases hopt : interpretAll _ false true with
    | error _ => rw [hopt] at hm; cases hm
    | ok _ =>
      rw [hopt] at hm; simp only [Option.some.injEq] at hm
      have hteq : first.header.tos = BitVec.ofNat 8 (v4Tos (hdr ++ first.payload)) :=
        (congrArg (fun d => d.header.tos) hm).symm
      rw [hteq]; unfold v4Tos byteAt; rw [List.getElem?_append_left (by omega), BitVec.toNat_ofNat]
      have hlt256 : (hdr[1]?.map UInt8.toNat).getD 0 < 256 := by
        cases h : hdr[1]? with
        | none => simp
        | some b => simp; exact UInt8.toNat_lt b
      exact Nat.mod_eq_of_lt hlt256
  have hfirst_in_ecn : b1.val % 4 ∈ fs.map (fun f => f.header.tos.toNat % 4) := by
    rw [← hba1_eq, ← hfirst_tos]
    exact List.mem_map.mpr ⟨first, hfirst_in, rfl⟩
  obtain ⟨ecn, hecn_op, hecn_rfc⟩ := ecn_rfc (fs.map (fun f => f.header.tos.toNat % 4))
    sl.ecn b1 hecn_fold hfirst_in_ecn hecn_nomix
  have hmax65 : unit.length ≤ 65535 := by have := hok.2.1; omega
  obtain ⟨unit1, hrej, hlen1, hfull_eq, hwhole1, htl1⟩ :=
    ipv4_rejoin_eq_reassembledEcn4 unit sl.head ecn hdr body hunit_app hhdr_len h20 h60
      hmax65 hecn_rfc.1
  rw [hbody_len] at hfull_eq
  let r_mut := backU unit1
  obtain ⟨hslots_m, hcnt_m, _, hhold_m, hunit_m⟩ := hbackU unit1 hlen1
  obtain ⟨ou, hheld_op, hheld_post⟩ :=
    v4_held_spec mem c e4 e6 g4 g6 s.host hcfg hok hok.2.2.2.2.1 s4 hs4 hs4le hs4eq
      hg4le hg4eq sl.cast unit1 hwhole1
  obtain ⟨hacc1, hpr1_ne1, hup4⟩ := hdeliver ecn.val hecn_rfc.1
  rw [← hfull_eq] at hacc1 hpr1_ne1 hup4
  cases ou with
  | none =>
    exfalso; rcases hheld_post with hna | ⟨hp1, _⟩
    · exact hna hacc1
    · exact hpr1_ne1 hp1
  | some u =>
    obtain ⟨_, _, _, htr_u, hout_u⟩ := hheld_post
    rcases hout_u with ⟨_, out, _, pr_r, d_r, rfl, hru⟩ | ⟨hp1, _⟩
    · cases u with
      | ProbeDue _ _ => exact False.elim hru
      | Upward up =>
        cases up with
        | Error _ _ => exact False.elim hru
        | Transport pr dg =>
          obtain ⟨hdg_w, _⟩ := htr_u pr dg rfl
          have hdat4_u1 : datagram4 (wire unit1.val) = wire unit1.val := by
            unfold datagram4
            have hwl : (wire unit1.val).length = unit1.length := by simp [Slice.length]
            rw [htl1, ← hwl, List.take_length]
          rw [hdat4_u1] at hdg_w
          obtain ⟨r1, ss1, hvl1', hhold_ok, hcnt1, hholding1, hss1, hk1, hcast1, hunit1⟩ :=
            reasm_hold_unit mem r_mut atIdx unit1 hSl (by rw [hcnt_m]; exact hat)
              (by rw [hhold_m, hcnt_m]; exact hhold_none) ss (by rw [hslots_m]; exact hss)
              (by rw [hcnt_m]; exact hcnt_le) hvl hunit_m
          have hrun : v4.reassembled mem s now atIdx = ok (.Held, { s with reasm := r1 }) := by
            unfold v4.reassembled
            refine step_bind hslot (step_bind humut ?_)
            change (if Slice.len unit > s.host.config.mtu then _ else _) = _
            simp only [hng_mtu, ↓reduceIte]
            refine step_bind hb1 (step_bind hecn_op (step_bind hrej ?_))
            change (if true = true then _ else _) = _
            simp only [↓reduceIte]
            refine step_bind hunit_m (step_bind hheld_op ?_)
            simp only [core.option.Option.is_some, ↓reduceIte]
            exact step_bind hhold_ok rfl
          have hidx1_ok : Slice.index_usize ss1 atIdx = ok (ss1.val[atIdx.val]'hvl1') := by
            obtain ⟨x, hx, hxv⟩ := ok_of_spec (Slice.index_usize_spec ss1 atIdx (by simpa [Slice.length] using hvl1'))
            rw [hx, hxv]
          have hheld_top :
              Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.held
                mem { s with reasm := r1 } = ok (some (.Upward (.Transport pr dg))) := by
            unfold Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.held
            have hnge : ¬ (atIdx >= r1.count) := by rw [hcnt1, hcnt_m]; scalar_tac
            have hv4_1 : (ss1.val[atIdx.val]'hvl1').key.version = .V4 := by rw [hk1]; exact hv4
            have hcast_1 : (ss1.val[atIdx.val]'hvl1').cast = sl.cast := hcast1
            simp only [hholding1, hnge, ↓reduceIte, hss1, bind_ok, hidx1_ok, hunit1, hv4_1, hcast_1, hheld_op]
          obtain ⟨ot, _, htk⟩ := ok_of_spec (taken_spec unit1)
          obtain ⟨d, hdm⟩ : ∃ d, ipv4Meaning (wire unit1.val) = some d := by
            cases ot with
            | none => exact absurd ⟨hacc1.1, hacc1.2.2.2⟩ htk
            | some _ => exact let ⟨_, _, _, ⟨d, hdm, _⟩, _⟩ := htk; ⟨d, hdm⟩
          rw [hfull_eq] at hdm
          obtain ⟨hd_mod, hd_div, hd_hdr, hd_pay⟩ :=
            ipv4_reassembled_header_eq hdr body ecn.val first d (by omega) (by omega)
              (by have := hok.2.1; omega) hecn_rfc.1 hihl hfirst_m (by rw [hbody_len]; exact hdm)
          have hihl_first_nat : first.header.ihl.toNat * 4 = hdr.length := by
            have hm := hfirst_m; unfold ipv4Meaning at hm; dsimp only at hm
            split at hm; swap; · cases hm
            cases hopt : interpretAll _ false true with
            | error _ => rw [hopt] at hm; cases hm
            | ok _ =>
              rw [hopt] at hm; simp only [Option.some.injEq] at hm
              have hieq : first.header.ihl = BitVec.ofNat 4 (v4Ihl (hdr ++ first.payload)) :=
                (congrArg (fun d => d.header.ihl) hm).symm
              rw [hieq, BitVec.toNat_ofNat]
              have h0 : v4Ihl (hdr ++ first.payload) = v4Ihl hdr := by
                unfold v4Ihl byteAt; rw [List.getElem?_append_left (by omega)]
              rw [h0, Nat.mod_eq_of_lt (by unfold v4Ihl; omega)]; exact hihl
          refine ⟨{ s with reasm := r1 }, pr, dg, d, hrun, hheld_top, by rw [hdg_w, hfull_eq]; exact hdm, ?_⟩
          refine ⟨hfs_valid, sl.total.val, first, last, hfs_same, hfirst_in, hfirst0, hlast_in, hlast_mf, hlast_end,
            fun k hk => let ⟨f, hf, h1, h2, _⟩ := hbody_cov k hk; ⟨f, hf, h1, h2⟩,
            by have := hok.2.1; omega, by rw [hd_mod]; exact hecn_rfc, hd_div, by rw [← hbody_len]; exact hd_hdr,
            by rw [hd_pay, hbody_len], fun k hk => by rw [hd_pay]; exact hbody_cov k hk⟩
    · exact absurd hp1 hpr1_ne1

end IpLayerV4
