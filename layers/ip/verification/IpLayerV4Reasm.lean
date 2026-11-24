import IpLayerV4Timeout
import Ipv4Rejoin

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerQueue IpLayerSend IpLayerReassemble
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

/-- When the IPv4 header has reserved flag clear (`byteAt hdr 6 < 128`), `ipv4.rejoin`
produces the EXACT byte sequence `reassembledEcn4 hdr body.length ecn.val ++ body`
and a whole datagram (`Whole4`). -/
theorem ipv4_rejoin_eq_reassembledEcn4 (unit : Slice U8) (hl : Usize) (ecn : U8)
    (hdr body : Bytes)
    (hunit : wire unit.val = hdr ++ body)
    (hhl_len : hdr.length = hl.val)
    (h20 : 20 ≤ hl.val) (h60 : hl.val ≤ 60) (hmax : unit.length ≤ 65535)
    (hevil : byteAt hdr 6 < 128) (hecn : ecn.val < 4) :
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
  have ha6_lt128 : a6.val < 128 := by rw [← hba6]; exact hevil
  have hF0 : F0.val = 0 := by have := u8_lt F0; have := u8_lt F1; split at hF <;> omega
  have hF1 : F1.val = a6.val / 64 * 64 := by
    have := u8_lt F0; have := u8_lt F1; split at hF <;> omega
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
      hu8_eq F1 _ (by rw [hF1, hba6, Nat.mod_eq_of_lt (by omega)])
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
structure V4HeldData {M A4 A6 R4 R6 Sl Re Ms Mb : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb) (q : Whole.State) where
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
  hostInv : IpInv mem c e4 e6 g4 g6 s { q with reasm := q.reasm.filter (fun e => decide (e.1 ≠ k)) }

/-- Unconditional specification of `v4.reassembled` on a completed IPv4 reassembly slot. -/
theorem v4_reassembled_spec {M A4 A6 R4 R6 Sl Re Ms Mb : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb) (q : Whole.State)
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
      ((a = .Held ∧ Nonempty (V4HeldData mem c e4 e6 g4 g6 s' q)) ∨
       (a = .Done ∧ ∃ ev q',
         Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q ev q' ∧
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
        ReasmInv mem (hostOf c e4 e6 g4 g6) r1 qrRest := by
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
    obtain ⟨r1, hfree, hrinv1, _, _, _⟩ :=
      reasm_free_other_spec mem (hostOf c e4 e6 g4 g6) (backU u') qrRest atIdx hwf'.laws
        hwf'.dataMaxBound hwf'.dataMaxAligned hwf'.holdingBound (by rw [hcnt']; exact hat)
        (by rw [hhold']; exact hhold_ne) hpw_rest hslices
    exact ⟨r1, hfree, hrinv1⟩
  have hinv_drop : ∀ (r1 : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb),
      ReasmInv mem (hostOf c e4 e6 g4 g6) r1 qrRest →
      IpInv mem c e4 e6 g4 g6 { s with reasm := r1 } { q with reasm := qrRest } := fun r1 hr1 =>
    { memLaws := hinv.memLaws, cfgEq := hinv.cfgEq, cfgOk := hinv.cfgOk, pmax := hinv.pmax,
      addr4 := hinv.addr4, addr6 := hinv.addr6, groups4 := hinv.groups4, groups6 := hinv.groups6,
      last4 := hinv.last4, last4Redir := hinv.last4Redir, last6 := hinv.last6,
      reasm := hr1,
      reasmV4Ok := fun k0 r0 hm0 hv40 => hinv.reasmV4Ok k0 r0 (List.mem_filter.mp hm0).1 hv40,
      owed := hinv.owed, icmpCountHalf := hinv.icmpCountHalf, icmpSize := hinv.icmpSize,
      owedOk := hinv.owedOk, limit := hinv.limit, limit4 := hinv.limit4, limitNow := hinv.limitNow,
      paths := hinv.paths, sent4Atomic := hinv.sent4Atomic, noIpsec := hinv.noIpsec, defaults := hinv.defaults }
  have hstep_drop : Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q (.dropReasm4 k) { q with reasm := qrRest } :=
    ⟨r, hmem, hk_v4, Or.inl ⟨sl.total.val, z, hfin⟩, rfl⟩
  by_cases hgt_mtu : Slice.len unit > s.host.config.mtu
  · obtain ⟨r1, hfree, hr1⟩ := hfree_after unit rfl
    have hrun : v4.reassembled mem s now atIdx = ok (.Done, { s with reasm := r1 }) := by
      unfold v4.reassembled
      refine step_bind hslot ?_; refine step_bind humut ?_
      change (if Slice.len unit > s.host.config.mtu then _ else _) = _
      simp only [hgt_mtu, ↓reduceIte]; exact step_bind hfree rfl
    exact ⟨.Done, { s with reasm := r1 }, hrun, rfl, rfl,
      Or.inr ⟨rfl, .dropReasm4 k, { q with reasm := qrRest }, hstep_drop,
        rfl, rfl, rfl, rfl, Or.inl rfl, hinv_drop r1 hr1, rfl, rfl⟩⟩
  · have hle_mtu : unit.length ≤ c.mtu.val := by
      have : ¬ (s.host.config.mtu.val < unit.length) := by
        intro hc; exact hgt_mtu (by scalar_tac)
      rw [hinv.cfgEq] at this; omega
    have hmtu_b := hostOf_mtu4_ge_576 hinv.cfgOk
    obtain ⟨b6, hb6, hb6v⟩ := slice_idx_ok unit 6#usize 6 rfl (by omega)
    by_cases hevil : (b6 &&& 128#u8) != 0#u8
    · obtain ⟨r1, hfree, hr1⟩ := hfree_after unit rfl
      have hrun : v4.reassembled mem s now atIdx = ok (.Done, { s with reasm := r1 }) := by
        unfold v4.reassembled
        refine step_bind hslot ?_; refine step_bind humut ?_
        change (if Slice.len unit > s.host.config.mtu then _ else _) = _
        simp only [hgt_mtu, ↓reduceIte]
        refine step_bind hb6 ?_
        simp only [lift, bind_ok, hevil, ↓reduceIte]
        exact step_bind hfree rfl
      exact ⟨.Done, { s with reasm := r1 }, hrun, rfl, rfl,
        Or.inr ⟨rfl, .dropReasm4 k, { q with reasm := qrRest }, hstep_drop,
          rfl, rfl, rfl, rfl, Or.inl rfl, hinv_drop r1 hr1, rfl, rfl⟩⟩
    · have hevil_f : ((b6 &&& 128#u8) != 0#u8) = false := Bool.eq_false_iff.mpr hevil
      have hb6_lt128 : b6.val < 128 := by
        have hz : (b6 &&& 128#u8) = 0#u8 := bne_eq_false_iff_eq.mp hevil_f
        have hzv : b6.val &&& 128 = 0 := by simpa [UScalar.val_and] using congrArg UScalar.val hz
        have htb : b6.val.testBit 7 = false := by
          have h7 : b6.val &&& 2 ^ 7 = 0 := hzv
          rw [Nat.and_two_pow] at h7
          cases ht : b6.val.testBit 7 <;> simp [ht] at h7 ⊢
        have hlt256 := u8_lt b6
        rw [Nat.testBit_eq_decide_div_mod_eq] at htb
        simp only [decide_eq_false_iff_not] at htb
        omega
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
      have hba6_z : byteAt z.header 6 < 128 := by
        have : byteAt z.header 6 = b6.val := by
          have h1 : byteAt (wire unit.val) 6 = b6.val := by
            rw [hb6v]; unfold byteAt wire
            simp [List.getElem?_eq_getElem (show 6 < unit.val.length by show 6 < unit.length; omega)]
          rw [← h1, hunit_app]; unfold byteAt
          rw [List.getElem?_append_left (by omega)]
        omega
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
          (by omega) hba6_z hecn_lt4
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
                   let b2 ← match cast with | .Ours => ok false | .Broadcast => ok false | .Multicast => ok false | .Not => ok true
                   if b2 then ok s.host
                   else do
                     let message ← core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)
                       unit1 { start := h1.header_len, «end» := h1.total_len }
                     let i4 := Slice.len message
                     let i5 ← fictionet_codec.checksum.internet message
                     if (i4 >= 8#usize) && (i5 = 0#u16) then do
                       let kind ← Slice.index_usize message 0#usize
                       let i6 ← Slice.index_usize message 1#usize
                       let b3 ← match cast with | .Ours => ok true | .Broadcast => ok false | .Multicast => ok false | .Not => ok false
                       if ((kind = 8#u8) && (i6 = 0#u8)) && b3 then do
                         let i7 ← Slice.index_usize message 4#usize
                         let i8 ← Slice.index_usize message 5#usize
                         let i9 ← lift (core.num.U16.from_be_bytes (Array.make 2#usize [i7, i8]))
                         let i10 ← Slice.index_usize message 6#usize
                         let i11 ← Slice.index_usize message 7#usize
                         let i12 ← lift (core.num.U16.from_be_bytes (Array.make 2#usize [i10, i11]))
                         v4.echo mem s.host h1 { identifier := i9, sequence := i12 } unit1
                       else if kind = 5#u8 then v4.handle_redirect mem s.host h1.source message
                       else ok s.host
                     else ok s.host
                 else ok s.host
             let r1 ← reasm.Reassembly.free mem r_mut atIdx
             ok (.Done, { host := h, reasm := r1 })) := by
        unfold v4.reassembled
        refine step_bind hslot ?_; refine step_bind humut ?_
        change (if Slice.len unit > s.host.config.mtu then _ else _) = _
        simp only [hgt_mtu, ↓reduceIte]
        refine step_bind hb6 ?_
        simp only [lift, bind_ok, hevil_f, Bool.false_eq_true, ↓reduceIte]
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
            memQ := hmem, kV4 := hk_v4, finished := hfin, fitLimit := hfit_lim,
            reasmBody := hreasm, reasmEcn := hecn_rfc, fullEq := hfull_eq, linkEq := hlg_eq.symm,
            whole := hwhole1, outcome := hout_u,
            transportEq := fun pr dg heq => by
              obtain ⟨hp, hl⟩ := htr_u pr dg heq
              exact ⟨hp.trans hdat4_u1, hl⟩,
            hostInv := hinv_drop r1 hheldInv1.toReasmInv }
      | none =>
        obtain ⟨r1, hfree, hr1⟩ := hfree_after unit1 hlen1
        -- Helper: any unchanged-host branch closes with `Whole.Step.dropReasm4 k`!
        have hdrop_close :
            (v4.reassembled mem s now atIdx = ok (.Done, { host := s.host, reasm := r1 })) →
            ∃ a s', v4.reassembled mem s now atIdx = ok (a, s') ∧
              s'.host.limit.last = s.host.limit.last ∧ s'.host.now = s.host.now ∧
              ((a = .Held ∧ Nonempty (V4HeldData mem c e4 e6 g4 g6 s' q)) ∨
               (a = .Done ∧ ∃ ev q',
                 Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q ev q' ∧
                 (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).below ev = [] ∧
                 (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).above ev = [] ∧
                 (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).up ev = [] ∧
                 (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).down ev = [] ∧
                 ((Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).time ev = none ∨
                  (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).time ev = some t) ∧
                 IpInv mem c e4 e6 g4 g6 s' q' ∧ q'.sent4 = q.sent4 ∧ q'.errors6 = q.errors6)) := by
          intro hrun
          exact ⟨.Done, { host := s.host, reasm := r1 }, hrun, rfl, rfl,
            Or.inr ⟨rfl, .dropReasm4 k, { q with reasm := qrRest }, hstep_drop,
              rfl, rfl, rfl, rfl, Or.inl rfl, hinv_drop r1 hr1, rfl, rfl⟩⟩
        obtain ⟨ot, hot, htaken⟩ := ok_of_spec (taken_spec unit1)
        cases ot with
        | none =>
          exact hdrop_close (by rw [hprefix]; simp only [core.option.Option.is_some, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, hot, bind_ok, r_mut, hfree])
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
            obtain ⟨hne_not, hours, _, _⟩ := haddr_iff
            by_cases hac_not : ac = .Not
            · exact hdrop_close (by
                rw [hprefix]; simp only [core.option.Option.is_some, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
                  hot, bind_ok, hicmp_n, hp1, hac, hac_not, r_mut, hfree])
            · have haddr1 : Addressed4 (hostOf c e4 e6 g4 g6) (wire unit1.val) (castOf sl.cast) := hne_not.mp hac_not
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
                  (match x with | .Ours => ok false | .Broadcast => ok false | .Multicast => ok false | .Not => ok true) = ok false :=
                fun x hx => by cases x <;> first | exact absurd rfl hx | rfl
              have hmatch_not := hmatch_not_all ac hac_not
              by_cases hok_mc : ((Slice.len msg >= 8#usize) && (csum = 0#u16)) = false
              · exact hdrop_close (by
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
                      (hinv_drop r1 hr1) hcnt_pos h1 { identifier := idU, sequence := sqU } unit1
                      (wire unit1.val) rfl hwf1 hwhole1 hclean1 hp1v (castOf sl.cast) hnl_c haddr1 hloc_d
                      hhl1 htl1 hsrc1 hdst1 d_m hdm hdm_pay h8 hcv ht8 hc0 hmean_echo t
                  have hrun_echo : v4.reassembled mem s now atIdx = ok (.Done, { host := h', reasm := r1 }) := by
                    rw [hprefix]; simp only [core.option.Option.is_some, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
                      hot, bind_ok, hicmp_n, hp1, hac, hmatch_not, hmsg_op, hcsum_op, hok_mc_t,
                      hkind_op, hcode_op, hac_ours, hk8, hc0_u, decide_true, Bool.and_self,
                      hi7, hi8, hi10, hi11, lift, idU, sqU, hecho, r_mut, hfree]
                  rcases hres with ⟨_, hinv'⟩ | ⟨act, owe, hans, hinv'⟩
                  · exact ⟨.Done, { host := h', reasm := r1 }, hrun_echo, hlim', hnow',
                      Or.inr ⟨rfl, .dropReasm4 k, { q with reasm := qrRest }, hstep_drop,
                        rfl, rfl, rfl, rfl, Or.inl rfl, hinv', rfl, rfl⟩⟩
                  · have hri_none : RecvIcmp4 (hostOf c e4 e6 g4 g6) (wire unit1.val) (castOf sl.cast) .none := by
                      rintro ⟨_, q0, pr0, heq4, _, _⟩
                      rw [errorQuote4_icmp4Message_ne _ (by omega) (by omega) (by omega)] at heq4; cases heq4
                    have hstep_ic : Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q
                        (.completeReasmIcmp4 t k (wire unit1.val) (castOf sl.cast) .none act owe)
                        { q with owed := q.owed ++ owe, reasm := qrRest } :=
                      ⟨r, sl.total.val, z, body, ecn.val, hmem, hk_v4, hfin, hfit_lim, hreasm, hecn_rfc,
                        hfull_eq, hlg_eq.symm, hp1v, hacc1, hri_none, q.paths, hans, rfl⟩
                    exact ⟨.Done, { host := h', reasm := r1 }, hrun_echo, hlim', hnow',
                      Or.inr ⟨rfl, .completeReasmIcmp4 t k (wire unit1.val) (castOf sl.cast) .none act owe,
                        { q with owed := q.owed ++ owe, reasm := qrRest }, hstep_ic,
                        rfl, rfl, rfl, rfl, Or.inr rfl, hinv', rfl, rfl⟩⟩
                · have hb3_all : ∀ x : v4.Cast4,
                      (match x with | .Ours => ok true | .Broadcast => ok false | .Multicast => ok false | .Not => ok false) =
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
                        (hinv_drop r1 hr1) (wire unit1.val) hwf1 hwhole1 hclean1 hp1v (castOf sl.cast) haddr1
                        d_m hdm hdm_pay h1.source hsrc1 msg hmsg_w h8m hcv ht5 t
                    have hrun_red : v4.reassembled mem s now atIdx = ok (.Done, { host := h', reasm := r1 }) := by
                      rw [hprefix]; simp only [core.option.Option.is_some, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
                        hot, bind_ok, hicmp_n, hp1, hac, hmatch_not, hmsg_op, hcsum_op, hok_mc_t,
                        hkind_op, hcode_op, hb3_eval, hcond8_f]
                      simp only [hk5, ↓reduceIte, hred_run, bind_ok, r_mut, hfree]
                    rcases hred_res with ⟨_, rfl⟩ | ⟨act, st', hans, hinv', hlim', hnow'⟩
                    · exact hdrop_close hrun_red
                    · have hri_none : RecvIcmp4 (hostOf c e4 e6 g4 g6) (wire unit1.val) (castOf sl.cast) .none := by
                        rintro ⟨_, q0, pr0, heq4, _, _⟩
                        rw [errorQuote4_icmp4Message_ne _ (by omega) (by omega) (by omega)] at heq4; cases heq4
                      have hstep_ic : Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q
                          (.completeReasmIcmp4 t k (wire unit1.val) (castOf sl.cast) .none act [])
                          { q with paths := st', reasm := qrRest } :=
                        ⟨r, sl.total.val, z, body, ecn.val, hmem, hk_v4, hfin, hfit_lim, hreasm, hecn_rfc,
                          hfull_eq, hlg_eq.symm, hp1v, hacc1, hri_none, st', hans, by cases q; simp [qrRest]⟩
                      exact ⟨.Done, { host := h', reasm := r1 }, hrun_red, hlim', hnow',
                        Or.inr ⟨rfl, .completeReasmIcmp4 t k (wire unit1.val) (castOf sl.cast) .none act [],
                          { q with paths := st', reasm := qrRest }, hstep_ic,
                          rfl, rfl, rfl, rfl, Or.inr rfl, hinv', rfl, rfl⟩⟩
                  · exact hdrop_close (by
                      rw [hprefix]; simp only [core.option.Option.is_some, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
                        hot, bind_ok, hicmp_n, hp1, hac, hmatch_not, hmsg_op, hcsum_op, hok_mc_t,
                        hkind_op, hcode_op, hb3_eval, hcond8_f, hk5, r_mut, hfree])
          · exact hdrop_close (by
              rw [hprefix]; simp only [core.option.Option.is_some, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
                hot, bind_ok, hicmp_n, hp1, r_mut, hfree])

end IpLayerV4
