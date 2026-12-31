import RouterAcceptance.Messages
import FictionetRouter.Groups.table_Table_may_be_told
import FictionetRouter.Groups.header_may_be_told
import FictionetRouter.Groups.header_asks_or_answers
import FictionetRouter.Groups.kinds_is_unicast
import FictionetRouter.Groups.kinds_is_v4
import FictionetRouter.Groups.kinds_is_link_local
import FictionetRouter.Groups.kinds_may_hold
import FictionetLayerIp.Groups.icmp_Limit_new
import IpLayer.Top.Routes.Lookup4Loop
import IpLayer.Lemmas.Host.AddrsValid
import IpLayer.Lemmas.Queue.LimitTake
import Ipv6Carries
import RouterProofs.Effect.Header.Ipv4HeaderLen
import RouterProofs.Effect.Header.ValidSeen
import RouterProofs.Inv.Room
import Library

/-! # Eligibility and rate limiting for router error messages

Connects:
- `header.may_be_told` and `table.Table.may_be_told` to `RouterAccept.View.MayReport`
  for both IPv4 and IPv6 packets;
- `IpLayerQueue.LimitInv` and `icmp.Limit.take` to the sublist rate-limit condition
  in `RouterAccept.View.MayTell`. -/

open Aeneas Aeneas.Std Result fictionet_router RouterAccept

set_option autoImplicit false

namespace RouterProofs.Contained.Messages

/-! ## Rate-limit history and `View.MayTell.rate` -/

/-- Decidable equality on packet origins. -/
def originEq : rules.Origin → rules.Origin → Bool
  | .Host, .Host => true
  | .Port a, .Port b => decide (a = b)
  | _, _ => false

theorem originEq_iff (a b : rules.Origin) : originEq a b = true ↔ a = b := by
  cases a <;> cases b <;> simp [originEq]

theorem originEq_self (a : rules.Origin) : originEq a a = true :=
  (originEq_iff a a).mpr rfl

/-- All millisecond timestamps recorded in `told` for the origin `src`. -/
def pastTimes (src : rules.Origin) (told : List (rules.Origin × Nat)) : List Nat :=
  told.filterMap fun x => if originEq x.1 src then some x.2 else none

theorem pastTimes_append (src : rules.Origin) (a b : List (rules.Origin × Nat)) :
    pastTimes src (a ++ b) = pastTimes src a ++ pastTimes src b :=
  List.filterMap_append

theorem pastTimes_append_same (src : rules.Origin) (told : List (rules.Origin × Nat)) (ms : Nat) :
    pastTimes src (told ++ [(src, ms)]) = pastTimes src told ++ [ms] := by
  rw [pastTimes_append]
  simp [pastTimes, originEq_self]

theorem pastTimes_append_other {src other : rules.Origin} (hne : other ≠ src)
    (told : List (rules.Origin × Nat)) (ms : Nat) :
    pastTimes src (told ++ [(other, ms)]) = pastTimes src told := by
  have hf : originEq other src = false := by
    cases h : originEq other src with
    | false => rfl
    | true => exact absurd ((originEq_iff other src).mp h) hne
  rw [pastTimes_append]
  simp [pastTimes, hf]

/-- `Icmp6RateLimited` is closed downward under `List.Sublist`. -/
theorem icmp6RateLimited_sublist {burst rate : Nat} {xs ys : List Nat}
    (h : FictionetSpec.Ip.Icmp6RateLimited burst rate xs) (hsub : ys.Sublist xs) :
    FictionetSpec.Ip.Icmp6RateLimited burst rate ys := by
  intro t w
  exact Nat.le_trans (List.Sublist.length_le (hsub.filter _)) (h t w)

/-- A fresh `icmp.Limit` satisfies `LimitInv` with an empty history. -/
theorem limitInv_new :
    ∃ lim, fictionet_layer_ip.icmp.Limit.new = ok lim ∧ IpLayerQueue.LimitInv lim [] := by
  have hB : fictionet_layer_ip.icmp.BURST = 10#u64 := IpEffect.icmp_BURST_eq
  have h10 : (10#u64 : U64).val = 10 := rfl
  refine ⟨{ tokens := fictionet_layer_ip.icmp.BURST, last := 0#u64 }, rfl, ?_⟩
  refine
    { tokens_le := by rw [hB, h10]
      past_le_last := fun _ h => by cases h
      rate_limited := fun t w => by simp
      potential := fun t => by
        simp only [List.filter_nil, List.length_nil, Nat.zero_add, hB, h10]
        omega
      tight := fun h => by rw [hB, h10] at h; omega }

/-! ## Byte and address bridges between `RouterAccept` and `FictionetSpec.Ip` -/

private theorem spec_eq_wire (p : Octets) : spec p = IpLayerWire.wire p := rfl

private theorem byteAt_spec (p : Octets) (i : Nat) :
    FictionetSpec.Ip.byteAt (spec p) i = byte p i := by
  unfold FictionetSpec.Ip.byteAt byte spec
  rw [List.getElem?_map, List.getD_eq_getElem?_getD]
  cases p[i]? with
  | none => rfl
  | some b => rfl

private theorem slice_spec (p : Octets) (i n : Nat) :
    FictionetSpec.Ip.slice (spec p) i n = spec (part p i n) := by
  simp only [FictionetSpec.Ip.slice, part, spec, List.map_take, List.map_drop]

private theorem be16_spec (p : Octets) (i : Nat) :
    FictionetSpec.Ip.be16 (spec p) i = pair p i := by
  simp only [FictionetSpec.Ip.be16, FictionetSpec.Ip.beNat, List.range_succ, List.range_zero,
    List.foldl_append, List.foldl_nil, List.foldl_cons, Nat.zero_mul, Nat.zero_add,
    Nat.add_zero, byteAt_spec, pair]

private theorem u16_from_be_bytes_val (hi lo : U8) :
    (core.num.U16.from_be_bytes (Array.make 2#usize [hi, lo])).val =
      hi.val * 256 + lo.val := by
  rw [CodecMeaning.u16_from_be_bytes]
  simp [Array.make, Array.from_val, Wire.beNat]

private theorem u32_from_be_bytes_top (a : Array U8 4#usize) :
    (core.num.U32.from_be_bytes a).val / 2 ^ 24 = byte a.val 0 ∧
    (core.num.U32.from_be_bytes a).val / 2 ^ 28 = byte a.val 0 / 16 := by
  have hv := IpLayerWire.u32_from_be_bytes_val a
  have hlen : a.val.length = 4 := a.property
  rcases ha : a.val with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | _⟩⟩⟩⟩
  · simp [ha] at hlen
  · simp [ha] at hlen
  · simp [ha] at hlen
  · simp [ha] at hlen
  · have h0 : b0.val < 256 := b0.hBounds
    have h1 : b1.val < 256 := b1.hBounds
    have h2 : b2.val < 256 := b2.hBounds
    have h3 : b3.val < 256 := b3.hBounds
    have hbn : FictionetSpec.Ip.beNat (IpLayerWire.wire [b0, b1, b2, b3]) 0 4 =
        ((b0.val * 256 + b1.val) * 256 + b2.val) * 256 + b3.val := by
      simp only [FictionetSpec.Ip.beNat, show List.range 4 = [0, 1, 2, 3] by rfl,
        List.foldl_cons, List.foldl_nil, Nat.zero_mul, Nat.zero_add, ← spec_eq_wire, byteAt_spec]
      rfl
    rw [ha, hbn] at hv
    have hby : byte [b0, b1, b2, b3] 0 = b0.val := rfl
    rw [hby, hv]
    omega
  · simp [ha] at hlen

private theorem beNat_foldl_shift (b : List UInt8) (i : Nat) :
    ∀ (n acc : Nat),
      (List.range n).foldl (fun a k => a * 256 + FictionetSpec.Ip.byteAt b (i + k)) acc =
        acc * 256 ^ n + FictionetSpec.Ip.beNat b i n
  | 0, acc => by simp [FictionetSpec.Ip.beNat]
  | n + 1, acc => by
    simp only [FictionetSpec.Ip.beNat, List.range_succ, List.foldl_append, List.foldl_cons,
      List.foldl_nil]
    rw [beNat_foldl_shift b i n acc]
    unfold FictionetSpec.Ip.beNat
    rw [Nat.pow_succ, Nat.add_mul, Nat.mul_assoc]
    omega

private theorem beNat_lt_pow (b : List UInt8) (i : Nat) :
    ∀ n, FictionetSpec.Ip.beNat b i n < 256 ^ n
  | 0 => by simp [FictionetSpec.Ip.beNat]
  | n + 1 => by
    simp only [FictionetSpec.Ip.beNat, List.range_succ, List.foldl_append, List.foldl_cons,
      List.foldl_nil]
    have hlt := beNat_lt_pow b i n
    unfold FictionetSpec.Ip.beNat at hlt
    have hb : FictionetSpec.Ip.byteAt b (i + n) < 256 := by
      unfold FictionetSpec.Ip.byteAt
      cases b[i + n]? with
      | none => decide
      | some x => exact x.toBitVec.isLt
    rw [Nat.pow_succ]
    omega

private theorem beNat_cons (x : UInt8) (xs : List UInt8) (n : Nat) :
    FictionetSpec.Ip.beNat (x :: xs) 0 (n + 1) =
      x.toNat * 256 ^ n + FictionetSpec.Ip.beNat xs 0 n := by
  unfold FictionetSpec.Ip.beNat
  rw [List.range_succ_eq_map, List.foldl_cons, List.foldl_map]
  simp only [Nat.zero_mul, Nat.zero_add, Nat.add_zero]
  have hbyte0 : FictionetSpec.Ip.byteAt (x :: xs) 0 = x.toNat := rfl
  have hshift : ∀ k, FictionetSpec.Ip.byteAt (x :: xs) k.succ =
      FictionetSpec.Ip.byteAt xs (0 + k) := fun k => by
    simp only [Nat.zero_add, FictionetSpec.Ip.byteAt, List.getElem?_cons_succ]
  simp only [hbyte0, hshift]
  simpa only [FictionetSpec.Ip.beNat, Nat.zero_add] using beNat_foldl_shift xs 0 n x.toNat

private theorem u128_from_be_bytes_top (a : Array U8 16#usize) :
    (core.num.U128.from_be_bytes a).val / 2 ^ 120 = byte a.val 0 := by
  have hv := IpLayerWire.u128_from_be_bytes_val a
  have hlen : a.val.length = 16 := a.property
  cases ha : a.val with
  | nil => simp [ha] at hlen
  | cons b0 rest =>
    rw [ha] at hv
    have hmap : IpLayerWire.wire (b0 :: rest) = UInt8.ofBitVec b0.bv :: IpLayerWire.wire rest := rfl
    rw [hmap] at hv
    have hcons := beNat_cons (UInt8.ofBitVec b0.bv) (IpLayerWire.wire rest) 15
    have hlt := beNat_lt_pow (IpLayerWire.wire rest) 0 15
    have hpow : (256 : Nat) ^ 15 = 2 ^ 120 := by decide
    have hby : byte (b0 :: rest) 0 = b0.val := rfl
    have hto : (UInt8.ofBitVec b0.bv).toNat = b0.val := rfl
    rw [hby, hv, hcons, hto, ← hpow]
    omega

private theorem beNat_eq_zero_of_all_zero : ∀ (b : List UInt8),
    b.all (· == 0) = true → FictionetSpec.Ip.beNat b 0 b.length = 0
  | [], _ => by simp [FictionetSpec.Ip.beNat]
  | x :: xs, hall => by
    simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at hall
    simp only [List.length_cons, beNat_cons, hall.1, UInt8.toNat_zero, Nat.zero_mul, Nat.zero_add]
    exact beNat_eq_zero_of_all_zero xs hall.2

private theorem beNat_loopback6 :
    FictionetSpec.Ip.beNat (List.replicate 15 (0 : UInt8) ++ [1]) 0 16 = 1 := by
  decide

/-! ## `kinds` and `header.asks_or_answers` semantic lemmas -/

private theorem is_unicast_v4_iff (a : Array U8 4#usize) (b : Bool)
    (h : kinds.is_unicast (.V4 a) = ok b) :
    b = true ↔ FictionetSpec.Ip.validUnicast4 (core.num.U32.from_be_bytes a).bv := by
  unfold kinds.is_unicast at h
  simp only [lift, bind_ok] at h
  obtain ⟨b0, hb0, hiff⟩ := Library.ok_of_spec (IpLayerRoutes.is_unicast4_spec (core.num.U32.from_be_bytes a))
  obtain rfl := Library.ok_inj (h.symm.trans hb0)
  exact hiff

private theorem is_unicast_v6_iff (a : Array U8 16#usize) (b : Bool)
    (h : kinds.is_unicast (.V6 a) = ok b) :
    b = true ↔ IpLayerHost.Addr6Ok { address := core.num.U128.from_be_bytes a, «prefix» := 128#u8 } := by
  unfold kinds.is_unicast kinds.may_hold at h
  simp only [lift, bind_ok] at h
  have h1 := IpLayerHost.addrs_valid_alone
    (fictionet_layer_ip.memory.OwnedIp.Insts.Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64BoxedArrayRoute48ABoxedArrayRoute68ABoxedArraySlot4ABlockU8ABlockMessageABlockU8ABoxedArrayPathMtu461ABoxedArrayPmtu661A
      fictionet_block.region.Borrowed)
    { address := core.num.U128.from_be_bytes a, «prefix» := 128#u8 }
  obtain rfl := Library.ok_inj (h.symm.trans h1)
  exact decide_eq_true_iff

private theorem is_link_local_v4_spec (a : Array U8 4#usize) :
    kinds.is_link_local (.V4 a) ⦃ b => b = false → ¬ LinkLocal a.val ⦄ := by
  unfold kinds.is_link_local
  step as ⟨i0, hi0⟩
  step as ⟨i1, hi1⟩
  intro hf
  have hne : ¬ (i0 = 169#u8 ∧ i1 = 254#u8) := by
    intro ⟨h0, h1⟩; simp [h0, h1] at hf
  have hi0v : i0.val = byte a.val 0 := by
    simp only [hi0, byte, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by rw [a.property]; decide : 0 < a.val.length), Option.getD_some]
  have hi1v : i1.val = byte a.val 1 := by
    simp only [hi1, byte, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by rw [a.property]; decide : 1 < a.val.length), Option.getD_some]
  rintro (⟨_, hp⟩ | ⟨h16, _⟩)
  · unfold pair at hp
    simp only [Nat.zero_add] at hp
    have hb0 : byte a.val 0 < 256 := by rw [← hi0v]; exact i0.hBounds
    have hb1 : byte a.val 1 < 256 := by rw [← hi1v]; exact i1.hBounds
    exact hne ⟨UScalar.eq_of_val_eq (by change i0.val = 169; rw [hi0v]; omega),
      UScalar.eq_of_val_eq (by change i1.val = 254; rw [hi1v]; omega)⟩
  · rw [a.property] at h16; cases h16

private theorem asks_or_answers_spec (s : Slice U8) :
    header.asks_or_answers s ⦃ b => b = true →
      0 < s.length ∧ FictionetSpec.Ip.Host.linuxIcmpError4 (byte s.val 0) = false ⦄ := by
  unfold header.asks_or_answers
  step as ⟨empty, hempty⟩
  cases empty with
  | true => simp [WP.spec_ok]
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hpos : 0 < s.length := by
      have : s.length ≠ 0 := fun hz => by simp [hz] at hempty
      omega
    step as ⟨b0, hb0⟩
    have hb0v : byte s.val 0 = b0.val := by
      simp only [hb0, byte, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hpos, Option.getD_some]
    rw [hb0v]
    split
    · simp only [WP.spec_ok]; intro _; exact ⟨hpos, by decide⟩
    · simp only [WP.spec_ok]; intro _; exact ⟨hpos, by decide⟩
    · split
      · split
        · simp only [WP.spec_ok]
          intro _
          refine ⟨hpos, ?_⟩
          have hv13 : 13 ≤ b0.val := by scalar_tac
          have hv18 : b0.val ≤ 18 := by scalar_tac
          have hcases : b0.val = 13 ∨ b0.val = 14 ∨ b0.val = 15 ∨ b0.val = 16 ∨ b0.val = 17 ∨ b0.val = 18 := by omega
          rcases hcases with hv | hv | hv | hv | hv | hv <;>
            simp [FictionetSpec.Ip.Host.linuxIcmpError4, FictionetSpec.Ip.Host.icmpError4, hv]
        · simp [WP.spec_ok]
      · simp [WP.spec_ok]

/-! ## `header.may_be_told` and `table.Table.may_be_told` -> `View.MayReport` -/

private theorem v6ErrorInspectLength_of_whole (p : Octets)
    (hwhole : ¬ IsV4 p ∧ Whole p) :
    FictionetSpec.Ip.v6ErrorInspectLength (spec p) = (spec p).length := by
  have hw := hwhole.2
  unfold Whole at hw
  rw [ite_eq_right hwhole.1] at hw
  obtain ⟨_, _, hpl⟩ := hw
  unfold FictionetSpec.Ip.v6ErrorInspectLength
  split
  · rfl
  · have hspl : (spec p).length = p.length := List.length_map ..
    have hv6pl : FictionetSpec.Ip.v6PayloadLength (spec p) = pair p 4 := be16_spec p 4
    unfold FictionetSpec.Ip.v6PacketPayloadLength
    by_cases hpz : FictionetSpec.Ip.v6PayloadLength (spec p) = 0
    · rw [ite_eq_left hpz]
      have hlen40 : p.length = 40 := by omega
      cases FictionetSpec.Ip.v6ValidJumboField (spec p) with
      | none =>
        simp only [Option.map_none, Option.getD_none, Nat.add_zero, hspl, hlen40, Nat.min_self]
      | some _ =>
        simp only [Option.map_some, Option.getD_some, hspl, hlen40]
        omega
    · rw [ite_eq_right hpz, hv6pl, hspl, hpl, Nat.min_self]

private theorem unicast4_singleHost_and_not_bcast
    (a : Array U8 4#usize) (host : FictionetSpec.Ip.Host.HostConfig)
    (huni : FictionetSpec.Ip.validUnicast4 (core.num.U32.from_be_bytes a).bv)
    (hbcast : host.broadcast4 (spec a.val) = false) :
    FictionetSpec.Ip.Host.singleHost4 host (spec a.val) = true ∧
    FictionetSpec.Ip.Host.broadcastTo4 host (spec a.val) = false ∧
    FictionetSpec.Ip.Host.multicast4 (spec a.val) = false := by
  obtain ⟨htop24, htop28⟩ := u32_from_be_bytes_top a
  have hbv : (core.num.U32.from_be_bytes a).bv.toNat = (core.num.U32.from_be_bytes a).val := rfl
  obtain ⟨h0, h127, h14, hll⟩ := huni
  rw [hbv, htop24] at h0 h127
  rw [hbv, htop28] at h14
  have hba0 : FictionetSpec.Ip.byteAt (spec a.val) 0 = byte a.val 0 := byteAt_spec a.val 0
  have hllb : FictionetSpec.Ip.Host.linkLocalBroadcast4 (spec a.val) = false := by
    unfold FictionetSpec.Ip.Host.linkLocalBroadcast4
    cases h : (spec a.val == [169, 254, 255, 255]) with
    | false => rfl
    | true =>
      have heq : spec a.val = [169, 254, 255, 255] := beq_iff_eq.mp h
      have hbe : (core.num.U32.from_be_bytes a).bv.toNat = Wire.beNat a.val := CodecMeaning.u32_from_be_bytes a
      have ha_eq : a.val = [169#u8, 254#u8, 255#u8, 255#u8] := by
        have hinj : Function.Injective (fun x : U8 => (⟨x.bv⟩ : UInt8)) := fun x y hxy =>
          UScalar.eq_of_val_eq (congrArg (fun u : UInt8 => u.toBitVec.toNat) hxy)
        exact List.map_injective_iff.mpr hinj (by simpa [spec] using heq)
      exact absurd (BitVec.eq_of_toNat_eq (by rw [hbe, ha_eq]; decide)) hll
  have hlim : FictionetSpec.Ip.Host.limited4 (spec a.val) = false := by
    unfold FictionetSpec.Ip.Host.limited4
    cases h : (spec a.val == [255, 255, 255, 255]) with
    | false => rfl
    | true =>
      have heq : spec a.val = [255, 255, 255, 255] := beq_iff_eq.mp h
      have : FictionetSpec.Ip.byteAt (spec a.val) 0 = 255 := by rw [heq]; decide
      omega
  have hzero : FictionetSpec.Ip.Host.zero4 (spec a.val) = false := by
    unfold FictionetSpec.Ip.Host.zero4
    cases h : (spec a.val == [0, 0, 0, 0]) with
    | false => rfl
    | true =>
      have heq : spec a.val = [0, 0, 0, 0] := beq_iff_eq.mp h
      have : FictionetSpec.Ip.byteAt (spec a.val) 0 = 0 := by rw [heq]; decide
      omega
  have hloop : FictionetSpec.Ip.Host.loopback4 (spec a.val) = false := by
    unfold FictionetSpec.Ip.Host.loopback4; rw [hba0]; simp [h127]
  have hmcast : FictionetSpec.Ip.Host.multicast4 (spec a.val) = false := by
    unfold FictionetSpec.Ip.Host.multicast4; rw [hba0]; simp; omega
  have hclE : FictionetSpec.Ip.Host.classE4 (spec a.val) = false := by
    unfold FictionetSpec.Ip.Host.classE4; rw [hba0]; simp; omega
  have hne0 : (FictionetSpec.Ip.byteAt (spec a.val) 0 != 0) = true := by
    rw [hba0]; simp [h0]
  refine ⟨?_, ?_, hmcast⟩
  · unfold FictionetSpec.Ip.Host.singleHost4
    simp [hne0, hloop, hlim, hllb, hbcast, hmcast, hclE]
  · unfold FictionetSpec.Ip.Host.broadcastTo4
    simp [hlim, hzero, hbcast]

private theorem v4_tail_may_be_told_spec (seen : header.Seen)
    (h20 : 20 ≤ seen.octets.length)
    (hihl_le : (seen.octets.val[0]!.val % 16) * 4 ≤ seen.octets.length) :
    (do
      let i ← Slice.index_usize seen.octets 6#usize
      let i1 ← Slice.index_usize seen.octets 7#usize
      let i2 ← lift (core.num.U16.from_be_bytes (Array.make 2#usize [i, i1]))
      let i3 ← lift (i2 &&& 8191#u16)
      let i4 ← Slice.index_usize seen.octets 9#usize
      if i4 = fictionet_proto_ip.ip.protocol.ICMP then
        let i5 ← header.ipv4_header_len seen.octets
        let s ← core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeFromUsizeSlice U8) seen.octets { start := i5 }
        let b4 ← header.asks_or_answers s
        ok ((¬ (i3 != 0#u16)) && (¬ (¬ b4)))
      else ok ((¬ (i3 != 0#u16)) && (¬ false))) ⦃ res =>
      res = true →
      FictionetSpec.Ip.v4FragmentOffset (spec seen.octets.val) = 0 ∧
      (FictionetSpec.Ip.v4Protocol (spec seen.octets.val) = 1 →
        ¬ ((spec seen.octets.val).length ≤ FictionetSpec.Ip.v4Ihl (spec seen.octets.val) * 4) ∧
        FictionetSpec.Ip.Host.linuxIcmpError4
          (FictionetSpec.Ip.byteAt (spec seen.octets.val)
            (FictionetSpec.Ip.v4Ihl (spec seen.octets.val) * 4)) = false) ⦄ := by
  have hlenv : seen.octets.val.length = seen.octets.length := rfl
  step as ⟨i6, hi6⟩
  step as ⟨i7, hi7⟩
  simp only [lift, bind_ok]
  step as ⟨i9, hi9⟩
  have hi6v : i6.val = byte seen.octets.val 6 := by
    simp only [hi6, byte, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by omega : 6 < seen.octets.val.length), Option.getD_some]
  have hi7v : i7.val = byte seen.octets.val 7 := by
    simp only [hi7, byte, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by omega : 7 < seen.octets.val.length), Option.getD_some]
  have hi9v : i9.val = byte seen.octets.val 9 := by
    simp only [hi9, byte, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by omega : 9 < seen.octets.val.length), Option.getD_some]
  have hfo_val : ((core.num.U16.from_be_bytes (Array.make 2#usize [i6, i7])) &&& 8191#u16).val =
      FictionetSpec.Ip.v4FragmentOffset (spec seen.octets.val) := by
    rw [UScalar.val_and, u16_from_be_bytes_val, show (8191#u16 : U16).val = 2 ^ 13 - 1 by decide,
      Nat.and_two_pow_sub_one_eq_mod, FictionetSpec.Ip.v4FragmentOffset, be16_spec, pair,
      hi6v, hi7v]
  have hIcmpDef : fictionet_proto_ip.ip.protocol.ICMP = 1#u8 := by
    unfold fictionet_proto_ip.ip.protocol.ICMP; rfl
  by_cases hicmp : i9 = fictionet_proto_ip.ip.protocol.ICMP
  · rw [ite_eq_left hicmp]
    step with Effect.Header.ipv4_header_len_spec seen.octets (by omega) as ⟨i5, hi5v, _⟩
    step as ⟨sub, hsubv, _⟩
    step with asks_or_answers_spec sub as ⟨b4, hb4⟩
    intro hres
    have hfo0 : ((core.num.U16.from_be_bytes (Array.make 2#usize [i6, i7])) &&& 8191#u16) = 0#u16 := by
      simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq, not_not] at hres
      exact hres.1
    have hb4t : b4 = true := by
      simp only [Bool.and_eq_true, decide_eq_true_eq, not_not] at hres
      exact hres.2
    obtain ⟨hsubPos, hsubNotErr⟩ := hb4 hb4t
    have hihlEq : i5.val = FictionetSpec.Ip.v4Ihl (spec seen.octets.val) * 4 := by
      rw [hi5v, FictionetSpec.Ip.v4Ihl, byteAt_spec, byte, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by omega : 0 < seen.octets.val.length), Option.getD_some,
        List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : 0 < seen.octets.val.length),
        Option.getD_some]
    have hsubDrop : sub.val = seen.octets.val.drop i5.val := by
      simpa [Slice.length, List.slice] using hsubv
    have hsubByte0 : byte sub.val 0 =
        FictionetSpec.Ip.byteAt (spec seen.octets.val) (FictionetSpec.Ip.v4Ihl (spec seen.octets.val) * 4) := by
      rw [byteAt_spec, ← hihlEq, hsubDrop]
      simp only [byte, List.getD_eq_getElem?_getD, List.getElem?_drop, Nat.add_zero]
    refine ⟨by rw [← hfo_val, hfo0]; rfl, fun _ => ⟨?_, by rw [← hsubByte0]; exact hsubNotErr⟩⟩
    have hlenS : (spec seen.octets.val).length = seen.octets.val.length := List.length_map ..
    rw [hlenS, ← hihlEq]
    have hlenDrop : sub.length = seen.octets.val.length - i5.val := by
      show sub.val.length = _; rw [hsubDrop, List.length_drop]
    omega
  · rw [ite_eq_right hicmp]
    rw [WP.spec_ok]
    intro hres
    have hfo0 : ((core.num.U16.from_be_bytes (Array.make 2#usize [i6, i7])) &&& 8191#u16) = 0#u16 := by
      simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq, not_not] at hres
      exact hres.1
    refine ⟨by rw [← hfo_val, hfo0]; rfl, fun hproto => ?_⟩
    have : i9 = 1#u8 := UScalar.eq_of_val_eq (by
      rw [hi9v]; simpa [FictionetSpec.Ip.v4Protocol, byteAt_spec] using hproto)
    exact absurd (this.trans hIcmpDef.symm) hicmp

/-- If `header.may_be_told seen = ok true` and neither endpoint is a router
broadcast address, then `View.MayReport seen.octets.val` holds. -/
theorem header_may_be_told_implies_mayReport {R : Type} (v : View R) (seen : header.Seen)
    (hvalid : Effect.Header.ValidSeen seen) (hwhole : Whole seen.octets.val)
    (hsrc : source seen.octets.val = match seen.source with | .V4 a => a.val | .V6 a => a.val)
    (hdst : destination seen.octets.val = match seen.destination with | .V4 a => a.val | .V6 a => a.val)
    (hmbt : header.may_be_told seen = ok true)
    (hnbSrc : ¬ v.BroadcastAnywhere (source seen.octets.val))
    (hnbDst : ¬ v.BroadcastAnywhere (destination seen.octets.val)) :
    v.MayReport seen.octets.val := by
  unfold header.may_be_told at hmbt
  obtain ⟨b, hb, h1⟩ := Library.bind_ok_inv hmbt
  obtain ⟨b1, hb1, h2⟩ := Library.bind_ok_inv h1
  have hbu : b = true ∧ b1 = true := by
    cases b <;> cases b1 <;> simp at h2
    exact ⟨rfl, rfl⟩
  obtain ⟨rfl, rfl⟩ := hbu
  rw [show (decide (¬ true = true) || decide (¬ true = true)) = false from rfl,
    ite_eq_right Bool.false_ne_true] at h2
  obtain ⟨b2, hb2, h3⟩ := Library.bind_ok_inv h2
  obtain ⟨b3, hb3, h4⟩ := Library.bind_ok_inv h3
  have hnotll : (b2 && b3) = false := by
    cases hll : b2 && b3 with
    | true => rw [hll] at h4; simp only [↓reduceIte] at h4; cases Library.ok_inj h4
    | false => rfl
  rw [hnotll, ite_eq_right Bool.false_ne_true] at h4
  cases hsf : seen.source with
  | V4 s4 =>
    rw [hsf] at hb hb2 hb3 h4 hsrc
    rcases hvalid with ⟨a4, d4, hs4, hd4, h20, _, _, hihl_le, _, _⟩ | ⟨_, _, hs6, _⟩
    · obtain rfl := fictionet_core.addresses.Address.V4.inj (hsf.symm.trans hs4)
      rw [hd4] at hb1 hdst
      dsimp only at hsrc hdst h4
      have hb2t : b2 = true := by unfold kinds.is_v4 at hb2; exact (Library.ok_inj hb2).symm
      have hb3f : b3 = false := by rw [hb2t, Bool.true_and] at hnotll; exact hnotll
      subst hb3f
      have hnotLL : ¬ LinkLocal s4.val := by
        obtain ⟨r0, hr0, hpost⟩ := Library.ok_of_spec (is_link_local_v4_spec s4)
        obtain rfl := Library.ok_inj (hb3.symm.trans hr0)
        exact hpost rfl
      have hv4 : IsV4 seen.octets.val := by
        by_contra hnv4
        have hw := hwhole
        unfold Whole at hw; rw [ite_eq_right hnv4] at hw
        have hlen : (source seen.octets.val).length = 16 := by
          unfold source; rw [ite_eq_right hnv4]; simp [part]; omega
        rw [hsrc, s4.property] at hlen; cases hlen
      have hsrc4 : FictionetSpec.Ip.Host.source4 (spec seen.octets.val) = spec s4.val := by
        unfold FictionetSpec.Ip.Host.source4
        rw [slice_spec]
        unfold source at hsrc; rw [ite_eq_left hv4] at hsrc; rw [hsrc]
      have hdst4 : FictionetSpec.Ip.Host.destination4 (spec seen.octets.val) = spec d4.val := by
        unfold FictionetSpec.Ip.Host.destination4
        rw [slice_spec]
        unfold destination at hdst; rw [ite_eq_left hv4] at hdst; rw [hdst]
      have hs4Uni := (is_unicast_v4_iff s4 true hb).mp rfl
      have hd4Uni := (is_unicast_v4_iff d4 true hb1).mp rfl
      have hfragAndIcmp : FictionetSpec.Ip.v4FragmentOffset (spec seen.octets.val) = 0 ∧
          (FictionetSpec.Ip.v4Protocol (spec seen.octets.val) = 1 →
            ¬ ((spec seen.octets.val).length ≤ FictionetSpec.Ip.v4Ihl (spec seen.octets.val) * 4) ∧
            FictionetSpec.Ip.Host.linuxIcmpError4
              (FictionetSpec.Ip.byteAt (spec seen.octets.val)
                (FictionetSpec.Ip.v4Ihl (spec seen.octets.val) * 4)) = false) := by
        obtain ⟨r0, hr0, hpost⟩ := Library.ok_of_spec (v4_tail_may_be_told_spec seen h20 hihl_le)
        obtain rfl := Library.ok_inj (h4.symm.trans hr0)
        exact hpost rfl
      refine ⟨fun ⟨_, hll⟩ => hnotLL (hsrc ▸ hll), fun host hbcast _ => ?_⟩
      rw [ite_eq_left hv4]
      have hbSrc : host.broadcast4 (spec s4.val) = false := by
        cases h : host.broadcast4 (spec s4.val) with
        | false => rfl
        | true => exact absurd (hbcast s4.val h) (hsrc ▸ hnbSrc)
      have hbDst : host.broadcast4 (spec d4.val) = false := by
        cases h : host.broadcast4 (spec d4.val) with
        | false => rfl
        | true => exact absurd (hbcast d4.val h) (hdst ▸ hnbDst)
      obtain ⟨hsh, _, _⟩ := unicast4_singleHost_and_not_bcast s4 host hs4Uni hbSrc
      obtain ⟨_, hnb, hnm⟩ := unicast4_singleHost_and_not_bcast d4 host hd4Uni hbDst
      unfold FictionetSpec.Ip.Host.mayReport4
      rw [hsrc4, hdst4, hsh, hnb, hnm, hfragAndIcmp.1]
      by_cases hp1 : FictionetSpec.Ip.v4Protocol (spec seen.octets.val) = 1
      · obtain ⟨hnotle, hnoterr⟩ := hfragAndIcmp.2 hp1
        have hleF : decide ((spec seen.octets.val).length ≤ FictionetSpec.Ip.v4Ihl (spec seen.octets.val) * 4) = false :=
          decide_eq_false hnotle
        simp [hp1, hleF, hnoterr]
      · simp [hp1]
    · rw [hsf] at hs6; cases hs6
  | V6 s6 =>
    rw [hsf] at hb h4 hsrc
    rcases hvalid with ⟨_, _, hs4, _⟩ | ⟨a6, d6, hs6, hd6, h40, _, _, _⟩
    · rw [hsf] at hs4; cases hs4
    · obtain rfl := fictionet_core.addresses.Address.V6.inj (hsf.symm.trans hs6)
      rw [hd6] at hb1 hdst
      dsimp only at hsrc hdst h4
      have hnv4 : ¬ IsV4 seen.octets.val := by
        intro hv4
        have hlen : (source seen.octets.val).length ≤ 4 := by
          unfold source; rw [ite_eq_left hv4]; simp [part]
        have h16 : s6.val.length = 16 := s6.property
        rw [hsrc, h16] at hlen; omega
      have hsrc6 : FictionetSpec.Ip.Host.source6 (spec seen.octets.val) = spec s6.val := by
        unfold FictionetSpec.Ip.Host.source6
        rw [slice_spec]
        unfold source at hsrc; rw [ite_eq_right hnv4] at hsrc; rw [hsrc]
      have hdst6 : FictionetSpec.Ip.Host.destination6 (spec seen.octets.val) = spec d6.val := by
        unfold FictionetSpec.Ip.Host.destination6
        rw [slice_spec]
        unfold destination at hdst; rw [ite_eq_right hnv4] at hdst; rw [hdst]
      have hs6Ok := (is_unicast_v6_iff s6 true hb).mp rfl
      have hd6Ok := (is_unicast_v6_iff d6 true hb1).mp rfl
      have hnotCarries : ¬ FictionetSpec.Ip.carriesIcmp6ErrorOrRedirect
          ⟨spec seen.octets.val, false, false, false⟩ := by
        obtain ⟨b4, hb4, h5⟩ := Library.bind_ok_inv h4
        have hb4f : b4 = false := by
          have := Library.ok_inj h5
          cases b4 <;> simp_all
        subst hb4f
        obtain ⟨r0, hr0, hiff⟩ := Library.ok_of_spec (Ipv6Carries.carries_icmp6_error_rfc seen.octets)
        obtain rfl := Library.ok_inj (hb4.symm.trans hr0)
        intro hc
        exact Bool.false_ne_true ((hiff ⟨spec seen.octets.val, false, false, false⟩ rfl).mpr hc)
      have hms6 : FictionetSpec.Ip.Host.multicast6 (spec s6.val) = false := by
        unfold FictionetSpec.Ip.Host.multicast6
        rw [byteAt_spec, ← u128_from_be_bytes_top s6]
        exact beq_false_of_ne hs6Ok.2.1
      have hmd6 : FictionetSpec.Ip.Host.multicast6 (spec d6.val) = false := by
        unfold FictionetSpec.Ip.Host.multicast6
        rw [byteAt_spec, ← u128_from_be_bytes_top d6]
        exact beq_false_of_ne hd6Ok.2.1
      have hus6 : FictionetSpec.Ip.Host.unspecified6 (spec s6.val) = false := by
        unfold FictionetSpec.Ip.Host.unspecified6
        cases h : (spec s6.val).all (· == 0) with
        | false => rfl
        | true =>
          have hlen16 : (spec s6.val).length = 16 := by
            unfold spec; rw [List.length_map]; exact s6.property
          have hz := beNat_eq_zero_of_all_zero (spec s6.val) h
          rw [hlen16] at hz
          have hv := IpLayerWire.u128_from_be_bytes_val s6
          rw [← spec_eq_wire, hz] at hv
          exact absurd hv hs6Ok.2.2.1
      have hlb6 : FictionetSpec.Ip.Host.loopback6 (spec s6.val) = false := by
        unfold FictionetSpec.Ip.Host.loopback6
        cases h : (spec s6.val == List.replicate 15 0 ++ [1]) with
        | false => rfl
        | true =>
          have heq : spec s6.val = List.replicate 15 0 ++ [1] := beq_iff_eq.mp h
          have hv := IpLayerWire.u128_from_be_bytes_val s6
          rw [← spec_eq_wire, heq, beNat_loopback6] at hv
          exact absurd hv hs6Ok.2.2.2
      refine ⟨fun ⟨hv4, _⟩ => hnv4 hv4, fun host _ hany => ?_⟩
      rw [ite_eq_right hnv4]
      have hnotErrPkt : FictionetSpec.Ip.Host.icmpErrorPacket host (spec seen.octets.val)
          (FictionetSpec.Ip.Host.errorLimit6 (spec seen.octets.val) seen.octets.val.length) = false := by
        have hlenS : (spec seen.octets.val).length = seen.octets.val.length := List.length_map ..
        have hlenV : seen.octets.val.length = seen.octets.length := rfl
        have hinsp := v6ErrorInspectLength_of_whole seen.octets.val ⟨hnv4, hwhole⟩
        have helim : FictionetSpec.Ip.Host.errorLimit6 (spec seen.octets.val) seen.octets.val.length =
            (spec seen.octets.val).length := by
          unfold FictionetSpec.Ip.Host.errorLimit6; split <;> omega
        unfold FictionetSpec.Ip.Host.icmpErrorPacket
        rw [helim, List.take_length]
        rw [Ipv6Carries.quotedUpperBy_eq_chainUpperBy true (spec seen.octets.val)
          (spec seen.octets.val).length (FictionetSpec.Ip.byteAt (spec seen.octets.val) 6) 40
          (by rw [hlenS, hlenV]; omega) (by rw [hlenS, hlenV]; omega)]
        cases hcu : FictionetSpec.Ip.chainUpperBy true (FictionetSpec.Ip.byteAt (spec seen.octets.val) 6) 40
            ((spec seen.octets.val).drop 40) with
        | none => rfl
        | some res =>
          rcases res with ⟨nh, pos⟩
          dsimp only
          by_cases hbad : (nh == 58 && decide (pos < (spec seen.octets.val).length) &&
              (decide (FictionetSpec.Ip.byteAt (spec seen.octets.val) pos < 128) ||
               FictionetSpec.Ip.byteAt (spec seen.octets.val) pos == 137)) = true
          · exfalso
            simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hbad
            apply hnotCarries
            refine ⟨pos, ?_, by rw [hinsp]; exact hbad.1.2, hbad.1.2, hbad.2⟩
            have hsl : FictionetSpec.Ip.slice (spec seen.octets.val) 40
                (FictionetSpec.Ip.v6ErrorInspectLength (spec seen.octets.val) - 40) =
                (spec seen.octets.val).drop 40 := by
              rw [hinsp, FictionetSpec.Ip.slice, List.take_of_length_le (by rw [List.length_drop])]
            rw [hsl]
            simpa [FictionetSpec.Ip.v6NextHeader, FictionetSpec.Ip.nhIcmpv6, hbad.1.1] using hcu
          · cases hval : (nh == 58 && decide (pos < (spec seen.octets.val).length) &&
                (decide (FictionetSpec.Ip.byteAt (spec seen.octets.val) pos < 128) ||
                 FictionetSpec.Ip.byteAt (spec seen.octets.val) pos == 137)) with
            | false => rfl
            | true => exact absurd hval hbad
      unfold FictionetSpec.Ip.Host.mayReport6
      rw [hsrc6, hdst6, hnotErrPkt, hmd6, hus6, hlb6, hms6, hany]
      rfl

/-- If `table.Table.may_be_told` returns `true` and `broadcast_port = ok none`
implies `¬ v.BroadcastAnywhere`, then `View.MayReport seen.octets.val` holds. -/
theorem table_may_be_told_implies_mayReport {Ports Routes R D : Type}
    {portRoom : room.Room Ports (interface.Port D)}
    {routeRoom : room.Room Routes RouteBy}
    (v : View R) (t : table.Table Ports Routes) (seen : header.Seen)
    (hbcastSound : ∀ a, table.Table.broadcast_port portRoom routeRoom t a = ok none →
      ¬ v.BroadcastAnywhere (match a with | .V4 x => x.val | .V6 x => x.val))
    (hvalid : Effect.Header.ValidSeen seen) (hwhole : Whole seen.octets.val)
    (hsrc : source seen.octets.val = match seen.source with | .V4 a => a.val | .V6 a => a.val)
    (hdst : destination seen.octets.val = match seen.destination with | .V4 a => a.val | .V6 a => a.val)
    (ht : table.Table.may_be_told portRoom routeRoom t seen = ok true) :
    v.MayReport seen.octets.val := by
  unfold table.Table.may_be_told at ht
  obtain ⟨b, hb, h1⟩ := Library.bind_ok_inv ht
  cases b with
  | false => simp only [Bool.false_eq_true, ↓reduceIte] at h1; cases Library.ok_inj h1
  | true =>
    simp only [↓reduceIte] at h1
    obtain ⟨o, ho, h2⟩ := Library.bind_ok_inv h1
    cases o with
    | some _ =>
      simp only [core.option.Option.is_none, Option.isNone_some, Bool.false_eq_true, ↓reduceIte] at h2
      cases Library.ok_inj h2
    | none =>
      simp only [core.option.Option.is_none, Option.isNone_none, ↓reduceIte] at h2
      obtain ⟨o1, ho1, h3⟩ := Library.bind_ok_inv h2
      cases o1 with
      | some _ =>
        simp only [Option.isNone_some] at h3
        cases Library.ok_inj h3
      | none =>
        exact header_may_be_told_implies_mayReport v seen hvalid hwhole hsrc hdst hb
          (hsrc ▸ hbcastSound seen.source ho) (hdst ▸ hbcastSound seen.destination ho1)

end RouterProofs.Contained.Messages
