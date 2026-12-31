import RouterAcceptance.Flows
import RouterProofs.Effect.Flows.Upper
import RouterProofs.Effect.Flows.QuoteAndPorts
import RouterProofs.Effect.Flows.Speaker
import Ipv6Carries
import Library
import RouterProofs.Effect.Flows.Basic
import RouterProofs.Effect.Flows.Sum
import RouterProofs.Effect.Kinds.Total
import CodecMeaning.Checksum.Internet
import AddressOctets

/-! # Upper-layer protocol, ports, quote offset, and speaker refinement for `flows`

Bridges `flows.upper`, `flows.ports_of`, `flows.quote_of`, and `flows.speaker`
to `RouterAccept.upper`, `RouterAccept.PortsAt`, `RouterAccept.PortIs`, and the
ICMP error-quote predicates of `RouterAccept.SaysOfQuote`. -/

open Aeneas Aeneas.Std Result fictionet_router RouterAccept

set_option autoImplicit false

namespace RouterProofs.Contained.Flows

/-! ## Byte, pair, and address-octet helpers -/

theorem octetsOf_len_v4 (a : Array U8 4#usize) : (octetsOf (.V4 a)).length = 4 :=
  a.property

theorem octetsOf_len_v6 (a : Array U8 16#usize) : (octetsOf (.V6 a)).length = 16 :=
  a.property

theorem octetsOf_len_eq (a : fictionet_core.addresses.Address) :
    (octetsOf a).length = 4 ∨ (octetsOf a).length = 16 := by
  cases a with
  | V4 x => exact Or.inl x.property
  | V6 x => exact Or.inr x.property

theorem kinds_same_family_octets (a b : fictionet_core.addresses.Address) :
    kinds.same_family a b = ok (decide ((octetsOf a).length = (octetsOf b).length)) := by
  unfold kinds.same_family
  cases a <;> cases b <;> simp [octetsOf_len_v4, octetsOf_len_v6]

theorem kinds_same_octets (a b : fictionet_core.addresses.Address) :
    kinds.same a b = ok (decide (octetsOf a = octetsOf b)) := by
  unfold kinds.same
  cases a with
  | V4 x =>
    cases b with
    | V4 y =>
      simp only [lift, Std.bind_ok, ok.injEq]
      by_cases heq : core.num.U32.from_be_bytes x = core.num.U32.from_be_bytes y
      · obtain rfl := AddressOctets.u32_from_be_bytes_inj x y heq; simp
      · have hne : octetsOf (.V4 x) ≠ octetsOf (.V4 y) := fun h =>
          heq (congrArg core.num.U32.from_be_bytes ((Array.eq_iff x y).mpr h))
        simp [heq, hne]
    | V6 y =>
      have hne : octetsOf (.V4 x) ≠ octetsOf (.V6 y) := fun h => by
        have hlen := congrArg List.length h; rw [octetsOf_len_v4, octetsOf_len_v6] at hlen; omega
      simp [hne]
  | V6 x =>
    cases b with
    | V4 y =>
      have hne : octetsOf (.V6 x) ≠ octetsOf (.V4 y) := fun h => by
        have hlen := congrArg List.length h; rw [octetsOf_len_v6, octetsOf_len_v4] at hlen; omega
      simp [hne]
    | V6 y =>
      simp only [lift, Std.bind_ok, ok.injEq]
      by_cases heq : core.num.U128.from_be_bytes x = core.num.U128.from_be_bytes y
      · obtain rfl := AddressOctets.u128_from_be_bytes_inj x y heq; simp
      · have hne : octetsOf (.V6 x) ≠ octetsOf (.V6 y) := fun h =>
          heq (congrArg core.num.U128.from_be_bytes ((Array.eq_iff x y).mpr h))
        simp [heq, hne]

theorem byte_eq_getElem (l : Wire.Bytes) (i : Nat) (h : i < l.length) :
    RouterAccept.byte l i = (l[i]'h).val := by
  simp only [RouterAccept.byte, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h,
    Option.getD_some]

theorem byte_eq_getElem! (l : Wire.Bytes) (i : Nat) (h : i < l.length) :
    RouterAccept.byte l i = l[i]!.val := by
  rw [byte_eq_getElem l i h, getElem!_pos l i h]

theorem pair_eq_getElem (l : Wire.Bytes) (i : Nat) (h : i + 1 < l.length) :
    RouterAccept.pair l i = (l[i]'(by omega)).val * 256 + (l[i + 1]'h).val := by
  simp only [RouterAccept.pair, byte_eq_getElem l i (by omega), byte_eq_getElem l (i + 1) h]

theorem u16_to_be_bytes (x : U16) :
    (core.num.U16.to_be_bytes x).val = Wire.beBytes 2 x.val := by
  have number : Wire.beNat (core.num.U16.to_be_bytes x).val = x.val := by
    have hv : (core.num.U16.to_be_bytes x).val = x.bv.toBEBytes.map (@UScalar.mk UScalarTy.U8) := by
      simp only [core.num.U16.to_be_bytes, Std.Array.from_val, UScalarTy.U8_numBits_eq]
    have mapped : (x.bv.toBEBytes.map (@UScalar.mk .U8)).map U8.bv = x.bv.toBEBytes := by
      rw [List.map_map]
      exact List.map_id _
    rw [hv, ← CodecMeaning.fromBEBytes_toNat, mapped]
    rw [BitVec.fromBEBytes, BitVec.toNat_cast, BitVec.toBEBytes, List.reverse_reverse]
    rw [BitVec.fromLEBytes_toLEBytes (w := 16) (by decide)]
    rfl
  have bytes := Wire.beBytes_beNat (core.num.U16.to_be_bytes x).val
  have size : (core.num.U16.to_be_bytes x).val.length = 2 := by simp
  rw [size, number] at bytes
  exact bytes.symm

/-! ## Pure `Wire.onesSum % 65535` algebra -/

theorem foldCarries_mod_65535 (n : Nat) :
    Wire.foldCarries n % 65535 = n % 65535 := by
  rw [Wire.foldCarries_eq]
  split <;> omega

theorem onesSum_mod_65535 (l : Wire.Bytes) :
    Wire.onesSum l % 65535 = (Wire.words16 l).sum % 65535 :=
  foldCarries_mod_65535 (Wire.words16 l).sum

theorem onesSum_append_mod (a b : Wire.Bytes) (ha : a.length % 2 = 0) :
    Wire.onesSum (a ++ b) % 65535 = (Wire.onesSum a + Wire.onesSum b) % 65535 := by
  rw [onesSum_mod_65535, Wire.words16_sum_append a b ha, Nat.add_mod,
    ← onesSum_mod_65535 a, ← onesSum_mod_65535 b, ← Nat.add_mod]

theorem onesSum_two (hi lo : U8) :
    Wire.onesSum [hi, lo] = hi.val * 256 + lo.val := by
  have hw : Wire.words16 [hi, lo] = [hi.val * 256 + lo.val] := rfl
  unfold Wire.onesSum
  rw [hw]
  simp only [List.sum_cons, List.sum_nil, Nat.add_zero]
  have h1 := Wire.val_lt hi
  have h2 := Wire.val_lt lo
  exact Wire.foldCarries_of_lt (by omega)

theorem sameSum_trans {a b c : Octets} (h1 : SameSum a b) (h2 : SameSum b c) : SameSum a c :=
  h1.trans h2

theorem sameSum_of_append {a b a' b' : Octets}
    (ha : a.length % 2 = 0) (ha' : a'.length % 2 = 0)
    (h : (Wire.onesSum a + Wire.onesSum b) % 65535 = (Wire.onesSum a' + Wire.onesSum b') % 65535) :
    SameSum (a ++ b) (a' ++ b') := by
  unfold SameSum
  rw [onesSum_append_mod a b ha, onesSum_append_mod a' b' ha']
  exact h

/-- Replacing a slice `old` by `new` of equal length at an even offset `at_`
shifts `Wire.onesSum` modulo `65535` by `Wire.onesSum new - Wire.onesSum old`,
provided `old` has even length or reaches the end of `l`. -/
theorem onesSum_replace_even (l old new : Wire.Bytes) (at_ : Nat)
    (heven : at_ % 2 = 0) (hfit : at_ + old.length ≤ l.length)
    (hlen : new.length = old.length)
    (hodd : old.length % 2 = 0 ∨ at_ + old.length = l.length)
    (hslice : l = l.take at_ ++ old ++ l.drop (at_ + old.length)) :
    (Wire.onesSum (l.take at_ ++ new ++ l.drop (at_ + old.length)) + Wire.onesSum old) % 65535 =
    (Wire.onesSum l + Wire.onesSum new) % 65535 := by
  have htk : (l.take at_).length % 2 = 0 := by
    rw [List.length_take_of_le (by omega)]; exact heven
  rcases hodd with hevOld | hend
  · have hevNew : new.length % 2 = 0 := by omega
    have h1 : (Wire.onesSum (l.take at_ ++ new ++ l.drop (at_ + old.length))) % 65535 =
        ((Wire.words16 (l.take at_)).sum + (Wire.words16 new).sum +
          (Wire.words16 (l.drop (at_ + old.length))).sum) % 65535 := by
      rw [onesSum_mod_65535, List.append_assoc, Wire.words16_sum_append _ _ htk,
        Wire.words16_sum_append _ _ hevNew, Nat.add_assoc]
    have h2 : Wire.onesSum l % 65535 =
        ((Wire.words16 (l.take at_)).sum + (Wire.words16 old).sum +
          (Wire.words16 (l.drop (at_ + old.length))).sum) % 65535 := by
      conv_lhs => rw [hslice]
      rw [onesSum_mod_65535, List.append_assoc, Wire.words16_sum_append _ _ htk,
        Wire.words16_sum_append _ _ hevOld, Nat.add_assoc]
    have ho := onesSum_mod_65535 old
    have hn := onesSum_mod_65535 new
    omega
  · have hdrop : l.drop (at_ + old.length) = [] := List.drop_eq_nil_of_le (by omega)
    rw [hdrop, List.append_nil]
    have h1 : Wire.onesSum (l.take at_ ++ new) % 65535 =
        ((Wire.words16 (l.take at_)).sum + (Wire.words16 new).sum) % 65535 := by
      rw [onesSum_mod_65535, Wire.words16_sum_append _ _ htk]
    have h2 : Wire.onesSum l % 65535 =
        ((Wire.words16 (l.take at_)).sum + (Wire.words16 old).sum) % 65535 := by
      conv_lhs => rw [hslice]
      rw [hdrop, List.append_nil, onesSum_mod_65535, Wire.words16_sum_append _ _ htk]
    have ho := onesSum_mod_65535 old
    have hn := onesSum_mod_65535 new
    omega

theorem list_split_pair (l : Wire.Bytes) (at_ : Nat) (h : at_ + 2 ≤ l.length) :
    l = l.take at_ ++ [l[at_]'(by omega), l[at_ + 1]'(by omega)] ++ l.drop (at_ + 2) := by
  apply List.ext_getElem?
  intro i
  have htk : (l.take at_).length = at_ := List.length_take_of_le (by omega)
  have hlen2 : [l[at_]'(by omega), l[at_ + 1]'(by omega)].length = 2 := rfl
  by_cases hlt : i < at_
  · rw [List.append_assoc, List.getElem?_append_left (by omega), List.getElem?_take_of_lt hlt]
  · by_cases heq0 : i = at_
    · subst heq0
      rw [List.append_assoc, List.getElem?_append_right (by omega), htk, Nat.sub_self,
        List.cons_append, List.getElem?_cons_zero, List.getElem?_eq_getElem (by omega)]
    · by_cases heq1 : i = at_ + 1
      · subst heq1
        rw [List.append_assoc, List.getElem?_append_right (by omega), htk,
          show at_ + 1 - at_ = 1 by omega, List.cons_append, List.getElem?_cons_succ,
          List.cons_append, List.getElem?_cons_zero, List.getElem?_eq_getElem (by omega)]
      · rw [List.getElem?_append_right (by rw [List.length_append, htk, hlen2]; omega),
          List.length_append, htk, hlen2, List.getElem?_drop,
          show at_ + 2 + (i - (at_ + 2)) = i by omega]

theorem list_set_pair_eq (l : Wire.Bytes) (at_ : Nat) (hi lo : U8) (h : at_ + 2 ≤ l.length) :
    (l.set at_ hi).set (at_ + 1) lo = l.take at_ ++ [hi, lo] ++ l.drop (at_ + 2) := by
  apply List.ext_getElem?
  intro i
  have htk : (l.take at_).length = at_ := List.length_take_of_le (by omega)
  have hlen2 : [hi, lo].length = 2 := rfl
  by_cases hlt : i < at_
  · rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
      List.append_assoc, List.getElem?_append_left (by omega), List.getElem?_take_of_lt hlt]
  · by_cases heq0 : i = at_
    · subst heq0
      rw [List.getElem?_set_ne (by omega), List.getElem?_set_self (by omega),
        List.append_assoc, List.getElem?_append_right (by omega), htk, Nat.sub_self,
        List.cons_append, List.getElem?_cons_zero]
    · by_cases heq1 : i = at_ + 1
      · subst heq1
        rw [List.getElem?_set_self (by rw [List.length_set]; omega),
          List.append_assoc, List.getElem?_append_right (by omega), htk,
          show at_ + 1 - at_ = 1 by omega, List.cons_append, List.getElem?_cons_succ,
          List.cons_append, List.getElem?_cons_zero]
      · rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
          List.getElem?_append_right (by rw [List.length_append, htk, hlen2]; omega),
          List.length_append, htk, hlen2, List.getElem?_drop,
          show at_ + 2 + (i - (at_ + 2)) = i by omega]

theorem onesSum_set_pair (l : Wire.Bytes) (at_ : Nat) (hi lo : U8)
    (heven : at_ % 2 = 0) (h : at_ + 2 ≤ l.length) :
    (Wire.onesSum ((l.set at_ hi).set (at_ + 1) lo) + RouterAccept.pair l at_) % 65535 =
    (Wire.onesSum l + (hi.val * 256 + lo.val)) % 65535 := by
  rw [list_set_pair_eq l at_ hi lo h, pair_eq_getElem l at_ (by omega),
    ← onesSum_two (l[at_]'(by omega)) (l[at_ + 1]'(by omega)), ← onesSum_two hi lo]
  exact onesSum_replace_even l [l[at_]'(by omega), l[at_ + 1]'(by omega)] [hi, lo] at_
    heven (by simp; omega) rfl (Or.inl (by simp)) (list_split_pair l at_ h)

/-! ## Byte-exact and checksum specifications of `flows` leaf operations -/

theorem port_at_val_spec (p : Slice U8) (at_ : Usize) (h : at_.val + 1 < p.length) :
    flows.port_at p at_ ⦃ v => v.val = RouterAccept.pair p.val at_.val ⦄ := by
  unfold flows.port_at
  step as ⟨b0, hb0⟩
  step as ⟨i1, hi1⟩
  step as ⟨b1, hb1⟩
  rw [CodecMeaning.u16_from_be_bytes]
  simp only [Array.make, Array.from_val, Wire.beNat, List.foldl_cons, List.foldl_nil,
    Nat.zero_mul, Nat.zero_add]
  rw [hb0, hb1, pair_eq_getElem p.val at_.val h]
  simp only [hi1]

theorem sum_val_spec (octets : Slice U8) :
    flows.sum octets ⦃ v => v.val = Wire.onesSum octets.val ⦄ := by
  unfold flows.sum
  step with CodecMeaning.internet_spec octets as ⟨i, hi⟩
  have hnot : (~~~ i).val = 65535 - i.val := by
    show (~~~ i.bv).toNat = 65535 - i.bv.toNat
    rw [BitVec.toNat_not]
  have hlt : Wire.onesSum octets.val < 65536 := Wire.foldCarries_lt _
  unfold Wire.internetChecksum at hi
  omega

theorem put_exact_spec (p : Slice U8) (at_ : Usize) (value : U16) (h : at_.val + 1 < p.length) :
    flows.put p at_ value ⦃ out =>
      out.length = p.length ∧
      out.val = (p.val.set at_.val (Wire.byte (value.val / 256))).set (at_.val + 1)
        (Wire.byte value.val) ∧
      RouterAccept.pair out.val at_.val = value.val ∧
      (∀ i < p.length, i ≠ at_.val → i ≠ at_.val + 1 →
        RouterAccept.byte out.val i = RouterAccept.byte p.val i) ⦄ := by
  have hp_vl : p.val.length = p.length := rfl
  unfold flows.put
  simp only [lift, bind_ok]
  set a := core.num.U16.to_be_bytes value
  have ha : a.val = [Wire.byte (value.val / 256), Wire.byte value.val] := by
    have hbe := u16_to_be_bytes value
    simp only [Wire.beBytes, Nat.pow_one, Nat.pow_zero, Nat.div_one] at hbe
    exact hbe
  step as ⟨hi, hhi⟩
  step as ⟨lo, hlo⟩
  have hhi_eq : hi = Wire.byte (value.val / 256) := by
    rw [hhi]; simp only [ha, List.getElem_cons_zero]
  have hlo_eq : lo = Wire.byte value.val := by
    rw [hlo]; simp only [ha, List.getElem_cons_succ, List.getElem_cons_zero]
  step as ⟨p1, hp1⟩
  have hp1_len : p1.length = p.length := by simp [Slice.length, hp1]
  step as ⟨i1, hi1⟩
  step as ⟨p2, hp2⟩
  have hp2_val : p2.val = (p.val.set at_.val (Wire.byte (value.val / 256))).set (at_.val + 1)
      (Wire.byte value.val) := by
    rw [hp2, hp1, Slice.set_val_eq, Slice.set_val_eq, hi1, hhi_eq, hlo_eq]
  have hp2_vl : p2.val.length = p.length := by
    rw [hp2_val, List.length_set, List.length_set, hp_vl]
  have hp2_len : p2.length = p.length := hp2_vl
  refine ⟨hp2_len, hp2_val, ?_, ?_⟩
  · rw [pair_eq_getElem p2.val at_.val (by omega)]
    have hget0 : (p2.val[at_.val]'(by omega)) = Wire.byte (value.val / 256) := by
      simp only [hp2_val]
      rw [List.getElem_set_ne (by omega), List.getElem_set_self (by rw [List.length_set]; omega)]
    have hget1 : (p2.val[at_.val + 1]'(by omega)) = Wire.byte value.val := by
      simp only [hp2_val]
      exact List.getElem_set_self (by simp only [List.length_set]; omega)
    rw [hget0, hget1, Wire.byte_val, Wire.byte_val]
    have hv : value.val < 65536 := value.hBounds
    omega
  · intro i hilt hne0 hne1
    rw [byte_eq_getElem p2.val i (by omega), byte_eq_getElem p.val i (by omega)]
    congr 1
    simp only [hp2_val]
    rw [List.getElem_set_ne hne1.symm, List.getElem_set_ne hne0.symm]

theorem amend_exact_spec (p : Slice U8) (at_ : Usize) (old new : U16) (h : at_.val + 1 < p.length) :
    flows.amend p at_ old new ⦃ out =>
      out.length = p.length ∧
      (∀ i < p.length, i ≠ at_.val → i ≠ at_.val + 1 →
        RouterAccept.byte out.val i = RouterAccept.byte p.val i) ∧
      (RouterAccept.pair out.val at_.val + new.val) % 65535 =
        (RouterAccept.pair p.val at_.val + old.val) % 65535 ⦄ := by
  have hnot : ∀ x : U16, (~~~ x).val = 65535 - x.val := by
    intro x; show (~~~ x.bv).toNat = 65535 - x.bv.toNat; rw [BitVec.toNat_not]
  unfold flows.amend
  step with port_at_val_spec p at_ h as ⟨i, hi⟩
  simp only [lift, bind_ok]
  set i1 := ~~~ i
  set i2 := core.convert.num.FromU64U16.from i1
  set i3 := ~~~ old
  set i4 := core.convert.num.FromU64U16.from i3
  have hi2v : i2.val = 65535 - i.val := by
    rw [show i2 = core.convert.num.FromU64U16.from i1 from rfl,
      core.convert.num.FromU64U16.from_val_eq, hnot]
  have hi4v : i4.val = 65535 - old.val := by
    rw [show i4 = core.convert.num.FromU64U16.from i3 from rfl,
      core.convert.num.FromU64U16.from_val_eq, hnot]
  have hi2_le : i2.val ≤ 65535 := by omega
  have hi4_le : i4.val ≤ 65535 := by omega
  step as ⟨i5, hi5⟩
  set i6 := core.convert.num.FromU64U16.from new
  have hi6v : i6.val = new.val := core.convert.num.FromU64U16.from_val_eq new
  have hi6_le : i6.val ≤ 65535 := by
    have : new.val < 65536 := new.hBounds
    omega
  step as ⟨total, htotal⟩
  obtain ⟨i7, hi7, hodd, hsum⟩ := Library.ok_of_spec (CodecMeaning.of_total_spec total)
  rw [hi7, bind_ok]
  obtain ⟨i8, hi8, hi8v⟩ := Library.ok_of_spec (CodecMeaning.value_spec i7)
  rw [hi8, bind_ok]
  simp only [CodecMeaning.pendingSum, hodd] at hi8v
  apply WP.spec_mono (put_exact_spec p at_ i8 h)
  intro out ⟨hlen, _, hpair, hsame⟩
  refine ⟨hlen, hsame, ?_⟩
  have hfm := foldCarries_mod_65535 total.val
  have hfl := Wire.foldCarries_lt total.val
  have hi_lt : i.val < 65536 := i.hBounds
  have hold_lt : old.val < 65536 := old.hBounds
  omega



/-! ## Helpers linking `wire` and `RouterAccept` packet views -/

private theorem wire_eq_map_ofNat (l : Wire.Bytes) :
    l.map (fun (x : U8) => UInt8.ofBitVec x.bv) = l.map (fun b => UInt8.ofNat b.val) := by
  apply List.map_congr_left
  intro x _
  conv_lhs => rw [← Wire.byte_val_self x]
  rfl

private theorem extSize_even (nh len : Nat) :
    FictionetSpec.Ip.extSize nh len % 2 = 0 := by
  unfold FictionetSpec.Ip.extSize
  split
  · omega
  · split <;> omega

private theorem tcp_val : (fictionet_proto_ip.ip.protocol.TCP : U8).val = 6 := by
  unfold fictionet_proto_ip.ip.protocol.TCP; rfl

private theorem udp_val : (fictionet_proto_ip.ip.protocol.UDP : U8).val = 17 := by
  unfold fictionet_proto_ip.ip.protocol.UDP; rfl

private theorem icmp_eq : fictionet_proto_ip.ip.protocol.ICMP = 1#u8 := by
  unfold fictionet_proto_ip.ip.protocol.ICMP; rfl

private theorem icmpv6_eq : fictionet_proto_ip.ipv6.ICMPV6 = 58#u8 := by
  unfold fictionet_proto_ip.ipv6.ICMPV6; rfl

private theorem chainUpperBy_even (past : Bool) :
    ∀ (l : List UInt8) (nh pos pr at_ : Nat),
      pos % 2 = 0 →
      FictionetSpec.Ip.chainUpperBy past nh pos l = some (pr, at_) →
      at_ % 2 = 0 := by
  suffices ∀ (n : Nat) (l : List UInt8) (nh pos pr at_ : Nat),
      l.length = n → pos % 2 = 0 →
      FictionetSpec.Ip.chainUpperBy past nh pos l = some (pr, at_) →
      at_ % 2 = 0 from fun l nh pos pr at_ hpos h => this l.length l nh pos pr at_ rfl hpos h
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro l nh pos pr at_ hlen hpos h
    rw [FictionetSpec.Ip.chainUpperBy.eq_def] at h
    split at h
    · cases h
    · split at h
      · split at h
        · cases h
        · split at h
          · cases h
          · split at h
            · cases h
            · split at h
              · rename_i hfit
                have hexp := FictionetSpec.Ip.extSize_pos nh (FictionetSpec.Ip.byteAt l 1)
                have heven := extSize_even nh (FictionetSpec.Ip.byteAt l 1)
                exact ih (l.drop (FictionetSpec.Ip.extSize nh (FictionetSpec.Ip.byteAt l 1))).length
                  (by simp only [List.length_drop]; omega)
                  _ _ _ _ _ rfl (by omega) h
              · cases h
      · cases h
        exact hpos

/-! ## `flows.upper` -> `RouterAccept.upper` -/

/-- Exact facts guaranteed when `flows.upper p` locates the upper-layer header
at `(pr, at_)`. -/
structure UpperHerePost (p : Slice U8) (pr : U8) (at_ : Usize) : Prop where
  upper_eq : RouterAccept.upper p.val = some (pr.val, at_.val)
  at_even : at_.val % 2 = 0
  at_le : at_.val ≤ p.length
  version :
    (IsV4 p.val ∧ 20 ≤ p.length ∧ at_.val = headerLength p.val ∧
      pair p.val 6 % 0x2000 = 0 ∧ pr.val = byte p.val 9) ∨
    (¬ IsV4 p.val ∧ byte p.val 0 / 16 = 6 ∧ 40 ≤ p.length ∧ 40 ≤ at_.val)

private def defaultV6Cfg : FictionetSpec.Ip.Ipv6Config :=
  ⟨fun _ => false, fun _ => true, fun _ => 0⟩

theorem upper_here_spec (hlen : RouterProofs.Flows.HeaderLenSpec) {p : Slice U8}
    {pr : U8} {at_ : Usize} (hup : flows.upper p = ok (.Here pr at_)) :
    UpperHerePost p pr at_ := by
  have hp_vl : p.val.length = p.length := rfl
  unfold flows.upper at hup
  obtain ⟨b, hb_ok, hb⟩ := Library.ok_of_spec (IcmpEncoder.valid_v4_quote_spec p)
  rw [hb_ok, bind_ok] at hup
  by_cases hv4 : b = true
  · simp only [hv4, ↓reduceIte] at hup
    obtain ⟨h20w, hverw, hihlw, hfitw⟩ := hb.mp hv4
    have h20 : 20 ≤ p.length := by simpa only [List.length_map] using h20w
    have hb0 := IcmpHeaderRfc.idx_val p 0 (by omega)
    have hver4 : p.val[0]!.val / 16 = 4 := by
      unfold FictionetSpec.Ip.v4Version at hverw
      rw [← hb0] at hverw
      exact hverw
    have his4 : IsV4 p.val := by
      unfold IsV4; rw [byte_eq_getElem! p.val 0 (by omega)]; exact hver4
    obtain ⟨pr0, hpr0, hpr0e⟩ := Library.ok_of_spec (Slice.index_usize_spec p 9#usize (by scalar_tac))
    rw [hpr0, bind_ok] at hup
    obtain ⟨b6, hb6, hb6e⟩ := Library.ok_of_spec (Slice.index_usize_spec p 6#usize (by scalar_tac))
    rw [hb6, bind_ok] at hup
    obtain ⟨b7, hb7, hb7e⟩ := Library.ok_of_spec (Slice.index_usize_spec p 7#usize (by scalar_tac))
    rw [hb7, bind_ok] at hup
    simp only [lift, bind_ok] at hup
    set i2 := core.num.U16.from_be_bytes (Array.make 2#usize [b6, b7])
    set i3 := i2 &&& 8191#u16
    have hi2v : i2.val = pair p.val 6 := by
      rw [show i2 = core.num.U16.from_be_bytes (Array.make 2#usize [b6, b7]) from rfl,
        CodecMeaning.u16_from_be_bytes]
      simp only [Array.make, Array.from_val, Wire.beNat, List.foldl_cons, List.foldl_nil,
        Nat.zero_mul, Nat.zero_add]
      rw [hb6e, hb7e, pair_eq_getElem p.val 6 (by omega)]
      rfl
    have hi3v : i3.val = pair p.val 6 % 0x2000 := by
      rw [show i3 = i2 &&& 8191#u16 from rfl, UScalar.val_and, hi2v]
      have hmask : (8191#u16 : U16).val = 2 ^ 13 - 1 := by decide
      rw [hmask, Nat.and_two_pow_sub_one_eq_mod]
    by_cases hfrag : (i3 != 0#u16) = true
    · rw [ite_eq_left hfrag] at hup
      cases Library.ok_inj hup
    · rw [ite_eq_right hfrag] at hup
      have hi3z : pair p.val 6 % 0x2000 = 0 := by
        have h0 : i3 = 0#u16 := by by_contra hne; exact hfrag (bne_iff_ne.mpr hne)
        rw [← hi3v, h0]; rfl
      obtain ⟨hl, hhl, hhlv⟩ := hlen p (by omega)
      rw [hhl, bind_ok] at hup
      have heq := Library.ok_inj hup
      cases heq
      have hpr9 : pr.val = byte p.val 9 := by
        rw [hpr0e, byte_eq_getElem p.val 9 (by omega)]; rfl
      have hhl_eq : at_.val = headerLength p.val := by
        unfold headerLength
        rw [ite_eq_left his4, hhlv, byte_eq_getElem! p.val 0 (by omega)]
      have hfit : at_.val ≤ p.length := by
        rw [List.length_map] at hfitw
        unfold FictionetSpec.Ip.v4HeaderLen FictionetSpec.Ip.v4Ihl at hfitw
        rw [← hb0] at hfitw
        omega
      refine ⟨?_, (by omega), hfit, Or.inl ⟨his4, h20, hhl_eq, hi3z, hpr9⟩⟩
      unfold RouterAccept.upper
      rw [ite_eq_left his4, ite_eq_left hi3z, hpr9, hhl_eq]
  · simp only [hv4, Bool.false_eq_true, ↓reduceIte] at hup
    obtain ⟨o, ho_ok, ho⟩ := Library.ok_of_spec (Ipv6Write.ipv6_fixed_read defaultV6Cfg p)
    rw [ho_ok, bind_ok] at hup
    cases o with
    | none => cases Library.ok_inj hup
    | some fixed =>
      dsimp only at hup
      obtain ⟨h40w, hv6w, _, hnh, _, _, _⟩ := ho
      have h40 : 40 ≤ p.length := by simpa only [List.length_map] using h40w
      have hb0 := IcmpHeaderRfc.idx_val p 0 (by omega)
      have hv6 : byte p.val 0 / 16 = 6 := by
        rw [byte_eq_getElem! p.val 0 (by omega)]
        unfold FictionetSpec.Ip.v6Version at hv6w
        rw [← hb0] at hv6w; exact hv6w
      have hnot4 : ¬ IsV4 p.val := by unfold IsV4; omega
      have hb6 := IcmpHeaderRfc.idx_val p 6 (by omega)
      have hnh6 : fixed.next_header.val = byte p.val 6 := by
        rw [hnh, byte_eq_getElem! p.val 6 (by omega)]
        unfold FictionetSpec.Ip.v6NextHeader
        exact hb6.symm
      have hh : fictionet_proto_ip.ipv6.HEADER = 40#usize := ProtoIp.ipv6_HEADER_eq
      rw [hh] at hup
      obtain ⟨o1, ho1_ok, ho1⟩ := Library.ok_of_spec
        (Ipv6Upper.ipv6_upper_skipping_ah p fixed.next_header 40#usize (p.length + 1) (by omega))
      rw [ho1_ok, bind_ok] at hup
      cases o1 with
      | some p1 =>
        rcases p1 with ⟨pr1, pos1⟩
        dsimp only at hup
        cases Library.ok_inj hup
        have hwire_len : (List.map (fun (x : U8) => UInt8.ofBitVec x.bv) p.val).length = p.length := by
          simp only [List.length_map]
        have hq_eq : RouterAccept.upper p.val = some (pr.val, at_.val) := by
          unfold RouterAccept.upper
          rw [ite_eq_right hnot4, ← hnh6]
          have hch := Ipv6Carries.quotedUpperBy_eq_chainUpperBy true
            (List.map (fun (x : U8) => UInt8.ofBitVec x.bv) p.val)
            (p.length + 1) fixed.next_header.val 40 (by omega) (by omega)
          rw [← wire_eq_map_ofNat, List.map_drop, ← hch]
          exact ho1.symm
        have heven : at_.val % 2 = 0 := by
          unfold RouterAccept.upper at hq_eq
          rw [ite_eq_right hnot4] at hq_eq
          exact chainUpperBy_even true _ (byte p.val 6) 40 pr.val at_.val (by decide) hq_eq
        have hvalid := (RouterProofs.Flows.upper_spec hlen p)
        obtain ⟨u', hu', hval⟩ := Library.ok_of_spec hvalid
        have hu_eq : flows.upper p = ok (.Here pr at_) := by
          unfold flows.upper
          rw [hb_ok, bind_ok, ite_eq_right hv4, ho_ok, bind_ok]
          dsimp only
          rw [hh, ho1_ok, bind_ok]
          rfl
        have := Library.ok_inj (hu'.symm.trans hu_eq)
        subst this
        rcases hval with ⟨_, _, _, h4c⟩ | ⟨_, hge40, hleP, _⟩
        · exfalso; rw [byte_eq_getElem! p.val 0 (by omega)] at hv6; omega
        · exact ⟨hq_eq, heven, hleP, Or.inr ⟨hnot4, hv6, h40, hge40⟩⟩
      | none =>
        dsimp only at hup
        obtain ⟨r, hr_ok, _⟩ := Library.ok_of_spec
          (Ipv6Walk.decode_spec Ipv6Walk.receiver_represents Ipv6Walk.receiver_upper p)
        rw [hr_ok, bind_ok] at hup
        cases r with
        | Err _ => cases Library.ok_inj hup
        | Ok pkt =>
          dsimp only at hup
          cases htail : pkt.tail with
          | Upper _ _ => rw [htail] at hup; dsimp only at hup; cases Library.ok_inj hup
          | NoNext _ => rw [htail] at hup; dsimp only at hup; cases Library.ok_inj hup
          | Ipsec _ _ =>
            rw [htail] at hup
            dsimp only at hup
            split at hup <;> cases Library.ok_inj hup
          | Fragment fat =>
            rw [htail] at hup
            dsimp only at hup
            obtain ⟨nx, hnx, hrest⟩ := Library.bind_ok_inv hup
            obtain ⟨u', hu', hspec⟩ := Library.ok_of_spec (RouterProofs.Flows.after_fragment_spec nx)
            have heq := Library.ok_inj (hu'.symm.trans hrest)
            rcases hspec with rfl | rfl <;> cases heq

/-! ## `flows.ports_of` -> `RouterAccept.PortsAt` and `RouterAccept.PortIs` -/

/-- Source and destination port offsets corresponding to `flows.Ports`. -/
def portOffsets : flows.Ports → Option Nat × Option Nat
  | .Both a => (some a.val, some (a.val + 2))
  | .Source a => (some a.val, none)
  | .Destination a => (none, some a.val)

theorem portIs_none (p : Octets) : PortIs p none 0#u16 := rfl

theorem portIs_some_of_pair (p : Octets) (i : Nat) (port : U16) (h : pair p i = port.val) :
    PortIs p (some i) port := by
  simp only [PortIs, Option.map_some, Option.getD_some]
  exact h

/-- Exact facts when `flows.ports_of` succeeds with `some ports`. -/
structure PortsOfHerePost (p : Slice U8) (pr : U8) (at_ : Usize) (ports : flows.Ports) : Prop where
  ports_at : PortsAt p.val (portOffsets ports).1 (portOffsets ports).2
  detail : match ports with
    | .Both a => a = at_ ∧ a.val % 2 = 0 ∧ a.val + 4 ≤ p.length ∧ (pr.val = 6 ∨ pr.val = 17)
    | .Source a => a.val = at_.val + 4 ∧ a.val % 2 = 0 ∧ at_.val + 8 ≤ p.length ∧
        (pr.val, byte p.val at_.val) = if IsV4 p.val then (1, 8) else (58, 128)
    | .Destination a => a.val = at_.val + 4 ∧ a.val % 2 = 0 ∧ at_.val + 8 ≤ p.length ∧
        (pr.val, byte p.val at_.val) = if IsV4 p.val then (1, 0) else (58, 129)

theorem ports_of_here_spec (hlen : RouterProofs.Flows.HeaderLenSpec) {p : Slice U8}
    {pr : U8} {at_ : Usize} {ports : flows.Ports}
    (hup : flows.upper p = ok (.Here pr at_))
    (hpo : flows.ports_of p (.Here pr at_) = ok (.Ok (some ports))) :
    PortsOfHerePost p pr at_ ports := by
  have hp_vl : p.val.length = p.length := rfl
  have hu := upper_here_spec hlen hup
  have hat_even := hu.at_even
  have h0 : 0 < p.length := by rcases hu.version with ⟨_, h20, _⟩ | ⟨_, _, h40, _⟩ <;> omega
  unfold flows.ports_of at hpo
  simp only [lift, bind_ok] at hpo
  set left := core.num.Usize.saturating_sub (Slice.len p) at_
  have hleftv : left.val = p.length - at_.val := by
    rw [show left = core.num.Usize.saturating_sub (Slice.len p) at_ from rfl,
      Library.usize_saturating_sub_val, Slice.len_val]
  by_cases htu : ((pr = fictionet_proto_ip.ip.protocol.TCP) ||
      (pr = fictionet_proto_ip.ip.protocol.UDP)) = true
  · rw [ite_eq_left htu] at hpo
    have hkind : pr.val = 6 ∨ pr.val = 17 := by
      simp only [Bool.or_eq_true, decide_eq_true_eq] at htu
      rcases htu with rfl | rfl
      · exact Or.inl tcp_val
      · exact Or.inr udp_val
    by_cases hlt4 : left < 4#usize
    · rw [ite_eq_left hlt4] at hpo; cases Library.ok_inj hpo
    · rw [ite_eq_right hlt4] at hpo
      have heq := Library.ok_inj hpo
      cases heq
      have h4le : at_.val + 4 ≤ p.length := by
        have : ¬ left.val < 4 := by intro hc; exact hlt4 (by scalar_tac)
        omega
      exact ⟨PortsAt.both hu.upper_eq hkind, rfl, hat_even, h4le, hkind⟩
  · rw [ite_eq_right htu] at hpo
    obtain ⟨bi, hbi_ok, hbi⟩ := Library.ok_of_spec (RouterProofs.Flows.is_icmp_spec p pr h0)
    rw [hbi_ok, bind_ok] at hpo
    cases bi with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hpo
      cases Library.ok_inj hpo
    | true =>
      simp only [↓reduceIte] at hpo
      by_cases hlt8 : left < 8#usize
      · rw [ite_eq_left hlt8] at hpo; cases Library.ok_inj hpo
      · rw [ite_eq_right hlt8] at hpo
        have h8le : at_.val + 8 ≤ p.length := by
          have : ¬ left.val < 8 := by intro hc; exact hlt8 (by scalar_tac)
          omega
        obtain ⟨kind, hkind_ok, hkind_e⟩ := Library.ok_of_spec
          (Slice.index_usize_spec p at_ (by omega))
        rw [hkind_ok, bind_ok] at hpo
        have hkind_b : kind.val = byte p.val at_.val := by
          rw [hkind_e, byte_eq_getElem p.val at_.val (by omega)]
        have hicmp : (IsV4 p.val ∧ pr = 1#u8) ∨ (¬ IsV4 p.val ∧ pr = 58#u8) := by
          rw [icmp_eq, icmpv6_eq] at hbi
          rcases hu.version with ⟨his4, _, _, _, _⟩ | ⟨hnot4, _, _, _⟩
          · have h4d : p.val[0]!.val / 16 = 4 := by
              rw [← byte_eq_getElem! p.val 0 h0]; exact his4
            rw [ite_eq_left h4d] at hbi
            exact Or.inl ⟨his4, of_decide_eq_true hbi.symm⟩
          · have hne4 : p.val[0]!.val / 16 ≠ 4 := by
              rw [← byte_eq_getElem! p.val 0 h0]; exact hnot4
            rw [ite_eq_right hne4] at hbi
            exact Or.inr ⟨hnot4, of_decide_eq_true hbi.symm⟩
        split at hpo
        · have his4 : IsV4 p.val := by
            rcases hicmp with ⟨h, _⟩ | ⟨_, h⟩
            · exact h
            · exact absurd (show (1 : Nat) = 58 from congrArg UScalar.val h) (by decide)
          split at hpo
          · obtain ⟨a4, ha4_ok, ha4v⟩ := Library.ok_of_spec
              (Usize.add_spec (x := at_) (y := 4#usize) (by scalar_tac))
            rw [ha4_ok, bind_ok] at hpo
            cases Library.ok_inj hpo
            have ha4e : a4.val = at_.val + 4 := by scalar_tac
            have hkp : (1, byte p.val at_.val) = if IsV4 p.val then (1, 8) else (58, 128) := by
              rw [ite_eq_left his4, ← hkind_b]; rfl
            refine ⟨?_, ha4e, (by omega), h8le, hkp⟩
            simpa only [portOffsets, ha4e] using PortsAt.request hu.upper_eq hkp
          · obtain ⟨a4, ha4_ok, ha4v⟩ := Library.ok_of_spec
              (Usize.add_spec (x := at_) (y := 4#usize) (by scalar_tac))
            rw [ha4_ok, bind_ok] at hpo
            cases Library.ok_inj hpo
            have ha4e : a4.val = at_.val + 4 := by scalar_tac
            have hkp : (1, byte p.val at_.val) = if IsV4 p.val then (1, 0) else (58, 129) := by
              rw [ite_eq_left his4, ← hkind_b]; rfl
            refine ⟨?_, ha4e, (by omega), h8le, hkp⟩
            simpa only [portOffsets, ha4e] using PortsAt.reply hu.upper_eq hkp
          · cases Library.ok_inj hpo
        · have hnot4 : ¬ IsV4 p.val := by
            rcases hicmp with ⟨_, h⟩ | ⟨h, _⟩
            · exact absurd (show (58 : Nat) = 1 from congrArg UScalar.val h) (by decide)
            · exact h
          split at hpo
          · obtain ⟨a4, ha4_ok, ha4v⟩ := Library.ok_of_spec
              (Usize.add_spec (x := at_) (y := 4#usize) (by scalar_tac))
            rw [ha4_ok, bind_ok] at hpo
            cases Library.ok_inj hpo
            have ha4e : a4.val = at_.val + 4 := by scalar_tac
            have hkp : (58, byte p.val at_.val) = if IsV4 p.val then (1, 8) else (58, 128) := by
              rw [ite_eq_right hnot4, ← hkind_b]; rfl
            refine ⟨?_, ha4e, (by omega), h8le, hkp⟩
            simpa only [portOffsets, ha4e] using PortsAt.request hu.upper_eq hkp
          · obtain ⟨a4, ha4_ok, ha4v⟩ := Library.ok_of_spec
              (Usize.add_spec (x := at_) (y := 4#usize) (by scalar_tac))
            rw [ha4_ok, bind_ok] at hpo
            cases Library.ok_inj hpo
            have ha4e : a4.val = at_.val + 4 := by scalar_tac
            have hkp : (58, byte p.val at_.val) = if IsV4 p.val then (1, 0) else (58, 129) := by
              rw [ite_eq_right hnot4, ← hkind_b]; rfl
            refine ⟨?_, ha4e, (by omega), h8le, hkp⟩
            simpa only [portOffsets, ha4e] using PortsAt.reply hu.upper_eq hkp
          · cases Library.ok_inj hpo
        · cases Library.ok_inj hpo

/-! ## `flows.quote_of` and `flows.speaker` -> `RouterAccept.SaysOfQuote` framing -/

private theorem is_error_true_iff (pr kind : U8) :
    flows.is_error pr kind = ok true ↔
      if pr = 1#u8 then kind.val ∈ [3, 4, 5, 11, 12] else kind.val < 128 := by
  unfold flows.is_error
  rw [icmp_eq]
  by_cases h1 : pr = 1#u8
  · rw [ite_eq_left h1, ite_eq_left h1]
    constructor
    · intro h
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      split at h
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
      · cases Library.ok_inj h
    · intro hmem
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with h | h | h | h | h
      · rw [show kind = 3#u8 from UScalar.eq_of_val_eq h]; rfl
      · rw [show kind = 4#u8 from UScalar.eq_of_val_eq h]; rfl
      · rw [show kind = 5#u8 from UScalar.eq_of_val_eq h]; rfl
      · rw [show kind = 11#u8 from UScalar.eq_of_val_eq h]; rfl
      · rw [show kind = 12#u8 from UScalar.eq_of_val_eq h]; rfl
  · rw [ite_eq_right h1, ite_eq_right h1]
    constructor
    · intro h; exact of_decide_eq_true (Library.ok_inj h)
    · intro hlt; exact congrArg ok (decide_eq_true hlt)

/-- Exact facts when `flows.quote_of` locates a non-empty quoted packet inside `p`. -/
structure QuoteOfHerePost (p : Slice U8) (pr : U8) (at_ q : Usize) : Prop where
  upper_eq : RouterAccept.upper p.val = some (pr.val, at_.val)
  q_eq : q.val = at_.val + 8
  q_even : q.val % 2 = 0
  q_lt : q.val < p.length
  is_error : if IsV4 p.val then pr.val = 1 ∧ byte p.val at_.val ∈ [3, 4, 5, 11, 12]
    else pr.val = 58 ∧ byte p.val at_.val < 128

theorem quote_of_here_spec (hlen : RouterProofs.Flows.HeaderLenSpec) {p : Slice U8}
    {pr : U8} {at_ q : Usize}
    (hup : flows.upper p = ok (.Here pr at_))
    (hq : flows.quote_of p (.Here pr at_) = ok (some q))
    (hlt : q.val < p.length) :
    QuoteOfHerePost p pr at_ q := by
  have hp_vl : p.val.length = p.length := rfl
  have hu := upper_here_spec hlen hup
  have h0 : 0 < p.length := by rcases hu.version with ⟨_, h20, _⟩ | ⟨_, _, h40, _⟩ <;> omega
  unfold flows.quote_of at hq
  dsimp only at hq
  obtain ⟨bi, hbi_ok, hbi⟩ := Library.ok_of_spec (RouterProofs.Flows.is_icmp_spec p pr h0)
  rw [hbi_ok, bind_ok] at hq
  cases bi with
  | false => simp only [Bool.false_eq_true, ↓reduceIte] at hq; cases Library.ok_inj hq
  | true =>
    simp only [↓reduceIte] at hq
    by_cases hge : at_ >= Slice.len p
    · simp only [hge, ↓reduceIte] at hq; cases Library.ok_inj hq
    · simp only [hge, ↓reduceIte] at hq
      have hatlt : at_.val < p.length := by scalar_tac
      obtain ⟨kind, hkind_ok, hkind_e⟩ := Library.ok_of_spec (Slice.index_usize_spec p at_ hatlt)
      rw [hkind_ok, bind_ok] at hq
      obtain ⟨be, hbe_ok⟩ := RouterProofs.Flows.is_error_ok pr kind
      rw [hbe_ok, bind_ok] at hq
      cases be with
      | false => simp only [Bool.false_eq_true, ↓reduceIte] at hq; cases Library.ok_inj hq
      | true =>
        simp only [↓reduceIte] at hq
        obtain ⟨rem, hrem_ok, hremv⟩ := Library.ok_of_spec
          (Usize.sub_spec (x := Slice.len p) (y := at_) (by scalar_tac))
        rw [hrem_ok, bind_ok] at hq
        by_cases hshort : rem < 8#usize
        · simp only [hshort, ↓reduceIte] at hq
          have heq := Option.some.inj (Library.ok_inj hq)
          subst heq
          simp only [Slice.len_val] at hlt
          omega
        · simp only [hshort, ↓reduceIte] at hq
          have h8le : at_.val + 8 ≤ p.length := by scalar_tac
          obtain ⟨q1, hq1_ok, hq1v⟩ := Library.ok_of_spec
            (Usize.add_spec (x := at_) (y := 8#usize) (by scalar_tac))
          rw [hq1_ok, bind_ok] at hq
          have heq := Option.some.inj (Library.ok_inj hq)
          subst heq
          have hqeq : q1.val = at_.val + 8 := by scalar_tac
          have hkind_b : kind.val = byte p.val at_.val := by
            rw [hkind_e, byte_eq_getElem p.val at_.val hatlt]
          have herr := (is_error_true_iff pr kind).mp hbe_ok
          rw [icmp_eq, icmpv6_eq] at hbi
          refine ⟨hu.upper_eq, hqeq, (by have := hu.at_even; omega), hlt, ?_⟩
          rcases hu.version with ⟨his4, _, _, _, _⟩ | ⟨hnot4, _, _, _⟩
          · have h4d : p.val[0]!.val / 16 = 4 := by rw [← byte_eq_getElem! p.val 0 (by omega)]; exact his4
            rw [ite_eq_left h4d] at hbi
            have hpr1 : pr = 1#u8 := of_decide_eq_true hbi.symm
            rw [ite_eq_left hpr1] at herr
            rw [ite_eq_left his4, ← hkind_b]
            exact ⟨(by rw [hpr1]; rfl), herr⟩
          · have hne4 : p.val[0]!.val / 16 ≠ 4 := by rw [← byte_eq_getElem! p.val 0 (by omega)]; exact hnot4
            rw [ite_eq_right hne4] at hbi
            have hpr58 : pr = 58#u8 := of_decide_eq_true hbi.symm
            have hne1 : pr ≠ 1#u8 := by rw [hpr58]; decide
            rw [ite_eq_right hne1] at herr
            rw [ite_eq_right hnot4, ← hkind_b]
            exact ⟨(by rw [hpr58]; rfl), herr⟩

/-- Exact facts when `flows.speaker p` returns `(at_, .Here pr qat)`. -/
structure SpeakerHerePost (p : Slice U8) (at_ : Usize) (pr : U8) (qat : Usize) : Prop where
  direct : at_ = 0#usize → flows.upper p = ok (.Here pr qat)
  quoted : at_ ≠ 0#usize →
    ∃ outerPr outerStart,
      flows.upper p = ok (.Here outerPr outerStart) ∧
      QuoteOfHerePost p outerPr outerStart at_ ∧
      (IsV4 p.val ↔ IsV4 (p.val.drop at_.val)) ∧
      ∀ s : Slice U8, s.val = p.val.drop at_.val → flows.upper s = ok (.Here pr qat)

private theorem slice_eq {a b : Slice U8} (h : a.val = b.val) : a = b :=
  (Slice.eq_iff a b).mpr h

private theorem slice_index_range_from_val {p s : Slice U8} {q : Usize}
    (hle : q.val ≤ p.length)
    (h : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice U8) p
      { start := q } = ok s) :
    s.val = p.val.drop q.val := by
  have hsp : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice U8) p
      { start := q } ⦃ s' => s'.val = p.val.drop q.val ⦄ := by
    step as ⟨s', hs', _⟩
    exact hs'
  obtain ⟨s', hs'_ok, hs'_val⟩ := Library.ok_of_spec hsp
  obtain rfl := Library.ok_inj (h.symm.trans hs'_ok)
  exact hs'_val

theorem speaker_here_spec (hlen : RouterProofs.Flows.HeaderLenSpec) {p : Slice U8}
    {at_ : Usize} {pr : U8} {qat : Usize}
    (hsp : flows.speaker p = ok (at_, .Here pr qat)) :
    SpeakerHerePost p at_ pr qat := by
  have hp_vl : p.val.length = p.length := rfl
  unfold flows.speaker at hsp
  obtain ⟨u0, hu0_ok, hu0⟩ := RouterProofs.Flows.upper_ok hlen p
  rw [hu0_ok, bind_ok] at hsp
  obtain ⟨oq, hoq_ok, hoq⟩ := Library.ok_of_spec (RouterProofs.Flows.quote_of_spec p u0 hu0)
  rw [hoq_ok, bind_ok] at hsp
  cases oq with
  | none =>
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hsp
    exact ⟨fun _ => hu0_ok, fun h => absurd rfl h⟩
  | some q =>
    obtain ⟨h20, hle, h28, _⟩ := hoq q rfl
    have hq_outer : ∃ outerPr outerStart, u0 = .Here outerPr outerStart := by
      cases u0 with
      | Here op os => exact ⟨op, os, rfl⟩
      | Elsewhere _ => unfold flows.quote_of at hoq_ok; cases Library.ok_inj hoq_ok
      | Hidden => unfold flows.quote_of at hoq_ok; cases Library.ok_inj hoq_ok
    obtain ⟨outerPr, outerStart, rfl⟩ := hq_outer
    dsimp only at hsp
    by_cases hlt : q < Slice.len p
    · simp only [hlt, ↓reduceIte] at hsp
      have hlt' : q.val < p.length := by scalar_tac
      have h0 : 0 < p.length := by omega
      obtain ⟨ba, hba_ok, hba⟩ := Library.ok_of_spec (Slice.index_usize_spec p q hlt')
      rw [hba_ok, bind_ok] at hsp
      obtain ⟨va, hva_ok, hva, _⟩ := Library.ok_of_spec
        (U8.ShiftRight_IScalar_spec (x := ba) (y := 4#i32) (by decide) (by decide))
      rw [hva_ok, bind_ok] at hsp
      obtain ⟨b0, hb0_ok, hb0⟩ := Library.ok_of_spec (Slice.index_usize_spec p 0#usize h0)
      rw [hb0_ok, bind_ok] at hsp
      obtain ⟨v0, hv0_ok, hv0, _⟩ := Library.ok_of_spec
        (U8.ShiftRight_IScalar_spec (x := b0) (y := 4#i32) (by decide) (by decide))
      rw [hv0_ok, bind_ok] at hsp
      by_cases hne : (va != v0) = true
      · rw [ite_eq_left hne] at hsp
        obtain ⟨_, hcontra⟩ := Library.ok_pair_inj hsp
        cases hcontra
      · rw [ite_eq_right hne] at hsp
        obtain ⟨s, hs_ok, hsp⟩ := Library.bind_ok_inv hsp
        have hs_val := slice_index_range_from_val hle hs_ok
        obtain ⟨u1, hu1_ok, _⟩ := RouterProofs.Flows.upper_ok hlen s
        rw [hu1_ok, bind_ok] at hsp
        obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hsp
        have hqpost := quote_of_here_spec hlen hu0_ok hoq_ok hlt'
        have hqne0 : q ≠ 0#usize := by
          intro hz
          have := h28 hlt'
          have : q.val = 0 := by rw [hz]; rfl
          omega
        have hveq : IsV4 p.val ↔ IsV4 (p.val.drop q.val) := by
          have hv_eq : va = v0 := by by_contra hc; exact hne (bne_iff_ne.mpr hc)
          have h16 : 2 ^ (4#i32).toNat = 16 := by decide
          have hva' : va.val = byte (p.val.drop q.val) 0 / 16 := by
            rw [hva, hba, Nat.shiftRight_eq_div_pow, h16,
              byte_eq_getElem (p.val.drop q.val) 0 (by rw [List.length_drop]; omega)]
            simp only [List.getElem_drop, Nat.add_zero]
          have hv0' : v0.val = byte p.val 0 / 16 := by
            rw [hv0, hb0, Nat.shiftRight_eq_div_pow, h16, byte_eq_getElem p.val 0 h0]
            rfl
          unfold IsV4
          rw [← hv0', ← hva', hv_eq]
        refine ⟨fun hz => absurd hz hqne0, fun _ => ⟨outerPr, outerStart, hu0_ok, hqpost, hveq, ?_⟩⟩
        intro s' hs'
        have : s' = s := slice_eq (hs'.trans hs_val.symm)
        rw [this]; exact hu1_ok
    · simp only [hlt, ↓reduceIte] at hsp
      have hge : p.length ≤ q.val := by scalar_tac
      obtain ⟨s, hs_ok, hsp⟩ := Library.bind_ok_inv hsp
      have hs_val := slice_index_range_from_val hle hs_ok
      obtain ⟨u1, hu1_ok, hu1⟩ := RouterProofs.Flows.upper_ok hlen s
      rw [hu1_ok, bind_ok] at hsp
      obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hsp
      have hsempty : s.length = 0 := by
        show s.val.length = 0
        rw [hs_val, List.length_drop]; omega
      exfalso
      rcases hu1 with ⟨h20s, _⟩ | ⟨h40s, _⟩ <;> omega

end RouterProofs.Contained.Flows
