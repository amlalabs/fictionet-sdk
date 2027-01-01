import CidrFacts
import RouterProofs.Contained.Packets.Kinds
import RouterProofs.Contained.Ways.Ports
import RouterProofs.Effect.Routes.Blocks
import RouterProofs.Effect.Table.IsLive
import RouterProofs.Effect.Table.RouteFor

/-! # IPv4 longest-prefix lookup and shared prefix-key helpers

Bridges `RouterAccept.Covers` to the `(family, prefix_len, masked_network)`
sort key, proves `Table::leads_match` against `RouterAccept.View.Leads`, and
proves the exact IPv4 lookup specification `route_for_v4_loop_spec`. -/

open Aeneas Aeneas.Std Result fictionet_router RouterAccept

set_option autoImplicit false

namespace RouterProofs.Contained.Ways

/-! ## Prefix-mask equivalence with `RouterAccept.Covers` -/

private theorem ipMask4_bit {n : Nat} (hn : n ≤ 32) (i : Nat) :
    (IpLayerHost.maskOf n).getLsbD i = decide (32 - n ≤ i ∧ i < 32) := by
  unfold IpLayerHost.maskOf RfcFormIpReading.ipMask4
  by_cases h0 : n = 0
  · subst h0; simp only [↓reduceIte, BitVec.getLsbD_zero]; symm; exact decide_eq_false (by omega)
  · simp only [h0, ↓reduceIte]
    by_cases h32 : 32 ≤ n
    · have heq : n = 32 := by omega
      subst heq; simp only [le_refl, ↓reduceIte, BitVec.getLsbD_allOnes, Nat.sub_self, Nat.zero_le, true_and]
    · simp only [h32, ↓reduceIte, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_allOnes]
      by_cases hi1 : i < 32
      · by_cases hi2 : 32 - n ≤ i
        · simp [hi1, hi2, show ¬ (i < 32 - n) by omega, show i - (32 - n) < 32 by omega]
        · simp [hi1, hi2, show i < 32 - n by omega]
      · simp [hi1]

private theorem ipMask6_bit {n : Nat} (hn : n ≤ 128) (i : Nat) :
    (IpLayerHost.mask6Of n).getLsbD i = decide (128 - n ≤ i ∧ i < 128) := by
  unfold IpLayerHost.mask6Of RfcFormIpReading.ipMask6
  by_cases h0 : n = 0
  · subst h0; simp only [↓reduceIte, BitVec.getLsbD_zero]; symm; exact decide_eq_false (by omega)
  · simp only [h0, ↓reduceIte]
    by_cases h128 : 128 ≤ n
    · have heq : n = 128 := by omega
      subst heq; simp only [le_refl, ↓reduceIte, BitVec.getLsbD_allOnes, Nat.sub_self, Nat.zero_le, true_and]
    · simp only [h128, ↓reduceIte, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_allOnes]
      by_cases hi1 : i < 128
      · by_cases hi2 : 128 - n ≤ i
        · simp [hi1, hi2, show ¬ (i < 128 - n) by omega, show i - (128 - n) < 128 by omega]
        · simp [hi1, hi2, show i < 128 - n by omega]
      · simp [hi1]

private theorem bv_and_mask_eq_iff_div {w n : Nat} (m : BitVec w)
    (hm : ∀ i, m.getLsbD i = decide (w - n ≤ i ∧ i < w)) (x y : BitVec w) :
    (x &&& m).toNat = (y &&& m).toNat ↔ x.toNat / 2 ^ (w - n) = y.toNat / 2 ^ (w - n) := by
  constructor
  · intro heq
    apply Nat.eq_of_testBit_eq
    intro j
    rw [← Nat.shiftRight_eq_div_pow, ← Nat.shiftRight_eq_div_pow,
      Nat.testBit_shiftRight, Nat.testBit_shiftRight]
    by_cases hlt : w - n + j < w
    · have hb := congrArg (fun k => k.testBit (w - n + j)) heq
      change (x &&& m).getLsbD (w - n + j) = (y &&& m).getLsbD (w - n + j) at hb
      rw [BitVec.getLsbD_and, BitVec.getLsbD_and, hm (w - n + j)] at hb
      simp only [hlt, show w - n ≤ w - n + j by omega, and_self, decide_true, Bool.and_true] at hb
      exact hb
    · have hpow : 2 ^ w ≤ 2 ^ (w - n + j) := Nat.pow_le_pow_right (by decide) (by omega)
      rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le x.isLt hpow),
          Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le y.isLt hpow)]
  · intro hdiv
    apply Nat.eq_of_testBit_eq
    intro i
    change (x &&& m).getLsbD i = (y &&& m).getLsbD i
    rw [BitVec.getLsbD_and, BitVec.getLsbD_and, hm i]
    by_cases hi : w - n ≤ i ∧ i < w
    · simp only [hi, and_self, decide_true, Bool.and_true]
      have h := congrArg (fun k => k.testBit (i - (w - n))) hdiv
      rw [← Nat.shiftRight_eq_div_pow, ← Nat.shiftRight_eq_div_pow,
        Nat.testBit_shiftRight, Nat.testBit_shiftRight,
        show w - n + (i - (w - n)) = i by omega] at h
      exact h
    · have hf : decide (w - n ≤ i ∧ i < w) = false := decide_eq_false hi
      simp only [hf, Bool.and_false]

private theorem covers_eq_div' {net a : Octets} {n : Nat} (hlen : net.length = a.length) :
    Covers net n a ↔
      n ≤ 8 * a.length ∧
      Wire.beNat a / 2 ^ (8 * a.length - n) = Wire.beNat net / 2 ^ (8 * a.length - n) := by
  have hltA : Wire.beNat a < 2 ^ (8 * a.length) := by
    have h := Wire.beNat_lt a
    rwa [show (256 : Nat) = 2 ^ 8 by rfl, ← Nat.pow_mul] at h
  have hltN : Wire.beNat net < 2 ^ (8 * a.length) := by
    have h := Wire.beNat_lt net
    rw [hlen] at h
    rwa [show (256 : Nat) = 2 ^ 8 by rfl, ← Nat.pow_mul] at h
  simp only [Covers, FictionetSpec.Router.Route.covers, hlen, true_and, Bool.and_eq_true,
    decide_eq_true_eq, beq_iff_eq, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hltA, Nat.mod_eq_of_lt hltN]

/-- An IPv4 route covers `.V4 bytes` iff its address is IPv4, its length is
`≤ 32`, and its `entryKey` matches `(0, len, (addr &&& maskOf len).toNat)`. -/
theorem covers_v4_iff_key (e : RouteBy) (bytes : Array U8 4#usize) :
    Covers (octetsOf e.2.cidr.address) e.2.cidr.length.val (addrOctets (.V4 bytes)) ↔
      e.2.cidr.length.val ≤ 32 ∧
      Routes.entryKey e =
        (0, e.2.cidr.length.val,
          ((core.num.U32.from_be_bytes bytes).bv &&& IpLayerHost.maskOf e.2.cidr.length.val).toNat) := by
  cases haddr : e.2.cidr.address with
  | V6 bb =>
    constructor
    · intro hc
      have hlen := hc.1
      have h4 : (4#usize).val = 4 := rfl
      have h16 : (16#usize).val = 16 := rfl
      simp only [octetsOf, addrOctets, bb.property, bytes.property, h4, h16] at hlen
      omega
    · rintro ⟨_, hkey⟩
      simp [Routes.entryKey, Routes.routeKey, haddr] at hkey
  | V4 aa =>
    have hlen : (octetsOf (.V4 aa)).length = (addrOctets (.V4 bytes)).length := by
      simp [octetsOf, addrOctets, aa.property, bytes.property]
    rw [covers_eq_div' hlen]
    have h8 : 8 * (addrOctets (.V4 bytes)).length = 32 := by simp [addrOctets, bytes.property]
    rw [h8]
    have hbeA : (core.num.U32.from_be_bytes aa).bv.toNat = Wire.beNat aa.val :=
      CodecMeaning.u32_from_be_bytes aa
    have hbeB : (core.num.U32.from_be_bytes bytes).bv.toNat = Wire.beNat bytes.val :=
      CodecMeaning.u32_from_be_bytes bytes
    simp only [Routes.entryKey, Routes.routeKey, haddr, Prod.mk.injEq, true_and, octetsOf, addrOctets]
    constructor
    · rintro ⟨hn32, hdiv⟩
      refine ⟨hn32, ?_⟩
      exact (bv_and_mask_eq_iff_div (IpLayerHost.maskOf e.2.cidr.length.val)
        (ipMask4_bit hn32) _ _).mpr (by rw [hbeA, hbeB]; exact hdiv.symm)
    · rintro ⟨hn32, hmask⟩
      refine ⟨hn32, ?_⟩
      have hdiv := (bv_and_mask_eq_iff_div (IpLayerHost.maskOf e.2.cidr.length.val)
        (ipMask4_bit hn32) _ _).mp hmask
      rw [hbeA, hbeB] at hdiv
      exact hdiv.symm

/-- An IPv6 route covers `.V6 bytes` iff its address is IPv6, its length is
`≤ 128`, and its `entryKey` matches `(1, len, (addr &&& mask6Of len).toNat)`. -/
theorem covers_v6_iff_key (e : RouteBy) (bytes : Array U8 16#usize) :
    Covers (octetsOf e.2.cidr.address) e.2.cidr.length.val (addrOctets (.V6 bytes)) ↔
      e.2.cidr.length.val ≤ 128 ∧
      Routes.entryKey e =
        (1, e.2.cidr.length.val,
          ((core.num.U128.from_be_bytes bytes).bv &&& IpLayerHost.mask6Of e.2.cidr.length.val).toNat) := by
  cases haddr : e.2.cidr.address with
  | V4 aa =>
    constructor
    · intro hc
      have hlen := hc.1
      have h4 : (4#usize).val = 4 := rfl
      have h16 : (16#usize).val = 16 := rfl
      simp only [octetsOf, addrOctets, aa.property, bytes.property, h4, h16] at hlen
      omega
    · rintro ⟨_, hkey⟩
      simp [Routes.entryKey, Routes.routeKey, haddr] at hkey
  | V6 bb =>
    have hlen : (octetsOf (.V6 bb)).length = (addrOctets (.V6 bytes)).length := by
      simp [octetsOf, addrOctets, bb.property, bytes.property]
    rw [covers_eq_div' hlen]
    have h8 : 8 * (addrOctets (.V6 bytes)).length = 128 := by simp [addrOctets, bytes.property]
    rw [h8]
    have hbeB : (core.num.U128.from_be_bytes bb).bv.toNat = Wire.beNat bb.val :=
      CodecMeaning.u128_from_be_bytes bb
    have hbeA : (core.num.U128.from_be_bytes bytes).bv.toNat = Wire.beNat bytes.val :=
      CodecMeaning.u128_from_be_bytes bytes
    simp only [Routes.entryKey, Routes.routeKey, haddr, Prod.mk.injEq, true_and, octetsOf, addrOctets]
    constructor
    · rintro ⟨hn128, hdiv⟩
      refine ⟨hn128, ?_⟩
      exact (bv_and_mask_eq_iff_div (IpLayerHost.mask6Of e.2.cidr.length.val)
        (ipMask6_bit hn128) _ _).mpr (by rw [hbeB, hbeA]; exact hdiv.symm)
    · rintro ⟨hn128, hmask⟩
      refine ⟨hn128, ?_⟩
      have hdiv := (bv_and_mask_eq_iff_div (IpLayerHost.mask6Of e.2.cidr.length.val)
        (ipMask6_bit hn128) _ _).mp hmask
      rw [hbeB, hbeA] at hdiv
      exact hdiv.symm

/-! ## Lexicographic key helper on `Nat × Nat × Nat` -/

def routeKeyLtNat (a b : Nat × Nat × Nat) : Prop :=
  a.1 < b.1 ∨ (a.1 = b.1 ∧ (a.2.1 < b.2.1 ∨ (a.2.1 = b.2.1 ∧ a.2.2 < b.2.2)))

instance : DecidableRel routeKeyLtNat := fun a b => by
  unfold routeKeyLtNat; infer_instance

def routeKeyLeNat (a b : Nat × Nat × Nat) : Prop := ¬ routeKeyLtNat b a

theorem routeKeyLtNat_irrefl (a : Nat × Nat × Nat) : ¬ routeKeyLtNat a a := by
  unfold routeKeyLtNat; omega

theorem routeKeyLtNat_of_le_of_lt {a b c : Nat × Nat × Nat}
    (hab : routeKeyLeNat a b) (hbc : routeKeyLtNat b c) : routeKeyLtNat a c := by
  unfold routeKeyLeNat routeKeyLtNat at *; omega

theorem routeKeyLeNat_trans {a b c : Nat × Nat × Nat}
    (hab : routeKeyLeNat a b) (hbc : routeKeyLeNat b c) : routeKeyLeNat a c := by
  unfold routeKeyLeNat routeKeyLtNat at *; omega

theorem routeKeyLtNat_of_le_ne {a b : Nat × Nat × Nat}
    (hab : routeKeyLeNat a b) (hne : a ≠ b) : routeKeyLtNat a b := by
  rcases a with ⟨a1, a2, a3⟩; rcases b with ⟨b1, b2, b3⟩
  unfold routeKeyLeNat routeKeyLtNat at *
  by_contra hc
  exact hne (Prod.ext (by omega) (Prod.ext (by omega) (by omega)))

/-! ## `Table::leads_match` semantic specification -/

private theorem is_live_eq_inForce' (port : Usize) (route : fictionet_net.iface.types.Route)
    (now : fictionet_stack.time.Instant) :
    table.is_live route now = ok (inForce now (port, route)) := by
  rw [Table.is_live_eq]; unfold inForce
  cases route.expires_at with
  | none => rfl
  | some end_ => congr 1

section RouteForV4Specs

variable {Ports RouteStore D R : Type}
  {portRoom : room.Room Ports (interface.Port D)}
  {portsIn : Ports → List (interface.Port D)}
  {routeRoom : room.Room RouteStore RouteBy}
  {routesIn : RouteStore → List RouteBy}
  {v : View R}

theorem table_leads_match_spec (hPorts : Keeps portRoom portsIn) (t : table.Table Ports RouteStore)
    (hrel : PortsAddrsRel (portsIn t.ports) v) (htime : t.now = v.now)
    (port : Usize) (route : fictionet_net.iface.types.Route)
    (to_ : fictionet_core.addresses.Address) :
    ∃ b, table.Table.leads_match portRoom routeRoom t port route to_ = ok b ∧
      (b = true ↔
        inForce v.now (port, route) = true ∧
        (∃ set, v.At port.val set) ∧
        (octetsOf route.via_router).length = (addrOctets to_).length) := by
  have ha1o : Packets.addrOctets route.via_router = octetsOf route.via_router := by
    cases route.via_router <;> rfl
  have hao : Packets.addrOctets to_ = addrOctets to_ := by cases to_ <;> rfl
  unfold table.Table.leads_match
  rw [Packets.same_family_spec, bind_ok]
  by_cases hfl : (octetsOf route.via_router).length = (addrOctets to_).length
  · have hfd : decide ((Packets.addrOctets route.via_router).length = (Packets.addrOctets to_).length) = true := by
      rw [ha1o, hao]; exact decide_eq_true hfl
    simp only [hfd, ↓reduceIte, is_live_eq_inForce' port, htime, bind_ok]
    cases hinf : inForce v.now (port, route) with
    | false => exact ⟨false, rfl, ⟨(fun h => by cases h), (fun ⟨hi, _⟩ => by cases hi)⟩⟩
    | true =>
      simp only [↓reduceIte]
      obtain ⟨o, ho, hsome, hnone⟩ := table_port_spec hPorts routeRoom t hrel port
      refine ⟨core.option.Option.is_some o, (by rw [ho, bind_ok]), ?_⟩
      cases o with
      | none =>
        simp only [core.option.Option.is_some, Option.isSome_none, Bool.false_eq_true, false_iff]
        rintro ⟨_, ⟨set, hat⟩, _⟩; exact hnone.mp rfl set hat
      | some used =>
        simp only [core.option.Option.is_some, Option.isSome_some, true_iff]
        obtain ⟨set, hat, _⟩ := hsome used rfl
        exact ⟨trivial, ⟨set, hat⟩, hfl⟩
  · have hfd : decide ((Packets.addrOctets route.via_router).length = (Packets.addrOctets to_).length) = false := by
      rw [ha1o, hao]; exact decide_eq_false hfl
    exact ⟨false, (by simp only [hfd, Bool.false_eq_true, ↓reduceIte]),
      ⟨(fun h => by cases h), (fun ⟨_, _, hlen⟩ => (hfl hlen).elim)⟩⟩

/-! ## IPv4 binary search, block scan, and bitset scan -/

private theorem v4_key_lt_spec (e : RouteBy) (len : U8) (mask target : U32)
    (hv4 : Routes.isV4Addr e.2.cidr.address = true)
    (hmask : mask.bv = IpLayerHost.maskOf len.val) :
    table.v4_key_lt e.2.cidr len mask target =
      ok (decide (routeKeyLtNat (Routes.entryKey e) (0, len.val, target.val))) := by
  unfold table.v4_key_lt
  simp only [CidrFacts.length_eq, bind_ok]
  cases ha : e.2.cidr.address with
  | V6 _ => rw [ha] at hv4; cases hv4
  | V4 b =>
    by_cases hlen : e.2.cidr.length = len
    · simp only [hlen, ↓reduceIte, CidrFacts.address_eq, ha, lift, bind_ok, ok.injEq]
      have hbv : ((core.num.U32.from_be_bytes b) &&& mask).val =
          ((core.num.U32.from_be_bytes b).bv &&& IpLayerHost.maskOf len.val).toNat := by
        change ((core.num.U32.from_be_bytes b).bv &&& mask.bv).toNat = _; rw [hmask]
      change decide (((core.num.U32.from_be_bytes b) &&& mask).val < target.val) = _
      rw [hbv]
      unfold routeKeyLtNat Routes.entryKey Routes.routeKey
      simp only [ha, hlen, Nat.lt_irrefl, false_or, true_and]
    · simp only [hlen, ↓reduceIte, ok.injEq]
      have hne : e.2.cidr.length.val ≠ len.val := fun h => hlen (UScalar.eq_of_val_eq h)
      unfold routeKeyLtNat Routes.entryKey Routes.routeKey
      simp only [ha, Nat.lt_irrefl, false_or, true_and, hne, false_and, or_false]
      rfl

private theorem lower_bound_v4_loop_spec
    (routes : Slice RouteBy) (end_ : Usize) (len : U8) (mask target : U32)
    (hend : end_.val ≤ routes.length)
    (hSorted : routes.val.Pairwise Routes.entryKeyLe)
    (hAllV4 : ∀ (i : Nat) (hi_ : i < end_.val),
      Routes.isV4Addr (routes.val[i]'(Nat.lt_of_lt_of_le hi_ hend)).2.cidr.address = true)
    (hmask : mask.bv = IpLayerHost.maskOf len.val)
    (lo hi : Usize) (hlo : lo.val ≤ hi.val) (hhi : hi.val ≤ end_.val)
    (hLeft : ∀ (i : Nat) (hi_ : i < lo.val),
      routeKeyLtNat (Routes.entryKey (routes.val[i]'(by show i < routes.length; omega))) (0, len.val, target.val))
    (hRight : ∀ (i : Nat) (hi_ : hi.val ≤ i ∧ i < end_.val),
      routeKeyLeNat (0, len.val, target.val) (Routes.entryKey (routes.val[i]'(by show i < routes.length; omega)))) :
    ∃ at_ : Usize, table.Table.lower_bound_v4_loop routes len mask target lo hi = ok at_ ∧
      ∃ _ : at_.val ≤ end_.val,
      (∀ (i : Nat) (hi_ : i < at_.val),
        routeKeyLtNat (Routes.entryKey (routes.val[i]'(by show i < routes.length; omega))) (0, len.val, target.val)) ∧
      (∀ (i : Nat) (hi_ : at_.val ≤ i ∧ i < end_.val),
        routeKeyLeNat (0, len.val, target.val) (Routes.entryKey (routes.val[i]'(by show i < routes.length; omega)))) := by
  have hrl : routes.val.length = routes.length := rfl
  generalize hk : hi.val - lo.val = k
  induction k using Nat.strong_induction_on generalizing lo hi with
  | _ k ih =>
    by_cases hlt : lo.val < hi.val
    · have hlt_u : lo < hi := by scalar_tac
      obtain ⟨diff, hdiff, hdiffv⟩ := Library.ok_of_spec (Usize.sub_spec (x := hi) (y := lo) (by scalar_tac))
      obtain ⟨half, hhalf, hhalfv⟩ := Library.ok_of_spec (Usize.div_spec (x := diff) (y := 2#usize) (by decide))
      have hd_eq : diff.val = hi.val - lo.val := by scalar_tac
      have hh_eq : half.val = diff.val / 2 := by scalar_tac
      have hhi_max : hi.val ≤ Usize.max := by
        rcases System.Platform.numBits_eq with h | h <;> have := hi.hBounds <;>
          simp [Usize.max, Usize.numBits, h] at this ⊢ <;> omega
      have hmid_le : lo.val + half.val ≤ Usize.max := by omega
      obtain ⟨mid, hmid, hmidv⟩ := Library.ok_of_spec (Usize.add_spec (x := lo) (y := half) hmid_le)
      have hmid_eq : mid.val = lo.val + (hi.val - lo.val) / 2 := by
        have hm : mid.val = lo.val + half.val := by scalar_tac
        omega
      obtain ⟨⟨port, r⟩, hidx, hr_eq⟩ := Library.ok_of_spec (Slice.index_usize_spec routes mid (by omega))
      have hv4m : Routes.isV4Addr (port, r).2.cidr.address = true := by
        rw [hr_eq]; exact hAllV4 mid.val (by omega)
      have hklt := v4_key_lt_spec (port, r) len mask target hv4m hmask
      by_cases hlt_m : routeKeyLtNat (Routes.entryKey (port, r)) (0, len.val, target.val)
      · have hlo1_le : mid.val + 1 ≤ Usize.max := by omega
        obtain ⟨lo1, hlo1, hlo1v⟩ := Library.ok_of_spec (Usize.add_spec (x := mid) (y := 1#usize) hlo1_le)
        have hlo1_eq : lo1.val = mid.val + 1 := by
          have h1 : (1#usize : Usize).val = 1 := rfl; omega
        have hLeft' : ∀ (i : Nat) (hi_ : i < lo1.val),
            routeKeyLtNat (Routes.entryKey (routes.val[i]'(by show i < routes.length; omega))) (0, len.val, target.val) := by
          intro i hi_
          by_cases him : i < mid.val
          · have hpw := List.pairwise_iff_getElem.mp hSorted i mid.val (by omega) (by omega) him
            rw [← hr_eq] at hpw
            exact routeKeyLtNat_of_le_of_lt hpw hlt_m
          · have hieq : i = mid.val := by omega
            subst hieq; simpa [← hr_eq] using hlt_m
        obtain ⟨at_, hrec, h1, h2, h3⟩ := ih (hi.val - lo1.val) (by omega) lo1 hi (by omega) hhi hLeft' hRight rfl
        refine ⟨at_, ?_, h1, h2, h3⟩
        rw [table.Table.lower_bound_v4_loop]
        simp only [hlt_u, ↓reduceIte, hdiff, hhalf, hmid, hidx, bind_ok, uncurry_apply_pair,
          hklt, decide_eq_true hlt_m, hlo1]
        exact hrec
      · have hge_m : routeKeyLeNat (0, len.val, target.val) (Routes.entryKey (port, r)) := hlt_m
        have hRight' : ∀ (i : Nat) (hi_ : mid.val ≤ i ∧ i < end_.val),
            routeKeyLeNat (0, len.val, target.val) (Routes.entryKey (routes.val[i]'(by show i < routes.length; omega))) := by
          intro i hi_
          by_cases him : mid.val < i
          · have hpw := List.pairwise_iff_getElem.mp hSorted mid.val i (by omega) (by omega) him
            rw [← hr_eq] at hpw
            exact routeKeyLeNat_trans hge_m hpw
          · have hieq : i = mid.val := by omega
            subst hieq; simpa [← hr_eq] using hge_m
        obtain ⟨at_, hrec, h1, h2, h3⟩ := ih (mid.val - lo.val) (by omega) lo mid (by omega) (by omega) hLeft hRight' rfl
        refine ⟨at_, ?_, h1, h2, h3⟩
        rw [table.Table.lower_bound_v4_loop]
        simp only [hlt_u, ↓reduceIte, hdiff, hhalf, hmid, hidx, bind_ok, uncurry_apply_pair,
          hklt, decide_eq_false hlt_m, Bool.false_eq_true]
        exact hrec
    · have hlt_u : ¬ (lo < hi) := by scalar_tac
      have heq : lo.val = hi.val := by omega
      refine ⟨lo, ?_, by omega, hLeft, fun i hi_ => hRight i (by omega)⟩
      rw [table.Table.lower_bound_v4_loop]; simp only [hlt_u, ↓reduceIte]

private theorem find_v4_at_spec (hPorts : Keeps portRoom portsIn)
    (t : table.Table Ports RouteStore) (hrel : PortsAddrsRel (portsIn t.ports) v)
    (htime : t.now = v.now)
    (routes : Slice RouteBy) (hidx : Routes.RoutesIndexed v.routes routes.val t.index)
    (bytes : Array U8 4#usize) (len : U8) (hlen32 : len.val ≤ 32) :
    let addr := core.num.U32.from_be_bytes bytes
    let ktarget := (0, len.val, (addr.bv &&& IpLayerHost.maskOf len.val).toNat)
    ∃ o, table.Table.find_v4_at portRoom routeRoom t routes t.index.v4_end (.V4 bytes) addr len = ok o ∧
      (o = none → ∀ r, Routes.entryKey r = ktarget → ¬ v.Leads r (addrOctets (.V4 bytes))) ∧
      (∀ r, o = some r →
        v.Leads r (addrOctets (.V4 bytes)) ∧
        r.2.cidr.length.val = len.val ∧
        ∃ before after, v.routes = before ++ r :: after ∧
          ∀ r' ∈ before, Routes.entryKey r' = ktarget → ¬ v.Leads r' (addrOctets (.V4 bytes))) := by
  intro addr ktarget
  have hrl : routes.val.length = routes.length := rfl
  have hend : t.index.v4_end.val ≤ routes.length := by
    have := hidx.indexMatches.v4_end_le; omega
  have hAllV4 : ∀ (i : Nat) (hi : i < t.index.v4_end.val),
      Routes.isV4Addr (routes.val[i]'(by show i < routes.length; omega)).2.cidr.address = true :=
    fun i hi => (hidx.indexMatches.v4_end_iff i (by omega)).mp hi
  obtain ⟨mask, hmask, hmbv⟩ := Library.ok_of_spec (IpLayerHost.mask4_spec len)
  set target : U32 := addr &&& mask
  have htv : target.val = (addr.bv &&& IpLayerHost.maskOf len.val).toNat := by
    change (addr.bv &&& mask.bv).toNat = _; rw [hmbv]
  have hk_eq : (0, len.val, target.val) = ktarget := by rw [htv]
  obtain ⟨at0, hat0, hat0_le, hLt, hGe⟩ := lower_bound_v4_loop_spec routes t.index.v4_end
    len mask target hend hidx.stableSorted.isSorted hAllV4 hmbv
    0#usize t.index.v4_end (by scalar_tac) (Nat.le_refl _) (fun _ h => by scalar_tac) (fun _ h => by omega)
  have hscan : ∀ (at_ : Usize) (_ : at0.val ≤ at_.val) (_ : at_.val ≤ t.index.v4_end.val),
      (∀ (i : Nat) (hi : at0.val ≤ i ∧ i < at_.val),
        Routes.entryKey (routes.val[i]'(by omega)) = ktarget ∧
        ¬ v.Leads (routes.val[i]'(by omega)) (addrOctets (.V4 bytes))) →
      ∃ o, table.Table.find_v4_at_loop portRoom routeRoom t routes t.index.v4_end
          (.V4 bytes) len mask target at_ = ok o ∧
        (o = none → ∀ r, Routes.entryKey r = ktarget → ¬ v.Leads r (addrOctets (.V4 bytes))) ∧
        (∀ r, o = some r →
          v.Leads r (addrOctets (.V4 bytes)) ∧
          r.2.cidr.length.val = len.val ∧
          ∃ before after, v.routes = before ++ r :: after ∧
            ∀ r' ∈ before, Routes.entryKey r' = ktarget → ¬ v.Leads r' (addrOctets (.V4 bytes))) := by
    intro at_ hge0 hle_end hprev
    generalize hrem : t.index.v4_end.val - at_.val = rem
    induction rem generalizing at_ with
    | zero =>
      have heq_end : at_.val = t.index.v4_end.val := by omega
      have hge_u : ¬ (at_ < t.index.v4_end) := by
        show ¬ (at_.val < t.index.v4_end.val); omega
      refine ⟨none, by rw [table.Table.find_v4_at_loop]; simp only [hge_u, ↓reduceIte],
        ?_, fun _ h => by cases h⟩
      intro _ r hrk hleads
      have hmem : r ∈ routes.val := (hidx.mem_iff r).mpr hleads.1
      rw [List.mem_iff_getElem] at hmem
      obtain ⟨idx, hidx_lt, rfl⟩ := hmem
      by_cases hlt_end : idx < t.index.v4_end.val
      · by_cases hlt0 : idx < at0.val
        · have h := hLt idx hlt0
          rw [hk_eq, hrk] at h; exact routeKeyLtNat_irrefl _ h
        · exact (hprev idx (by omega)).2 hleads
      · have hv6 : Routes.isV4Addr (routes.val[idx]'hidx_lt).2.cidr.address = false := by
          cases hb : Routes.isV4Addr (routes.val[idx]'hidx_lt).2.cidr.address with
          | false => rfl
          | true => exact absurd ((hidx.indexMatches.v4_end_iff idx hidx_lt).mpr hb) hlt_end
        cases ha : (routes.val[idx]'hidx_lt).2.cidr.address with
        | V4 _ => rw [ha] at hv6; cases hv6
        | V6 _ => simp [Routes.entryKey, Routes.routeKey, ha, ktarget] at hrk
    | succ rem ih =>
      have hlt_end : at_.val < t.index.v4_end.val := by omega
      have hlt_u : at_ < t.index.v4_end := by
        show at_.val < t.index.v4_end.val; omega
      obtain ⟨⟨port, route⟩, hget, hr_eq⟩ := Library.ok_of_spec (Slice.index_usize_spec routes at_ (by omega))
      have hv4_cur : Routes.isV4Addr route.cidr.address = true := by
        have := hAllV4 at_.val hlt_end; rwa [← hr_eq] at this
      have hkey_eq_iff : (route.cidr.length = len ∧
          match route.cidr.address with
          | .V4 b => ((core.num.U32.from_be_bytes b) &&& mask) = target
          | .V6 _ => False) ↔ Routes.entryKey (port, route) = ktarget := by
        cases ha : route.cidr.address with
        | V6 _ => rw [ha] at hv4_cur; cases hv4_cur
        | V4 b =>
          simp only [Routes.entryKey, Routes.routeKey, ha, ktarget, Prod.mk.injEq, true_and]
          constructor
          · rintro ⟨rfl, hm⟩
            refine ⟨rfl, ?_⟩
            have h1 := congrArg UScalar.val hm
            change ((core.num.U32.from_be_bytes b).bv &&& mask.bv).toNat = target.val at h1
            rw [hmbv, htv] at h1; exact h1
          · rintro ⟨hlen_v, hm⟩
            have hlene : route.cidr.length = len := UScalar.eq_of_val_eq hlen_v
            subst hlene
            refine ⟨rfl, UScalar.eq_of_val_eq ?_⟩
            change ((core.num.U32.from_be_bytes b).bv &&& mask.bv).toNat = target.val
            rw [hmbv, htv]; exact hm
      have hstop_none : Routes.entryKey (port, route) ≠ ktarget →
          ∀ r, Routes.entryKey r = ktarget → ¬ v.Leads r (addrOctets (.V4 bytes)) := by
        intro hne r hrk hleads
        have hmem : r ∈ routes.val := (hidx.mem_iff r).mpr hleads.1
        rw [List.mem_iff_getElem] at hmem
        obtain ⟨j, hj_lt, rfl⟩ := hmem
        by_cases hj_end : j < t.index.v4_end.val
        · by_cases hj0 : j < at0.val
          · have h := hLt j hj0; rw [hk_eq, hrk] at h; exact routeKeyLtNat_irrefl _ h
          · by_cases hjat : j < at_.val
            · exact (hprev j (by omega)).2 hleads
            · have hge_at := hGe at_.val (by omega)
              rw [hk_eq, ← hr_eq] at hge_at
              have hlt_cur : routeKeyLtNat ktarget (Routes.entryKey (port, route)) :=
                routeKeyLtNat_of_le_ne hge_at hne.symm
              by_cases hjeq : j = at_.val
              · subst hjeq; rw [← hr_eq] at hrk; exact hne hrk
              · have hpw := List.pairwise_iff_getElem.mp hidx.stableSorted.isSorted at_.val j
                  (by omega) hj_lt (by omega)
                rw [← hr_eq] at hpw
                have hgt : routeKeyLtNat ktarget (Routes.entryKey (routes.val[j]'hj_lt)) := by
                  unfold Routes.entryKeyLe Routes.entryKey Routes.routeKeyLe Routes.routeKeyLt routeKeyLtNat at *
                  omega
                rw [hrk] at hgt; exact routeKeyLtNat_irrefl _ hgt
        · have hv6 : Routes.isV4Addr (routes.val[j]'hj_lt).2.cidr.address = false := by
            cases hb : Routes.isV4Addr (routes.val[j]'hj_lt).2.cidr.address with
            | false => rfl
            | true => exact absurd ((hidx.indexMatches.v4_end_iff j hj_lt).mpr hb) hj_end
          cases ha : (routes.val[j]'hj_lt).2.cidr.address with
          | V4 _ => rw [ha] at hv6; cases hv6
          | V6 _ => simp [Routes.entryKey, Routes.routeKey, ha, ktarget] at hrk
      by_cases hne_len : route.cidr.length ≠ len
      · have hne_k : Routes.entryKey (port, route) ≠ ktarget := fun hk => hne_len (hkey_eq_iff.mpr hk).1
        have hbne : (route.cidr.length != len) = true := bne_iff_ne.mpr hne_len
        refine ⟨none, ?_, fun _ => hstop_none hne_k, fun _ h => by cases h⟩
        rw [table.Table.find_v4_at_loop]
        simp only [hlt_u, ↓reduceIte, hget, bind_ok, uncurry_apply_pair, CidrFacts.length_eq, hbne]
      · have heq_len : route.cidr.length = len := Classical.byContradiction hne_len
        have hbne_f : (route.cidr.length != len) = false := by simp [heq_len]
        have hsp_eq : table.v4_same_prefix route.cidr mask target =
            ok (decide (Routes.entryKey (port, route) = ktarget)) := by
          unfold table.v4_same_prefix
          simp only [CidrFacts.address_eq, bind_ok]
          cases ha : route.cidr.address with
          | V6 _ => rw [ha] at hv4_cur; cases hv4_cur
          | V4 b =>
            simp only [lift, bind_ok, ok.injEq]
            have hiff : ((core.num.U32.from_be_bytes b) &&& mask) = target ↔
                Routes.entryKey (port, route) = ktarget := by
              rw [← hkey_eq_iff, ha]; simp [heq_len]
            exact decide_eq_decide.mpr hiff
        by_cases hk_cur : Routes.entryKey (port, route) = ktarget
        · obtain ⟨b1, hb1, hb1_iff⟩ := table_leads_match_spec (routeRoom := routeRoom)
            hPorts t hrel htime port route (.V4 bytes)
          have hmem_v : (port, route) ∈ v.routes := by
            rw [← hidx.mem_iff, hr_eq]; exact List.getElem_mem (by omega)
          have hcov_cur : Covers (octetsOf route.cidr.address) route.cidr.length.val (addrOctets (.V4 bytes)) :=
            (covers_v4_iff_key (port, route) bytes).mpr ⟨by rw [heq_len]; exact hlen32, by rw [heq_len]; exact hk_cur⟩
          have hleads_iff : b1 = true ↔ v.Leads (port, route) (addrOctets (.V4 bytes)) :=
            hb1_iff.trans ⟨fun ⟨h1, h2, h3⟩ => ⟨hmem_v, h1, h2, hcov_cur, h3⟩,
              fun ⟨_, h1, h2, _, h3⟩ => ⟨h1, h2, h3⟩⟩
          cases b1 with
          | true =>
            have hleads_cur := hleads_iff.mp rfl
            have hsplit_v : ∃ before after, v.routes = before ++ (port, route) :: after ∧
                ∀ r' ∈ before, Routes.entryKey r' = ktarget → ¬ v.Leads r' (addrOctets (.V4 bytes)) := by
              have hfilt_eq : v.routes.filter (fun e => decide (Routes.entryKey e = ktarget)) =
                  (routes.val.take at_.val).filter (fun e => decide (Routes.entryKey e = ktarget)) ++
                  (port, route) :: (routes.val.drop (at_.val + 1)).filter (fun e => decide (Routes.entryKey e = ktarget)) := by
                rw [← hidx.stableSorted.stable ktarget]
                have hsp : routes.val = routes.val.take at_.val ++ (port, route) :: routes.val.drop (at_.val + 1) := by
                  rw [hr_eq, ← List.drop_eq_getElem_cons (by omega), List.take_append_drop]
                conv_lhs => rw [hsp]
                rw [List.filter_append, List.filter_cons, ite_eq_left (decide_eq_true hk_cur)]
              obtain ⟨before, after, hsp_v, hbef_v⟩ :=
                Routes.exists_split_of_filter_eq (p := fun e => decide (Routes.entryKey e = ktarget))
                  (P := fun e => v.Leads e (addrOctets (.V4 bytes))) hfilt_eq (by
                    intro x hx
                    rw [List.mem_filter] at hx
                    obtain ⟨hx_take, hx_k⟩ := hx
                    rw [List.mem_iff_getElem] at hx_take
                    obtain ⟨i, hi, rfl⟩ := hx_take
                    have hi_at : i < at_.val := by simp at hi; omega
                    rw [List.getElem_take]
                    by_cases hi0 : i < at0.val
                    · have h := hLt i hi0
                      have hk_i : Routes.entryKey (routes.val[i]'(by omega)) = ktarget := by
                        simpa [List.getElem_take] using hx_k
                      rw [hk_eq, hk_i] at h; exact (routeKeyLtNat_irrefl _ h).elim
                    · exact (hprev i (by omega)).2)
              exact ⟨before, after, hsp_v, fun r' hr' hk' => hbef_v r' hr' (decide_eq_true hk')⟩
            refine ⟨some (port, route), ?_, (fun h => by cases h), fun r hr => ?_⟩
            · rw [table.Table.find_v4_at_loop]
              simp only [hlt_u, ↓reduceIte, hget, bind_ok, uncurry_apply_pair, CidrFacts.length_eq, hbne_f,
                Bool.false_eq_true, hsp_eq, decide_eq_true hk_cur, hb1]
            · obtain rfl := Option.some.inj hr
              exact ⟨hleads_cur, by rw [heq_len], hsplit_v⟩
          | false =>
            have hnleads_cur : ¬ v.Leads (port, route) (addrOctets (.V4 bytes)) :=
              fun h => by have := hleads_iff.mpr h; cases this
            obtain ⟨at1, hat1, hat1v⟩ := Loop.loopIndex_next at_ t.index.v4_end hlt_end
            have hprev1 : ∀ (i : Nat) (hi : at0.val ≤ i ∧ i < at1.val),
                Routes.entryKey (routes.val[i]'(by omega)) = ktarget ∧
                ¬ v.Leads (routes.val[i]'(by omega)) (addrOctets (.V4 bytes)) := by
              intro i hi
              by_cases hilt : i < at_.val
              · exact hprev i (by omega)
              · have hieq : i = at_.val := by omega
                subst hieq; rw [← hr_eq]; exact ⟨hk_cur, hnleads_cur⟩
            obtain ⟨o, hrec, hnone, hsome⟩ := ih at1 (by omega) (by omega) hprev1 (by omega)
            refine ⟨o, ?_, hnone, hsome⟩
            rw [table.Table.find_v4_at_loop]
            simp only [hlt_u, ↓reduceIte, hget, bind_ok, uncurry_apply_pair, CidrFacts.length_eq, hbne_f,
              Bool.false_eq_true, hsp_eq, decide_eq_true hk_cur, hb1, hat1]
            exact hrec
        · exact ⟨none, (by rw [table.Table.find_v4_at_loop]; simp only [hlt_u, ↓reduceIte, hget, bind_ok,
            uncurry_apply_pair, CidrFacts.length_eq, hbne_f, Bool.false_eq_true, hsp_eq, decide_eq_false hk_cur]),
            (fun _ => hstop_none hk_cur), (fun _ h => by cases h)⟩
  obtain ⟨o, hloop, hnone, hsome⟩ := hscan at0 (Nat.le_refl _) hat0_le (fun _ h => by omega)
  refine ⟨o, ?_, hnone, hsome⟩
  unfold table.Table.find_v4_at
  simp only [hmask, bind_ok, lift, table.Table.lower_bound_v4]
  change (table.Table.lower_bound_v4_loop routes len mask target 0#usize t.index.v4_end >>=
    fun at_ => table.Table.find_v4_at_loop portRoom routeRoom t routes t.index.v4_end (.V4 bytes) len mask target at_) = ok o
  rw [hat0, bind_tc_ok, hloop]

theorem route_for_v4_loop_spec (hPorts : Keeps portRoom portsIn)
    (t : table.Table Ports RouteStore) (hrel : PortsAddrsRel (portsIn t.ports) v)
    (htime : t.now = v.now)
    (routes : Slice RouteBy) (hidx : Routes.RoutesIndexed v.routes routes.val t.index)
    (bytes : Array U8 4#usize) (lens : U64)
    (hlens_sub : ∀ n < 64, lens.bv.getLsbD n = true → n ≤ 32)
    (hlens_cov : ∀ r, v.Leads r (addrOctets (.V4 bytes)) → lens.bv.getLsbD r.2.cidr.length.val = true) :
    ∃ o, table.Table.route_for_v4_loop portRoom routeRoom t.ports t.routes
        t.index.v4_end t.index.v4_lens t.index.v6_lens_lo t.index.v6_lens_hi t.index.v6_len_128
        t.now t.expiry t.has_net t.waiting t.limit t.identification
        routes (.V4 bytes) (core.num.U32.from_be_bytes bytes) t.index.v4_end lens = ok o ∧
      (o = none → ∀ r, ¬ v.Leads r (addrOctets (.V4 bytes))) ∧
      (∀ r, o = some r → v.Longest r (addrOctets (.V4 bytes))) := by
  generalize hk : lens.val = k
  induction k using Nat.strong_induction_on generalizing lens with
  | _ k ih =>
    by_cases h0 : lens = 0#u64
    · refine ⟨none, ?_, ?_, fun _ h => by cases h⟩
      · rw [table.Table.route_for_v4_loop]
        simp only [h0, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      · intro _ r hlr
        have hbit := hlens_cov r hlr
        rw [h0] at hbit; simp at hbit
    · have hne : (lens != 0#u64) = true := bne_iff_ne.mpr h0
      obtain ⟨i, bit, m, hi, hbit, hm, _, hbit64, hlt, hclr, hhigh, hset⟩ :=
        Table.clear_top_bit_spec lens h0
      have hbit32 : bit.val ≤ 32 := hlens_sub bit.val hbit64 hset
      obtain ⟨o, ho, hnone, hsome⟩ := find_v4_at_spec (routeRoom := routeRoom)
        hPorts t hrel htime routes hidx bytes bit hbit32
      have ho' : table.Table.find_v4_at portRoom routeRoom
          ({ ports := t.ports, routes := t.routes,
             index := order.RouteIndex.mk t.index.v4_end t.index.v4_lens
               t.index.v6_lens_lo t.index.v6_lens_hi t.index.v6_len_128,
             now := t.now, expiry := t.expiry, has_net := t.has_net,
             waiting := t.waiting, limit := t.limit, identification := t.identification } : table.Table Ports RouteStore)
          routes t.index.v4_end (.V4 bytes) (core.num.U32.from_be_bytes bytes) bit = ok o := ho
      cases o with
      | some r =>
        obtain ⟨hlr, hlen_r, before, after, hsplit, hbef⟩ := hsome r rfl
        have hmax : ∀ r', v.Leads r' (addrOctets (.V4 bytes)) → r'.2.cidr.length.val ≤ bit.val := by
          intro r' hlr'
          have hcov' := (covers_v4_iff_key r' bytes).mp hlr'.2.2.2.1
          have hbit' := hlens_cov r' hlr'
          by_contra hgt
          have hf := hhigh r'.2.cidr.length.val (by omega) (by omega)
          rw [hf] at hbit'; cases hbit'
        refine ⟨some r, ?_, (fun h => by cases h), fun r1 hr1 => ?_⟩
        · rw [table.Table.route_for_v4_loop]
          simp only [hne, ↓reduceIte, lift, hi, ← hbit, hm, ho', bind_ok]
        · obtain rfl := Option.some.inj hr1
          refine ⟨hlr, fun r' hlr' => by rw [hlen_r]; exact hmax r' hlr', before, after, hsplit, ?_⟩
          intro r' hr' hlr'
          have hle' : r'.2.cidr.length.val ≤ bit.val := hmax r' hlr'
          have hne' : r'.2.cidr.length.val ≠ bit.val := by
            intro heq
            have hk' := (covers_v4_iff_key r' bytes).mp hlr'.2.2.2.1
            rw [heq] at hk'
            exact hbef r' hr' hk'.2 hlr'
          omega
      | none =>
        have hnone' := hnone rfl
        have hsub1 : ∀ n < 64, (lens &&& ~~~m).bv.getLsbD n = true → n ≤ 32 := by
          intro n hn hbn
          rw [hclr n hn, Bool.and_eq_true] at hbn
          exact hlens_sub n hn hbn.1
        have hcov1 : ∀ r, v.Leads r (addrOctets (.V4 bytes)) →
            (lens &&& ~~~m).bv.getLsbD r.2.cidr.length.val = true := by
          intro r hlr
          have hk_r := (covers_v4_iff_key r bytes).mp hlr.2.2.2.1
          rw [hclr r.2.cidr.length.val (by omega), Bool.and_eq_true, decide_eq_true_eq]
          refine ⟨hlens_cov r hlr, ?_⟩
          intro heq
          rw [heq] at hk_r
          exact hnone' r hk_r.2 hlr
        obtain ⟨res, hrec, hres_none, hres_some⟩ :=
          ih (lens &&& ~~~m).val (by omega) (lens &&& ~~~m) hsub1 hcov1 rfl
        refine ⟨res, ?_, hres_none, hres_some⟩
        rw [table.Table.route_for_v4_loop]
        simp only [hne, ↓reduceIte, lift, hi, ← hbit, hm, ho', bind_ok]
        exact hrec

end RouteForV4Specs

end RouterProofs.Contained.Ways
