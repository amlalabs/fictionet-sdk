import RouterProofs.Contained.Link.PlacesEthArriveNdWire
import RouterProofs.Contained.Link.PlacesLinkHeader
import LinkLayer.Effect.Arrive
import LinkLayer.Effect.LongestFrame
import LinkLayer.Effect.Ipv6Disabled
import LinkLayer.Lemmas.Nd.Core.Lengths
import LinkLayer.Lemmas.Receive.Envelope
import LinkLayer.Lemmas.Receive.Octets
import LinkEthDecode

/-! # Bidirectional `View.conflicts` and `View.listens6` bridges on `Places`

Connects the concrete Ethernet decode, IPv6 extension-header walk, `nd.Nd.listens`,
and `ndwire.read` decisions in `crates/layers/link` to `RouterAccept.View.conflicts`
and `RouterAccept.View.listens6` in both directions:
- forward (`conflicts = true`) on every `found_duplicate` path, and
- backward (`conflicts = false` for every non-duplicate `nd.Own` row) on every
  non-`found_duplicate` arrival path so `PlacesUntestedInv.non_duplicate_not_failed`
  is preserved across `Link::arrive`. -/

open Aeneas Aeneas.Std Result fictionet_router fictionet_layer_link RouterAccept
open RouterProofs.Effect.Places (PLink)
open RouterProofs.Effect.Interface (PlacesLinkInv)

set_option autoImplicit false

namespace RouterProofs.Contained.Link

/-! ## 1. `readFailed` membership and `PlacesLinkStateRel` wrappers -/

theorem readFailed_mem_own {R : Type} {p : Nat} {set : PortSet} {v : View R} {f : Octets} :
    ∀ x ∈ readFailed v p set f, x.1 = p → x.2 ∈ v.own p := by
  intro x hx _
  unfold readFailed at hx
  cases hm : set.device.medium with
  | Ip => rw [hm] at hx; cases hx
  | Ethernet =>
    rw [hm] at hx
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
    exact (List.mem_filter.mp ha).1

theorem anycast_not_mem_own {R : Type} {p : Nat} {set : PortSet} {v : View R} {s : PLink}
    {j : Nat} {o : nd.Own}
    (h : PlacesLinkStateRel p set v s) (heth : s.medium = .Ethernet)
    (hj : j < s.nd.own_len.val) (hget : s.nd.own.val[j]? = some o) (hany : o.anycast = true) :
    (core.num.U128.to_be_bytes o.address).val ∉ v.own p := by
  intro hmem
  obtain ⟨j', hj', o', hget', haddr', hna'⟩ := (h.own_inv heth).v6_mem (core.num.U128.to_be_bytes o.address) hmem
  rw [AddressOctets.u128_from_to] at haddr'
  by_cases hjj : j' = j
  · subst hjj; rw [hget] at hget'; obtain rfl := Option.some.inj hget'
    rw [hany] at hna'; cases hna'
  · exact (h.own_inv heth).own_nodup j' j hj' hj hjj o' o hget' hget haddr'

theorem assigned_non_anycast_not_underTest {R : Type} {p : Nat} {set : PortSet} {v : View R} {s : PLink}
    {j : Nat} {o : nd.Own}
    (h : PlacesLinkStateRel p set v s) (heth : s.medium = .Ethernet)
    (hj : j < s.nd.own_len.val) (hget : s.nd.own.val[j]? = some o)
    (has : o.state = .Assigned) (hna : o.anycast = false) :
    v.underTest p (core.num.U128.to_be_bytes o.address).val = false := by
  obtain ⟨⟨t0, on0, hm0⟩, hle⟩ := (h.untested_inv heth).assigned_tested j hj o hget has hna
  unfold View.underTest
  have hany : (v.tested.any fun t => t.1 == p && t.2.1 == (core.num.U128.to_be_bytes o.address).val) = true :=
    List.any_eq_true.mpr ⟨(p, (core.num.U128.to_be_bytes o.address).val, t0, on0), hm0, by simp⟩
  have hnone : (v.tested.any fun t => t.1 == p && t.2.1 == (core.num.U128.to_be_bytes o.address).val &&
      decide (v.ms < t.2.2.1 + 1000)) = false := by
    apply List.any_eq_false.mpr; intro x hx
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, not_and]
    intro ⟨hx1, hx2⟩ hlt
    rcases x with ⟨x1, x2, x3, x4⟩; dsimp only at hx1 hx2 hlt
    rw [hx1, hx2] at hx
    have := hle x3 x4 hx; omega
  simp only [hany, ↓reduceIte, hnone, Bool.and_false]

theorem assigned_not_mem_readFailed {R : Type} {p : Nat} {set : PortSet} {v : View R} {s : PLink}
    {f : Octets} {j : Nat} {o : nd.Own}
    (h : PlacesLinkStateRel p set v s) (heth : s.medium = .Ethernet)
    (hj : j < s.nd.own_len.val) (hget : s.nd.own.val[j]? = some o) (has : o.state = .Assigned) :
    (p, (core.num.U128.to_be_bytes o.address).val) ∉ readFailed v p set f := by
  intro hmem
  unfold readFailed at hmem
  cases hm : set.device.medium with
  | Ip => rw [hm] at hmem; cases hmem
  | Ethernet =>
    rw [hm] at hmem
    obtain ⟨a, ha, heq⟩ := List.mem_map.mp hmem
    have ha_eq : a = (core.num.U128.to_be_bytes o.address).val := (Prod.mk.inj heq).2
    subst ha_eq
    obtain ⟨hin, hcond⟩ := List.mem_filter.mp ha
    cases hany : o.anycast with
    | true => exact anycast_not_mem_own h heth hj hget hany hin
    | false =>
      have hut := assigned_non_anycast_not_underTest h heth hj hget has hany
      simp [hut] at hcond

theorem readFailed_non_dup_absent_of_tentative {R : Type} {p : Nat} {set : PortSet} {v : View R}
    {s : PLink} {f : Octets}
    (h : PlacesLinkStateRel p set v s) (heth : s.medium = .Ethernet)
    (htent : ∀ j < s.nd.own_len.val, ∀ o, s.nd.own.val[j]? = some o → o.state = .Tentative →
      v.conflicts p f (core.num.U128.to_be_bytes o.address).val = false) :
    ∀ j < s.nd.own_len.val, ∀ o, s.nd.own.val[j]? = some o → o.state ≠ .Duplicate →
      (p, (core.num.U128.to_be_bytes o.address).val) ∉ readFailed v p set f := by
  intro j hj o hget hnd
  cases hst : o.state with
  | Duplicate => exact absurd hst hnd
  | Assigned => exact assigned_not_mem_readFailed h heth hj hget hst
  | Tentative =>
    intro hmem
    unfold readFailed at hmem
    cases hm : set.device.medium with
    | Ip => rw [hm] at hmem; cases hmem
    | Ethernet =>
      rw [hm] at hmem
      obtain ⟨a, ha, heq⟩ := List.mem_map.mp hmem
      have ha_eq : a = (core.num.U128.to_be_bytes o.address).val := (Prod.mk.inj heq).2
      subst ha_eq
      have hcond := (List.mem_filter.mp ha).2
      rw [htent j hj o hget hst, Bool.and_false] at hcond; cases hcond

theorem placesLinkStateRel_readFailed_append_of_tentative {R : Type} {p : Nat} {set : PortSet}
    {v : View R} {s : PLink} {f : Octets}
    (h : PlacesLinkStateRel p set v s) (heth : s.medium = .Ethernet)
    (htent : ∀ j < s.nd.own_len.val, ∀ o, s.nd.own.val[j]? = some o → o.state = .Tentative →
      v.conflicts p f (core.num.U128.to_be_bytes o.address).val = false) :
    PlacesLinkStateRel p set { v with failed := v.failed ++ readFailed v p set f } s :=
  placesLinkStateRel_failed_append (readFailed v p set f) h readFailed_mem_own
    (fun _ => readFailed_non_dup_absent_of_tentative h heth htent)

theorem placesLinkStateRel_readFailed_append_of_false {R : Type} {p : Nat} {set : PortSet}
    {v : View R} {s : PLink} {f : Octets}
    (h : PlacesLinkStateRel p set v s) (heth : s.medium = .Ethernet)
    (hfalse : ∀ a, v.conflicts p f a = false) :
    PlacesLinkStateRel p set { v with failed := v.failed ++ readFailed v p set f } s :=
  placesLinkStateRel_readFailed_append_of_tentative h heth (fun _ _ _ _ _ => hfalse _)

/-! ## 2. Ethernet prefix, `ndMessage = none`, and `ArriveEth` drop lemmas -/

/-- Ethernet-level preconditions checked at the top of `View.conflicts`. -/
def EthConflictsPrefix {R : Type} (p : Nat) (v : View R) (f : Octets) : Prop :=
  ∃ set me, v.ports[p]? = some (some set) ∧ set.device.medium = .Ethernet ∧
    set.hardware = .Ethernet me ∧
    1280 ≤ set.device.max_transmission_unit.val - 14 ∧
    f.length ≤ max ((if (byte f 12 == 0x81 && byte f 13 == 0) = true then 18 else 14) +
      (set.device.max_transmission_unit.val - 14)) 1996 ∧
    (byte f 0 % 2 == 0 && part f 0 6 != me.val) = false

theorem conflicts_false_of_ndMessage_none {R : Type} {p : Nat} {v : View R} {f a : Octets}
    (hnd : ndMessage f = none) : v.conflicts p f a = false := by
  unfold View.conflicts
  split; · rfl
  cases v.ports[p]? with
  | none => rfl
  | some o =>
    cases o with
    | none => rfl
    | some set =>
      cases hm : set.device.medium <;> cases hhw : set.hardware <;> simp only [hm, hhw]
      rw [hnd]; simp

theorem ndMessage_none_of_carried_ne_ipv6 {f : Octets}
    (hne : ∀ raw, _root_.Link.Eth.carried (spec f) ≠ some (0x86dd, raw)) :
    ndMessage f = none := by
  unfold ndMessage
  cases hc : _root_.Link.Eth.carried (spec f) with
  | none => rfl
  | some pr =>
    rcases pr with ⟨ty, raw⟩
    by_cases h6 : ty = 0x86dd
    · subst h6; exact absurd hc (hne raw)
    · simp [h6]

theorem conflicts_false_of_carried_ne_ipv6 {R : Type} {p : Nat} {v : View R} {f : Octets}
    (hne : ∀ raw, _root_.Link.Eth.carried (spec f) ≠ some (0x86dd, raw)) :
    ∀ a, v.conflicts p f a = false := fun _ =>
  conflicts_false_of_ndMessage_none (ndMessage_none_of_carried_ne_ipv6 hne)

theorem conflicts_false_of_ethCarries_ne {R : Type} {p : Nat} {v : View R} {f data : Octets} {ty : Nat}
    (hcar : EthCarries f ty data) (hne : ty ≠ 0x86dd) :
    ∀ a, v.conflicts p f a = false :=
  conflicts_false_of_carried_ne_ipv6 fun raw h6 => by
    unfold EthCarries at hcar; rw [hcar] at h6
    exact hne (Prod.mk.inj (Option.some.inj h6)).1

theorem carried_length_le {b : _root_.Link.Bytes} {ty : Nat} {raw : _root_.Link.Bytes}
    (hc : _root_.Link.Eth.carried b = some (ty, raw)) :
    raw.length + 14 ≤ b.length := by
  unfold _root_.Link.Eth.carried at hc
  cases hdec : _root_.Link.Eth.decodeLeast (_root_.Link.Eth.headerSize b) .envelope false b with
  | error _ => rw [hdec] at hc; cases hc
  | ok f =>
    rw [hdec] at hc; dsimp only at hc
    cases hpay : f.payload with
    | llc _ => rw [hpay] at hc; cases hc
    | typed ty' raw' =>
      rw [hpay] at hc; dsimp only at hc
      split at hc
      · obtain ⟨_, rfl⟩ := Prod.mk.inj (Option.some.inj hc)
        unfold _root_.Link.Eth.decodeLeast at hdec
        split at hdec; · cases hdec
        split at hdec; · cases hdec
        dsimp only at hdec
        by_cases ht : _root_.Link.be16At b 12 = _root_.Link.Eth.tpidCTag
        · rw [ite_eq_left ht] at hdec; dsimp only at hdec
          unfold _root_.Link.Eth.headerSize at *; simp only [ht, ↓reduceIte] at *
          split at hdec; · cases hdec
          split at hdec
          · split at hdec; · cases hdec
            split at hdec; · cases hdec
            obtain rfl := Except.ok.inj hdec; simp at hpay
          · split at hdec; · cases hdec
            obtain rfl := Except.ok.inj hdec; dsimp only at hpay
            obtain ⟨_, rfl⟩ := _root_.Link.Eth.Payload.typed.inj hpay
            simp; omega
        · rw [ite_eq_right ht] at hdec; dsimp only at hdec
          unfold _root_.Link.Eth.headerSize at *; simp only [ht, ↓reduceIte] at *
          split at hdec; · cases hdec
          split at hdec
          · split at hdec; · cases hdec
            split at hdec; · cases hdec
            obtain rfl := Except.ok.inj hdec; simp at hpay
          · split at hdec; · cases hdec
            obtain rfl := Except.ok.inj hdec; dsimp only at hpay
            obtain ⟨_, rfl⟩ := _root_.Link.Eth.Payload.typed.inj hpay
            simp; omega
      · cases hc

theorem decodeLeast_eq_decodeFor_of_60 {b : _root_.Link.Bytes} (h60 : 60 ≤ b.length) :
    _root_.Link.Eth.decodeLeast (_root_.Link.Eth.headerSize b) .envelope false b =
    _root_.Link.Eth.decodeFor .envelope false b := by
  unfold _root_.Link.Eth.decodeFor _root_.Link.Eth.decodeLeast _root_.Link.Eth.headerSize
  have h1 : ¬ b.length < _root_.Link.Eth.minFrameNoFcs := by unfold _root_.Link.Eth.minFrameNoFcs; omega
  have h2 : ¬ b.length < (if _root_.Link.be16At b 12 = _root_.Link.Eth.tpidCTag then 18 else 14) := by
    split <;> omega
  simp only [h1, h2, ↓reduceIte]

theorem ndExtHeaders_ge {pkt : Octets} :
    ∀ {m next at_ start : Nat}, pkt.length - at_ = m → ndExtHeaders pkt next at_ = some start → at_ ≤ start := by
  intro m; induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro next at_ start hm hnd
    rw [ndExtHeaders] at hnd
    split at hnd
    · split at hnd; · cases hnd
      split at hnd
      · dsimp only at hnd
        split at hnd
        · split at hnd
          · split at hnd
            · have hge8 : 8 ≤ 8 * (byte pkt (at_ + 1) + 1) := by omega
              have := ih (pkt.length - (at_ + 8 * (byte pkt (at_ + 1) + 1))) (by omega) rfl hnd
              omega
            · cases hnd
          · split at hnd
            · have hge8 : 8 ≤ 8 * (byte pkt (at_ + 1) + 1) := by omega
              have := ih (pkt.length - (at_ + 8 * (byte pkt (at_ + 1) + 1))) (by omega) rfl hnd
              omega
            · cases hnd
        · cases hnd
      · cases hnd
    · split at hnd
      · obtain rfl := Option.some.inj hnd; exact le_refl _
      · cases hnd

theorem conflicts_false_of_short {R : Type} {p : Nat} {v : View R} {f : Octets}
    (hshort : f.length < 60) : ∀ a, v.conflicts p f a = false := by
  intro a
  apply conflicts_false_of_ndMessage_none
  by_contra hne
  obtain ⟨tup, hndm⟩ := Option.ne_none_iff_exists'.mp hne
  unfold ndMessage at hndm
  cases hc : _root_.Link.Eth.carried (spec f) with
  | none => rw [hc] at hndm; cases hndm
  | some pr =>
    rcases pr with ⟨ty, raw⟩
    rw [hc] at hndm
    by_cases h6 : ty = 0x86dd
    · subst h6
      have hraw_le : raw.length + 14 ≤ f.length := by simpa [spec] using carried_length_le hc
      split at hndm
      · rename_i raw' heq
        obtain rfl : raw = raw' := (Prod.mk.inj (Option.some.inj heq)).2
        split at hndm
        · dsimp only at hndm
          split at hndm
          · let size := (List.getD raw 4 0).toNat * 256 + (List.getD raw 5 0).toNat
            let pkt := (List.take (40 + size) raw).map fun b => Wire.byte b.toNat
            cases hex : ndExtHeaders pkt (byte pkt 6) 40 with
            | none => rw [hex] at hndm; cases hndm
            | some start =>
              rw [hex] at hndm; dsimp only at hndm
              have h40le := ndExtHeaders_ge rfl hex
              split at hndm
              · rename_i hicmp_ok
                simp only [Bool.and_eq_true, decide_eq_true_eq, List.length_drop,
                  List.length_map, List.length_take] at hicmp_ok
                omega
              · cases hndm
          · cases hndm
        · cases hndm
      · cases hndm
    · simp [h6] at hndm

theorem conflicts_eq_of_prefix {R : Type} {p : Nat} {v : View R} {f a : Octets}
    {kind flags : Nat} {src dst target : Octets} {nonce : Option Octets} {hasSlla : Bool}
    (hpre : EthConflictsPrefix p v f)
    (hndm : ndMessage f = some (kind, flags, src, dst, target, nonce, hasSlla))
    (ha16 : a.length = 16) (hanmc : byte a 0 ≠ 0xff) :
    v.conflicts p f a =
      (target == a && src != Wire.beBytes 16 1 && byte src 0 != 0xff && v.listens6 p dst &&
        ((kind == 135 && src == Wire.beBytes 16 0 && !hasSlla &&
           part dst 0 13 == [0xff#u8, 2#u8] ++ List.replicate 9 0#u8 ++ [1#u8, 0xff#u8] &&
           !(nonce.elim false fun n => v.tested.any fun t => t.1 == p && t.2.1 == a && t.2.2.2 == some n)) ||
         (kind == 136 && (byte dst 0 != 0xff || flags / 64 % 2 == 0)))) := by
  obtain ⟨set, me, hport, hmed, hhw, hmtu, hlen, hmac⟩ := hpre
  unfold View.conflicts
  have h1 : (a.length != 16 || byte a 0 == 0xff) = false := by
    simp [ha16, hanmc]
  have h2 : (decide (set.device.max_transmission_unit.val - 14 < 1280) ||
      decide (max ((if (byte f 12 == 0x81 && byte f 13 == 0) = true then 18 else 14) +
        (set.device.max_transmission_unit.val - 14)) 1996 < f.length) ||
      byte f 0 % 2 == 0 && part f 0 6 != me.val) = false := by
    rw [decide_eq_false (by omega), decide_eq_false (Nat.not_lt.mpr hlen), hmac]; rfl
  simp only [h1, Bool.false_eq_true, ↓reduceIte, hport, hmed, hhw, h2, hndm]
  cases nonce <;> rfl

theorem conflicts_false_of_ndMessage_target_ne {R : Type} {p : Nat} {v : View R} {f a : Octets}
    {kind flags : Nat} {src dst target : Octets} {nonce : Option Octets} {hasSlla : Bool}
    (hndm : ndMessage f = some (kind, flags, src, dst, target, nonce, hasSlla))
    (hne : target ≠ a) : v.conflicts p f a = false := by
  unfold View.conflicts
  split; · rfl
  cases v.ports[p]? with
  | none => rfl
  | some o =>
    cases o with
    | none => rfl
    | some set =>
      cases hm : set.device.medium <;> cases hhw : set.hardware <;> simp only [hm, hhw]
      rw [hndm]; simp [hne]

theorem places_eth_port_fields {R : Type} {p : Nat} {set : PortSet} {v : View R} {s : PLink}
    (h : PlacesLinkStateRel p set v s) (heth : s.medium = .Ethernet) :
    ∃ me, v.ports[p]? = some (some set) ∧ set.device.medium = .Ethernet ∧
      set.hardware = .Ethernet me ∧ s.address = me ∧
      s.device_mtu.val = set.device.max_transmission_unit.val - 14 := by
  rcases h.medium_eq with ⟨hip, _⟩ | ⟨_, hdev, me, hhw, haddr⟩
  · rw [heth] at hip; cases hip
  · obtain ⟨dm, hdm, hdm_eq⟩ := h.mtu_eq
    unfold fictionet_stack.device.DeviceCapabilities.ip_mtu at hdm
    rw [hdev] at hdm
    obtain rfl := Library.ok_inj hdm
    have hsat : (core.num.Usize.saturating_sub set.device.max_transmission_unit 14#usize).val =
        set.device.max_transmission_unit.val - 14 := Library.usize_saturating_sub_val set.device.max_transmission_unit 14#usize
    exact ⟨me, h.at_port, hdev, hhw, haddr, hdm_eq.symm.trans hsat⟩

/-- `longestAt` agrees with the `View.conflicts` receive bound whenever `f.length > 1996`
(and is `1996` otherwise). -/
theorem longestAt_le_iff {s : PLink} {b : Slice U8} {l : Usize}
    (hlong : LinkEffect.longestAt Effect.Places.placesMem s b = ok l) :
    b.val.length ≤ l.val ↔
      b.val.length ≤ max ((if (byte b.val 12 == 0x81 && byte b.val 13 == 0) = true then 18 else 14) +
        s.device_mtu.val) 1996 := by
  unfold LinkEffect.longestAt at hlong
  split at hlong
  · rename_i hgt
    have h1996 : 1996 < b.val.length := by
      have : ENVELOPE.val < b.len.val := hgt
      rw [Slice.len_val, LinkEffect.envelope_eq] at this; exact this
    obtain ⟨b12, hb12, hlong⟩ := Library.bind_ok_inv hlong
    obtain ⟨b13, hb13, hlong⟩ := Library.bind_ok_inv hlong
    obtain ⟨hdr, hhdr, hrun⟩ := Library.bind_ok_inv hlong
    have hget12 : byte b.val 12 = b12.val := by
      obtain ⟨b12', hb12', hv12⟩ := LinkStationSend.ok_of_spec (Slice.index_usize_spec b 12#usize (by simp [Slice.length]; omega))
      obtain rfl := Library.ok_inj (hb12.symm.trans hb12')
      unfold byte; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some, hv12]; rfl
    have hget13 : byte b.val 13 = b13.val := by
      obtain ⟨b13', hb13', hv13⟩ := LinkStationSend.ok_of_spec (Slice.index_usize_spec b 13#usize (by simp [Slice.length]; omega))
      obtain rfl := Library.ok_inj (hb13.symm.trans hb13')
      unfold byte; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some, hv13]; rfl
    have hhdr_val : hdr.val = if (byte b.val 12 == 0x81 && byte b.val 13 == 0) = true then 18 else 14 := by
      have heq_cond : ((decide (b12 = 129#u8) && decide (b13 = 0#u8)) : Bool) =
          (byte b.val 12 == 0x81 && byte b.val 13 == 0) := by
        rw [hget12, hget13]
        have h1 : decide (b12 = 129#u8) = (b12.val == 0x81) := by
          by_cases h : b12.val = 129
          · have : b12 = 129#u8 := UScalar.eq_of_val_eq h; simp [this]
          · have : b12 ≠ 129#u8 := fun e => h (congrArg UScalar.val e); simp [this, h]
        have h2 : decide (b13 = 0#u8) = (b13.val == 0) := by
          by_cases h : b13.val = 0
          · have : b13 = 0#u8 := UScalar.eq_of_val_eq h; simp [this]
          · have : b13 ≠ 0#u8 := fun e => h (congrArg UScalar.val e); simp [this, h]
        rw [h1, h2]
      by_cases hc : ((decide (b12 = 129#u8) && decide (b13 = 0#u8)) : Bool) = true
      · rw [ite_eq_left hc] at hhdr
        simp only [← heq_cond, hc, ↓reduceIte]
        have := Library.add_val hhdr
        rw [LinkEffect.header_eq] at this; exact this
      · rw [ite_eq_right hc] at hhdr
        obtain rfl := Library.ok_inj hhdr
        rw [← heq_cond, ite_eq_right hc, LinkEffect.header_eq]; rfl
    unfold Link.longest at hrun
    simp only [lift, Std.bind_ok] at hrun
    obtain ⟨j, hj, hrun⟩ := Library.bind_ok_inv hrun
    have hjv : j.val = hdr.val + (UScalar.cast .Usize s.device_mtu).val := Library.add_val hj
    have hcast : (UScalar.cast .Usize s.device_mtu).val = s.device_mtu.val :=
      UScalar.cast_val_mod_pow_of_inBounds_eq .Usize s.device_mtu (by scalar_tac)
    have hj_eq : j.val = hdr.val + s.device_mtu.val := by rw [hjv, hcast]
    have hl_eq : l.val = max (hdr.val + s.device_mtu.val) 1996 := by
      have hE : ENVELOPE.val = 1996 := by simp [LinkEffect.envelope_eq]
      split at hrun
      · rename_i hgt_e; obtain rfl := Library.ok_inj hrun
        have : ENVELOPE.val < j.val := hgt_e; omega
      · rename_i hle_e; obtain rfl := Library.ok_inj hrun
        have : ¬ ENVELOPE.val < j.val := hle_e; omega
    rw [hl_eq, hhdr_val]
  · rename_i hle
    obtain rfl := Library.ok_inj hlong
    have hE : ENVELOPE.val = 1996 := by simp [LinkEffect.envelope_eq]
    have h1996 : b.val.length ≤ 1996 := by
      have : ¬ ENVELOPE.val < b.val.length := hle; omega
    constructor <;> intro _ <;> omega

private theorem decodeAt_ok_frame_facts {s : PLink} {b : Slice U8}
    {frame : fictionet_proto_link.ethernet.Frame}
    (hdec : LinkEffect.decodeAt Effect.Places.placesMem s b = ok (.Ok frame)) :
    b.val.length ≤ max ((if (byte b.val 12 == 0x81 && byte b.val 13 == 0) = true then 18 else 14) +
      s.device_mtu.val) 1996 ∧
    60 ≤ b.val.length ∧
    frame.destination.val = part b.val 0 6 ∧
    _root_.Link.Eth.decodeFor .envelope false (spec b.val) = .ok (LinkEthDecode.frameOf b.val frame) := by
  obtain ⟨l, hlong, hdec_up⟩ := LinkEffect.decodeAt_inv hdec
  obtain ⟨out, hout, href⟩ := LinkEthDecode.decode_up_to_refines b l
  obtain rfl := Library.ok_inj (hdec_up.symm.trans hout)
  have h60 : 60 ≤ b.val.length := by
    by_contra hlt
    rw [ite_eq_right (by omega : ¬ (60 ≤ b.val.length ∧ l.val < b.val.length))] at href
    simp only [LinkEthDecode.resultOf, _root_.Link.Eth.decodeFor, _root_.Link.Eth.decodeLeast,
      _root_.Link.Eth.minFrameNoFcs, show (b.val.map _root_.Link.ofWire).length < 60 by simp; omega, ↓reduceIte] at href
    cases href
  have hle_l : b.val.length ≤ l.val := by
    by_contra hgt
    rw [ite_eq_left (⟨h60, by omega⟩ : 60 ≤ b.val.length ∧ l.val < b.val.length)] at href
    simp [LinkEthDecode.resultOf] at href
  rw [ite_eq_right (by omega : ¬ (60 ≤ b.val.length ∧ l.val < b.val.length))] at href
  have hdecFor : _root_.Link.Eth.decodeFor .envelope false (spec b.val) =
      .ok (LinkEthDecode.frameOf b.val frame) := href.symm
  have hdst_mac : LinkEthDecode.mac frame.destination = _root_.Link.Eth.macAt (spec b.val) 0 := by
    by_cases ht : _root_.Link.be16At (spec b.val) 12 = 0x8100
    · rw [LinkEthFacts.taggedOpen _ (by simp [spec]; omega) ht] at hdecFor
      dsimp only at hdecFor
      split at hdecFor
      · cases hdecFor
      · cases hc : LinkEthFacts.client (spec b.val) 18 (_root_.Link.be16At (spec b.val) 16) <;>
          simp [hc, Except.map, LinkEthDecode.frameOf] at hdecFor
        exact hdecFor.1.symm
    · rw [LinkEthFacts.untaggedOpen _ (by simp [spec]; omega) ht] at hdecFor
      cases hc : LinkEthFacts.client (spec b.val) 14 (_root_.Link.be16At (spec b.val) 12) <;>
        simp [hc, Except.map, LinkEthDecode.frameOf] at hdecFor
      exact hdecFor.1.symm
  have hdst_part : frame.destination.val = part b.val 0 6 := by
    have h1 : (LinkEthDecode.mac frame.destination).toList = (_root_.Link.Eth.macAt (b.val.map _root_.Link.ofWire) 0).toList := by
      rw [hdst_mac]; rfl
    rw [LinkLayerReceive.mac_toList b (by simp [Slice.length]; omega)] at h1
    have h2 : (LinkEthDecode.mac frame.destination).toList = frame.destination.val.map _root_.Link.ofWire := by
      apply List.ext_getElem
      · simp [LinkEthDecode.mac, frame.destination.property]
      · intro i hi1 _
        have hi6 : i < 6 := by simp [LinkEthDecode.mac] at hi1; exact hi1
        simp only [LinkEthDecode.mac, Vector.getElem_toList, Vector.getElem_ofFn, List.getElem_map]
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [frame.destination.property]; exact hi6),
          Option.getD_some]
    rw [h2] at h1
    have heq := LinkLayerReceive.map_ofWire_inj h1
    simpa [part] using heq
  exact ⟨(longestAt_le_iff hlong).mp hle_l, h60, hdst_part, hdecFor⟩

theorem conflicts_false_of_decodeErr {R : Type} {p : Nat} {set : PortSet} {v : View R}
    {s : PLink} {b : Slice U8} {err : fictionet_proto_link.ethernet.Error}
    (h : PlacesLinkStateRel p set v s) (heth : s.medium = .Ethernet)
    (h60 : 60 ≤ b.val.length)
    (hdec : LinkEffect.decodeAt Effect.Places.placesMem s b = ok (.Err err)) :
    ∀ a, v.conflicts p b.val a = false := by
  obtain ⟨me, hport, hdev, hhw, _, hmtu⟩ := places_eth_port_fields h heth
  obtain ⟨l, hlong, hdec_up⟩ := LinkEffect.decodeAt_inv hdec
  obtain ⟨out, hout, href⟩ := LinkEthDecode.decode_up_to_refines b l
  obtain rfl := Library.ok_inj (hdec_up.symm.trans hout)
  by_cases hgt : l.val < b.val.length
  · have hlong_gt : max ((if (byte b.val 12 == 0x81 && byte b.val 13 == 0) = true then 18 else 14) +
        (set.device.max_transmission_unit.val - 14)) 1996 < b.val.length := by
      rw [← hmtu]; have := (longestAt_le_iff hlong).not.mp (by omega); omega
    intro a; unfold View.conflicts
    split; · rfl
    simp only [hport, hdev, hhw, decide_eq_true hlong_gt, Bool.or_true, Bool.true_or, ↓reduceIte]
  · rw [ite_eq_right (by omega : ¬ (60 ≤ b.val.length ∧ l.val < b.val.length))] at href
    apply conflicts_false_of_carried_ne_ipv6
    intro raw hc
    unfold _root_.Link.Eth.carried at hc
    rw [decodeLeast_eq_decodeFor_of_60 (by simp [spec]; exact h60)] at hc
    cases hd : _root_.Link.Eth.decodeFor .envelope false (b.val.map _root_.Link.ofWire) with
    | error _ => rw [show spec b.val = b.val.map _root_.Link.ofWire from rfl, hd] at hc; cases hc
    | ok _ => rw [hd] at href; cases href

theorem conflicts_false_of_tagged {R : Type} {p : Nat} {v : View R}
    {s : PLink} {b : Slice U8} {frame : fictionet_proto_link.ethernet.Frame}
    (hdec : LinkEffect.decodeAt Effect.Places.placesMem s b = ok (.Ok frame))
    (htag : LinkEthDecode.onVlan frame.tag = true) :
    ∀ a, v.conflicts p b.val a = false := by
  obtain ⟨_, h60, _, hdecFor⟩ := decodeAt_ok_frame_facts hdec
  apply conflicts_false_of_carried_ne_ipv6
  intro raw hc
  unfold _root_.Link.Eth.carried at hc
  rw [decodeLeast_eq_decodeFor_of_60 (by simp [spec]; exact h60), hdecFor] at hc
  dsimp only at hc
  cases hpay : (LinkEthDecode.frameOf b.val frame).payload with
  | llc _ => rw [hpay] at hc; cases hc
  | typed ty' raw' =>
    rw [hpay] at hc; dsimp only at hc
    split at hc
    · rename_i hnv
      have h1 := LinkEthDecode.noVlan_iff.mp hnv.1
      rw [htag] at h1; cases h1
    · cases hc

theorem conflicts_false_of_otherUnicast {R : Type} {p : Nat} {set : PortSet} {v : View R}
    {s : PLink} {b : Slice U8} {frame : fictionet_proto_link.ethernet.Frame}
    (h : PlacesLinkStateRel p set v s) (heth : s.medium = .Ethernet)
    (hdec : LinkEffect.decodeAt Effect.Places.placesMem s b = ok (.Ok frame))
    (huni : cast_of frame.destination = ok .Unicast)
    (hne : core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8 frame.destination s.address = ok true) :
    ∀ a, v.conflicts p b.val a = false := by
  obtain ⟨me, hport, hdev, hhw, haddr, _⟩ := places_eth_port_fields h heth
  obtain ⟨_, _, hdst_part, _⟩ := decodeAt_ok_frame_facts hdec
  have hev : byte b.val 0 % 2 = 0 := by
    rw [LinkLayerReceive.cast_of_spec] at huni
    have hc := Library.ok_inj huni
    unfold LinkLayerReceive.castOf at hc
    split at hc; · cases hc
    split at hc; · cases hc
    rename_i hnotodd
    have h0 : frame.destination.val.getD 0 0#u8 = b.val.getD 0 0#u8 := by
      rw [hdst_part, part, List.drop_zero, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_take_of_lt (by decide)]
    rw [h0] at hnotodd; unfold byte; omega
  have hne_val : part b.val 0 6 ≠ me.val := by
    intro heq
    have hf_eq : frame.destination = s.address :=
      (Std.Array.eq_iff _ _).mpr (hdst_part.trans (heq.trans (congrArg Std.Array.val haddr.symm)))
    rw [hf_eq] at hne
    have hne_spec := CodecMeaning.byte_array_ne_value s.address s.address
    simp only [bne_self_eq_false] at hne_spec
    have := Library.ok_inj (hne.symm.trans hne_spec); cases this
  intro a; unfold View.conflicts
  split; · rfl
  simp only [hport, hdev, hhw, hev, beq_self_eq_true, bne_iff_ne.mpr hne_val, Bool.and_self,
    Bool.or_true, ↓reduceIte]

theorem conflicts_false_of_llc {R : Type} {p : Nat} {v : View R}
    {s : PLink} {b : Slice U8} {frame : fictionet_proto_link.ethernet.Frame}
    {llcPayload : fictionet_codec.parse.Span}
    (hdec : LinkEffect.decodeAt Effect.Places.placesMem s b = ok (.Ok frame))
    (hllc : frame.payload = .Llc llcPayload) :
    ∀ a, v.conflicts p b.val a = false := by
  obtain ⟨_, h60, _, hdecFor⟩ := decodeAt_ok_frame_facts hdec
  apply conflicts_false_of_carried_ne_ipv6
  intro raw hc
  unfold _root_.Link.Eth.carried at hc
  rw [decodeLeast_eq_decodeFor_of_60 (by simp [spec]; exact h60), hdecFor] at hc
  simp [LinkEthDecode.frameOf, LinkEthDecode.payloadOf, hllc] at hc

theorem conflicts_false_of_typed_ne_ipv6 {R : Type} {p : Nat} {v : View R}
    {s : PLink} {b : Slice U8} {frame : fictionet_proto_link.ethernet.Frame}
    {kind : U16} {span : fictionet_codec.parse.Span}
    (hdec : LinkEffect.decodeAt Effect.Places.placesMem s b = ok (.Ok frame))
    (hpay : frame.payload = .Typed kind span) (hne : kind ≠ IPV6) :
    ∀ a, v.conflicts p b.val a = false := by
  obtain ⟨_, h60, _, hdecFor⟩ := decodeAt_ok_frame_facts hdec
  apply conflicts_false_of_carried_ne_ipv6
  intro raw hc
  unfold _root_.Link.Eth.carried at hc
  rw [decodeLeast_eq_decodeFor_of_60 (by simp [spec]; exact h60), hdecFor] at hc
  simp only [LinkEthDecode.frameOf, LinkEthDecode.payloadOf, hpay] at hc
  split at hc
  · have hty := (Prod.mk.inj (Option.some.inj hc)).1
    exact hne (UScalar.eq_of_val_eq (hty.trans (by simp [LinkEffect.ipv6_eq])))
  · cases hc

theorem conflicts_false_of_ipv6_disabled {R : Type} {p : Nat} {set : PortSet} {v : View R}
    {s : PLink} {f : Octets}
    (h : PlacesLinkStateRel p set v s) (heth : s.medium = .Ethernet)
    (hdis : Link.ipv6_disabled Effect.Places.placesMem s = ok true) :
    ∀ a, v.conflicts p f a = false := by
  obtain ⟨me, hport, hdev, hhw, _, hmtu⟩ := places_eth_port_fields h heth
  rw [LinkEffect.ipv6_disabled_eq] at hdis
  have hlt : set.device.max_transmission_unit.val - 14 < 1280 := by
    have := of_decide_eq_true (Library.ok_inj hdis)
    change s.device_mtu.val < nd.MIN_LINK_MTU.val at this
    rw [LinkEffect.min_link_mtu_eq] at this
    have h1280 : (1280#u32).val = 1280 := rfl
    omega
  intro a; unfold View.conflicts
  split; · rfl
  simp only [hport, hdev, hhw, decide_eq_true hlt, Bool.true_or, ↓reduceIte]

theorem ethConflictsPrefix_of_client {R : Type} {p : Nat} {set : PortSet} {v : View R}
    {s : PLink} {b : Slice U8} {frame : fictionet_proto_link.ethernet.Frame}
    {cast : fictionet_interface_packets.LinkCast} {neq : Bool}
    (h : PlacesLinkStateRel p set v s) (heth : s.medium = .Ethernet)
    (hdec : LinkEffect.decodeAt Effect.Places.placesMem s b = ok (.Ok frame))
    (hcast : cast_of frame.destination = ok cast)
    (hneq : core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8 frame.destination s.address = ok neq)
    (hrec : (LinkEffect.isUnicastBool cast && neq) = false)
    (hmtu1280 : 1280 ≤ s.device_mtu.val) :
    EthConflictsPrefix p v b.val := by
  obtain ⟨me, hport, hdev, hhw, haddr, hmtu⟩ := places_eth_port_fields h heth
  obtain ⟨hlen_le, _, hdst_part, _⟩ := decodeAt_ok_frame_facts hdec
  have hmac_ok : (byte b.val 0 % 2 == 0 && part b.val 0 6 != me.val) = false := by
    by_cases hev : byte b.val 0 % 2 = 0
    · have h0 : (frame.destination.val.getD 0 0#u8).val % 2 = 0 := by
        have h0eq : frame.destination.val.getD 0 0#u8 = b.val.getD 0 0#u8 := by
          rw [hdst_part, part, List.drop_zero, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
            List.getElem?_take_of_lt (by decide)]
        rw [h0eq]; exact hev
      have hcast_u : cast = .Unicast := by
        rw [LinkLayerReceive.cast_of_spec] at hcast
        have hc := Library.ok_inj hcast; rw [← hc]
        unfold LinkLayerReceive.castOf
        have hnb : frame.destination.val ≠ BROADCAST.val := fun hb => by
          have := LinkLayerReceive.broadcast_odd; rw [← hb] at this; omega
        rw [ite_eq_right hnb, ite_eq_right (by omega)]
      rw [hcast_u] at hrec; simp only [LinkEffect.isUnicastBool, Bool.true_and] at hrec
      rw [hrec] at hneq
      have hne_spec := CodecMeaning.byte_array_ne_value frame.destination s.address
      rw [hneq] at hne_spec
      have heq_f : frame.destination.val = s.address.val := bne_eq_false_iff_eq.mp (Library.ok_inj hne_spec).symm
      have heq_part : part b.val 0 6 = me.val := hdst_part.symm.trans (heq_f.trans (congrArg Std.Array.val haddr))
      simp [heq_part]
    · simp [hev]
  exact ⟨set, me, hport, hdev, hhw, by omega, by rwa [← hmtu], hmac_ok⟩

/-! ## 3. `ndwire.envelope = ok none` -> `v.conflicts = false` -/

theorem optionsSkip_of_ndExtOptionsSkip : ∀ (bs : Octets),
    ndExtOptionsSkip bs = true → _root_.Link.Nd.optionsSkip (bs.map _root_.Link.ofWire) = true := by
  intro bs
  induction bs using (measure List.length).wf.induction with
  | h bs ih =>
    intro hsk
    match bs with
    | [] => simp [_root_.Link.Nd.optionsSkip_nil]
    | [k] =>
      rw [ndExtOptionsSkip.eq_def] at hsk; dsimp only at hsk
      by_cases hk0 : k.val = 0
      · simp only [List.map_cons, List.map_nil]
        rw [_root_.Link.Nd.optionsSkip.eq_def]; dsimp only
        have hk_nat : (_root_.Link.ofWire k).toNat = k.val := rfl
        rw [hk_nat, ite_eq_left hk0]; simp [_root_.Link.Nd.optionsSkip_nil]
      · simp only [show (k.val == 0) = false by simp [hk0], Bool.false_eq_true, ↓reduceIte] at hsk
        split at hsk <;> cases hsk
    | k :: len :: tail =>
      rw [ndExtOptionsSkip.eq_def] at hsk; dsimp only at hsk
      simp only [List.map_cons]
      rw [_root_.Link.Nd.optionsSkip.eq_def]; dsimp only
      have hk_nat : (_root_.Link.ofWire k).toNat = k.val := rfl
      have hlen_nat : (_root_.Link.ofWire len).toNat = len.val := rfl
      by_cases hk0 : k.val = 0
      · simp only [hk0, beq_self_eq_true, ↓reduceIte] at hsk
        rw [hk_nat, ite_eq_left hk0]
        exact ih (len :: tail) (by change (len :: tail).length < (k :: len :: tail).length; simp) hsk
      · simp only [show (k.val == 0) = false by simp [hk0], Bool.false_eq_true, ↓reduceIte] at hsk
        rw [hk_nat, ite_eq_right hk0]
        by_cases hk64 : k.val / 64 = 0
        · simp only [show (k.val / 64 != 0) = false by simp [hk64], Bool.false_eq_true, ↓reduceIte] at hsk
          split at hsk
          · rename_i hle
            simp only [List.length_map, hlen_nat, Bool.and_eq_true, decide_eq_true_eq]
            refine ⟨⟨hk64, hle⟩, ?_⟩
            rw [← List.map_drop]
            exact ih (tail.drop len.val) (by change (tail.drop len.val).length < (k :: len :: tail).length; simp; omega) hsk
          · cases hsk
        · simp only [show (k.val / 64 != 0) = true by simp [hk64], ↓reduceIte] at hsk; cases hsk

theorem extensionChain_of_ndExtHeaders (pkt : Octets) :
    ∀ (m next at_ start : Nat),
      pkt.length - at_ = m →
      40 ≤ at_ →
      ndExtHeaders pkt next at_ = some start →
      at_ ≤ start ∧ start < pkt.length ∧
      _root_.Link.Nd.ExtensionChain {} (pkt.map _root_.Link.ofWire)
        ((pkt.drop start).map _root_.Link.ofWire) false (decide (at_ = 40)) next
        ((pkt.drop at_).map _root_.Link.ofWire)
        (((pkt.drop at_).take (start - at_)).map _root_.Link.ofWire) 0 none := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro next at_ start hm h40 hnd
    rw [ndExtHeaders] at hnd
    by_cases hkind : (next == 0 || next == 60 || next == 43) = true
    · rw [ite_eq_left hkind] at hnd
      by_cases hbad0 : (next == 0 && at_ != 40) = true
      · rw [ite_eq_left hbad0] at hnd; cases hnd
      rw [ite_eq_right hbad0] at hnd
      by_cases h8 : at_ + 8 ≤ pkt.length
      · rw [ite_eq_left h8] at hnd
        let len := 8 * (byte pkt (at_ + 1) + 1)
        by_cases hlen_le : at_ + len ≤ pkt.length
        · rw [ite_eq_left hlen_le] at hnd
          have hlen_ge8 : 8 ≤ len := by dsimp [len]; omega
          have htail_m : pkt.length - (at_ + len) < m := by omega
          let h_u8 := (pkt.drop at_).take len
          let h_w := h_u8.map _root_.Link.ofWire
          have hh_len : h_w.length = len := by simp [h_w, h_u8]; omega
          have hsplit_w : (pkt.drop at_).map _root_.Link.ofWire = h_w ++ (pkt.drop (at_ + len)).map _root_.Link.ofWire := by
            rw [← List.map_append]; congr 1
            rw [show pkt.drop (at_ + len) = (pkt.drop at_).drop len by rw [List.drop_drop]]
            exact (List.take_append_drop len (pkt.drop at_)).symm
          have hbyte_hw : ∀ i < len, _root_.Link.byteAt h_w i = byte pkt (at_ + i) := fun i hi => by
            rw [LinkLayerReceive.byteAt_map]; unfold byte h_u8
            rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
              List.getElem?_take_of_lt hi, List.getElem?_drop]
          have hnot40 : decide (at_ + len = 40) = false := by simp; omega
          by_cases h43 : next = 43
          · subst h43
            simp only [beq_self_eq_true, ↓reduceIte] at hnd
            by_cases hseg0 : byte pkt (at_ + 3) = 0
            · rw [ite_eq_left (beq_iff_eq.mpr hseg0)] at hnd
              obtain ⟨hle_s, hlt_s, hchain⟩ := ih _ htail_m (byte pkt at_) (at_ + len) start rfl (by omega) hnd
              have hhdr_split : ((pkt.drop at_).take (start - at_)).map _root_.Link.ofWire =
                  h_w ++ (((pkt.drop (at_ + len)).take (start - (at_ + len))).map _root_.Link.ofWire) := by
                rw [← List.map_append]; congr 1
                have : (pkt.drop at_).take (start - at_) =
                    ((pkt.drop at_).take (start - at_)).take len ++ ((pkt.drop at_).take (start - at_)).drop len :=
                  (List.take_append_drop len _).symm
                rw [this, List.take_take, Nat.min_eq_left (by omega), List.drop_take, List.drop_drop, Nat.sub_sub]
              rw [hsplit_w, hhdr_split]
              refine ⟨by omega, hlt_s, ?_⟩
              have htail' : _root_.Link.Nd.ExtensionChain {} (pkt.map _root_.Link.ofWire)
                  ((pkt.drop start).map _root_.Link.ofWire) false false (_root_.Link.byteAt h_w 0)
                  ((pkt.drop (at_ + len)).map _root_.Link.ofWire)
                  (((pkt.drop (at_ + len)).take (start - (at_ + len))).map _root_.Link.ofWire) 0 none := by
                rw [hbyte_hw 0 (by omega), Nat.add_zero]; rwa [hnot40] at hchain
              have hrcv0 : _root_.Link.byteAt h_w 3 = 0 := by rw [hbyte_hw 3 (by omega)]; exact hseg0
              exact _root_.Link.Nd.ExtensionChain.routing (decide (at_ = 40)) h_w _ _ 0 none none
                (by rw [hh_len, hbyte_hw 1 (by omega)]) (fun _ => hrcv0) (by simp [hrcv0]) htail'
            · rw [ite_eq_right (by simp [hseg0])] at hnd; cases hnd
          · simp only [show (next == 43) = false by simp [h43], Bool.false_eq_true, ↓reduceIte] at hnd
            by_cases hsk : ndExtOptionsSkip ((pkt.drop (at_ + 2)).take (len - 2)) = true
            · rw [ite_eq_left hsk] at hnd
              obtain ⟨hle_s, hlt_s, hchain⟩ := ih _ htail_m (byte pkt at_) (at_ + len) start rfl (by omega) hnd
              have hhdr_split : ((pkt.drop at_).take (start - at_)).map _root_.Link.ofWire =
                  h_w ++ (((pkt.drop (at_ + len)).take (start - (at_ + len))).map _root_.Link.ofWire) := by
                rw [← List.map_append]; congr 1
                have : (pkt.drop at_).take (start - at_) =
                    ((pkt.drop at_).take (start - at_)).take len ++ ((pkt.drop at_).take (start - at_)).drop len :=
                  (List.take_append_drop len _).symm
                rw [this, List.take_take, Nat.min_eq_left (by omega), List.drop_take, List.drop_drop, Nat.sub_sub]
              rw [hsplit_w, hhdr_split]
              refine ⟨by omega, hlt_s, ?_⟩
              have hkok : next = 0 ∨ next = 60 := by
                simp only [Bool.or_eq_true, beq_iff_eq] at hkind
                rcases hkind with (h1 | h1) | h1
                · exact Or.inl h1
                · exact Or.inr h1
                · exact absurd h1 h43
              have hhopF : next = 0 → decide (at_ = 40) = true := fun h0 => by
                have : at_ = 40 := by
                  by_contra hne; exact hbad0 (by simp [h0, hne])
                simp [this]
              have hdrop2 : h_w.drop 2 = ((pkt.drop (at_ + 2)).take (len - 2)).map _root_.Link.ofWire := by
                simp only [h_w, h_u8, ← List.map_drop, List.drop_take, List.drop_drop]
              have htail' : _root_.Link.Nd.ExtensionChain {} (pkt.map _root_.Link.ofWire)
                  ((pkt.drop start).map _root_.Link.ofWire) false false (_root_.Link.byteAt h_w 0)
                  ((pkt.drop (at_ + len)).map _root_.Link.ofWire)
                  (((pkt.drop (at_ + len)).take (start - (at_ + len))).map _root_.Link.ofWire) 0 none := by
                rw [hbyte_hw 0 (by omega), Nat.add_zero]; rwa [hnot40] at hchain
              exact _root_.Link.Nd.ExtensionChain.options (decide (at_ = 40)) next h_w _ _ 0 none
                hkok hhopF (by rw [hh_len, hbyte_hw 1 (by omega)])
                (fun _ => hdrop2 ▸ optionsSkip_of_ndExtOptionsSkip _ hsk) htail'
            · rw [ite_eq_right hsk] at hnd; cases hnd
        · rw [ite_eq_right hlen_le] at hnd; cases hnd
      · rw [ite_eq_right h8] at hnd; cases hnd
    · rw [ite_eq_right hkind] at hnd
      by_cases h58 : (next == 58 && decide (at_ < pkt.length)) = true
      · rw [ite_eq_left h58] at hnd
        obtain rfl := Option.some.inj hnd
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h58
        obtain ⟨rfl, hlt⟩ := h58
        refine ⟨le_refl _, hlt, ?_⟩
        simpa using _root_.Link.Nd.ExtensionChain.upper (layer := {}) (packet := pkt.map _root_.Link.ofWire)
          (icmp := (pkt.drop at_).map _root_.Link.ofWire) (sending := false) (decide (at_ = 40))
      · rw [ite_eq_right h58] at hnd; cases hnd

theorem conflicts_false_of_envelope_none {R : Type} {p : Nat} {v : View R}
    {f : Octets} {data : Slice U8}
    (hcar : EthCarries f 0x86dd data.val)
    (henv : ndwire.envelope data = ok none) :
    ∀ a, v.conflicts p f a = false := by
  obtain ⟨res, hres, hspec⟩ := LinkLayerReceive.envelope_spec data
  rw [henv] at hres; obtain rfl := Library.ok_inj hres
  intro a
  by_contra hne
  have htrue : v.conflicts p f a = true := Bool.eq_true_of_not_eq_false hne
  have ⟨kind, flags, src, dst, target, nonce, hasSlla, hndm, hkind1356⟩ :
      ∃ kind flags src dst target nonce hasSlla,
        ndMessage f = some (kind, flags, src, dst, target, nonce, hasSlla) ∧ (kind = 135 ∨ kind = 136) := by
    unfold View.conflicts at htrue
    split at htrue; · cases htrue
    cases hp : v.ports[p]? with
    | none => rw [hp] at htrue; cases htrue
    | some o =>
      rw [hp] at htrue
      cases o with
      | none => cases htrue
      | some set =>
        dsimp only at htrue
        cases hm : set.device.medium with
        | Ip => rw [hm] at htrue; cases htrue
        | Ethernet =>
          cases hhw : set.hardware with
          | Ip => rw [hm, hhw] at htrue; cases htrue
          | Ethernet me =>
            rw [hm, hhw] at htrue; dsimp only at htrue
            cases hndm : ndMessage f with
            | none => rw [hndm] at htrue; simp at htrue
            | some tup =>
              rcases tup with ⟨kind, flags, src, dst, target, nonce, hasSlla⟩
              rw [hndm] at htrue
              by_cases hbad : (decide (set.device.max_transmission_unit.val - 14 < 1280) ||
                  decide (max ((if (byte f 12 == 0x81 && byte f 13 == 0) = true then 18 else 14) +
                    (set.device.max_transmission_unit.val - 14)) 1996 < f.length) ||
                  byte f 0 % 2 == 0 && part f 0 6 != me.val) = true
              · rw [ite_eq_left hbad] at htrue; cases htrue
              · rw [ite_eq_right hbad] at htrue
                simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at htrue
                refine ⟨kind, flags, src, dst, target, nonce, hasSlla, rfl, ?_⟩
                rcases htrue.2 with h1 | h2
                · exact Or.inl h1.1.1.1.1
                · exact Or.inr h2.1
  unfold ndMessage at hndm
  have hcar' : _root_.Link.Eth.carried (spec f) = some (0x86dd, spec data.val) := hcar
  rw [hcar'] at hndm
  have hndm_inner :
      (if 40 ≤ (spec data.val).length && ((spec data.val).getD 0 0).toNat / 16 == 6 && (spec data.val).getD 7 0 == 255 then
        let size := ((spec data.val).getD 4 0).toNat * 256 + ((spec data.val).getD 5 0).toNat
        if 40 + size ≤ (spec data.val).length then
          let pkt := ((spec data.val).take (40 + size)).map fun b => Wire.byte b.toNat
          match ndExtHeaders pkt (byte pkt 6) 40 with
          | some start =>
            let icmp := pkt.drop start
            let src := part pkt 8 16
            let dst := part pkt 24 16
            if 24 ≤ icmp.length && byte icmp 1 == 0 && Wire.onesSum (pseudo icmp.length src dst ++ icmp) == 65535 then
              let kind := byte icmp 0
              match ndOptions kind (icmp.drop 24) with
              | some (nonce, hasSlla) => some (kind, byte icmp 4, src, dst, part icmp 8 16, nonce, hasSlla)
              | none => none
            else none
          | none => none
        else none
      else none) = some (kind, flags, src, dst, target, nonce, hasSlla) := hndm
  split at hndm_inner
  · rename_i hhdr
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hhdr
    let size := ((spec data.val).getD 4 0).toNat * 256 + ((spec data.val).getD 5 0).toNat
    dsimp only at hndm_inner
    split at hndm_inner
    · rename_i h40size
      let pkt := ((spec data.val).take (40 + size)).map fun b => Wire.byte b.toNat
      have hpkt_eq : pkt = data.val.take (40 + size) := by
        dsimp only [pkt]
        rw [show (spec data.val).take (40 + size) = spec (data.val.take (40 + size)) by simp [spec, List.map_take]]
        induction data.val.take (40 + size) with
        | nil => rfl
        | cons x xs ihx =>
          simp only [spec, List.map_cons, List.cons.injEq]
          exact ⟨UScalar.eq_of_val_eq (by rw [Wire.byte_val]; exact Nat.mod_eq_of_lt x.hBounds), ihx⟩
      cases hex : ndExtHeaders pkt (byte pkt 6) 40 with
      | none => rw [hex] at hndm_inner; cases hndm_inner
      | some start =>
        rw [hex] at hndm_inner; dsimp only at hndm_inner
        split at hndm_inner
        · rename_i hicmp_ok
          cases hopts : ndOptions (byte (pkt.drop start) 0) ((pkt.drop start).drop 24) with
          | none => rw [hopts] at hndm_inner; cases hndm_inner
          | some pr =>
            rw [hopts] at hndm_inner
            have hkind_eq : byte (pkt.drop start) 0 = kind := by
              have := Option.some.inj hndm_inner; exact (Prod.mk.inj this).1
            obtain ⟨h40s, hlt_s, hchain⟩ := extensionChain_of_ndExtHeaders pkt (pkt.length - 40) (byte pkt 6) 40 start rfl (le_refl 40) hex
            have h40size' : 40 + size ≤ data.val.length := by
              simpa [size, spec] using h40size
            have hbe4 : _root_.Link.be16At (data.val.map _root_.Link.ofWire) 4 = size := rfl
            have hpkt_map : pkt.map _root_.Link.ofWire = (data.val.map _root_.Link.ofWire).take (40 + size) := by
              rw [hpkt_eq, List.map_take]
            have hpkt_len : pkt.length = 40 + size := by
              rw [hpkt_eq, List.length_take, Nat.min_eq_left h40size']
            let rawPkt := (data.val.map _root_.Link.ofWire).take (40 + size)
            let hdr := rawPkt.take 40
            let payload := rawPkt.drop 40
            let icmpW := (pkt.drop start).map _root_.Link.ofWire
            let extW := ((pkt.drop 40).take (start - 40)).map _root_.Link.ofWire
            let ip : _root_.Link.Nd.IpFields :=
              { src := _root_.Link.Nd.ip6At hdr 8, dst := _root_.Link.Nd.ip6At hdr 24,
                hopLimit := 255, extensionHeaders := extW, securityOverhead := 0,
                checksumDestination := none }
            have hmatch : _root_.Link.Nd.Ipv6PacketMatches {} false ip icmpW
                ((data.val.map _root_.Link.ofWire).take (40 + _root_.Link.be16At (data.val.map _root_.Link.ofWire) 4)) := by
              rw [hbe4]
              refine ⟨hdr, payload, none, (List.take_append_drop 40 rawPkt).symm, by simp [hdr, rawPkt]; omega, ?_, ?_, ?_, rfl, rfl, ?_, ?_, rfl⟩
              · have hget0 : _root_.Link.byteAt hdr 0 = ((spec data.val).getD 0 0).toNat := by
                  simp [hdr, rawPkt, _root_.Link.byteAt, spec, List.getD_eq_getElem?_getD,
                    List.getElem?_take_of_lt (show 0 < 40 by decide),
                    List.getElem?_take_of_lt (show 0 < 40 + size by omega)]
                  rfl
                rw [hget0]; exact hhdr.1.2
              · have hget4 : _root_.Link.be16At hdr 4 = size := by
                  rw [← hbe4]
                  simp [hdr, rawPkt, _root_.Link.be16At, _root_.Link.byteAt,
                    List.getD_eq_getElem?_getD, List.getElem?_take_of_lt (show 4 < 40 by decide),
                    List.getElem?_take_of_lt (show 5 < 40 by decide),
                    List.getElem?_take_of_lt (show 4 < 40 + size by omega),
                    List.getElem?_take_of_lt (show 5 < 40 + size by omega)]
                rw [hget4]; simp [payload, rawPkt]; omega
              · have hget7 : _root_.Link.byteAt hdr 7 = ((spec data.val).getD 7 0).toNat := by
                  simp [hdr, rawPkt, _root_.Link.byteAt, spec, List.getD_eq_getElem?_getD,
                    List.getElem?_take_of_lt (show 7 < 40 by decide),
                    List.getElem?_take_of_lt (show 7 < 40 + size by omega)]
                  rfl
                rw [hget7, hhdr.2]; rfl
              · have hnh6 : _root_.Link.byteAt hdr 6 = byte pkt 6 := by
                  rw [show byte pkt 6 = _root_.Link.byteAt (pkt.map _root_.Link.ofWire) 6 from (LinkLayerReceive.byteAt_map pkt 6).symm, hpkt_map]
                  simp [hdr, rawPkt, _root_.Link.byteAt, List.getD_eq_getElem?_getD,
                    List.getElem?_take_of_lt (show 6 < 40 by decide)]
                rw [hnh6, show payload = (pkt.drop 40).map _root_.Link.ofWire by rw [List.map_drop, hpkt_map]]
                simpa [hpkt_map, ip, icmpW, extW, List.map_drop, List.map_take] using hchain
              · simp [payload, rawPkt, ip, extW, icmpW, hpkt_len]; omega
            have hkindSome : (_root_.Link.Nd.kindOf (_root_.Link.byteAt icmpW 0)).isSome = true := by
              have hb0 : _root_.Link.byteAt icmpW 0 = kind := by
                rw [LinkLayerReceive.byteAt_map]; exact hkind_eq
              rw [hb0]
              rcases hkind1356 with rfl | rfl <;> decide
            exact hspec ip icmpW ⟨hmatch, hkindSome⟩
        · cases hndm_inner
    · cases hndm_inner
  · cases hndm_inner

end RouterProofs.Contained.Link
