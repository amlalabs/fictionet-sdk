import LinkLayerState
import LinkLayerReceive
import LinkLayerArp
import LinkRfc
import LinkLayerEthDecodeMax

/-! # Ethernet frame reception (`arrive`) and trivial `Takes`/`Layer`/`Holds` specs

Proves the Ethernet reception dispatch of `ArrayLink` (`Link Mem`) against
`Link.Calls.Step`, `Link.Eth.HandsUp`, and `StateInv`:

1. `cast_of_spec` and `input_of_spec`: exact correspondence between `cast_of`,
   `input_of`, `Link.Eth.cast`, `Link.Eth.isGroup`, `c.station.recog.Recognizes`,
   and `Link.Eth.HandsUp`.
2. `envelope_none_not_carriesNd`: when `ndwire.envelope data = ok none`, an
   IPv6-typed Ethernet frame carrying `data` does not satisfy `Link.Calls.CarriesNd`.
3. `eth_decode_with_limit_typed_bounds` / `eth_decode_typed_bounds`: valid slice bounds
   for typed spans of `ethernet.decode_with_limit` (any limit) and `ethernet.decode`.
4. `arrive_eth_dispatch_spec`: complete Ethernet `arrive` wrapper over every branch
   (`decode = Err`, unrecognized unicast, `Payload.Llc`, non-IP/ARP typed frames,
   IPv4, ARP via `LinkLayerArp.arp_frame_spec` / full-queue callback, and IPv6 via
   discovery callback + `envelope_none_not_carriesNd`).
5. Trivial `Takes` / `Layer` / `Holds` trait methods:
   `refused_spec`, `held_spec`, `held_refused_spec`, `release_spec`,
   `unsent_spec`, and `header_now_device_refused_spec`. -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkLayerReceive

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false

namespace LinkLayerEthArrive

/-! ## Section 1: MAC helpers, `cast_of_spec`, `input_of_spec`, and `HandsUp` -/

theorem ofWire_inj {a b : U8} (h : _root_.Link.ofWire a = _root_.Link.ofWire b) : a = b := by
  apply UScalar.eq_of_val_eq
  have h1 := congrArg UInt8.toNat h
  simpa [_root_.Link.ofWire] using h1

theorem macOf_eq_iff (a b : Std.Array U8 6#usize) :
    macOf a = macOf b ↔ a.val = b.val := by
  constructor
  · intro h
    apply List.ext_getElem (by rw [a.property, b.property])
    intro i hi1 hi2
    have hi6 : i < 6 := by rw [a.property] at hi1; exact hi1
    have hget := congrArg (fun v : _root_.Link.Eth.Mac => v[i]'hi6) h
    simp only [macOf, Vector.getElem_ofFn] at hget
    have hwa := ofWire_inj hget
    rwa [LinkStationSend.getD_eq _ _ _ hi1, LinkStationSend.getD_eq _ _ _ hi2] at hwa
  · intro h
    apply Vector.ext
    intro i hi
    simp only [macOf, Vector.getElem_ofFn, h]

theorem macOf_broadcast : macOf BROADCAST = _root_.Link.Eth.broadcast := by
  apply Vector.ext
  intro i hi
  have hbr : BROADCAST.val = List.replicate 6 255#u8 := by
    simp [BROADCAST, Array.repeat]
  simp only [macOf, Vector.getElem_ofFn, _root_.Link.Eth.broadcast, Vector.getElem_replicate]
  rw [LinkStationSend.getD_eq _ _ _ (by rw [hbr]; simp; exact hi)]
  simp only [hbr, List.getElem_replicate]
  rfl

theorem isGroup_macOf (d : Std.Array U8 6#usize) :
    _root_.Link.Eth.isGroup (macOf d) = decide ((d.val.getD 0 0#u8).val % 2 = 1) := by
  unfold _root_.Link.Eth.isGroup
  simp only [macOf, Vector.getElem_ofFn]
  have hnat : (_root_.Link.ofWire (d.val.getD 0 0#u8)).toNat = (d.val.getD 0 0#u8).val := rfl
  rw [hnat]
  rfl

def isGroupCast : fictionet_interface_packets.LinkCast → Bool
  | .Unicast => false
  | .Multicast => true
  | .Broadcast => true

theorem cast_of_spec (dst : Std.Array U8 6#usize) :
    ∃ cast, cast_of dst = ok cast ∧
      readCast cast = _root_.Link.Eth.cast (macOf dst) ∧
      (cast = .Broadcast ↔ macOf dst = _root_.Link.Eth.broadcast) ∧
      (cast = .Multicast ↔ macOf dst ≠ _root_.Link.Eth.broadcast ∧ _root_.Link.Eth.isGroup (macOf dst) = true) ∧
      (cast = .Unicast ↔ _root_.Link.Eth.isGroup (macOf dst) = false) := by
  obtain ⟨cast, hok, heq⟩ := LinkStationSend.ok_of_spec (LinkStationSend.cast_of_spec dst)
  have hmb : macOf dst = _root_.Link.Eth.broadcast ↔ dst.val = BROADCAST.val := by
    rw [← macOf_broadcast, macOf_eq_iff]
  have hbr_grp : (BROADCAST.val.getD 0 0#u8).val % 2 = 1 := by
    have hbrv : BROADCAST.val = List.replicate 6 255#u8 := by simp [BROADCAST, Array.repeat]
    rw [hbrv]; decide
  refine ⟨cast, hok, ?_, ?_, ?_, ?_⟩
  · rw [heq]
    unfold _root_.Link.Eth.cast
    by_cases hbr : dst.val = BROADCAST.val
    · have hmb' : macOf dst = _root_.Link.Eth.broadcast := hmb.mpr hbr
      simp [hbr, hmb', readCast]
    · have hmb' : macOf dst ≠ _root_.Link.Eth.broadcast := fun h => hbr (hmb.mp h)
      simp only [hbr, hmb', ↓reduceIte, isGroup_macOf, decide_eq_true_eq]
      by_cases hg : (dst.val.getD 0 0#u8).val % 2 = 1 <;> simp only [hg, ↓reduceIte, readCast]
  · rw [heq, hmb]
    by_cases hbr : dst.val = BROADCAST.val
    · simp [hbr]
    · simp only [hbr, ↓reduceIte]
      split <;> simp
  · rw [heq, ne_eq, hmb, isGroup_macOf]
    by_cases hbr : dst.val = BROADCAST.val
    · simp [hbr]
    · simp only [hbr, ↓reduceIte, not_false_eq_true, true_and, decide_eq_true_eq]
      by_cases hg : (dst.val.getD 0 0#u8).val % 2 = 1 <;> simp [hg]
  · rw [heq, isGroup_macOf]
    by_cases hbr : dst.val = BROADCAST.val
    · simp only [hbr, ↓reduceIte, hbr_grp, decide_true, Bool.true_eq_false, iff_false]
      intro h; cases h
    · simp only [hbr, ↓reduceIte, decide_eq_false_iff_not]
      by_cases hg : (dst.val.getD 0 0#u8).val % 2 = 1 <;> simp [hg]

theorem recognizes_iff_of_stateInv {c : _root_.Link.Calls.Config} {s : ArrayLink}
    {q : _root_.Link.Calls.State} (inv : StateInv c s q) (dst : Std.Array U8 6#usize) :
    c.station.recog.Recognizes (macOf dst) ↔
      (_root_.Link.Eth.isGroup (macOf dst) = true ∨ dst.val = s.address.val) := by
  unfold _root_.Link.Eth.Recognition.Recognizes
  rw [inv.station_promisc, inv.station_mac, inv.station_active, macOf_eq_iff]
  constructor
  · rintro (h | h | h | h)
    · cases h
    · exact Or.inr h
    · exact Or.inl (by rw [h]; exact _root_.Link.Eth.isGroup_broadcast)
    · exact Or.inl h
  · rintro (h | h)
    · exact Or.inr (Or.inr (Or.inr h))
    · exact Or.inr (Or.inl h)

theorem input_of_spec (kind : U16) (cast : fictionet_interface_packets.LinkCast) (bytes : Slice U8) :
    ∃ o, input_of kind cast bytes = ok o ∧
      (kind = IPV4 → o = some (.Ipv4 bytes cast)) ∧
      (kind = IPV6 → o = some (.Ipv6 bytes (isGroupCast cast))) ∧
      (kind ≠ IPV4 → kind ≠ IPV6 → o = none) := by
  unfold input_of
  by_cases h4 : kind = IPV4
  · refine ⟨some (.Ipv4 bytes cast), by simp [h4], fun _ => rfl,
      fun h6 => absurd (h4.symm.trans h6) (by simp [IPV4, IPV6]), fun hn _ => absurd h4 hn⟩
  · by_cases h6 : kind = IPV6
    · refine ⟨some (.Ipv6 bytes (isGroupCast cast)), ?_,
        fun h => absurd h h4, fun _ => rfl, fun _ hn => absurd h6 hn⟩
      cases cast <;> simp [h4, h6, IPV4, IPV6, Std.bind_ok, isGroupCast]
    · exact ⟨none, by simp [h4, h6], fun h => absurd h h4, fun h => absurd h h6, fun _ _ => rfl⟩

theorem ipv4_val : IPV4.val = _root_.Link.Eth.etherTypeIPv4 := by
  simp [IPV4, _root_.Link.Eth.etherTypeIPv4]

theorem ipv6_val : IPV6.val = _root_.Link.Eth.etherTypeIPv6 := by
  simp [IPV6, _root_.Link.Eth.etherTypeIPv6]

theorem arp_val : ARP.val = _root_.Link.Eth.etherTypeArp := by
  simp [ARP, _root_.Link.Eth.etherTypeArp]

theorem handsUp_typed_ipv4 {r : _root_.Link.Eth.Recognition} {f : _root_.Link.Eth.Frame}
    {bytes : Slice U8} {cast : fictionet_interface_packets.LinkCast}
    (hrecog : r.Recognizes f.dst) (htag : f.tag = none) (hown : ¬ _root_.Link.Eth.OwnMulticast r f)
    (hpay : f.payload = .typed _root_.Link.Eth.etherTypeIPv4 (bytes.val.map _root_.Link.ofWire))
    (hcast : readCast cast = _root_.Link.Eth.cast f.dst) :
    _root_.Link.Eth.HandsUp r f (some (readIpInput (.Ipv4 bytes cast))) := by
  unfold _root_.Link.Eth.HandsUp _root_.Link.Eth.HandsUpClient
  simp only [hrecog, htag, hown, not_false_eq_true, and_self, ↓reduceIte, hpay, readIpInput, hcast]

theorem handsUp_typed_ipv6 {r : _root_.Link.Eth.Recognition} {f : _root_.Link.Eth.Frame}
    {bytes : Slice U8} {cast : fictionet_interface_packets.LinkCast}
    (hrecog : r.Recognizes f.dst) (htag : f.tag = none)
    (hpay : f.payload = .typed _root_.Link.Eth.etherTypeIPv6 (bytes.val.map _root_.Link.ofWire))
    (hgrp : isGroupCast cast = _root_.Link.Eth.isGroup f.dst) :
    _root_.Link.Eth.HandsUp r f (some (readIpInput (.Ipv6 bytes (isGroupCast cast)))) := by
  unfold _root_.Link.Eth.HandsUp _root_.Link.Eth.HandsUpClient
  have hne : _root_.Link.Eth.etherTypeIPv6 ≠ _root_.Link.Eth.etherTypeIPv4 := by decide
  have hown : ¬ _root_.Link.Eth.OwnMulticast r f := by
    rintro ⟨-, -, h4⟩
    simp only [_root_.Link.Eth.carriesIpv4, hpay] at h4
    exact absurd h4 (by decide)
  simp only [hrecog, htag, hown, not_false_eq_true, and_self, ↓reduceIte, hpay, hne, readIpInput, hgrp]

theorem handsUp_typed_other {r : _root_.Link.Eth.Recognition} {f : _root_.Link.Eth.Frame}
    {et : Nat} {data : _root_.Link.Bytes}
    (hpay : f.payload = .typed et data)
    (hne4 : et ≠ _root_.Link.Eth.etherTypeIPv4)
    (hne6 : et ≠ _root_.Link.Eth.etherTypeIPv6) :
    _root_.Link.Eth.HandsUp r f none := by
  unfold _root_.Link.Eth.HandsUp _root_.Link.Eth.HandsUpClient
  by_cases hrec : r.Recognizes f.dst ∧ f.tag = none ∧ ¬ _root_.Link.Eth.OwnMulticast r f
  · simp [hrec, hpay, hne4, hne6]
  · simp only [hrec, ↓reduceIte]

theorem handsUp_llc_none {r : _root_.Link.Eth.Recognition} {f : _root_.Link.Eth.Frame}
    {llc : _root_.Link.Bytes} (hpay : f.payload = .llc llc) :
    _root_.Link.Eth.HandsUp r f none := by
  unfold _root_.Link.Eth.HandsUp _root_.Link.Eth.HandsUpClient
  by_cases hrec : r.Recognizes f.dst ∧ f.tag = none ∧ ¬ _root_.Link.Eth.OwnMulticast r f
  · simp only [hrec, ↓reduceIte, hpay]
    cases _root_.Link.Eth.snapClient llc with
    | none => trivial
    | some p =>
      dsimp only
      split <;> simp
  · simp only [hrec, ↓reduceIte]

theorem handsUp_unrecognized {r : _root_.Link.Eth.Recognition} {f : _root_.Link.Eth.Frame}
    (hnrec : ¬ r.Recognizes f.dst) :
    _root_.Link.Eth.HandsUp r f none := by
  unfold _root_.Link.Eth.HandsUp
  simp [hnrec]

theorem handsUp_own {r : _root_.Link.Eth.Recognition} {f : _root_.Link.Eth.Frame}
    (hown : _root_.Link.Eth.OwnMulticast r f) :
    _root_.Link.Eth.HandsUp r f none := by
  unfold _root_.Link.Eth.HandsUp
  simp [hown]

/-- `Link.sent_here`: a multicast IPv4 frame from the link's own address. -/
theorem sent_here_spec (s : ArrayLink) (fr : Std.Array U8 6#usize) (kind : U16)
    (cast : fictionet_interface_packets.LinkCast) :
    ∃ b, Link.sent_here Mem s fr kind cast = ok b ∧
      (b = true ↔ (cast = .Multicast ∧ kind = IPV4 ∧ fr.val = s.address.val)) := by
  unfold Link.sent_here
  cases cast
  · exact ⟨false, by simp, by simp⟩
  · by_cases hk : kind = IPV4
    · exact ⟨decide (fr.val = s.address.val), by simp [hk, LinkStationSend.array_eq], by simp [hk]⟩
    · exact ⟨false, by simp [hk], by simp [hk]⟩
  · exact ⟨false, by simp, by simp⟩

/-- A typed frame from `fr` to `dst` is a multicast IPv4 packet this station
sent exactly when the Rust's `sent_here` says so. -/
theorem ownMulticast_iff {c : _root_.Link.Calls.Config} {s : ArrayLink}
    {q : _root_.Link.Calls.State} (inv : StateInv c s q) {f : _root_.Link.Eth.Frame}
    {fr dst : Std.Array U8 6#usize} {cast : fictionet_interface_packets.LinkCast}
    {kind : U16} {data : _root_.Link.Bytes}
    (hsrc : f.src = macOf fr) (hdst : f.dst = macOf dst)
    (hcast : readCast cast = _root_.Link.Eth.cast (macOf dst))
    (hpay : f.payload = .typed kind.val data) :
    _root_.Link.Eth.OwnMulticast c.station.recog f ↔
      (cast = .Multicast ∧ kind = IPV4 ∧ fr.val = s.address.val) := by
  unfold _root_.Link.Eth.OwnMulticast _root_.Link.Eth.carriesIpv4
  rw [hsrc, inv.station_mac, macOf_eq_iff, hdst, ← hcast, hpay]
  have hk : (kind.val == _root_.Link.Eth.etherTypeIPv4) = true ↔ kind = IPV4 := by
    rw [← ipv4_val, beq_iff_eq]
    exact ⟨UScalar.eq_of_val_eq, fun h => by rw [h]⟩
  have hc : readCast cast = .multicast ↔ cast = .Multicast := by
    cases cast <;> simp [readCast]
  simp only [hk, hc]
  tauto

/-! ## Section 2: `envelope_none_not_carriesNd` and `ethernet.decode` span bounds -/

/-- When `ndwire.envelope data = ok none`, an IPv6-typed Ethernet frame carrying `data`
cannot satisfy `Link.Calls.CarriesNd`. -/
theorem envelope_none_not_carriesNd (b : _root_.Link.Bytes) (f : _root_.Link.Eth.Frame)
    (data : Slice U8)
    (hpay : f.payload = .typed _root_.Link.Eth.etherTypeIPv6 (data.val.map _root_.Link.ofWire))
    (henv : ndwire.envelope data = ok none) :
    ¬ ∃ ip icmp, _root_.Link.Calls.CarriesNd b f ip icmp := by
  obtain ⟨res, hres, hspec⟩ := LinkLayerReceive.envelope_spec data
  rw [henv, ok.injEq] at hres
  subst hres
  rintro ⟨ip, icmp, -, -, d, hfd, hmatch, hkind⟩
  rw [hpay] at hfd
  cases hfd
  exact hspec ip icmp ⟨hmatch, hkind⟩

/-- Every typed span returned by `ethernet.decode_with_limit`, at any limit, lies inside `sl`
with `start ≤ end ≤ sl.length`. -/
theorem eth_decode_with_limit_typed_bounds (sl : Slice U8) (limit : Usize)
    {frame : fictionet_proto_link.ethernet.Frame}
    {kind : U16} {span}
    (hdec : fictionet_proto_link.ethernet.decode_with_limit sl limit = ok (.Ok frame))
    (hpay : frame.payload = .Typed kind span) :
    span.start.val ≤ span.end.val ∧ span.end.val ≤ sl.val.length := by
  by_cases hs : sl.val.length < 60
  · simp [fictionet_proto_link.ethernet.decode_with_limit, show Slice.len sl < 60#usize from hs] at hdec
  · by_cases hl : Slice.len sl > limit
    · simp [fictionet_proto_link.ethernet.decode_with_limit, show ¬ Slice.len sl < 60#usize from hs,
        hl] at hdec
    · have hh := LinkEthRead.header_spec sl (by omega)
      simp only [fictionet_proto_link.ethernet.decode_with_limit, show ¬ Slice.len sl < 60#usize from hs,
        hl, ↓reduceIte, hh, Std.bind_ok, Pz.u16_get,
        core.result.Result.Insts.CoreOpsTry.branch] at hdec
      have hpayload_typed : ∀ (lt : U16) (tagged : Bool) (out : core.result.Result fictionet_proto_link.ethernet.Payload fictionet_proto_link.ethernet.Error),
          fictionet_proto_link.ethernet.payload lt tagged (Slice.len sl) = ok out →
          out = .Ok (.Typed kind span) →
          span.start.val ≤ span.end.val ∧ span.end.val ≤ sl.val.length := by
        intro lt tagged out hp hout
        subst hout
        let first : Usize := if tagged then 18#usize else 14#usize
        have hfirst : (if tagged then ok 18#usize else ok 14#usize) = ok first := by
          cases tagged <;> rfl
        have hns : ¬ Slice.len sl < 60#usize := by scalar_tac
        have hfirst_le : first.val ≤ 18 := by cases tagged <;> simp [first]
        simp only [fictionet_proto_link.ethernet.payload, hns, ↓reduceIte, hfirst, Std.bind_ok] at hp
        by_cases hlt1500 : lt ≤ 1500#u16
        · simp only [hlt1500, ↓reduceIte, lift, Std.bind_ok] at hp
          have hc : (UScalar.cast .Usize lt).val = lt.val :=
            UScalar.cast_val_mod_pow_of_inBounds_eq .Usize lt (by have := lt.hmax; scalar_tac)
          obtain ⟨fin, hfin, _⟩ := LinkStationSend.ok_of_spec
            (Usize.add_spec (x := first) (y := UScalar.cast .Usize lt) (by rw [hc]; scalar_tac))
          rw [hfin, Std.bind_ok] at hp
          split at hp
          · rw [ok.injEq] at hp; cases hp
          · split at hp
            · split at hp <;> (rw [ok.injEq] at hp; cases hp)
            · rw [ok.injEq] at hp; cases hp
        · simp only [hlt1500, ↓reduceIte] at hp
          split at hp
          · rw [ok.injEq] at hp; cases hp
          · rw [ok.injEq] at hp; cases hp
            exact ⟨by scalar_tac, by scalar_tac⟩
      by_cases ht : LinkPz.num16 (LinkEthRead.headerValue sl.val).length_type = 33024#u16
      · simp only [ht, ↓reduceIte] at hdec
        let rest := sl.drop 14#usize
        have hrest : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice U8)
            sl ⟨14#usize⟩ = ok rest := by
          simp [core.slice.index.Slice.index, core.slice.index.SliceIndexRangeFromUsizeSlice.index,
            show 14 ≤ sl.val.length by omega, rest]
        rw [hrest, Std.bind_ok, LinkEthRead.tag_spec rest (by simp [rest]; omega), Std.bind_ok] at hdec
        simp only [lift, Std.bind_ok] at hdec
        by_cases hr : LinkPz.num16 (LinkEthTag.tagValue rest.val).control &&& 4095#u16 = 4095#u16
        · simp [hr] at hdec
        · simp only [hr, ↓reduceIte] at hdec
          obtain ⟨p, hp, _⟩ := LinkEthDecode.payload_spec sl.val (LinkPz.num16 (LinkEthTag.tagValue rest.val).length_type) true (Slice.len sl) rfl
          rw [hp, Std.bind_ok] at hdec
          cases p with
          | Err e => simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from] at hdec
          | Ok pl =>
            simp only [Std.bind_ok, ok.injEq, core.result.Result.Ok.injEq] at hdec
            subst hdec
            simp only at hpay
            exact hpayload_typed _ true (.Ok pl) hp (by rw [hpay])
      · simp only [ht, ↓reduceIte] at hdec
        obtain ⟨p, hp, _⟩ := LinkEthDecode.payload_spec sl.val (LinkPz.num16 (LinkEthRead.headerValue sl.val).length_type) false (Slice.len sl) rfl
        rw [hp, Std.bind_ok] at hdec
        cases p with
        | Err e => simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from] at hdec
        | Ok pl =>
          simp only [Std.bind_ok, ok.injEq, core.result.Result.Ok.injEq] at hdec
          subst hdec
          simp only at hpay
          exact hpayload_typed _ false (.Ok pl) hp (by rw [hpay])

/-- Every typed span returned by `ethernet.decode` lies inside `sl` with `start ≤ end ≤ sl.length`. -/
theorem eth_decode_typed_bounds (sl : Slice U8)
    {frame : fictionet_proto_link.ethernet.Frame}
    {kind : U16} {span}
    (hdec : fictionet_proto_link.ethernet.decode sl = ok (.Ok frame))
    (hpay : frame.payload = .Typed kind span) :
    span.start.val ≤ span.end.val ∧ span.end.val ≤ sl.val.length :=
  eth_decode_with_limit_typed_bounds sl _ hdec hpay

theorem eth_slice_range_spec (sl : Slice U8) (start «end» : Usize)
    (h1 : start.val ≤ «end».val) (h2 : «end».val ≤ sl.val.length) :
    ∃ sub : Slice U8,
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) sl
        { start := start, «end» := «end» } = ok sub ∧
      sub.val = (sl.val.drop start.val).take («end».val - start.val) := by
  have hrange : start ≤ «end» ∧ «end» ≤ sl.length := ⟨by scalar_tac, by scalar_tac⟩
  let l := (sl.val.drop start.val).take («end».val - start.val)
  have hl_bound : l.length ≤ Usize.max := by
    have hp := sl.property
    have : l.length ≤ sl.val.length := by simp [l]
    omega
  refine ⟨Slice.from l hl_bound, ?_, ?_⟩
  · simp only [core.slice.index.Slice.index, core.slice.index.SliceIndexRangeUsizeSlice.index,
      hrange, and_self, ↓reduceIte, ok.injEq]
    apply Slice.ext
    simp [l, List.slice]
  · simp [l]

/-! ## Section 3: Full Ethernet `arrive` dispatch (`arrive_eth_dispatch_spec`) -/

private theorem callNow_idem (now : U64) : callNow (callNow now) = callNow now := by
  apply UScalar.eq_of_val_eq
  rw [callNow_val, callNow_val]
  omega

/-- On an Ethernet link whose receive limit is `usize::MAX`, `arrive` is `arrive_ethernet`
at that limit. -/
private theorem arrive_ethernet_at_max (s : ArrayLink) (now : U64)
    (below : fictionet_interface_frames.Wire (Slice U8))
    (hmed : s.medium = .Ethernet) (hlim : s.receive_limit = core.num.Usize.MAX) :
    fictionet_layer_link.Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.arrive Mem s now below =
      Link.arrive_ethernet Mem s now below.bytes core.num.Usize.MAX := by
  cases s
  subst hmed hlim
  unfold fictionet_layer_link.Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.arrive
  simp only [Std.bind_tc_ok, Std.bind_ok]
  try (split; rename_i m b hmb; simp only [Prod.mk.injEq] at hmb; obtain ⟨rfl, rfl⟩ := hmb)
  simp only [Bool.false_eq_true, ↓reduceIte, Link.impl.receive_limit, Std.bind_tc_ok, Std.bind_ok]
  rfl

private theorem runs_append_local {S E : Type} {Init : S → Prop} {Step : S → E → S → Prop}
    {l₁ l₂ : List E} {q₁ q₂ : S}
    (h1 : Machines.Rfc.Runs Init Step l₁ q₁)
    (h2 : Machines.Rfc.Runs (fun x => x = q₁) Step l₂ q₂) :
    Machines.Rfc.Runs Init Step (l₁ ++ l₂) q₂ := by
  induction h2 with
  | nil h0 => subst h0; simpa using h1
  | snoc _ hstep ih =>
    rw [← List.append_assoc]
    exact Machines.Rfc.Runs.snoc ih hstep

private theorem arp_ofFrame_typed_ne_arp {f : _root_.Link.Eth.Frame} {et : Nat} {data : _root_.Link.Bytes}
    (hpay : f.payload = .typed et data) (hne : et ≠ _root_.Link.Eth.etherTypeArp) :
    _root_.Link.Arp.ofFrame f = none := by
  simp [_root_.Link.Arp.ofFrame, _root_.Link.Eth.Frame.client, hpay, hne]

private theorem not_carriesNd_of_typed_ne_ipv6 {b : _root_.Link.Bytes} {f : _root_.Link.Eth.Frame}
    {et : Nat} {data : _root_.Link.Bytes}
    (hpay : f.payload = .typed et data) (hne : et ≠ _root_.Link.Eth.etherTypeIPv6) :
    ¬ ∃ ip icmp, _root_.Link.Calls.CarriesNd b f ip icmp := by
  rintro ⟨ip, icmp, -, -, d, hfd, -⟩
  rw [hpay] at hfd; cases hfd; exact hne rfl

private theorem not_carriesNd_of_llc {b : _root_.Link.Bytes} {f : _root_.Link.Eth.Frame}
    {llc : _root_.Link.Bytes} (hpay : f.payload = .llc llc) :
    ¬ ∃ ip icmp, _root_.Link.Calls.CarriesNd b f ip icmp := by
  rintro ⟨ip, icmp, -, -, d, hfd, -⟩
  rw [hpay] at hfd; cases hfd

/-- A tagged frame goes nowhere: not to IP (`HandsUp`), not to ARP
(`Arp.ofFrame`), not to Neighbor Discovery (`CarriesNd`). -/
theorem tagged_ip_step {c : _root_.Link.Calls.Config} {s : ArrayLink} {q : _root_.Link.Calls.State}
    (inv : StateInv c s q) {b : _root_.Link.Bytes} {f : _root_.Link.Eth.Frame}
    (hrec : _root_.Link.Eth.Receives b (.ok f)) (htag : f.tag ≠ none) :
    _root_.Link.Calls.Step c q (.station (.ip b f none)) q := by
  have harp : _root_.Link.Arp.ofFrame f = none := by simp [_root_.Link.Arp.ofFrame, htag]
  have hup : _root_.Link.Eth.HandsUp c.station.recog f none := by
    unfold _root_.Link.Eth.HandsUp
    simp [htag]
  refine ⟨q.arp, q.nd.missedDeadline, ⟨hrec, harp, hup, rfl⟩, rfl, by cases q; rfl,
    fun _ _ _ h => ?_, Or.inr inv.bareIp_false⟩
  cases h
  exact ⟨fun ⟨_, _, _, _, ht, _⟩ => htag ht, Or.inl inv.ipv6_enabled⟩

/-- Complete Ethernet `arrive` dispatch over all branches of `Link.arrive`:
* `ethernet.decode = Err _` → `Arrival.Done` via `[.tick now1, .station (.bad b err)]`
* Unrecognized unicast `dst ≠ s.address` → `Arrival.Done` via `[.tick now1, .station (.ip b f none)]` or `[.tick now1, .station (.arpIgnored b f)]`
* `Payload.Llc _` → `Arrival.Done` via `[.tick now1, .station (.ip b f none)]` or `[.tick now1, .station (.arpIgnored b f)]`
* `Payload.Typed kind span` with `kind ∉ {IPV4, IPV6, ARP}` → `Arrival.Done` via `[.tick now1, .station (.ip b f none)]`
* `kind = IPV4` → `Arrival.Up (.Packet (.Ipv4 sub cast))` via `[.tick now1, .station (.ip b f (some (.ipv4 ...)))]`
* `kind = ARP` → `Arrival.Done` via `LinkLayerArp.arp_frame_spec` (when `s1.owed_len < 8`) or `harp_full` (when `s1.owed_len = 8`)
* `kind = IPV6` → `hdisc` (if `handled = true`, `Arrival.Done`; if `handled = false`, `Arrival.Up (.Packet (.Ipv6 sub ...))` via `envelope_none_not_carriesNd`). -/
theorem arrive_eth_dispatch_spec {c : _root_.Link.Calls.Config} {s : ArrayLink}
    {q : _root_.Link.Calls.State} (inv : StateInv c s q)
    (now : U64) (below : fictionet_interface_frames.Wire (Slice U8))
    (harp_full : ∀ (f : _root_.Link.Eth.Frame) (sub : Slice U8) (q1 : _root_.Link.Calls.State),
      let s1 : ArrayLink := { s with now := if callNow now > s.now then callNow now else s.now }
      StateInv c s1 q1 →
      s1.owed_len.val = 8 →
      _root_.Link.Eth.Receives (below.bytes.val.map _root_.Link.ofWire) (.ok f) →
      c.station.recog.Recognizes f.dst → f.tag = none →
      f.payload = .typed _root_.Link.Eth.etherTypeArp (sub.val.map _root_.Link.ofWire) →
      ∃ s' es q',
        (do
          let s_t ← if s1.now ≥ s1.due then discovery.Link.timers Mem s1 s1.now else ok s1
          let s_p ← discovery.Link.prune_owed Mem s_t s1.now
          if s_p.owed_len = 8#usize then ok s_p else fictionet_layer_link.Link.arp Mem s_p s1.now sub) = ok s' ∧
        Machines.Rfc.Runs (fun x => x = q1) (_root_.Link.Calls.Step c) es q' ∧
        (es.flatMap (_root_.Link.Calls.rfc c).below) = [.frame (below.bytes.val.map _root_.Link.ofWire)] ∧
        (es.flatMap (_root_.Link.Calls.rfc c).above) = [] ∧
        (es.flatMap (_root_.Link.Calls.rfc c).up) = [] ∧
        (es.flatMap (_root_.Link.Calls.rfc c).down) = [] ∧
        (∀ e ∈ es, (_root_.Link.Calls.rfc c).time e = none ∨
          (_root_.Link.Calls.rfc c).time e = some s1.now.val) ∧
        StateInv c s' q')
    (hdisc : ∀ (f : _root_.Link.Eth.Frame) (srcMac : Std.Array U8 6#usize) (sub : Slice U8)
        (q1 : _root_.Link.Calls.State),
      let s1 : ArrayLink := { s with now := if callNow now > s.now then callNow now else s.now }
      StateInv c s1 q1 →
      _root_.Link.Eth.Receives (below.bytes.val.map _root_.Link.ofWire) (.ok f) →
      c.station.recog.Recognizes f.dst → f.tag = none →
      f.src = macOf srcMac →
      f.payload = .typed _root_.Link.Eth.etherTypeIPv6 (sub.val.map _root_.Link.ofWire) →
      ∃ handled s',
        discovery.Link.discovery Mem s1 s1.now srcMac sub = ok (handled, s') ∧
        (handled = true → ∃ es q',
          Machines.Rfc.Runs (fun x => x = q1) (_root_.Link.Calls.Step c) es q' ∧
          (es.flatMap (_root_.Link.Calls.rfc c).below) = [.frame (below.bytes.val.map _root_.Link.ofWire)] ∧
          (es.flatMap (_root_.Link.Calls.rfc c).above) = [] ∧
          (es.flatMap (_root_.Link.Calls.rfc c).up) = [] ∧
          (es.flatMap (_root_.Link.Calls.rfc c).down) = [] ∧
          (∀ e ∈ es, (_root_.Link.Calls.rfc c).time e = none ∨
            (_root_.Link.Calls.rfc c).time e = some s1.now.val) ∧
          StateInv c s' q') ∧
        (handled = false → ndwire.envelope sub = ok none ∧ s' = s1)) :
    ∃ a s' es q',
      linkTakes.arrive s now below = ok (a, s') ∧
      (a = .Done ∨ ∃ x, a = .Up x) ∧
      Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) es q' ∧
      (es.flatMap (_root_.Link.Calls.rfc c).below) = [.frame (below.bytes.val.map _root_.Link.ofWire)] ∧
      (es.flatMap (_root_.Link.Calls.rfc c).above) = [] ∧
      (es.flatMap (_root_.Link.Calls.rfc c).up) =
        (match a with | .Up x => [readToIp x] | _ => []) ∧
      (es.flatMap (_root_.Link.Calls.rfc c).down) = [] ∧
      (∀ e ∈ es, (_root_.Link.Calls.rfc c).time e = none ∨
        (_root_.Link.Calls.rfc c).time e = some (max s.now.val (callNow now).val)) ∧
      StateInv c s' q' := by
  let b : _root_.Link.Bytes := below.bytes.val.map _root_.Link.ofWire
  let now1 : U64 := if callNow now > s.now then callNow now else s.now
  let s1 : ArrayLink := { s with now := now1 }
  have hnow1_val : now1.val = max s.now.val (callNow now).val := advance_now_val s (callNow now)
  have hnow_le : s.now.val ≤ now1.val := by rw [hnow1_val]; exact le_max_left _ _
  have hs_eth : { s with medium := Medium.Ethernet } = s := by
    cases s with
    | mk medium _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
      have hm := inv.medium; simp only at hm; subst hm; rfl
  obtain ⟨m_tick, hm_tick⟩ := _root_.Link.Calls.exists_missedAt c q.nd now1.val
  let q1 : _root_.Link.Calls.State := { q.at now1.val with nd := { q.nd with missedDeadline := m_tick } }
  have hstep_tick : _root_.Link.Calls.Step c q (.tick now1.val) q1 :=
    ⟨by rw [inv.clock_eq]; exact hnow_le, m_tick, hm_tick, rfl⟩
  have hrun_tick : Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) [.tick now1.val] q1 := by
    have h1 : Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) ([] ++ [.tick now1.val]) q1 :=
      Machines.Rfc.Runs.snoc (Machines.Rfc.Runs.nil rfl) hstep_tick
    simpa using h1
  have inv1 : StateInv c s1 q1 :=
    (inv.tick now1 hnow_le).with_missedDeadline m_tick (fun h => hm_tick.mpr (Or.inl h))
  -- Unfold arrive through medium check and advance
  have harrive_unfold :
      linkTakes.arrive s now below =
      (do
        let r ← fictionet_proto_link.ethernet.decode_with_limit below.bytes core.num.Usize.MAX
        match r with
        | .Ok frame =>
          if core.option.Option.is_some frame.tag
          then ok (.Done, s1)
          else do
            let cast ← cast_of frame.destination
            let b1 ← match cast with
              | .Unicast => ok true
              | .Multicast => ok false
              | .Broadcast => ok false
            let b2 ← core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8
              frame.destination s1.address
            if b1 && b2
            then ok (.Done, s1)
            else
              match frame.payload with
              | .Typed kind span =>
                let sub ← core.slice.index.Slice.index
                  (core.slice.index.SliceIndexRangeUsizeSlice U8) below.bytes
                  { start := span.start, «end» := span.end }
                Link.client Mem s1 frame.source kind cast sub
              | .Llc _ => ok (.Done, s1)
        | .Err _ => ok (.Done, s1)) := by
    change fictionet_layer_link.Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.arrive Mem s now below = _
    rw [arrive_ethernet_at_max s now below inv.medium inv.receive_limit_eq]
    unfold Link.arrive_ethernet
    simp only [Std.bind_ok, call_time_eq, advance_spec, callNow_idem, s1, now1]
    rfl
  rw [harrive_unfold]
  obtain ⟨dec_out, hdec, hreceives⟩ := LinkLayerEthDecodeMax.eth_receives_max below.bytes
  rw [hdec, Std.bind_ok]
  cases dec_out with
  | Err err =>
    -- Branch 1: decode = Err _ -> Arrival.Done, Step.station (.bad b err')
    dsimp only at hreceives ⊢
    let err' : _root_.Link.Eth.Error :=
      (fun e : fictionet_proto_link.ethernet.Error =>
        match e with
        | .TooShort => .tooShort
        | .TooLong => .tooLong
        | .UndefinedLengthType => .undefinedLengthType
        | .LengthMismatch => .lengthMismatch
        | .ReservedVid => .reservedVid) err
    have hstep_bad : _root_.Link.Calls.Step c q1 (.station (.bad b err')) q1 := by
      refine ⟨q1.arp, q1.nd.missedDeadline, ⟨hreceives, rfl⟩, rfl, ?_, (fun _ _ _ h => by cases h), Or.inr inv1.bareIp_false⟩
      cases q1; rfl
    refine ⟨.Done, s1, [.tick now1.val, .station (.bad b err')], q1, rfl, Or.inl rfl,
      .snoc hrun_tick hstep_bad, rfl, rfl, rfl, rfl, ?_, inv1⟩
    intro e he
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · exact Or.inr (by simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps, hnow1_val])
    · exact Or.inl rfl
  | Ok frame =>
    dsimp only at hreceives ⊢
    let f : _root_.Link.Eth.Frame :=
      { dst := macOf frame.destination
        src := macOf frame.source
        tag := frame.tag.map fun v => _root_.Link.Eth.tciOf (v.val / 256) (v.val % 256)
        payload := match frame.payload with
          | .Typed n sp => .typed n.val
              (((below.bytes.val.drop sp.start.val).take (sp.end.val - sp.start.val)).map _root_.Link.ofWire)
          | .Llc sp => .llc
              (((below.bytes.val.drop sp.start.val).take (sp.end.val - sp.start.val)).map _root_.Link.ofWire) }
    have hrec_f : _root_.Link.Eth.Receives b (.ok f) := hreceives
    by_cases htagged : frame.tag.isSome = true
    · -- A tagged frame -> Arrival.Done, Step.station (.ip b f none)
      simp only [core.option.Option.is_some, htagged, ↓reduceIte]
      have hstep_ip : _root_.Link.Calls.Step c q1 (.station (.ip b f none)) q1 :=
        tagged_ip_step inv1 hrec_f (by intro h; simp [f] at h; simp [h] at htagged)
      refine ⟨.Done, s1, [.tick now1.val, .station (.ip b f none)], q1, rfl, Or.inl rfl,
        .snoc hrun_tick hstep_ip, rfl, rfl, rfl, rfl, ?_, inv1⟩
      intro e he
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · exact Or.inr (by simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps, hnow1_val])
      · exact Or.inl rfl
    have hftag : f.tag = none := by cases h : frame.tag <;> simp_all [f]
    simp only [core.option.Option.is_some, htagged, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨cast, hcast_ok, hcast_eq, hbr_iff, hmc_iff, huni_iff⟩ := cast_of_spec frame.destination
    rw [hcast_ok, Std.bind_ok]
    have hb1 : ∀ x : fictionet_interface_packets.LinkCast,
        (match x with
        | .Unicast => ok true
        | .Multicast => ok false
        | .Broadcast => ok false) = ok (!isGroupCast x) := fun x => by
      cases x <;> rfl
    rw [hb1 cast, Std.bind_ok, LinkStationSend.array_ne, Std.bind_ok]
    by_cases hdrop_uni : (!isGroupCast cast) && decide (frame.destination.val ≠ s1.address.val)
    · -- Branch 2: Unrecognized unicast frame -> Arrival.Done
      simp only [hdrop_uni, Bool.false_eq_true, ↓reduceIte]
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hdrop_uni
      have hcast_uni : cast = .Unicast := by
        cases hcg : cast <;> simp [hcg, isGroupCast] at hdrop_uni ⊢
      have hnot_grp : _root_.Link.Eth.isGroup (macOf frame.destination) = false :=
        huni_iff.mp hcast_uni
      have hnrecog : ¬ c.station.recog.Recognizes f.dst := by
        intro hrec
        have hr := (recognizes_iff_of_stateInv inv1 frame.destination).mp hrec
        rcases hr with hg | heq
        · rw [hnot_grp] at hg; cases hg
        · exact hdrop_uni.2 heq
      cases harpf : _root_.Link.Arp.ofFrame f with
      | none =>
        have hstep_ip : _root_.Link.Calls.Step c q1 (.station (.ip b f none)) q1 := by
          refine ⟨q1.arp, q1.nd.missedDeadline, ⟨hrec_f, harpf, handsUp_unrecognized hnrecog, rfl⟩,
            rfl, by cases q1; rfl, fun _ _ _ h => ?_, Or.inr inv1.bareIp_false⟩
          cases h
          exact ⟨fun ⟨h1, _⟩ => hnrecog h1, Or.inl inv1.ipv6_enabled⟩
        refine ⟨.Done, s1, [.tick now1.val, .station (.ip b f none)], q1, rfl, Or.inl rfl,
          .snoc hrun_tick hstep_ip, rfl, rfl, rfl, rfl, ?_, inv1⟩
        intro e he
        simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl
        · exact Or.inr (by simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps, hnow1_val])
        · exact Or.inl rfl
      | some x =>
        have hstep_ign : _root_.Link.Calls.Step c q1 (.station (.arpIgnored b f)) q1 := by
          refine ⟨q1.arp, q1.nd.missedDeadline, ⟨hrec_f, ⟨x, harpf⟩, Or.inl hnrecog, rfl⟩,
            rfl, by cases q1; rfl, (fun _ _ _ h => by cases h), Or.inr inv1.bareIp_false⟩
        refine ⟨.Done, s1, [.tick now1.val, .station (.arpIgnored b f)], q1, rfl, Or.inl rfl,
          .snoc hrun_tick hstep_ign, rfl, rfl, rfl, rfl, ?_, inv1⟩
        intro e he
        simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl
        · exact Or.inr (by simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps, hnow1_val])
        · exact Or.inl rfl
    · -- Recognized frame!
      simp only [hdrop_uni, Bool.false_eq_true, ↓reduceIte]
      have hrecog : c.station.recog.Recognizes f.dst := by
        apply (recognizes_iff_of_stateInv inv1 frame.destination).mpr
        cases hg : _root_.Link.Eth.isGroup (macOf frame.destination) with
        | true => exact Or.inl rfl
        | false =>
          right
          by_contra hne
          apply hdrop_uni
          simp [huni_iff.mpr hg, isGroupCast, hne]
      cases hpl : frame.payload with
      | Llc sp =>
        -- Branch 3: Recognized LLC frame -> Arrival.Done
        have hf_llc : f.payload = .llc
            (((below.bytes.val.drop sp.start.val).take (sp.end.val - sp.start.val)).map _root_.Link.ofWire) := by
          simp [f, hpl]
        cases harpf : _root_.Link.Arp.ofFrame f with
        | none =>
          have hstep_ip : _root_.Link.Calls.Step c q1 (.station (.ip b f none)) q1 := by
            refine ⟨q1.arp, q1.nd.missedDeadline, ⟨hrec_f, harpf, handsUp_llc_none hf_llc, rfl⟩,
              rfl, by cases q1; rfl, fun _ _ _ h => ?_, Or.inr inv1.bareIp_false⟩
            cases h
            exact ⟨fun ⟨_, hnd⟩ => not_carriesNd_of_llc hf_llc hnd, Or.inl inv1.ipv6_enabled⟩
          refine ⟨.Done, s1, [.tick now1.val, .station (.ip b f none)], q1, rfl, Or.inl rfl,
            .snoc hrun_tick hstep_ip, rfl, rfl, rfl, rfl, ?_, inv1⟩
          intro e he
          simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at he
          rcases he with rfl | rfl
          · exact Or.inr (by simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps, hnow1_val])
          · exact Or.inl rfl
        | some x =>
          have hstep_ign : _root_.Link.Calls.Step c q1 (.station (.arpIgnored b f)) q1 := by
            refine ⟨q1.arp, q1.nd.missedDeadline, ⟨hrec_f, ⟨x, harpf⟩, Or.inr (Or.inl ⟨_, hf_llc⟩), rfl⟩,
              rfl, by cases q1; rfl, (fun _ _ _ h => by cases h), Or.inr inv1.bareIp_false⟩
          refine ⟨.Done, s1, [.tick now1.val, .station (.arpIgnored b f)], q1, rfl, Or.inl rfl,
            .snoc hrun_tick hstep_ign, rfl, rfl, rfl, rfl, ?_, inv1⟩
          intro e he
          simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at he
          rcases he with rfl | rfl
          · exact Or.inr (by simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps, hnow1_val])
          · exact Or.inl rfl
      | Typed kind span =>
        dsimp only
        obtain ⟨hb1_le, hb2_le⟩ := eth_decode_with_limit_typed_bounds below.bytes _ hdec hpl
        obtain ⟨sub, hsub_ok, hsub_val⟩ := eth_slice_range_spec below.bytes span.start span.end hb1_le hb2_le
        rw [hsub_ok, Std.bind_ok]
        have hf_typed : f.payload = .typed kind.val (sub.val.map _root_.Link.ofWire) := by
          simp [f, hpl, hsub_val]
        unfold Link.client
        obtain ⟨own, hown_ok, hown_iff⟩ := sent_here_spec s1 frame.source kind cast
        rw [hown_ok, Std.bind_ok]
        by_cases hown_t : own = true
        · -- A multicast IPv4 packet this link sent: not delivered up (RFC 1112 7.3)
          have hsent := hown_iff.mp hown_t
          subst hown_t
          simp only [↓reduceIte]
          have hf_v4 : f.payload = .typed _root_.Link.Eth.etherTypeIPv4 (sub.val.map _root_.Link.ofWire) := by
            rw [hf_typed, hsent.2.1, ipv4_val]
          have hownf : _root_.Link.Eth.OwnMulticast c.station.recog f :=
            (ownMulticast_iff inv1 rfl rfl hcast_eq hf_typed).mpr hsent
          have hstep_ip : _root_.Link.Calls.Step c q1 (.station (.ip b f none)) q1 := by
            refine ⟨q1.arp, q1.nd.missedDeadline,
              ⟨hrec_f, arp_ofFrame_typed_ne_arp hf_v4 (by decide), handsUp_own hownf, rfl⟩,
              rfl, by cases q1; rfl, fun _ _ _ h => ?_, Or.inr inv1.bareIp_false⟩
            cases h
            exact ⟨fun ⟨_, hnd⟩ => not_carriesNd_of_typed_ne_ipv6 hf_v4 (by decide) hnd,
              Or.inl inv1.ipv6_enabled⟩
          refine ⟨.Done, s1, [.tick now1.val, .station (.ip b f none)], q1, rfl, Or.inl rfl,
            .snoc hrun_tick hstep_ip, rfl, rfl, rfl, rfl, ?_, inv1⟩
          intro e he
          simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at he
          rcases he with rfl | rfl
          · exact Or.inr (by simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps, hnow1_val])
          · exact Or.inl rfl
        have hsent : ¬ (cast = .Multicast ∧ kind = IPV4 ∧ frame.source.val = s1.address.val) :=
          fun h => hown_t (hown_iff.mpr h)
        simp only [Bool.not_eq_true] at hown_t
        subst hown_t
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hnown : ¬ _root_.Link.Eth.OwnMulticast c.station.recog f :=
          fun h => hsent ((ownMulticast_iff inv1 rfl rfl hcast_eq hf_typed).mp h)
        obtain ⟨o_in, ho_in, ho4, ho6, ho_none⟩ := input_of_spec kind cast sub
        rw [ho_in, Std.bind_ok]
        by_cases hk4 : kind = IPV4
        · -- Branch 4: IPv4 typed frame -> Arrival.Up (.Packet (.Ipv4 sub cast))
          rw [ho4 hk4]
          have hne6 : kind ≠ IPV6 := fun h => by
            have := hk4.symm.trans h; simp [IPV4, IPV6] at this
          simp only [hne6, ↓reduceIte]
          have hf_v4 : f.payload = .typed _root_.Link.Eth.etherTypeIPv4 (sub.val.map _root_.Link.ofWire) := by
            rw [hf_typed, hk4, ipv4_val]
          have hstep_ip : _root_.Link.Calls.Step c q1
              (.station (.ip b f (some (readIpInput (.Ipv4 sub cast))))) q1 := by
            refine ⟨q1.arp, q1.nd.missedDeadline,
              ⟨hrec_f, arp_ofFrame_typed_ne_arp hf_v4 (by decide),
               handsUp_typed_ipv4 hrecog hftag hnown hf_v4 hcast_eq, rfl⟩,
              rfl, by cases q1; rfl, fun _ _ _ h => ?_, Or.inr inv1.bareIp_false⟩
            cases h
            exact ⟨fun ⟨_, hnd⟩ => not_carriesNd_of_typed_ne_ipv6 hf_v4 (by decide) hnd,
              Or.inl inv1.ipv6_enabled⟩
          refine ⟨.Up (.Packet (.Ipv4 sub cast)), s1,
            [.tick now1.val, .station (.ip b f (some (readIpInput (.Ipv4 sub cast))))], q1,
            rfl, Or.inr ⟨_, rfl⟩, .snoc hrun_tick hstep_ip, rfl, rfl, rfl, rfl, ?_, inv1⟩
          intro e he
          simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at he
          rcases he with rfl | rfl
          · exact Or.inr (by simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps, hnow1_val])
          · exact Or.inl rfl
        · by_cases hk6 : kind = IPV6
          · -- Branch 5: IPv6 typed frame -> discovery callback
            rw [ho6 hk6]
            simp only [hk6, ↓reduceIte]
            have hf_v6 : f.payload = .typed _root_.Link.Eth.etherTypeIPv6 (sub.val.map _root_.Link.ofWire) := by
              rw [hf_typed, hk6, ipv6_val]
            obtain ⟨handled, s', hdisc_ok, htrue, hfalse⟩ :=
              hdisc f frame.source sub q1 inv1 hrec_f hrecog hftag rfl hf_v6
            rw [hdisc_ok]
            simp only [Std.bind_tc_ok, Std.bind_ok]
            cases handled with
            | true =>
              obtain ⟨es2, q', hrun2, hbel2, hab2, hup2, hdn2, htm2, inv'⟩ := htrue rfl
              refine ⟨.Done, s', [.tick now1.val] ++ es2, q', rfl, Or.inl rfl,
                runs_append_local hrun_tick hrun2,
                by rw [List.flatMap_append, hbel2]; rfl,
                by rw [List.flatMap_append, hab2]; rfl,
                by rw [List.flatMap_append, hup2]; rfl,
                by rw [List.flatMap_append, hdn2]; rfl,
                ?_, inv'⟩
              intro e he
              rcases List.mem_append.mp he with h1 | h2
              · simp only [List.mem_singleton] at h1; subst h1
                exact Or.inr (by simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps, hnow1_val])
              · have h := htm2 e h2; dsimp only at h; rwa [hnow1_val] at h
            | false =>
              obtain ⟨henv_none, hs'_eq⟩ := hfalse rfl
              subst hs'_eq
              have hgrp_eq : isGroupCast cast = _root_.Link.Eth.isGroup f.dst := by
                cases hcg : cast with
                | Unicast => exact (huni_iff.mp hcg).symm
                | Multicast => exact (hmc_iff.mp hcg).2.symm
                | Broadcast =>
                  show true = _root_.Link.Eth.isGroup (macOf frame.destination)
                  rw [hbr_iff.mp hcg, _root_.Link.Eth.isGroup_broadcast]
              have hstep_ip : _root_.Link.Calls.Step c q1
                  (.station (.ip b f (some (readIpInput (.Ipv6 sub (isGroupCast cast)))))) q1 := by
                refine ⟨q1.arp, q1.nd.missedDeadline,
                  ⟨hrec_f, arp_ofFrame_typed_ne_arp hf_v6 (by decide),
                   handsUp_typed_ipv6 hrecog hftag hf_v6 hgrp_eq, rfl⟩,
                  rfl, by cases q1; rfl, fun _ _ _ h => ?_, Or.inr inv1.bareIp_false⟩
                cases h
                exact ⟨fun ⟨_, hnd⟩ => envelope_none_not_carriesNd b f sub hf_v6 henv_none hnd,
                  Or.inl inv1.ipv6_enabled⟩
              refine ⟨.Up (.Packet (.Ipv6 sub (isGroupCast cast))),
                s1,
                [.tick now1.val, .station (.ip b f (some (readIpInput (.Ipv6 sub (isGroupCast cast)))))],
                q1, rfl, Or.inr ⟨_, rfl⟩, .snoc hrun_tick hstep_ip, rfl, rfl, rfl, rfl, ?_, inv1⟩
              intro e he
              simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at he
              rcases he with rfl | rfl
              · exact Or.inr (by simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps, hnow1_val])
              · exact Or.inl rfl
          · -- Neither IPv4 nor IPv6
            rw [ho_none hk4 hk6]
            by_cases hkarp : kind = ARP
            · -- Branch 6: ARP typed frame -> arp_frame_spec or harp_full
              simp only [hkarp, ↓reduceIte]
              have hf_arp : f.payload = .typed _root_.Link.Eth.etherTypeArp (sub.val.map _root_.Link.ofWire) := by
                rw [hf_typed, hkarp, arp_val]
              rcases LinkLayerArp.arp_frame_spec inv1 b f sub hrec_f hrecog hftag hf_arp with
                ⟨hfull, harpf_eq⟩ | ⟨_, s', es2, q', harpf_ok, hrun2, hbel2, hab2, hup2, hdn2, htm2, inv'⟩
              · rw [harpf_eq]
                obtain ⟨s', es2, q', hdo_ok, hrun2, hbel2, hab2, hup2, hdn2, htm2, inv'⟩ :=
                  harp_full f sub q1 inv1 hfull hrec_f hrecog hftag hf_arp
                rw [hdo_ok, Std.bind_ok]
                refine ⟨.Done, s', [.tick now1.val] ++ es2, q', rfl, Or.inl rfl,
                  runs_append_local hrun_tick hrun2,
                  by rw [List.flatMap_append, hbel2]; rfl,
                  by rw [List.flatMap_append, hab2]; rfl,
                  by rw [List.flatMap_append, hup2]; rfl,
                  by rw [List.flatMap_append, hdn2]; rfl,
                  ?_, inv'⟩
                intro e he
                rcases List.mem_append.mp he with h1 | h2
                · simp only [List.mem_singleton] at h1; subst h1
                  exact Or.inr (by simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps, hnow1_val])
                · have h := htm2 e h2; dsimp only at h; rwa [hnow1_val] at h
              · rw [harpf_ok, Std.bind_ok]
                refine ⟨.Done, s', [.tick now1.val] ++ es2, q', rfl, Or.inl rfl,
                  runs_append_local hrun_tick hrun2,
                  by rw [List.flatMap_append, hbel2]; rfl,
                  by rw [List.flatMap_append, hab2]; rfl,
                  by rw [List.flatMap_append, hup2]; rfl,
                  by rw [List.flatMap_append, hdn2]; rfl,
                  ?_, inv'⟩
                intro e he
                rcases List.mem_append.mp he with h1 | h2
                · simp only [List.mem_singleton] at h1; subst h1
                  exact Or.inr (by simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps, hnow1_val])
                · have h := htm2 e h2; dsimp only [s1] at h; rwa [hnow1_val] at h
            · -- Branch 7: Other EtherType (not IPv4, IPv6, ARP) -> Arrival.Done
              simp only [hkarp, ↓reduceIte]
              have hne4_v : kind.val ≠ _root_.Link.Eth.etherTypeIPv4 := fun h =>
                hk4 (UScalar.eq_of_val_eq (by rw [h, ipv4_val]))
              have hne6_v : kind.val ≠ _root_.Link.Eth.etherTypeIPv6 := fun h =>
                hk6 (UScalar.eq_of_val_eq (by rw [h, ipv6_val]))
              have hnearp_v : kind.val ≠ _root_.Link.Eth.etherTypeArp := fun h =>
                hkarp (UScalar.eq_of_val_eq (by rw [h, arp_val]))
              have hstep_ip : _root_.Link.Calls.Step c q1 (.station (.ip b f none)) q1 := by
                refine ⟨q1.arp, q1.nd.missedDeadline,
                  ⟨hrec_f, arp_ofFrame_typed_ne_arp hf_typed hnearp_v,
                   handsUp_typed_other hf_typed hne4_v hne6_v, rfl⟩,
                  rfl, by cases q1; rfl, fun _ _ _ h => ?_, Or.inr inv1.bareIp_false⟩
                cases h
                exact ⟨fun ⟨_, hnd⟩ => not_carriesNd_of_typed_ne_ipv6 hf_typed hne6_v hnd,
                  Or.inl inv1.ipv6_enabled⟩
              refine ⟨.Done, s1, [.tick now1.val, .station (.ip b f none)], q1, rfl, Or.inl rfl,
                .snoc hrun_tick hstep_ip, rfl, rfl, rfl, rfl, ?_, inv1⟩
              intro e he
              simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at he
              rcases he with rfl | rfl
              · exact Or.inr (by simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps, hnow1_val])
              · exact Or.inl rfl

/-! ## Section 4: Trivial `Takes` / `Layer` / `Holds` trait methods -/

/-- `Link.refused` is a no-op backed by the untimed `.station .taken` step. -/
theorem refused_spec {c : _root_.Link.Calls.Config} {s : ArrayLink} {q : _root_.Link.Calls.State}
    (inv : StateInv c s q) (now : U64) (why : fictionet_interface_packets.Taken) :
    linkTakes.refused s now why = ok s ∧
    _root_.Link.Calls.Step c q (.station .taken) q ∧
    (_root_.Link.Calls.rfc c).below (.station .taken) = [] ∧
    (_root_.Link.Calls.rfc c).above (.station .taken) = [.taken] ∧
    (_root_.Link.Calls.rfc c).up (.station .taken) = [] ∧
    (_root_.Link.Calls.rfc c).down (.station .taken) = [] ∧
    (_root_.Link.Calls.rfc c).time (.station .taken) = none ∧
    StateInv c s q := by
  refine ⟨rfl, ?_, rfl, rfl, rfl, rfl, rfl, inv⟩
  exact ⟨q.arp, q.nd.missedDeadline, rfl, rfl, by cases q; rfl, (fun _ _ _ h => by cases h), Or.inl rfl⟩

/-- `Link.held` always returns `ok none`. -/
theorem held_spec (s : ArrayLink) :
    linkTakes.held s = ok none := rfl

/-- `Link.held_refused` always returns `ok ()`. -/
theorem held_refused_spec (s : ArrayLink) (why : fictionet_interface_packets.Taken) :
    linkTakes.held_refused s why = ok () := rfl

/-- `Link.release` always returns `ok s`. -/
theorem release_spec (s : ArrayLink) (now : U64) (r : Option Unit) :
    linkTakes.HoldsInst.release s now r = ok s := rfl

/-- Untimed `.deviceRefusedSend` step for `MeetsRfc.header` (`Now` branch when the layer below refuses). -/
theorem header_now_device_refused_spec {c : _root_.Link.Calls.Config} {s : ArrayLink}
    {q : _root_.Link.Calls.State} (inv : StateInv c s q)
    (rq : fictionet_interface_packets.Frame U32) (f : fictionet_interface_datagrams.SendRefusal) :
    _root_.Link.Calls.Step c q (.deviceRefusedSend (readAddress rq.next_hop) rq.bytes.val (readSendRefusal f)) q ∧
    (_root_.Link.Calls.rfc c).below
      (.deviceRefusedSend (readAddress rq.next_hop) rq.bytes.val (readSendRefusal f)) =
      [.deviceRefused (readSendRefusal f)] ∧
    (_root_.Link.Calls.rfc c).above
      (.deviceRefusedSend (readAddress rq.next_hop) rq.bytes.val (readSendRefusal f)) =
      [.sendRequest (readAddress rq.next_hop) rq.bytes.val] ∧
    (_root_.Link.Calls.rfc c).up
      (.deviceRefusedSend (readAddress rq.next_hop) rq.bytes.val (readSendRefusal f)) =
      [.sendRefused (readSendRefusal f)] ∧
    (_root_.Link.Calls.rfc c).down
      (.deviceRefusedSend (readAddress rq.next_hop) rq.bytes.val (readSendRefusal f)) =
      [.deviceRequest] ∧
    (_root_.Link.Calls.rfc c).time
      (.deviceRefusedSend (readAddress rq.next_hop) rq.bytes.val (readSendRefusal f)) = none ∧
    StateInv c s q :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, inv⟩

end LinkLayerEthArrive
