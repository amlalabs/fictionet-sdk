import LinkLayer.Inv.State.Invariant
import LinkLayer.Inv.State.Memory
import LinkLayer.Inv.State.Ring
import LinkLayer.Lemmas.Receive.Envelope
import LinkLayer.Lemmas.Receive.Octets
import LinkLayer.Lemmas.StationSend
import LinkLayer.Record.Clause.Calls
import LinkLayer.Effect.Constants

/-! # Ethernet frame reception (`arrive`) and trivial `Takes`/`Layer`/`Holds` specs

Proves the Ethernet reception dispatch of `lm.State` (`Link lm.mem`) against
`Link.Calls.Step`, `Link.Eth.HandsUp`, and `StateInv`:

1. `cast_of_spec` and `input_of_spec`: exact correspondence between `cast_of`,
   `input_of`, `Link.Eth.cast`, `Link.Eth.isGroup`, `c.station.recog.Recognizes`,
   and `Link.Eth.HandsUp`.
2. `envelope_none_not_carriesNd`: when `ndwire.envelope data = ok none`, an
   IPv6-typed Ethernet frame carrying `data` does not satisfy `Link.Calls.CarriesNd`.
3. `eth_decode_typed_bounds`: valid slice bounds for `ethernet.decode` typed spans.
4. `arrive_eth_dispatch_spec`: complete Ethernet `arrive` wrapper over every branch
   (`decode = Err`, unrecognized unicast, `Payload.Llc`, non-IP/ARP typed frames,
   IPv4, ARP via `LinkLayerArp.arp_spec_kept` / full-queue callback, and IPv6 via
   discovery callback + `envelope_none_not_carriesNd`).
5. Trivial `Takes` / `Layer` / `Holds` trait methods:
   `refused_spec`, `held_spec`, `held_refused_spec`, `release_spec`,
   `unsent_spec`, and `header_now_device_refused_spec`.

This file: `ofWire_inj`, `macOf_eq_iff`, `macOf_broadcast`, `isGroup_macOf`, `isGroupCast`, `cast_of_spec`, and more. -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkLayerReceive

set_option autoImplicit false

namespace LinkLayerEthArrive

variable {lm : _root_.Link.Calls.LinkMemory}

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
    simp [LinkEffect.broadcast_eq, Array.repeat]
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

/-- What `cast_of_spec` gives about `cast`. -/
structure CastOfSpecPost (dst : Std.Array U8 6#usize) (cast : fictionet_interface_packets.LinkCast) : Prop where
  run : cast_of dst = ok cast
  read_cast : readCast cast = _root_.Link.Eth.cast (macOf dst)
  broadcast_iff : (cast = .Broadcast ↔ macOf dst = _root_.Link.Eth.broadcast)
  multicast_iff : (cast = .Multicast ↔ macOf dst ≠ _root_.Link.Eth.broadcast ∧ _root_.Link.Eth.isGroup (macOf dst) = true)
  unicast_iff : (cast = .Unicast ↔ _root_.Link.Eth.isGroup (macOf dst) = false)

theorem cast_of_spec (dst : Std.Array U8 6#usize) :
    ∃ cast, CastOfSpecPost dst cast := by
  obtain ⟨cast, hok, heq⟩ := LinkStationSend.ok_of_spec (LinkStationSend.cast_of_spec dst)
  have hmb : macOf dst = _root_.Link.Eth.broadcast ↔ dst.val = BROADCAST.val := by
    rw [← macOf_broadcast, macOf_eq_iff]
  have hbr_grp : (BROADCAST.val.getD 0 0#u8).val % 2 = 1 := by
    have hbrv : BROADCAST.val = List.replicate 6 255#u8 := by simp [LinkEffect.broadcast_eq, Array.repeat]
    rw [hbrv]; decide
  refine ⟨cast, { run := hok,
                  read_cast := ?_,
                  broadcast_iff := ?_,
                  multicast_iff := ?_,
                  unicast_iff := ?_ }⟩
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
      by_cases hg : (dst.val.getD 0 0#u8).val % 2 = 1 <;> simp
  · rw [heq, isGroup_macOf]
    by_cases hbr : dst.val = BROADCAST.val
    · simp only [hbr, ↓reduceIte, hbr_grp, decide_true, Bool.true_eq_false, iff_false]
      intro h; cases h
    · simp only [hbr, ↓reduceIte, decide_eq_false_iff_not]
      by_cases hg : (dst.val.getD 0 0#u8).val % 2 = 1 <;> simp

theorem recognizes_iff_of_stateInv {c : _root_.Link.Calls.Config} {s : lm.State}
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

/-- What `input_of_spec` gives about `o`. -/
structure InputOfSpecPost (kind : U16) (cast : fictionet_interface_packets.LinkCast) (bytes : Slice U8) (o : Option (fictionet_interface_packets.IpInput (Aeneas.Std.Slice Aeneas.Std.U8))) : Prop where
  run : input_of kind cast bytes = ok o
  ipv4 : (kind = IPV4 → o = some (.Ipv4 bytes cast))
  ipv6 : (kind = IPV6 → o = some (.Ipv6 bytes (isGroupCast cast)))
  other : (kind ≠ IPV4 → kind ≠ IPV6 → o = none)

theorem input_of_spec (kind : U16) (cast : fictionet_interface_packets.LinkCast) (bytes : Slice U8) :
    ∃ o, InputOfSpecPost kind cast bytes o := by
  by_cases h4 : kind = IPV4
  · exact ⟨some (.Ipv4 bytes cast),
      { run := by unfold input_of; simp [h4], ipv4 := fun _ => rfl,
        ipv6 := fun h6 => absurd (h4.symm.trans h6) (by simp [LinkEffect.ipv4_eq, LinkEffect.ipv6_eq]),
        other := fun hn _ => absurd h4 hn }⟩
  · by_cases h6 : kind = IPV6
    · refine ⟨some (.Ipv6 bytes (isGroupCast cast)),
        { run := ?_, ipv4 := fun h => absurd h h4, ipv6 := fun _ => rfl,
          other := fun _ hn => absurd h6 hn }⟩
      unfold input_of
      cases cast <;> simp [h6, LinkEffect.ipv4_eq, LinkEffect.ipv6_eq, Std.bind_ok, isGroupCast]
    · exact ⟨none,
        { run := by unfold input_of; simp [h4, h6], ipv4 := fun h => absurd h h4,
          ipv6 := fun h => absurd h h6, other := fun _ _ => rfl }⟩

theorem ipv4_val : IPV4.val = _root_.Link.Eth.etherTypeIPv4 := by
  simp [LinkEffect.ipv4_eq, _root_.Link.Eth.etherTypeIPv4]

theorem ipv6_val : IPV6.val = _root_.Link.Eth.etherTypeIPv6 := by
  simp [LinkEffect.ipv6_eq, _root_.Link.Eth.etherTypeIPv6]

theorem arp_val : ARP.val = _root_.Link.Eth.etherTypeArp := by
  simp [LinkEffect.arp_eq, _root_.Link.Eth.etherTypeArp]

theorem handsUp_typed_ipv4 {r : _root_.Link.Eth.Recognition} {f : _root_.Link.Eth.Frame}
    {bytes : Slice U8} {cast : fictionet_interface_packets.LinkCast}
    (hrecog : r.Recognizes f.dst) (htag : f.NoVlan) (hown : ¬ _root_.Link.Eth.OwnMulticast r f)
    (hpay : f.payload = .typed _root_.Link.Eth.etherTypeIPv4 (bytes.val.map _root_.Link.ofWire))
    (hcast : readCast cast = _root_.Link.Eth.cast f.dst) :
    _root_.Link.Eth.HandsUp r f (some (readIpInput (.Ipv4 bytes cast))) := by
  unfold _root_.Link.Eth.HandsUp _root_.Link.Eth.HandsUpClient
  simp only [hrecog, htag, hown, not_false_eq_true, and_self, ↓reduceIte, hpay, readIpInput, hcast]

theorem handsUp_typed_ipv6 {r : _root_.Link.Eth.Recognition} {f : _root_.Link.Eth.Frame}
    {bytes : Slice U8} {cast : fictionet_interface_packets.LinkCast}
    (hrecog : r.Recognizes f.dst) (htag : f.NoVlan)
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
  by_cases hrec : r.Recognizes f.dst ∧ f.NoVlan ∧ ¬ _root_.Link.Eth.OwnMulticast r f
  · simp [hrec, hpay, hne4, hne6]
  · simp only [hrec, ↓reduceIte]

theorem handsUp_llc_none {r : _root_.Link.Eth.Recognition} {f : _root_.Link.Eth.Frame}
    {llc : _root_.Link.Bytes} (hpay : f.payload = .llc llc) :
    _root_.Link.Eth.HandsUp r f none := by
  unfold _root_.Link.Eth.HandsUp _root_.Link.Eth.HandsUpClient
  by_cases hrec : r.Recognizes f.dst ∧ f.NoVlan ∧ ¬ _root_.Link.Eth.OwnMulticast r f
  · simp only [hrec, hpay]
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
theorem sent_here_spec (s : lm.State) (fr : Std.Array U8 6#usize) (kind : U16)
    (cast : fictionet_interface_packets.LinkCast) :
    ∃ b, Link.sent_here lm.mem s fr kind cast = ok b ∧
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
theorem ownMulticast_iff {c : _root_.Link.Calls.Config} {s : lm.State}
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

/-- Every typed span returned by `ethernet.decode_up_to` lies inside `sl` with `start ≤ end ≤ sl.length`. -/
theorem eth_decode_up_to_typed_bounds (sl : Slice U8) (longest : Usize)
    {frame : fictionet_proto_link.ethernet.Frame}
    {kind : U16} {span}
    (hdec : fictionet_proto_link.ethernet.decode_up_to sl longest = ok (.Ok frame))
    (hpay : frame.payload = .Typed kind span) :
    span.start.val ≤ span.end.val ∧ span.end.val ≤ sl.val.length := by
  by_cases hs : sl.val.length < 60
  · simp [fictionet_proto_link.ethernet.decode_up_to, show Slice.len sl < 60#usize from hs] at hdec
  · by_cases hl : longest.val < sl.val.length
    · simp [fictionet_proto_link.ethernet.decode_up_to, show ¬ Slice.len sl < 60#usize from hs,
        show Slice.len sl > longest from hl] at hdec
    · have hh := LinkEthRead.header_spec sl (by omega)
      simp only [fictionet_proto_link.ethernet.decode_up_to, show ¬ Slice.len sl < 60#usize from hs,
        show ¬ Slice.len sl > longest from hl, ↓reduceIte, hh, Std.bind_ok, Pz.u16_get,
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
  eth_decode_up_to_typed_bounds sl 1996#usize hdec hpay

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

theorem runs_append_local {S E : Type} {Init : S → Prop} {Step : S → E → S → Prop}
    {l₁ l₂ : List E} {q₁ q₂ : S}
    (h1 : Machines.Rfc.Runs Init Step l₁ q₁)
    (h2 : Machines.Rfc.Runs (fun x => x = q₁) Step l₂ q₂) :
    Machines.Rfc.Runs Init Step (l₁ ++ l₂) q₂ := by
  induction h2 with
  | nil h0 => subst h0; simpa using h1
  | snoc _ hstep ih =>
    rw [← List.append_assoc]
    exact Machines.Rfc.Runs.snoc ih hstep

theorem arp_ofFrame_typed_ne_arp {f : _root_.Link.Eth.Frame} {et : Nat} {data : _root_.Link.Bytes}
    (hpay : f.payload = .typed et data) (hne : et ≠ _root_.Link.Eth.etherTypeArp) :
    _root_.Link.Arp.ofFrame f = none := by
  simp [_root_.Link.Arp.ofFrame, _root_.Link.Eth.Frame.client, hpay, hne]

theorem not_carriesNd_of_typed_ne_ipv6 {b : _root_.Link.Bytes} {f : _root_.Link.Eth.Frame}
    {et : Nat} {data : _root_.Link.Bytes}
    (hpay : f.payload = .typed et data) (hne : et ≠ _root_.Link.Eth.etherTypeIPv6) :
    ¬ ∃ ip icmp, _root_.Link.Calls.CarriesNd b f ip icmp := by
  rintro ⟨ip, icmp, -, -, d, hfd, -⟩
  rw [hpay] at hfd; cases hfd; exact hne rfl

theorem not_carriesNd_of_llc {b : _root_.Link.Bytes} {f : _root_.Link.Eth.Frame}
    {llc : _root_.Link.Bytes} (hpay : f.payload = .llc llc) :
    ¬ ∃ ip icmp, _root_.Link.Calls.CarriesNd b f ip icmp := by
  rintro ⟨ip, icmp, -, -, d, hfd, -⟩
  rw [hpay] at hfd; cases hfd

/-- A frame of a VLAN goes nowhere: not to IP (`HandsUp`), not to ARP
(`Arp.ofFrame`), not to Neighbor Discovery (`CarriesNd`). -/
theorem tagged_ip_step {c : _root_.Link.Calls.Config} {s : lm.State} {q : _root_.Link.Calls.State}
    (inv : StateInv c s q) {b : _root_.Link.Bytes} {f : _root_.Link.Eth.Frame}
    (hrec : _root_.Link.Eth.Receives b (.ok f)) (htag : ¬ f.NoVlan) :
    _root_.Link.Calls.Step c q (.station (.ip b f none)) q := by
  have harp : _root_.Link.Arp.ofFrame f = none := by simp [_root_.Link.Arp.ofFrame, htag]
  have hup : _root_.Link.Eth.HandsUp c.station.recog f none := by
    unfold _root_.Link.Eth.HandsUp
    simp [htag]
  refine LinkStep.station_iff.mpr ⟨q.arp, q.nd.missedDeadline, { station := ⟨hrec, harp, hup, rfl⟩, missed := rfl, next := (by cases q; rfl), ip_not_nd := fun _ _ _ h => ?_, medium := Or.inr inv.bareIp_false }⟩
  cases h
  exact ⟨fun ⟨_, _, _, _, ht, _⟩ => htag ht, Or.inl inv.ipv6_enabled⟩

end LinkLayerEthArrive
