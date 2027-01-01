import LinkLayer.Effect.Entry.Deferred
import LinkLayer.Effect.Header
import LinkLayer.Effect.HeaderFrame
import LinkLayer.Effect.Learn
import LinkLayer.Effect.MtuFor
import LinkLayer.Effect.Refused
import LinkLayer.Lemmas.Arp.Clock
import LinkLayer.Top.Hardware
import LinkLayer.Top.ReceiveLimit
import LinkLayer.Top.WantRetry

/-! # No call changes the link's settings but `Link::set_hardware_addr`, and none turns the clock back

`StationLater before after`: the link has the settings it had, the station's address and the medium among them, and
its clock is not turned back. Every other public call of the link leaves it so. -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkEffect LinkLayerState LinkLayerArp

set_option autoImplicit false

namespace LinkLayerTop

variable {lm : _root_.Link.Calls.LinkMemory}

/-- The link keeps its settings, and its clock is not turned back. -/
abbrev StationLater (before after : lm.State) : Prop :=
  settingParts after = settingParts before ∧ before.now.val ≤ after.now.val

namespace StationLater

variable {a b c : lm.State} {now : U64}

theorem refl (link : lm.State) : StationLater link link := ⟨rfl, Nat.le_refl _⟩

theorem trans (first : StationLater a b) (next : StationLater b c) : StationLater a c :=
  ⟨next.1.trans first.1, first.2.trans next.2⟩

theorem address (later : StationLater a b) : b.address = a.address := congrArg (·.2.2.2.1) later.1

theorem medium (later : StationLater a b) : b.medium = a.medium := congrArg (·.2.2.2.2) later.1

theorem device_mtu (later : StationLater a b) : b.device_mtu = a.device_mtu := congrArg (·.1) later.1

/-- `Link::hardware_addr` answers what it did: the station's address, or none on bare IP. -/
theorem hardware_addr (later : StationLater a b) : Link.hardware_addr lm.mem b = Link.hardware_addr lm.mem a := by
  rw [LinkHardware.hardware_addr_spec, LinkHardware.hardware_addr_spec, later.medium, later.address]

/-- The link MTU toward an IPv4 next hop is what it was. Toward an IPv6 one a router may change it. -/
theorem mtu_for_v4 (later : StationLater a b) (hop : Std.Array U8 4#usize) :
    Link.mtu_for lm.mem b (.V4 hop) = Link.mtu_for lm.mem a (.V4 hop) := by
  rw [LinkEffect.mtu_for_v4, LinkEffect.mtu_for_v4, later.device_mtu]

/-- Every step keeps both. -/
private theorem keeper (start : lm.State) : Keeper (StationLater start) :=
  (heldKeeper (R := (settingParts · = settingParts start)) fun same old => (congrArg (·.1) same).trans old).both
    (clockKeeper (R := (start.now.val ≤ ·.val)) fun _ old => old.trans (le_advancedNow _ _))

theorem advance (ran : Link.advance lm.mem a now = ok b) : StationLater a b := (keeper a).advanced (.refl a) ran

theorem arrive {frame answer} (ran : lm.takes.arrive a now frame = ok (answer, b)) : StationLater a b :=
  arrive_preserves (keeper a) (.refl a) ran

theorem pull {answer} (ran : lm.takes.pull a now = ok (answer, b)) : StationLater a b :=
  pull_preserves (keeper a) (.refl a) ran

theorem refused {why} (ran : lm.takes.refused a now why = ok b) : StationLater a b :=
  Library.ok_inj ((refused_eq lm.mem a now why).symm.trans ran) ▸ .refl a

theorem prepare {answer} (ran : lm.layer.prepare a now = ok (answer, b)) : StationLater a b :=
  prepare_preserves (keeper a).sending (.refl a) ran

theorem emit {out out' : Slice U8} (ran : lm.layer.emit a now out = ok (b, out')) : StationLater a b :=
  emit_preserves (keeper a).sending (.refl a) ran

theorem unsent {why} (ran : lm.layer.unsent a now why = ok b) : StationLater a b :=
  unsent_preserves (why := why) (keeper a).sending (.refl a) ran

theorem deferred (ran : lm.layer.deferred a now = ok b) : StationLater a b := deferred_preserves (keeper a) (.refl a) ran

theorem unblocked (ran : lm.layer.unblocked a = ok b) : StationLater a b := unblocked_preserves (keeper a) (.refl a) ran

theorem want {request} (ran : lm.layer.want a now request = ok b) : StationLater a b :=
  want_preserves (keeper a).sending (.refl a) ran

theorem want_retry {request answer} (ran : lm.layer.want_retry a now request = ok (answer, b)) : StationLater a b :=
  want (want_of_want_retry lm.mem ran)

theorem destination_for_send {hop found} (ran : Link.destination_for_send lm.mem a hop = ok (found, b)) : StationLater a b :=
  (keeper a).dfs (.refl a) ran

theorem header {request answer} (ran : lm.layer.header a request = ok (answer, b)) : StationLater a b := by
  rw [header_frame lm.mem ran]; exact .refl a

theorem send_to {request answer} (ran : Link.send_to lm.mem a request = ok (answer, b)) : StationLater a b :=
  header (header_of_send_to lm.mem _ _ _ _ ran).choose_spec

theorem wrap {request} {out out' : Slice U8} (ran : lm.layer.wrap a now request out = ok (b, out')) : StationLater a b :=
  wrap_preserves (keeper a).sending (.refl a) ran

theorem wrap_resolved {request mac} {out out' : Slice U8}
    (ran : Link.wrap_resolved lm.mem a now request mac out = ok (b, out')) : StationLater a b :=
  wrap_resolved_preserves (keeper a).sending (.refl a) ran

theorem call {request answer} (ran : Link.call lm.mem a now request = ok (answer, b)) : StationLater a b :=
  call_preserves (keeper a) (.refl a) ran

theorem address4 {request} (ran : Link.address4 lm.mem a request = ok b) : StationLater a b :=
  (keeper a).step (.refl a) (address4_step_kept ran) id

theorem request {asked} (ran : discovery.Link.request lm.mem a now asked = ok b) : StationLater a b :=
  (keeper a).step (.refl a) (request_step_kept ran)

theorem set_ipv4_broadcasts {addresses} (ran : Link.set_ipv4_broadcasts lm.mem a addresses = ok b) : StationLater a b := by
  have ⟨clock, settings⟩ := set_ipv4_broadcasts_settings ran
  exact ⟨settings, by rw [clock]⟩

theorem set_receive_limit {limit} (ran : Link.set_receive_limit lm.mem a limit = ok b) : StationLater a b := by
  cases Library.ok_inj ((LinkEffect.set_receive_limit_eq lm.mem a limit).symm.trans ran)
  exact .refl a

theorem learn {address mac insert heard merged}
    (ran : Link.learn lm.mem a address mac now insert heard = ok (merged, b)) : StationLater a b := by
  rw [((merge_effect lm.mem _ _ _ _ _ _ _ _).mp (merge_of_learn ran)).frame]; exact .refl a

end StationLater

end LinkLayerTop
