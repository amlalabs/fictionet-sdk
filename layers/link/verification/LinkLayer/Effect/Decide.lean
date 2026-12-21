import Library
import FictionetLayerLink
import LinkLayer.Effect.StaleWouldFillActive
import LinkLayer.Effect.Unresolved
import LinkLayer.Effect.Destination

/-! # `Link::decide`, the one place proofs read it

`decide` is the link's one decision for IP's datagram to its next hop:
`Layer::header` answers it without the destination, and the fused stack's
paths take it through `Link::send_to`. A datagram over the link MTU (1500 for IPv4,
the link's MTU for IPv6) is refused for good (RFC 894, RFC 2464 section
2). A link carrying bare IP packets needs no header. Otherwise, for a hop
with a link address the header goes now, or later while the cache is too
full to keep it fresh; for a hop without one, a resolution that failed and
cools down refuses it, an IPv4 hop the link cannot ask for (no IPv4
address) is refused, an IPv6 hop of the unspecified or loopback address,
or with no address to solicit from, is refused, and any other waits for
its resolution (`Link::unresolved`). Under a header now on Ethernet,
`decide` also answers the destination link address and the IPv4 neighbour
place `destination_slot` read it from; on a bare IP link no address
(`noMac`) and no place (`placed`).

`HeaderRun` states the answer (`HeaderV4`, `HeaderV6` for the hops on
Ethernet); `decide_effect` states a run as `DecideRun`. It is the only
proof that unfolds `Link.decide`. `sendMtu` is the bound the body reads. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link

set_option autoImplicit false

namespace LinkEffect

variable {M A N O N6 R6 D6 Ow OU : Type} (mem : memory.Memory M A N O N6 R6 D6 Ow OU)

/-- IPv6 is disabled when the device MTU is below the minimum link MTU. -/
theorem ipv6_disabled_eq (s : Link M A N O N6 R6 D6 Ow OU) :
    Link.ipv6_disabled mem s = ok (decide (s.device_mtu < nd.MIN_LINK_MTU)) := by
  rfl

theorem ipv6_disabled_false (s : Link M A N O N6 R6 D6 Ow OU)
    (mtu : 1280 ≤ s.device_mtu.val) : Link.ipv6_disabled mem s = ok false := by
  rw [ipv6_disabled_eq]
  have enough : ¬ (s.device_mtu < nd.MIN_LINK_MTU) := by
    intro small
    change s.device_mtu.val < nd.MIN_LINK_MTU.val at small
    simp [nd.MIN_LINK_MTU] at small
    omega
  rw [decide_eq_false enough]

/-- What `header` answers. -/
abbrev Sending := fictionet_core.layer.Sending fictionet_interface_frames.Device
  fictionet_interface_datagrams.SendRefusal

/-- The largest datagram the link sends to `hop`: `s.device_mtu` octets to an IPv4
hop, the link MTU to an IPv6 one. -/
def sendMtu (s : Link M A N O N6 R6 D6 Ow OU) (hop : fictionet_core.addresses.Address) : U32 :=
  match hop with
  | .V4 _ => s.device_mtu
  | .V6 _ => s.nd.link_mtu

/-- Whether `hop` is an IPv6 address while IPv6 is disabled on `s`
(`s.device_mtu < nd.MIN_LINK_MTU`, RFC 8200 section 5). -/
def v6DisabledHop (s : Link M A N O N6 R6 D6 Ow OU) (hop : fictionet_core.addresses.Address) : Prop :=
  (∃ a, hop = .V6 a) ∧ s.device_mtu < nd.MIN_LINK_MTU

theorem supports_family_eq (s : Link M A N O N6 R6 D6 Ow OU)
    (hop : fictionet_core.addresses.Address) :
    Link.supports_family mem s hop =
      ok (match hop with
      | .V4 _ => true
      | .V6 _ => !(decide (s.device_mtu < nd.MIN_LINK_MTU))) := by
  cases hop <;> simp [Link.supports_family, ipv6_disabled_eq]

theorem unsupported_family (s : Link M A N O N6 R6 D6 Ow OU)
    (hop : fictionet_core.addresses.Address) (dis : v6DisabledHop s hop) :
    Link.supports_family mem s hop = ok false := by
  obtain ⟨⟨addr, rfl⟩, small⟩ := dis
  simp [supports_family_eq, small]

theorem supported_family (s : Link M A N O N6 R6 D6 Ow OU)
    (hop : fictionet_core.addresses.Address) (enabled : ¬ v6DisabledHop s hop) :
    Link.supports_family mem s hop = ok true := by
  cases hop with
  | V4 _ => rw [supports_family_eq]
  | V6 a =>
    have large : ¬ s.device_mtu < nd.MIN_LINK_MTU :=
      fun small => enabled ⟨⟨a, rfl⟩, small⟩
    simp [supports_family_eq, large]

theorem fits_mtu_eq (s : Link M A N O N6 R6 D6 Ow OU)
    (rq : fictionet_interface_packets.Frame U32) :
    Link.fits_mtu mem s rq = ok (decide (rq.bytes ≤ sendMtu s rq.next_hop)) := by
  unfold Link.fits_mtu Link.mtu_for
  cases rq.next_hop <;> simp [sendMtu]

/-- The header of a frame to a resolved hop. -/
def resolvedHeader : fictionet_core.layer.Header fictionet_interface_frames.Device :=
  { len := HEADER, requested := (), least := MIN_FRAME }

/-- `header` to the IPv4 hop `a` on an Ethernet link, the datagram within
the MTU. -/
inductive HeaderV4 (s : Link M A N O N6 R6 D6 Ow OU) (a : Std.Array U8 4#usize) : Sending → Prop
  /-- Resolved, and the cache keeps it fresh: the header now. -/
  | resolved {dst : Std.Array U8 6#usize}
      (dest : Link.destination mem s (.V4 a) = ok (some dst))
      (fresh : Link.stale_would_fill_active mem s (.V4 a) = ok false) :
      HeaderV4 s a (.Now resolvedHeader)
  /-- Not resolved, and its resolution failed and cools down: refused. -/
  | failed (dest : Link.destination mem s (.V4 a) = ok none)
      (failed : Link.resolution_failed mem s (.V4 a) = ok true) :
      HeaderV4 s a (.Never .LocalNetwork)
  /-- Not resolved, and no IPv4 address to ask from: refused. -/
  | unaddressed (dest : Link.destination mem s (.V4 a) = ok none)
      (failed : Link.resolution_failed mem s (.V4 a) = ok false)
      (unaddressed : s.addresses_len = 0#usize) :
      HeaderV4 s a (.Never .LocalNetwork)
  /-- Not resolved, and the link can ask: later. -/
  | waiting (dest : Link.destination mem s (.V4 a) = ok none)
      (failed : Link.resolution_failed mem s (.V4 a) = ok false)
      (addressed : s.addresses_len ≠ 0#usize) :
      HeaderV4 s a .Later

/-- `header` to the IPv6 hop `a` on an Ethernet link, the datagram within
the link MTU. -/
inductive HeaderV6 (s : Link M A N O N6 R6 D6 Ow OU) (a : Std.Array U8 16#usize) : Sending → Prop
  /-- The unspecified or the loopback address: refused. -/
  | special (unusable : core.num.U128.from_be_bytes a = 0#u128 ∨ core.num.U128.from_be_bytes a = 1#u128) :
      HeaderV6 s a (.Never .LocalNetwork)
  /-- Resolved, and the cache keeps it fresh: the header now. -/
  | resolved {dst : Std.Array U8 6#usize}
      (usable : ¬ (core.num.U128.from_be_bytes a = 0#u128 ∨ core.num.U128.from_be_bytes a = 1#u128))
      (dest : Link.destination mem s (.V6 a) = ok (some dst))
      (fresh : Link.stale_would_fill_active mem s (.V6 a) = ok false) :
      HeaderV6 s a (.Now resolvedHeader)
  /-- Resolved, and the cache too full to keep it fresh: later. -/
  | stale {dst : Std.Array U8 6#usize}
      (usable : ¬ (core.num.U128.from_be_bytes a = 0#u128 ∨ core.num.U128.from_be_bytes a = 1#u128))
      (dest : Link.destination mem s (.V6 a) = ok (some dst))
      (stale : Link.stale_would_fill_active mem s (.V6 a) = ok true) :
      HeaderV6 s a .Later
  /-- Not resolved, and its resolution failed and cools down: refused. -/
  | failed (usable : ¬ (core.num.U128.from_be_bytes a = 0#u128 ∨ core.num.U128.from_be_bytes a = 1#u128))
      (dest : Link.destination mem s (.V6 a) = ok none)
      (failed : Link.resolution_failed mem s (.V6 a) = ok true) :
      HeaderV6 s a (.Never .LocalNetwork)
  /-- The hop needs a new resolution episode and the serial is exhausted. -/
  | exhausted
      (usable : ¬ (core.num.U128.from_be_bytes a = 0#u128 ∨ core.num.U128.from_be_bytes a = 1#u128))
      (dest : Link.destination mem s (.V6 a) = ok none)
      (failed : Link.resolution_failed mem s (.V6 a) = ok false)
      (exhausted : s.resolution_serial = core.num.U64.MAX)
      (absent : Link.resolving6 mem s (core.num.U128.from_be_bytes a) = ok none) :
      HeaderV6 s a (.Never .LocalNetwork)
  /-- Not resolved, and no address to solicit from: refused. -/
  | noSource {source : U128} {tentative : Bool}
      (usable : ¬ (core.num.U128.from_be_bytes a = 0#u128 ∨ core.num.U128.from_be_bytes a = 1#u128))
      (dest : Link.destination mem s (.V6 a) = ok none)
      (failed : Link.resolution_failed mem s (.V6 a) = ok false)
      (room : ResolutionRoom mem s a)
      (assigned : nd.Nd.assigned_source mem s.nd = ok source)
      (tentatives : nd.Nd.has_tentative mem s.nd = ok tentative)
      (none : source = 0#u128 ∧ tentative = false) :
      HeaderV6 s a (.Never .LocalNetwork)
  /-- Not resolved, and an address to solicit from: later. -/
  | waiting {source : U128} {tentative : Bool}
      (usable : ¬ (core.num.U128.from_be_bytes a = 0#u128 ∨ core.num.U128.from_be_bytes a = 1#u128))
      (dest : Link.destination mem s (.V6 a) = ok none)
      (failed : Link.resolution_failed mem s (.V6 a) = ok false)
      (room : ResolutionRoom mem s a)
      (assigned : nd.Nd.assigned_source mem s.nd = ok source)
      (tentatives : nd.Nd.has_tentative mem s.nd = ok tentative)
      (some : ¬ (source = 0#u128 ∧ tentative = false)) :
      HeaderV6 s a .Later

/-- The effect relation of `header`. -/
inductive HeaderRun (s : Link M A N O N6 R6 D6 Ow OU) (rq : fictionet_interface_packets.Frame U32) :
    Sending → Prop
  /-- IPv6 disabled on the link (`device_mtu < 1280`): refused for good. -/
  | disabledV6 (dis : v6DisabledHop s rq.next_hop) : HeaderRun s rq (.Never .LocalNetwork)
  /-- Over the MTU: refused for good. -/
  | tooLarge (enabled : ¬ v6DisabledHop s rq.next_hop) (big : rq.bytes > sendMtu s rq.next_hop) :
      HeaderRun s rq (.Never (.TooLarge (sendMtu s rq.next_hop)))
  /-- Bare IP packets: no header. -/
  | bare (enabled : ¬ v6DisabledHop s rq.next_hop) (fits : ¬ rq.bytes > sendMtu s rq.next_hop)
      (ip : s.medium = .Ip) :
      HeaderRun s rq (.Now { len := 0#usize, requested := (), least := 0#usize })
  /-- An IPv4 hop on Ethernet. -/
  | v4 {a : Std.Array U8 4#usize} {o : Sending}
      (fits : ¬ rq.bytes > sendMtu s rq.next_hop) (eth : s.medium = .Ethernet)
      (hop : rq.next_hop = .V4 a) (send : HeaderV4 mem s a o) : HeaderRun s rq o
  /-- An IPv6 hop on Ethernet. -/
  | v6 {a : Std.Array U8 16#usize} {o : Sending}
      (enabled : ¬ s.device_mtu < nd.MIN_LINK_MTU)
      (fits : ¬ rq.bytes > sendMtu s rq.next_hop) (eth : s.medium = .Ethernet)
      (hop : rq.next_hop = .V6 a) (send : HeaderV6 mem s a o) : HeaderRun s rq o


/-- The destination `decide` answers under a header now on a bare IP link. -/
def noMac : Std.Array U8 6#usize := Array.repeat 6#usize 0#u8

/-- What `decide` answers: under `Now`, the header carries the destination
link address and the IPv4 neighbour place. -/
abbrev Decision := fictionet_core.layer.Sending (Std.Array U8 6#usize × Usize)
  fictionet_interface_datagrams.SendRefusal

/-- The answer `o` with the destination `mac` and the place `slot` in its
header, if it has one. -/
def placed (o : Sending) (mac : Std.Array U8 6#usize) (slot : Usize) : Decision :=
  match o with
  | .Now hd => .Now { len := hd.len, requested := (mac, slot), least := hd.least }
  | .Later => .Later
  | .Never why => .Never why

/-- The effect relation of `decide`. -/
inductive DecideRun (s : Link M A N O N6 R6 D6 Ow OU) (rq : fictionet_interface_packets.Frame U32) :
    Decision → Prop
  /-- No header now on Ethernet: the answer, with no destination and no place. -/
  | answer {o : Sending} (run : HeaderRun mem s rq o)
      (noDest : ∀ hd, o = .Now hd → s.medium = .Ip) :
      DecideRun s rq (placed o noMac core.num.Usize.MAX)
  /-- The header now on Ethernet: the destination and the IPv4 place
  `destination_slot` read. -/
  | now {mac : Std.Array U8 6#usize} {slot : Usize} (run : HeaderRun mem s rq (.Now resolvedHeader))
      (eth : s.medium = .Ethernet)
      (slotted : Link.destination_slot mem s rq.next_hop = ok (some mac, slot)) :
      DecideRun s rq (placed (.Now resolvedHeader) mac slot)

/-! ## Reading the body -/

/-- The body when IPv6 is disabled on the link. -/
private theorem decide_disabledV6 (s : Link M A N O N6 R6 D6 Ow OU)
    (rq : fictionet_interface_packets.Frame U32) (dis : v6DisabledHop s rq.next_hop) :
    Link.decide mem s rq = ok (.Never .LocalNetwork) := by
  unfold Link.decide
  rw [unsupported_family mem s rq.next_hop dis, Std.bind_ok]
  rfl

/-- The body over the MTU (with IPv6 enabled if the hop is IPv6). -/
private theorem decide_big (s : Link M A N O N6 R6 D6 Ow OU) (rq : fictionet_interface_packets.Frame U32)
    (enabled : ¬ v6DisabledHop s rq.next_hop) (big : rq.bytes > sendMtu s rq.next_hop) :
    Link.decide mem s rq = ok (.Never (.TooLarge (sendMtu s rq.next_hop))) := by
  unfold Link.decide
  rw [supported_family mem s rq.next_hop enabled, Std.bind_ok]
  have outside : decide (rq.bytes ≤ sendMtu s rq.next_hop) = false :=
    decide_eq_false (not_le_of_gt big)
  have unfitted : Link.fits_mtu mem s rq = ok false := by
    rw [fits_mtu_eq, outside]
  simp only [ite_true, unfitted, Std.bind_ok]
  cases rq.next_hop <;> simp [Link.mtu_for, sendMtu]

/-- The body within the MTU on a link of bare IP packets. -/
private theorem decide_bare (s : Link M A N O N6 R6 D6 Ow OU) (rq : fictionet_interface_packets.Frame U32)
    (enabled : ¬ v6DisabledHop s rq.next_hop) (fits : ¬ rq.bytes > sendMtu s rq.next_hop)
    (ip : s.medium = .Ip) :
    Link.decide mem s rq =
      ok (.Now { len := 0#usize, requested := (noMac, core.num.Usize.MAX), least := 0#usize }) := by
  unfold Link.decide
  rw [supported_family mem s rq.next_hop enabled, Std.bind_ok]
  simp [fits_mtu_eq, le_of_not_gt fits, ip, noMac]

/-- A run of the body for an IPv4 hop on Ethernet within the device MTU reads
`destination_slot`. -/
private theorem decide_v4_slotted (s : Link M A N O N6 R6 D6 Ow OU) (rq : fictionet_interface_packets.Frame U32)
    (a : Std.Array U8 4#usize) (eth : s.medium = .Ethernet) (hop : rq.next_hop = .V4 a)
    (fits : ¬ rq.bytes > s.device_mtu) {r : Decision}
    (h : Link.decide mem s rq = ok r) :
    ∃ p, Link.destination_slot mem s (.V4 a) = ok p := by
  cases s
  simp only at eth fits
  subst eth
  unfold Link.decide at h
  simp [supports_family_eq, fits_mtu_eq, hop, sendMtu, le_of_not_gt fits] at h
  obtain ⟨p, slotted, _⟩ := Library.bind_ok_inv h
  exact ⟨p, slotted⟩

/-- The body for an IPv4 hop on Ethernet within the device MTU with no link
address. -/
private theorem decide_v4_none (s : Link M A N O N6 R6 D6 Ow OU) (rq : fictionet_interface_packets.Frame U32)
    (a : Std.Array U8 4#usize) (eth : s.medium = .Ethernet) (hop : rq.next_hop = .V4 a)
    (fits : ¬ rq.bytes > s.device_mtu) {slot : Usize}
    (slotted : Link.destination_slot mem s (.V4 a) = ok (none, slot)) :
    Link.decide mem s rq = Link.unresolved mem s (.V4 a) := by
  cases s
  simp only at eth fits
  subst eth
  unfold Link.decide
  simp [supports_family_eq, fits_mtu_eq, hop, sendMtu, le_of_not_gt fits, slotted]

/-- The body for an IPv4 hop on Ethernet within the device MTU with the link
address `mac` at `slot`, kept fresh. -/
private theorem decide_v4_some (s : Link M A N O N6 R6 D6 Ow OU) (rq : fictionet_interface_packets.Frame U32)
    (a : Std.Array U8 4#usize) (eth : s.medium = .Ethernet) (hop : rq.next_hop = .V4 a)
    (fits : ¬ rq.bytes > s.device_mtu) {mac : Std.Array U8 6#usize} {slot : Usize}
    (slotted : Link.destination_slot mem s (.V4 a) = ok (some mac, slot))
    (fresh : Link.stale_would_fill_active mem s (.V4 a) = ok false) :
    Link.decide mem s rq = ok (placed (.Now resolvedHeader) mac slot) := by
  cases s
  simp only at eth fits
  subst eth
  unfold Link.decide
  simp [supports_family_eq, fits_mtu_eq, hop, sendMtu, le_of_not_gt fits, slotted, fresh, placed, resolvedHeader]

/-- The body for the unspecified or loopback IPv6 hop on Ethernet within the
link MTU (with IPv6 enabled). -/
private theorem decide_v6_special (s : Link M A N O N6 R6 D6 Ow OU) (rq : fictionet_interface_packets.Frame U32)
    (a : Std.Array U8 16#usize) (eth : s.medium = .Ethernet) (hop : rq.next_hop = .V6 a)
    (enabled : ¬ s.device_mtu < nd.MIN_LINK_MTU) (fits : ¬ rq.bytes > s.nd.link_mtu)
    (unusable : core.num.U128.from_be_bytes a = 0#u128 ∨ core.num.U128.from_be_bytes a = 1#u128) :
    Link.decide mem s rq = ok (.Never .LocalNetwork) := by
  cases s
  simp only at eth enabled fits
  subst eth
  unfold Link.decide
  rcases unusable with u | u <;>
    simp [supports_family_eq, fits_mtu_eq, hop, sendMtu, enabled, le_of_not_gt fits, lift, u]

/-- A run of the body for another IPv6 hop on Ethernet within the link MTU
(with IPv6 enabled) reads `destination_slot`. -/
private theorem decide_v6_slotted (s : Link M A N O N6 R6 D6 Ow OU) (rq : fictionet_interface_packets.Frame U32)
    (a : Std.Array U8 16#usize) (eth : s.medium = .Ethernet) (hop : rq.next_hop = .V6 a)
    (enabled : ¬ s.device_mtu < nd.MIN_LINK_MTU) (fits : ¬ rq.bytes > s.nd.link_mtu)
    (usable : ¬ (core.num.U128.from_be_bytes a = 0#u128 ∨ core.num.U128.from_be_bytes a = 1#u128)) {r : Decision}
    (h : Link.decide mem s rq = ok r) :
    ∃ p, Link.destination_slot mem s (.V6 a) = ok p := by
  cases s
  simp only at eth enabled fits
  subst eth
  simp only [not_or] at usable
  unfold Link.decide at h
  simp [supports_family_eq, fits_mtu_eq, hop, sendMtu, enabled, le_of_not_gt fits, lift, usable.1, usable.2] at h
  obtain ⟨p, slotted, _⟩ := Library.bind_ok_inv h
  exact ⟨p, slotted⟩

/-- A run of the body for another IPv6 hop on Ethernet within the link MTU
(with IPv6 enabled) and a link address reads `stale_would_fill_active`. -/
private theorem decide_v6_stale (s : Link M A N O N6 R6 D6 Ow OU) (rq : fictionet_interface_packets.Frame U32)
    (a : Std.Array U8 16#usize) (eth : s.medium = .Ethernet) (hop : rq.next_hop = .V6 a)
    (enabled : ¬ s.device_mtu < nd.MIN_LINK_MTU) (fits : ¬ rq.bytes > s.nd.link_mtu)
    (usable : ¬ (core.num.U128.from_be_bytes a = 0#u128 ∨ core.num.U128.from_be_bytes a = 1#u128))
    {mac : Std.Array U8 6#usize} {slot : Usize}
    (slotted : Link.destination_slot mem s (.V6 a) = ok (some mac, slot)) {r : Decision}
    (h : Link.decide mem s rq = ok r) :
    ∃ b, Link.stale_would_fill_active mem s (.V6 a) = ok b := by
  cases s
  simp only at eth enabled fits
  subst eth
  simp only [not_or] at usable
  unfold Link.decide at h
  simp [supports_family_eq, fits_mtu_eq, hop, sendMtu, enabled, le_of_not_gt fits, lift, usable.1, usable.2, slotted] at h
  obtain ⟨b, st, _⟩ := Library.bind_ok_inv h
  exact ⟨b, st⟩

/-- The body for another IPv6 hop on Ethernet within the link MTU (with IPv6
enabled) and no link address. -/
private theorem decide_v6_none (s : Link M A N O N6 R6 D6 Ow OU) (rq : fictionet_interface_packets.Frame U32)
    (a : Std.Array U8 16#usize) (eth : s.medium = .Ethernet) (hop : rq.next_hop = .V6 a)
    (enabled : ¬ s.device_mtu < nd.MIN_LINK_MTU) (fits : ¬ rq.bytes > s.nd.link_mtu)
    (usable : ¬ (core.num.U128.from_be_bytes a = 0#u128 ∨ core.num.U128.from_be_bytes a = 1#u128))
    {slot : Usize} (slotted : Link.destination_slot mem s (.V6 a) = ok (none, slot)) :
    Link.decide mem s rq = Link.unresolved mem s (.V6 a) := by
  cases s
  simp only at eth enabled fits
  subst eth
  simp only [not_or] at usable
  unfold Link.decide
  simp [supports_family_eq, fits_mtu_eq, hop, sendMtu, enabled, le_of_not_gt fits, lift, usable.1, usable.2, slotted]

/-- The body for another IPv6 hop on Ethernet within the link MTU (with IPv6
enabled) with the link address `mac` at `slot`, fresh (`b = false`) or not. -/
private theorem decide_v6_some (s : Link M A N O N6 R6 D6 Ow OU) (rq : fictionet_interface_packets.Frame U32)
    (a : Std.Array U8 16#usize) (eth : s.medium = .Ethernet) (hop : rq.next_hop = .V6 a)
    (enabled : ¬ s.device_mtu < nd.MIN_LINK_MTU) (fits : ¬ rq.bytes > s.nd.link_mtu)
    (usable : ¬ (core.num.U128.from_be_bytes a = 0#u128 ∨ core.num.U128.from_be_bytes a = 1#u128))
    {mac : Std.Array U8 6#usize} {slot : Usize}
    (slotted : Link.destination_slot mem s (.V6 a) = ok (some mac, slot)) {b : Bool}
    (st : Link.stale_would_fill_active mem s (.V6 a) = ok b) :
    Link.decide mem s rq = ok (if b then .Later else placed (.Now resolvedHeader) mac slot) := by
  cases s
  simp only at eth enabled fits
  subst eth
  simp only [not_or] at usable
  unfold Link.decide
  cases b <;> simp [supports_family_eq, fits_mtu_eq, hop, sendMtu, enabled, le_of_not_gt fits, lift, usable.1, usable.2, slotted, st, placed, resolvedHeader]

/-! ## The run of a hop with no link address -/

private theorem v4_of_unresolved {s : Link M A N O N6 R6 D6 Ow OU} {a : Std.Array U8 4#usize}
    {u : Decision} (dest : Link.destination mem s (.V4 a) = ok none)
    (run : UnresolvedRun mem s (.V4 a) u) :
    ∃ o, HeaderV4 mem s a o ∧ u = placed o noMac core.num.Usize.MAX ∧
      ∀ hd, o = .Now hd → s.medium = .Ip := by
  cases run with
  | failed failed => exact ⟨_, .failed dest failed, rfl, fun _ e => by cases e⟩
  | unaddressed _ failed unaddressed =>
    exact ⟨_, .unaddressed dest failed unaddressed, rfl, fun _ e => by cases e⟩
  | waitingV4 _ failed addressed => exact ⟨_, .waiting dest failed addressed, rfl, fun _ e => by cases e⟩
  | exhausted v6 => cases v6
  | noSource v6 => cases v6
  | waitingV6 v6 => cases v6

private theorem v6_of_unresolved {s : Link M A N O N6 R6 D6 Ow OU} {a : Std.Array U8 16#usize}
    {u : Decision}
    (usable : ¬ (core.num.U128.from_be_bytes a = 0#u128 ∨ core.num.U128.from_be_bytes a = 1#u128))
    (dest : Link.destination mem s (.V6 a) = ok none) (run : UnresolvedRun mem s (.V6 a) u) :
    ∃ o, HeaderV6 mem s a o ∧ u = placed o noMac core.num.Usize.MAX ∧
      ∀ hd, o = .Now hd → s.medium = .Ip := by
  cases run with
  | failed failed => exact ⟨_, .failed usable dest failed, rfl, fun _ e => by cases e⟩
  | unaddressed v4 => cases v4
  | waitingV4 v4 => cases v4
  | exhausted v6 failed exhausted absent =>
    cases v6
    exact ⟨_, .exhausted usable dest failed exhausted absent, rfl, fun _ e => by cases e⟩
  | noSource v6 failed room assigned tentatives none =>
    cases v6
    exact ⟨_, .noSource usable dest failed room assigned tentatives none, rfl, fun _ e => by cases e⟩
  | waitingV6 v6 failed room assigned tentatives some =>
    cases v6
    exact ⟨_, .waiting usable dest failed room assigned tentatives some, rfl, fun _ e => by cases e⟩

/-! ## The effect -/

theorem decide_to_run {s : Link M A N O N6 R6 D6 Ow OU} {rq : fictionet_interface_packets.Frame U32}
    {r : Decision} (h : Link.decide mem s rq = ok r) :
    DecideRun mem s rq r := by
  by_cases dis : v6DisabledHop s rq.next_hop
  · rw [decide_disabledV6 mem s rq dis] at h
    cases Result.ok_injective h
    exact .answer (.disabledV6 dis) (fun _ e => by cases e)
  by_cases big : rq.bytes > sendMtu s rq.next_hop
  · rw [decide_big mem s rq dis big] at h
    cases Result.ok_injective h
    exact .answer (.tooLarge dis big) (fun _ e => by cases e)
  cases med : s.medium with
  | Ip =>
    rw [decide_bare mem s rq dis big med] at h
    cases Result.ok_injective h
    exact .answer (.bare dis big med) (fun _ _ => med)
  | Ethernet =>
    cases hop : rq.next_hop with
    | V4 a =>
      have fits : ¬ rq.bytes > s.device_mtu := by simpa [sendMtu, hop] using big
      obtain ⟨⟨d, slot⟩, slotted⟩ := decide_v4_slotted mem s rq a med hop fits h
      have dest := (destination_effect mem s (.V4 a) d).mpr ⟨slot, slotted⟩
      cases d with
      | none =>
        rw [decide_v4_none mem s rq a med hop fits slotted] at h
        obtain ⟨o, send, rfl, notNow⟩ := v4_of_unresolved mem dest (unresolved_to_run mem h)
        exact .answer (.v4 big med hop send) notNow
      | some mac =>
        rw [decide_v4_some mem s rq a med hop fits slotted (stale_v4 mem s a)] at h
        cases Result.ok_injective h
        exact .now (.v4 big med hop (.resolved dest (stale_v4 mem s a))) med (hop ▸ slotted)
    | V6 a =>
      have enabled : ¬ s.device_mtu < nd.MIN_LINK_MTU := fun hlt => dis ⟨⟨a, hop⟩, hlt⟩
      have fits : ¬ rq.bytes > s.nd.link_mtu := by simpa [sendMtu, hop] using big
      by_cases unusable : core.num.U128.from_be_bytes a = 0#u128 ∨ core.num.U128.from_be_bytes a = 1#u128
      · rw [decide_v6_special mem s rq a med hop enabled fits unusable] at h
        cases Result.ok_injective h
        exact .answer (.v6 enabled big med hop (.special unusable)) (fun _ e => by cases e)
      obtain ⟨⟨d, slot⟩, slotted⟩ := decide_v6_slotted mem s rq a med hop enabled fits unusable h
      have dest := (destination_effect mem s (.V6 a) d).mpr ⟨slot, slotted⟩
      cases d with
      | none =>
        rw [decide_v6_none mem s rq a med hop enabled fits unusable slotted] at h
        obtain ⟨o, send, rfl, notNow⟩ :=
          v6_of_unresolved mem unusable dest (unresolved_to_run mem h)
        exact .answer (.v6 enabled big med hop send) notNow
      | some mac =>
        obtain ⟨b, st⟩ := decide_v6_stale mem s rq a med hop enabled fits unusable slotted h
        rw [decide_v6_some mem s rq a med hop enabled fits unusable slotted st] at h
        cases b with
        | true =>
          cases Result.ok_injective h
          exact .answer (.v6 enabled big med hop (.stale unusable dest st)) (fun _ e => by cases e)
        | false =>
          cases Result.ok_injective h
          exact .now (.v6 enabled big med hop (.resolved unusable dest st)) med (hop ▸ slotted)

theorem decide_of_run {s : Link M A N O N6 R6 D6 Ow OU} {rq : fictionet_interface_packets.Frame U32}
    {r : Decision} (run : DecideRun mem s rq r) :
    Link.decide mem s rq = ok r := by
  cases run with
  | answer run noDest =>
    cases run with
    | disabledV6 dis => exact decide_disabledV6 mem s rq dis
    | tooLarge dis big => exact decide_big mem s rq dis big
    | bare dis fits ip => exact decide_bare mem s rq dis fits ip
    | v4 fits eth hop send =>
      have fits' : ¬ rq.bytes > s.device_mtu := by simpa [sendMtu, hop] using fits
      cases send with
      | resolved dest fresh => simp [noDest _ rfl] at eth
      | failed dest failed =>
        obtain ⟨slot, slotted⟩ := (destination_effect mem s _ _).mp dest
        rw [decide_v4_none mem s rq _ eth hop fits' slotted]
        exact unresolved_of_run mem (.failed failed)
      | unaddressed dest failed unaddressed =>
        obtain ⟨slot, slotted⟩ := (destination_effect mem s _ _).mp dest
        rw [decide_v4_none mem s rq _ eth hop fits' slotted]
        exact unresolved_of_run mem (.unaddressed rfl failed unaddressed)
      | waiting dest failed addressed =>
        obtain ⟨slot, slotted⟩ := (destination_effect mem s _ _).mp dest
        rw [decide_v4_none mem s rq _ eth hop fits' slotted]
        exact unresolved_of_run mem (.waitingV4 rfl failed addressed)
    | v6 enabled fits eth hop send =>
      have fits' : ¬ rq.bytes > s.nd.link_mtu := by simpa [sendMtu, hop] using fits
      cases send with
      | special unusable => exact decide_v6_special mem s rq _ eth hop enabled fits' unusable
      | resolved usable dest fresh => simp [noDest _ rfl] at eth
      | stale usable dest stale =>
        obtain ⟨slot, slotted⟩ := (destination_effect mem s _ _).mp dest
        rw [decide_v6_some mem s rq _ eth hop enabled fits' usable slotted stale]
        rfl
      | failed usable dest failed =>
        obtain ⟨slot, slotted⟩ := (destination_effect mem s _ _).mp dest
        rw [decide_v6_none mem s rq _ eth hop enabled fits' usable slotted]
        exact unresolved_of_run mem (.failed failed)
      | exhausted usable dest failed exhausted absent =>
        obtain ⟨slot, slotted⟩ := (destination_effect mem s _ _).mp dest
        rw [decide_v6_none mem s rq _ eth hop enabled fits' usable slotted]
        exact unresolved_of_run mem (.exhausted rfl failed exhausted absent)
      | noSource usable dest failed room assigned tentatives none =>
        obtain ⟨slot, slotted⟩ := (destination_effect mem s _ _).mp dest
        rw [decide_v6_none mem s rq _ eth hop enabled fits' usable slotted]
        exact unresolved_of_run mem (.noSource rfl failed room assigned tentatives none)
      | waiting usable dest failed room assigned tentatives some =>
        obtain ⟨slot, slotted⟩ := (destination_effect mem s _ _).mp dest
        rw [decide_v6_none mem s rq _ eth hop enabled fits' usable slotted]
        exact unresolved_of_run mem (.waitingV6 rfl failed room assigned tentatives some)
  | now run eth slotted =>
    generalize ho : (fictionet_core.layer.Sending.Now resolvedHeader : Sending) = o at run
    cases run with
    | disabledV6 => cases ho
    | tooLarge => cases ho
    | bare _ _ ip => simp [ip] at eth
    | v4 fits _ hop send =>
      have fits' : ¬ rq.bytes > s.device_mtu := by simpa [sendMtu, hop] using fits
      rw [hop] at slotted
      cases send with
      | resolved dest fresh => exact decide_v4_some mem s rq _ eth hop fits' slotted fresh
      | failed => cases ho
      | unaddressed => cases ho
      | waiting => cases ho
    | v6 enabled fits _ hop send =>
      have fits' : ¬ rq.bytes > s.nd.link_mtu := by simpa [sendMtu, hop] using fits
      rw [hop] at slotted
      cases send with
      | resolved usable dest fresh =>
        rw [decide_v6_some mem s rq _ eth hop enabled fits' usable slotted fresh]
        rfl
      | special => cases ho
      | stale => cases ho
      | failed => cases ho
      | exhausted => cases ho
      | noSource => cases ho
      | waiting => cases ho

theorem decide_effect (s : Link M A N O N6 R6 D6 Ow OU) (rq : fictionet_interface_packets.Frame U32)
    (r : Decision) :
    Link.decide mem s rq = ok r ↔ DecideRun mem s rq r :=
  ⟨decide_to_run mem, decide_of_run mem⟩

/-- Every answer `HeaderRun` allows is, placed, a run of `decide`. -/
theorem decide_of_header {s : Link M A N O N6 R6 D6 Ow OU} {rq : fictionet_interface_packets.Frame U32}
    {o : Sending} (run : HeaderRun mem s rq o) :
    ∃ mac slot, DecideRun mem s rq (placed o mac slot) := by
  cases run with
  | disabledV6 dis => exact ⟨_, _, .answer (.disabledV6 dis) (fun _ e => by cases e)⟩
  | tooLarge dis big => exact ⟨_, _, .answer (.tooLarge dis big) (fun _ e => by cases e)⟩
  | bare dis fits ip => exact ⟨_, _, .answer (.bare dis fits ip) (fun _ _ => ip)⟩
  | v4 fits eth hop send =>
    cases send with
    | resolved dest fresh =>
      obtain ⟨slot, slotted⟩ := (destination_effect mem s _ _).mp dest
      exact ⟨_, slot, .now (.v4 fits eth hop (.resolved dest fresh)) eth (hop ▸ slotted)⟩
    | failed dest failed =>
      exact ⟨_, _, .answer (.v4 fits eth hop (.failed dest failed)) (fun _ e => by cases e)⟩
    | unaddressed dest failed unaddressed =>
      exact ⟨_, _, .answer (.v4 fits eth hop (.unaddressed dest failed unaddressed))
        (fun _ e => by cases e)⟩
    | waiting dest failed addressed =>
      exact ⟨_, _, .answer (.v4 fits eth hop (.waiting dest failed addressed)) (fun _ e => by cases e)⟩
  | v6 enabled fits eth hop send =>
    cases send with
    | resolved usable dest fresh =>
      obtain ⟨slot, slotted⟩ := (destination_effect mem s _ _).mp dest
      exact ⟨_, slot, .now (.v6 enabled fits eth hop (.resolved usable dest fresh)) eth (hop ▸ slotted)⟩
    | special unusable =>
      exact ⟨_, _, .answer (.v6 enabled fits eth hop (.special unusable)) (fun _ e => by cases e)⟩
    | stale usable dest stale =>
      exact ⟨_, _, .answer (.v6 enabled fits eth hop (.stale usable dest stale)) (fun _ e => by cases e)⟩
    | failed usable dest failed =>
      exact ⟨_, _, .answer (.v6 enabled fits eth hop (.failed usable dest failed)) (fun _ e => by cases e)⟩
    | exhausted usable dest failed exhausted absent =>
      exact ⟨_, _, .answer (.v6 enabled fits eth hop (.exhausted usable dest failed exhausted absent))
        (fun _ e => by cases e)⟩
    | noSource usable dest failed room assigned tentatives none =>
      exact ⟨_, _, .answer (.v6 enabled fits eth hop (.noSource usable dest failed room assigned tentatives none))
        (fun _ e => by cases e)⟩
    | waiting usable dest failed room assigned tentatives some =>
      exact ⟨_, _, .answer (.v6 enabled fits eth hop (.waiting usable dest failed room assigned tentatives some))
        (fun _ e => by cases e)⟩

end LinkEffect
