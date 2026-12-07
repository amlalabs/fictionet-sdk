import Library
import FictionetLayerLink
import LinkLayer.Effect.StaleWouldFillActive

/-! # `Link::header` (the `Layer` impl), the one place proofs read it

`header` answers the Ethernet header for IP's datagram to its next hop. A
datagram over the link MTU (1500 for IPv4, the link's MTU for IPv6) is
refused for good (RFC 894, RFC 2464 section 2). A link carrying bare IP
packets needs no header. Otherwise, for a hop with a link address the
header goes now, or later while the cache is too full to keep it fresh; for
a hop without one, a resolution that failed and cools down refuses it, an
IPv4 hop the link cannot ask for (no IPv4 address) is refused, an IPv6 hop
of the unspecified or
loopback address, or with no address to solicit from, is refused, and any
other waits for its resolution.

`header_effect` states a run as `HeaderRun`; the IPv4 and IPv6 hops are
`HeaderV4` and `HeaderV6`. It is the only proof that unfolds
`Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.header`.
`sendMtu` is the bound the body reads. -/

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
  /-- Not resolved, and no address to solicit from: refused. -/
  | noSource {source : U128} {tentative : Bool}
      (usable : ¬ (core.num.U128.from_be_bytes a = 0#u128 ∨ core.num.U128.from_be_bytes a = 1#u128))
      (dest : Link.destination mem s (.V6 a) = ok none)
      (failed : Link.resolution_failed mem s (.V6 a) = ok false)
      (assigned : nd.Nd.assigned_source mem s.nd = ok source)
      (tentatives : nd.Nd.has_tentative mem s.nd = ok tentative)
      (none : source = 0#u128 ∧ tentative = false) :
      HeaderV6 s a (.Never .LocalNetwork)
  /-- Not resolved, and an address to solicit from: later. -/
  | waiting {source : U128} {tentative : Bool}
      (usable : ¬ (core.num.U128.from_be_bytes a = 0#u128 ∨ core.num.U128.from_be_bytes a = 1#u128))
      (dest : Link.destination mem s (.V6 a) = ok none)
      (failed : Link.resolution_failed mem s (.V6 a) = ok false)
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
      HeaderRun s rq (.Never .TooLarge)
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

/-! ## Reading the body -/

/-- The body when IPv6 is disabled on the link. -/
private theorem header_disabledV6 (s : Link M A N O N6 R6 D6 Ow OU)
    (rq : fictionet_interface_packets.Frame U32) (dis : v6DisabledHop s rq.next_hop) :
    Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.header mem s rq =
      ok (.Never .LocalNetwork) := by
  unfold Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.header
  rw [unsupported_family mem s rq.next_hop dis, Std.bind_ok]
  rfl

/-- The body over the MTU (with IPv6 enabled if the hop is IPv6). -/
private theorem header_big (s : Link M A N O N6 R6 D6 Ow OU) (rq : fictionet_interface_packets.Frame U32)
    (enabled : ¬ v6DisabledHop s rq.next_hop) (big : rq.bytes > sendMtu s rq.next_hop) :
    Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.header mem s rq =
      ok (.Never .TooLarge) := by
  unfold Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.header
  rw [supported_family mem s rq.next_hop enabled, Std.bind_ok]
  simp [fits_mtu_eq, not_le_of_gt big]

/-- The body within the MTU on a link of bare IP packets. -/
private theorem header_bare (s : Link M A N O N6 R6 D6 Ow OU) (rq : fictionet_interface_packets.Frame U32)
    (enabled : ¬ v6DisabledHop s rq.next_hop) (fits : ¬ rq.bytes > sendMtu s rq.next_hop)
    (ip : s.medium = .Ip) :
    Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.header mem s rq =
      ok (.Now { len := 0#usize, requested := (), least := 0#usize }) := by
  unfold Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.header
  rw [supported_family mem s rq.next_hop enabled, Std.bind_ok]
  simp [fits_mtu_eq, le_of_not_gt fits, ip]

/-- The body for an IPv4 hop on Ethernet within the device MTU. -/
private theorem header_v4_read (s : Link M A N O N6 R6 D6 Ow OU) (rq : fictionet_interface_packets.Frame U32)
    (a : Std.Array U8 4#usize) (eth : s.medium = .Ethernet) (hop : rq.next_hop = .V4 a)
    (fits : ¬ rq.bytes > s.device_mtu) :
    Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.header mem s rq =
      (do
        let o ← Link.destination mem s (.V4 a)
        if core.option.Option.is_some o then do
          let b2 ← Link.stale_would_fill_active mem s (.V4 a)
          if b2 then ok fictionet_core.layer.Sending.Later else ok (fictionet_core.layer.Sending.Now resolvedHeader)
        else do
          let failed ← Link.resolution_failed mem s (.V4 a)
          if failed then ok (fictionet_core.layer.Sending.Never fictionet_interface_datagrams.SendRefusal.LocalNetwork)
          else if s.addresses_len = 0#usize then
            ok (fictionet_core.layer.Sending.Never fictionet_interface_datagrams.SendRefusal.LocalNetwork)
          else ok fictionet_core.layer.Sending.Later) := by
  cases s
  simp only at eth fits
  subst eth
  unfold Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.header
  simp [supports_family_eq, fits_mtu_eq, hop, sendMtu, le_of_not_gt fits]; rfl

/-- The body for an IPv6 hop on Ethernet within the link MTU (with IPv6 enabled). -/
private theorem header_v6_read (s : Link M A N O N6 R6 D6 Ow OU) (rq : fictionet_interface_packets.Frame U32)
    (a : Std.Array U8 16#usize) (eth : s.medium = .Ethernet) (hop : rq.next_hop = .V6 a)
    (enabled : ¬ s.device_mtu < nd.MIN_LINK_MTU)
    (fits : ¬ rq.bytes > s.nd.link_mtu) :
    Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.header mem s rq =
      (if (core.num.U128.from_be_bytes a = 0#u128) || (core.num.U128.from_be_bytes a = 1#u128) then
        ok (fictionet_core.layer.Sending.Never fictionet_interface_datagrams.SendRefusal.LocalNetwork)
      else do
        let o ← Link.destination mem s (.V6 a)
        if core.option.Option.is_some o then do
          let b2 ← Link.stale_would_fill_active mem s (.V6 a)
          if b2 then ok fictionet_core.layer.Sending.Later else ok (fictionet_core.layer.Sending.Now resolvedHeader)
        else do
          let failed ← Link.resolution_failed mem s (.V6 a)
          if failed then ok (fictionet_core.layer.Sending.Never fictionet_interface_datagrams.SendRefusal.LocalNetwork)
          else do
            let i ← nd.Nd.assigned_source mem s.nd
            let b2 ← nd.Nd.has_tentative mem s.nd
            if (i = 0#u128) && (¬ b2) then ok (fictionet_core.layer.Sending.Never fictionet_interface_datagrams.SendRefusal.LocalNetwork)
            else ok fictionet_core.layer.Sending.Later) := by
  cases s
  simp only at eth enabled fits
  subst eth
  unfold Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.header
  simp [supports_family_eq, fits_mtu_eq, hop, sendMtu, enabled, le_of_not_gt fits, lift]; rfl

private theorem v4_to_run {s : Link M A N O N6 R6 D6 Ow OU} {a : Std.Array U8 4#usize} {o : Sending}
    (h : (do
        let o ← Link.destination mem s (.V4 a)
        if core.option.Option.is_some o then do
          let b2 ← Link.stale_would_fill_active mem s (.V4 a)
          if b2 then ok fictionet_core.layer.Sending.Later else ok (fictionet_core.layer.Sending.Now resolvedHeader)
        else do
          let failed ← Link.resolution_failed mem s (.V4 a)
          if failed then ok (fictionet_core.layer.Sending.Never fictionet_interface_datagrams.SendRefusal.LocalNetwork)
          else if s.addresses_len = 0#usize then
            ok (fictionet_core.layer.Sending.Never fictionet_interface_datagrams.SendRefusal.LocalNetwork)
          else ok fictionet_core.layer.Sending.Later) = ok o) :
    HeaderV4 mem s a o := by
  obtain ⟨dst, dest, h⟩ := Library.bind_ok_inv h
  cases dst with
  | some dst =>
    simp only [core.option.Option.is_some, Option.isSome_some, ↓reduceIte] at h
    obtain ⟨b, stale, h⟩ := Library.bind_ok_inv h
    rw [stale_v4] at stale
    cases Result.ok_injective stale
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    cases Result.ok_injective h
    exact .resolved dest (stale_v4 mem s a)
  | none =>
    simp only [core.option.Option.is_some, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨fail, failed, h⟩ := Library.bind_ok_inv h
    cases fail with
    | true =>
      simp only [↓reduceIte] at h
      cases Result.ok_injective h
      exact .failed dest failed
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      by_cases unaddressed : s.addresses_len = 0#usize
      · rw [ite_eq_left unaddressed] at h
        cases Result.ok_injective h
        exact .unaddressed dest failed unaddressed
      · rw [ite_eq_right unaddressed] at h
        cases Result.ok_injective h
        exact .waiting dest failed unaddressed

private theorem v4_of_run {s : Link M A N O N6 R6 D6 Ow OU} {a : Std.Array U8 4#usize} {o : Sending}
    (run : HeaderV4 mem s a o) :
    (do
        let o ← Link.destination mem s (.V4 a)
        if core.option.Option.is_some o then do
          let b2 ← Link.stale_would_fill_active mem s (.V4 a)
          if b2 then ok fictionet_core.layer.Sending.Later else ok (fictionet_core.layer.Sending.Now resolvedHeader)
        else do
          let failed ← Link.resolution_failed mem s (.V4 a)
          if failed then ok (fictionet_core.layer.Sending.Never fictionet_interface_datagrams.SendRefusal.LocalNetwork)
          else if s.addresses_len = 0#usize then
            ok (fictionet_core.layer.Sending.Never fictionet_interface_datagrams.SendRefusal.LocalNetwork)
          else ok fictionet_core.layer.Sending.Later) = ok o := by
  cases run with
  | resolved dest fresh =>
    rw [dest, Std.bind_ok]
    simp [core.option.Option.is_some, fresh]
  | failed dest failed =>
    rw [dest, Std.bind_ok]
    simp [core.option.Option.is_some, failed]
  | unaddressed dest failed unaddressed =>
    rw [dest, Std.bind_ok]
    simp [core.option.Option.is_some, failed, unaddressed]
  | waiting dest failed addressed =>
    rw [dest, Std.bind_ok]
    simp [core.option.Option.is_some, failed, addressed]

private theorem v6_to_run {s : Link M A N O N6 R6 D6 Ow OU} {a : Std.Array U8 16#usize} {o : Sending}
    (h : (if (core.num.U128.from_be_bytes a = 0#u128) || (core.num.U128.from_be_bytes a = 1#u128) then
        ok (fictionet_core.layer.Sending.Never fictionet_interface_datagrams.SendRefusal.LocalNetwork)
      else do
        let o ← Link.destination mem s (.V6 a)
        if core.option.Option.is_some o then do
          let b2 ← Link.stale_would_fill_active mem s (.V6 a)
          if b2 then ok fictionet_core.layer.Sending.Later else ok (fictionet_core.layer.Sending.Now resolvedHeader)
        else do
          let failed ← Link.resolution_failed mem s (.V6 a)
          if failed then ok (fictionet_core.layer.Sending.Never fictionet_interface_datagrams.SendRefusal.LocalNetwork)
          else do
            let i ← nd.Nd.assigned_source mem s.nd
            let b2 ← nd.Nd.has_tentative mem s.nd
            if (i = 0#u128) && (¬ b2) then ok (fictionet_core.layer.Sending.Never fictionet_interface_datagrams.SendRefusal.LocalNetwork)
            else ok fictionet_core.layer.Sending.Later) = ok o) :
    HeaderV6 mem s a o := by
  by_cases unusable : core.num.U128.from_be_bytes a = 0#u128 ∨ core.num.U128.from_be_bytes a = 1#u128
  · have cond : ((core.num.U128.from_be_bytes a = 0#u128) || (core.num.U128.from_be_bytes a = 1#u128)) = true := by
      simpa using unusable
    rw [cond, ite_eq_left rfl] at h
    cases Result.ok_injective h
    exact .special unusable
  have cond : ((core.num.U128.from_be_bytes a = 0#u128) || (core.num.U128.from_be_bytes a = 1#u128)) = false := by
    simpa using unusable
  rw [cond, ite_eq_right Bool.false_ne_true] at h
  obtain ⟨dst, dest, h⟩ := Library.bind_ok_inv h
  cases dst with
  | some dst =>
    simp only [core.option.Option.is_some, Option.isSome_some, ↓reduceIte] at h
    obtain ⟨b, stale, h⟩ := Library.bind_ok_inv h
    cases b with
    | true =>
      simp only [↓reduceIte] at h
      cases Result.ok_injective h
      exact .stale unusable dest stale
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      cases Result.ok_injective h
      exact .resolved unusable dest stale
  | none =>
    simp only [core.option.Option.is_some, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨fail, failed, h⟩ := Library.bind_ok_inv h
    cases fail with
    | true =>
      simp only [↓reduceIte] at h
      cases Result.ok_injective h
      exact .failed unusable dest failed
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨source, assigned, h⟩ := Library.bind_ok_inv h
      obtain ⟨tentative, tentatives, h⟩ := Library.bind_ok_inv h
      by_cases none : source = 0#u128 ∧ tentative = false
      · obtain ⟨zero, notTentative⟩ := none
        subst notTentative
        simp [zero] at h
        subst h
        exact .noSource unusable dest failed assigned tentatives ⟨zero, rfl⟩
      · have cond : ((source = 0#u128) && (¬ tentative)) = false := by
          cases tentative <;> simp_all
        rw [cond, ite_eq_right Bool.false_ne_true] at h
        cases Result.ok_injective h
        exact .waiting unusable dest failed assigned tentatives none

private theorem v6_of_run {s : Link M A N O N6 R6 D6 Ow OU} {a : Std.Array U8 16#usize} {o : Sending}
    (run : HeaderV6 mem s a o) :
    (if (core.num.U128.from_be_bytes a = 0#u128) || (core.num.U128.from_be_bytes a = 1#u128) then
        ok (fictionet_core.layer.Sending.Never fictionet_interface_datagrams.SendRefusal.LocalNetwork)
      else do
        let o ← Link.destination mem s (.V6 a)
        if core.option.Option.is_some o then do
          let b2 ← Link.stale_would_fill_active mem s (.V6 a)
          if b2 then ok fictionet_core.layer.Sending.Later else ok (fictionet_core.layer.Sending.Now resolvedHeader)
        else do
          let failed ← Link.resolution_failed mem s (.V6 a)
          if failed then ok (fictionet_core.layer.Sending.Never fictionet_interface_datagrams.SendRefusal.LocalNetwork)
          else do
            let i ← nd.Nd.assigned_source mem s.nd
            let b2 ← nd.Nd.has_tentative mem s.nd
            if (i = 0#u128) && (¬ b2) then ok (fictionet_core.layer.Sending.Never fictionet_interface_datagrams.SendRefusal.LocalNetwork)
            else ok fictionet_core.layer.Sending.Later) = ok o := by
  cases run with
  | special unusable =>
    have cond : ((core.num.U128.from_be_bytes a = 0#u128) || (core.num.U128.from_be_bytes a = 1#u128)) = true := by
      simpa using unusable
    rw [cond, ite_eq_left rfl]
  | resolved usable dest fresh =>
    rw [show ((core.num.U128.from_be_bytes a = 0#u128) || (core.num.U128.from_be_bytes a = 1#u128)) = false by
      simpa using usable, ite_eq_right Bool.false_ne_true, dest, Std.bind_ok]
    simp [core.option.Option.is_some, fresh]
  | stale usable dest stale =>
    rw [show ((core.num.U128.from_be_bytes a = 0#u128) || (core.num.U128.from_be_bytes a = 1#u128)) = false by
      simpa using usable, ite_eq_right Bool.false_ne_true, dest, Std.bind_ok]
    simp [core.option.Option.is_some, stale]
  | failed usable dest failed =>
    rw [show ((core.num.U128.from_be_bytes a = 0#u128) || (core.num.U128.from_be_bytes a = 1#u128)) = false by
      simpa using usable, ite_eq_right Bool.false_ne_true, dest, Std.bind_ok]
    simp [core.option.Option.is_some, failed]
  | noSource usable dest failed assigned tentatives none =>
    rw [show ((core.num.U128.from_be_bytes a = 0#u128) || (core.num.U128.from_be_bytes a = 1#u128)) = false by
      simpa using usable, ite_eq_right Bool.false_ne_true, dest, Std.bind_ok]
    obtain ⟨zero, notTentative⟩ := none
    simp [core.option.Option.is_some, failed, assigned, tentatives, zero, notTentative]
  | @waiting source tentative usable dest failed assigned tentatives some =>
    rw [show ((core.num.U128.from_be_bytes a = 0#u128) || (core.num.U128.from_be_bytes a = 1#u128)) = false by
      simpa using usable, ite_eq_right Bool.false_ne_true, dest, Std.bind_ok]
    cases tentative with
    | true => simp [core.option.Option.is_some, failed, assigned, tentatives]
    | false =>
      have nonzero : source ≠ 0#u128 := fun e => some ⟨e, rfl⟩
      simp [core.option.Option.is_some, failed, assigned, tentatives, nonzero]

theorem header_effect (s : Link M A N O N6 R6 D6 Ow OU) (rq : fictionet_interface_packets.Frame U32)
    (o : Sending) :
    Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.header mem s rq = ok o ↔
      HeaderRun mem s rq o := by
  constructor
  · intro h
    by_cases dis : v6DisabledHop s rq.next_hop
    · rw [header_disabledV6 mem s rq dis] at h
      cases Result.ok_injective h
      exact .disabledV6 dis
    by_cases big : rq.bytes > sendMtu s rq.next_hop
    · rw [header_big mem s rq dis big] at h
      cases Result.ok_injective h
      exact .tooLarge dis big
    cases med : s.medium with
    | Ip =>
      rw [header_bare mem s rq dis big med] at h
      cases Result.ok_injective h
      exact .bare dis big med
    | Ethernet =>
      cases hop : rq.next_hop with
      | V4 a =>
        have fits : ¬ rq.bytes > s.device_mtu := by simpa [sendMtu, hop] using big
        rw [header_v4_read mem s rq a med hop fits] at h
        exact .v4 big med hop (v4_to_run mem h)
      | V6 a =>
        have enabled : ¬ s.device_mtu < nd.MIN_LINK_MTU := fun hlt => dis ⟨⟨a, hop⟩, hlt⟩
        have fits : ¬ rq.bytes > s.nd.link_mtu := by simpa [sendMtu, hop] using big
        rw [header_v6_read mem s rq a med hop enabled fits] at h
        exact .v6 enabled big med hop (v6_to_run mem h)
  · intro run
    cases run with
    | disabledV6 dis => exact header_disabledV6 mem s rq dis
    | tooLarge dis big => exact header_big mem s rq dis big
    | bare dis fits ip => exact header_bare mem s rq dis fits ip
    | v4 fits eth hop send =>
      have fits' : ¬ rq.bytes > s.device_mtu := by simpa [sendMtu, hop] using fits
      rw [header_v4_read mem s rq _ eth hop fits']
      exact v4_of_run mem send
    | v6 enabled fits eth hop send =>
      have fits' : ¬ rq.bytes > s.nd.link_mtu := by simpa [sendMtu, hop] using fits
      rw [header_v6_read mem s rq _ eth hop enabled fits']
      exact v6_of_run mem send

end LinkEffect
