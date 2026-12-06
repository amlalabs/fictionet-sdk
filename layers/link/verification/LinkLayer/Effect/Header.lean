import ReceiveBufferProofs
import FictionetLayerLink
import LinkLayer.Effect.StaleWouldFillActive

/-! # `Link::header` (the `Layer` impl), the one place proofs read it

`header` answers the Ethernet header for IP's datagram to its next hop. A
datagram over the link MTU (1500 for IPv4, the link's MTU for IPv6) is
refused for good (RFC 894, RFC 2464 section 2). A link carrying bare IP
packets needs no header. Otherwise, for a hop with a link address the
header goes now, or later while the cache is too full to keep it fresh; for
a hop without one, a resolution that failed and cools down refuses it, an
IPv4 hop the link cannot ask for (no IPv4 address, and the period counted
from `unheld_since` over) is refused, an IPv6 hop of the unspecified or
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

variable {M A N O N6 R6 Ow : Type} (mem : memory.Memory M A N O N6 R6 Ow)

/-- What `header` answers. -/
abbrev Sending := fictionet_core.layer.Sending fictionet_interface_frames.Device
  fictionet_interface_datagrams.SendRefusal

/-- The largest datagram the link sends to `hop`: 1500 octets to an IPv4
hop, the link MTU to an IPv6 one. -/
def sendMtu (s : Link M A N O N6 R6 Ow) (hop : fictionet_core.addresses.Address) : U32 :=
  match hop with
  | .V4 _ => MTU
  | .V6 _ => s.nd.link_mtu

/-- The header of a frame to a resolved hop. -/
def resolvedHeader : fictionet_core.layer.Header fictionet_interface_frames.Device :=
  { len := HEADER, requested := (), least := MIN_FRAME }

/-- `header` to the IPv4 hop `a` on an Ethernet link, the datagram within
the MTU. -/
inductive HeaderV4 (s : Link M A N O N6 R6 Ow) (a : Std.Array U8 4#usize) : Sending → Prop
  /-- Resolved, and the cache keeps it fresh: the header now. -/
  | resolved {dst : Std.Array U8 6#usize}
      (dest : Link.destination mem s (.V4 a) = ok (some dst))
      (fresh : Link.stale_would_fill_active mem s (.V4 a) = ok false) :
      HeaderV4 s a (.Now resolvedHeader)
  /-- Not resolved, and its resolution failed and cools down: refused. -/
  | failed (dest : Link.destination mem s (.V4 a) = ok none)
      (failed : Link.resolution_failed mem s (.V4 a) = ok true) :
      HeaderV4 s a (.Never .LocalNetwork)
  /-- Not resolved, no IPv4 address to ask from, and the period counted from
  `unheld_since` over: refused. -/
  | unaddressed (dest : Link.destination mem s (.V4 a) = ok none)
      (failed : Link.resolution_failed mem s (.V4 a) = ok false)
      (unheld : Link.unheld_live mem s s.now = ok false)
      (unaddressed : s.addresses_len = 0#usize) :
      HeaderV4 s a (.Never .LocalNetwork)
  /-- Not resolved, and the link can ask: later. -/
  | waiting {live : Bool} (dest : Link.destination mem s (.V4 a) = ok none)
      (failed : Link.resolution_failed mem s (.V4 a) = ok false)
      (unheld : Link.unheld_live mem s s.now = ok live)
      (asks : ¬ (s.addresses_len = 0#usize ∧ live = false)) :
      HeaderV4 s a .Later

/-- `header` to the IPv6 hop `a` on an Ethernet link, the datagram within
the link MTU. -/
inductive HeaderV6 (s : Link M A N O N6 R6 Ow) (a : Std.Array U8 16#usize) : Sending → Prop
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
inductive HeaderRun (s : Link M A N O N6 R6 Ow) (rq : fictionet_interface_packets.Frame U32) :
    Sending → Prop
  /-- Over the MTU: refused for good. -/
  | tooLarge (big : rq.bytes > sendMtu s rq.next_hop) : HeaderRun s rq (.Never .TooLarge)
  /-- Bare IP packets: no header. -/
  | bare (fits : ¬ rq.bytes > sendMtu s rq.next_hop) (ip : s.medium = .Ip) :
      HeaderRun s rq (.Now { len := 0#usize, requested := (), least := 0#usize })
  /-- An IPv4 hop on Ethernet. -/
  | v4 {a : Std.Array U8 4#usize} {o : Sending}
      (fits : ¬ rq.bytes > sendMtu s rq.next_hop) (eth : s.medium = .Ethernet)
      (hop : rq.next_hop = .V4 a) (send : HeaderV4 mem s a o) : HeaderRun s rq o
  /-- An IPv6 hop on Ethernet. -/
  | v6 {a : Std.Array U8 16#usize} {o : Sending}
      (fits : ¬ rq.bytes > sendMtu s rq.next_hop) (eth : s.medium = .Ethernet)
      (hop : rq.next_hop = .V6 a) (send : HeaderV6 mem s a o) : HeaderRun s rq o

/-! ## Reading the body -/

/-- The body over the MTU. -/
private theorem header_big (s : Link M A N O N6 R6 Ow) (rq : fictionet_interface_packets.Frame U32)
    (big : rq.bytes > sendMtu s rq.next_hop) :
    Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.header mem s rq =
      ok (.Never .TooLarge) := by
  unfold Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.header
  cases hop : rq.next_hop with
  | V4 a =>
    simp only [hop, sendMtu] at big
    simp only [Std.bind_ok, uncurry_apply_pair, big, ↓reduceIte]
  | V6 a =>
    simp only [hop, sendMtu] at big
    simp only [Std.bind_ok, uncurry_apply_pair, big, ↓reduceIte]

/-- The body within the MTU on a link of bare IP packets. -/
private theorem header_bare (s : Link M A N O N6 R6 Ow) (rq : fictionet_interface_packets.Frame U32)
    (fits : ¬ rq.bytes > sendMtu s rq.next_hop) (ip : s.medium = .Ip) :
    Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.header mem s rq =
      ok (.Now { len := 0#usize, requested := (), least := 0#usize }) := by
  unfold Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.header
  cases hop : rq.next_hop with
  | V4 a =>
    simp only [hop, sendMtu] at fits
    simp only [Std.bind_ok, uncurry_apply_pair, fits, ↓reduceIte, ip]
  | V6 a =>
    simp only [hop, sendMtu] at fits
    simp only [Std.bind_ok, uncurry_apply_pair, fits, ↓reduceIte, ip]

/-- The body for an IPv4 hop on Ethernet within the MTU. -/
private theorem header_v4_read (s : Link M A N O N6 R6 Ow) (rq : fictionet_interface_packets.Frame U32)
    (a : Std.Array U8 4#usize) (eth : s.medium = .Ethernet) (hop : rq.next_hop = .V4 a)
    (fits : ¬ rq.bytes > MTU) :
    Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.header mem s rq =
      (do
        let o ← Link.destination mem s (.V4 a)
        if core.option.Option.is_some o then do
          let b2 ← Link.stale_would_fill_active mem s (.V4 a)
          if b2 then ok fictionet_core.layer.Sending.Later else ok (fictionet_core.layer.Sending.Now resolvedHeader)
        else do
          let failed ← Link.resolution_failed mem s (.V4 a)
          if failed then ok (fictionet_core.layer.Sending.Never fictionet_interface_datagrams.SendRefusal.LocalNetwork)
          else do
            let live ← Link.unheld_live mem s s.now
            if (s.addresses_len = 0#usize) && (¬ live) then ok (fictionet_core.layer.Sending.Never fictionet_interface_datagrams.SendRefusal.LocalNetwork)
            else ok fictionet_core.layer.Sending.Later) := by
  cases s
  simp only at eth
  subst eth
  unfold Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.header
  simp only [hop, fits, Std.bind_ok, Bool.false_eq_true, ↓reduceIte, uncurry_apply_pair]
  rfl

/-- The body for an IPv6 hop on Ethernet within the link MTU. -/
private theorem header_v6_read (s : Link M A N O N6 R6 Ow) (rq : fictionet_interface_packets.Frame U32)
    (a : Std.Array U8 16#usize) (eth : s.medium = .Ethernet) (hop : rq.next_hop = .V6 a)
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
  simp only at eth
  subst eth
  unfold Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.header
  simp only [hop, fits, lift, Std.bind_ok, Bool.false_eq_true, ↓reduceIte, uncurry_apply_pair]
  rfl

private theorem v4_to_run {s : Link M A N O N6 R6 Ow} {a : Std.Array U8 4#usize} {o : Sending}
    (h : (do
        let o ← Link.destination mem s (.V4 a)
        if core.option.Option.is_some o then do
          let b2 ← Link.stale_would_fill_active mem s (.V4 a)
          if b2 then ok fictionet_core.layer.Sending.Later else ok (fictionet_core.layer.Sending.Now resolvedHeader)
        else do
          let failed ← Link.resolution_failed mem s (.V4 a)
          if failed then ok (fictionet_core.layer.Sending.Never fictionet_interface_datagrams.SendRefusal.LocalNetwork)
          else do
            let live ← Link.unheld_live mem s s.now
            if (s.addresses_len = 0#usize) && (¬ live) then ok (fictionet_core.layer.Sending.Never fictionet_interface_datagrams.SendRefusal.LocalNetwork)
            else ok fictionet_core.layer.Sending.Later) = ok o) :
    HeaderV4 mem s a o := by
  obtain ⟨dst, dest, h⟩ := ReceiveBufferProofs.bind_ok_inv h
  cases dst with
  | some dst =>
    simp only [core.option.Option.is_some, Option.isSome_some, ↓reduceIte] at h
    obtain ⟨b, stale, h⟩ := ReceiveBufferProofs.bind_ok_inv h
    rw [stale_v4] at stale
    cases Result.ok_injective stale
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    cases Result.ok_injective h
    exact .resolved dest (stale_v4 mem s a)
  | none =>
    simp only [core.option.Option.is_some, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨fail, failed, h⟩ := ReceiveBufferProofs.bind_ok_inv h
    cases fail with
    | true =>
      simp only [↓reduceIte] at h
      cases Result.ok_injective h
      exact .failed dest failed
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨live, unheld, h⟩ := ReceiveBufferProofs.bind_ok_inv h
      by_cases refuse : s.addresses_len = 0#usize ∧ live = false
      · obtain ⟨unaddressed, over⟩ := refuse
        subst over
        simp [unaddressed] at h
        subst h
        exact .unaddressed dest failed unheld unaddressed
      · have cond : ((s.addresses_len = 0#usize) && (¬ live)) = false := by
          cases live <;> simp_all
        rw [cond, ite_eq_right Bool.false_ne_true] at h
        cases Result.ok_injective h
        exact .waiting dest failed unheld refuse

private theorem v4_of_run {s : Link M A N O N6 R6 Ow} {a : Std.Array U8 4#usize} {o : Sending}
    (run : HeaderV4 mem s a o) :
    (do
        let o ← Link.destination mem s (.V4 a)
        if core.option.Option.is_some o then do
          let b2 ← Link.stale_would_fill_active mem s (.V4 a)
          if b2 then ok fictionet_core.layer.Sending.Later else ok (fictionet_core.layer.Sending.Now resolvedHeader)
        else do
          let failed ← Link.resolution_failed mem s (.V4 a)
          if failed then ok (fictionet_core.layer.Sending.Never fictionet_interface_datagrams.SendRefusal.LocalNetwork)
          else do
            let live ← Link.unheld_live mem s s.now
            if (s.addresses_len = 0#usize) && (¬ live) then ok (fictionet_core.layer.Sending.Never fictionet_interface_datagrams.SendRefusal.LocalNetwork)
            else ok fictionet_core.layer.Sending.Later) = ok o := by
  cases run with
  | resolved dest fresh =>
    rw [dest, Std.bind_ok]
    simp [core.option.Option.is_some, fresh]
  | failed dest failed =>
    rw [dest, Std.bind_ok]
    simp [core.option.Option.is_some, failed]
  | unaddressed dest failed unheld unaddressed =>
    rw [dest, Std.bind_ok]
    simp [core.option.Option.is_some, failed, unheld, unaddressed]
  | @waiting live dest failed unheld asks =>
    rw [dest, Std.bind_ok]
    cases live with
    | true => simp [core.option.Option.is_some, failed, unheld]
    | false =>
      have addressed : s.addresses_len ≠ 0#usize := fun e => asks ⟨e, rfl⟩
      simp [core.option.Option.is_some, failed, unheld, addressed]

private theorem v6_to_run {s : Link M A N O N6 R6 Ow} {a : Std.Array U8 16#usize} {o : Sending}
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
  obtain ⟨dst, dest, h⟩ := ReceiveBufferProofs.bind_ok_inv h
  cases dst with
  | some dst =>
    simp only [core.option.Option.is_some, Option.isSome_some, ↓reduceIte] at h
    obtain ⟨b, stale, h⟩ := ReceiveBufferProofs.bind_ok_inv h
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
    obtain ⟨fail, failed, h⟩ := ReceiveBufferProofs.bind_ok_inv h
    cases fail with
    | true =>
      simp only [↓reduceIte] at h
      cases Result.ok_injective h
      exact .failed unusable dest failed
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨source, assigned, h⟩ := ReceiveBufferProofs.bind_ok_inv h
      obtain ⟨tentative, tentatives, h⟩ := ReceiveBufferProofs.bind_ok_inv h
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

private theorem v6_of_run {s : Link M A N O N6 R6 Ow} {a : Std.Array U8 16#usize} {o : Sending}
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

theorem header_effect (s : Link M A N O N6 R6 Ow) (rq : fictionet_interface_packets.Frame U32)
    (o : Sending) :
    Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.header mem s rq = ok o ↔
      HeaderRun mem s rq o := by
  constructor
  · intro h
    by_cases big : rq.bytes > sendMtu s rq.next_hop
    · rw [header_big mem s rq big] at h
      cases Result.ok_injective h
      exact .tooLarge big
    cases med : s.medium with
    | Ip =>
      rw [header_bare mem s rq big med] at h
      cases Result.ok_injective h
      exact .bare big med
    | Ethernet =>
      cases hop : rq.next_hop with
      | V4 a =>
        have fits : ¬ rq.bytes > MTU := by simpa [sendMtu, hop] using big
        rw [header_v4_read mem s rq a med hop fits] at h
        exact .v4 big med hop (v4_to_run mem h)
      | V6 a =>
        have fits : ¬ rq.bytes > s.nd.link_mtu := by simpa [sendMtu, hop] using big
        rw [header_v6_read mem s rq a med hop fits] at h
        exact .v6 big med hop (v6_to_run mem h)
  · intro run
    cases run with
    | tooLarge big => exact header_big mem s rq big
    | bare fits ip => exact header_bare mem s rq fits ip
    | v4 fits eth hop send =>
      have fits' : ¬ rq.bytes > MTU := by simpa [sendMtu, hop] using fits
      rw [header_v4_read mem s rq _ eth hop fits']
      exact v4_of_run mem send
    | v6 fits eth hop send =>
      have fits' : ¬ rq.bytes > s.nd.link_mtu := by simpa [sendMtu, hop] using fits
      rw [header_v6_read mem s rq _ eth hop fits']
      exact v6_of_run mem send

end LinkEffect
