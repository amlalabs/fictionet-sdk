import FictionetLayerIp
import Library
import IpLayer.Effect.Host.HeaderAnyIp4

/-! # `Host::header_for` and `Host::header_local`, the one place proofs read them

Both give the header a send gets, or why it is refused or must wait, and both are `decide_header`:
`header_for` for a datagram that leaves by the link, `header_local` for one to the host itself. They
check the same (`HeaderForRun`) but for the source. An IPv4 destination needs an IPv4 source. With a TTL
of zero the send is refused. A source in `0/8` is allowed only for the DHCP broadcast an initializing
host sends (`initialization4`). For `header_for` a source the host holds is allowed, and one it accepts
under its any-IP rule; for `header_local` it is an address of the host itself (`Host.takes_local`). Any
other source is refused. A destination in `0/8` or `127/8` is refused.

They differ in the next hop too. For `header_for` (`HeaderOutRun`) it is the last-route cache's when it
names this destination and the source is not `0/8`, else the route table's; for `header_local`
(`HeaderLocalRun`) it is the destination. `header4` then makes the IPv4 header of `header_for` at the
destination's path limit, and `header_to` the IPv6 header at the host's IPv6 payload limit. Of
`header_local`, `header_to` makes both, at the payload limit that the caller names.

Only the proofs here unfold `Host.decide_header`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip

set_option autoImplicit false

namespace IpEffect

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type} (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)

local notation "Answer" => fictionet_core.layer.Sending (fictionet_interface_packets.Frame U32)
  fictionet_interface_datagrams.SendRefusal

/-- The TTL an IPv4 send gets: its own hop limit, or the host's default. -/
def ttl4 (host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (send : fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading) :
    U8 :=
  send.hop_limit.getD host.config.hop_limit

/-- The next hop the last-route cache `last` holds for `destination`. -/
def cachedHop4 (last : U32 × Option U32) (destination : U32) : Option U32 :=
  match last.2 with
  | some hop => if last.1 = destination then some hop else none
  | none => none

/-- The IPv4 next hop of a send whose source's first octet is `top`: the cache's when the
source is not in `0/8` and the cache names the destination, else the route table's. -/
inductive Hop4 (host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (top source destination : U32) (tos : U8) :
    Option U32 → Prop
  /-- The route table's next hop. -/
  | lookup {hop : Option U32} (fresh : top = 0#u32 ∨ cachedHop4 host.last4 destination = none)
      (route : Host.next_hop4_for_at mem host source destination tos host.now = ok hop) :
      Hop4 host top source destination tos hop
  /-- The cache's next hop. -/
  | cached {hop : U32} (assigned : top ≠ 0#u32) (cache : cachedHop4 host.last4 destination = some hop) :
      Hop4 host top source destination tos (some hop)

/-- The IPv4 tail of `header_for` for an allowed source. -/
inductive Route4 (host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (send : fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading) (top source destination : U32) :
    Answer → Prop
  /-- A destination in `0/8` or `127/8`: refused. -/
  | badDestination {first : U32} (destinationTop : destination >>> 24#i32 = ok first)
      (refused : first = 0#u32 ∨ first = 127#u32) :
      Route4 host send top source destination (.Never .Arguments)
  /-- The header toward the next hop. -/
  | routed {first : U32} {hop : Option U32} {address : Option fictionet_core.addresses.Address}
      {r : Answer}
      (destinationTop : destination >>> 24#i32 = ok first)
      (notZero : first ≠ 0#u32) (notLoopback : first ≠ 127#u32)
      (found : Hop4 mem host top source destination send.tos hop)
      (made : Address4 hop address)
      (header : Host.header4 mem host send destination address = ok r) :
      Route4 host send top source destination r

/-- The IPv4 tail of `header_local` for an allowed source: the next hop is the destination, and the payload at most `most`. -/
inductive Inside4 (send : fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading) (most destination : U32) : Answer → Prop
  /-- A destination in `0/8` or `127/8`: refused. -/
  | badDestination {first : U32} (destinationTop : destination >>> 24#i32 = ok first)
      (refused : first = 0#u32 ∨ first = 127#u32) : Inside4 send most destination (.Never .Arguments)
  /-- The header toward the destination. -/
  | routed {first : U32} {r : Answer} (destinationTop : destination >>> 24#i32 = ok first)
      (notZero : first ≠ 0#u32) (notLoopback : first ≠ 127#u32)
      (header : header_to send v4.HEADER most (some send.destination) = ok r) : Inside4 send most destination r

/-- The IPv6 next hop `header_local` finds, the destination, or the refusal of the send. -/
inductive InsideHop6 (host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (send : fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading) (destination : U128) :
    core.result.Result (Option fictionet_core.addresses.Address) Answer → Prop
  | refused {answer : Answer} (check : Host.check_send6 mem host send destination false = ok (.Err answer)) :
      InsideHop6 host send destination (.Err answer)
  /-- The source is not the host's own. -/
  | foreign {hop : Option fictionet_core.addresses.Address}
      (check : Host.check_send6 mem host send destination false = ok (.Ok hop))
      (own : Host.takes_local mem host send.source = ok false) :
      InsideHop6 host send destination (.Err (.Never .Arguments))
  | passed {hop : Option fictionet_core.addresses.Address}
      (check : Host.check_send6 mem host send destination false = ok (.Ok hop))
      (own : Host.takes_local mem host send.source = ok true) :
      InsideHop6 host send destination (.Ok (some send.destination))

/-- The answer to a send, by the family and the source: `Held` says whether an IPv4 source is allowed as one the host
holds, `Ours` whether another is accepted under the any-IP rule, `Route` answers for one that is allowed, given its first
octet, `Hop6` finds the IPv6 next hop, and an IPv6 payload is at most `most6`. -/
inductive HeaderForRun (host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (send : fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading) (Held Ours : Std.Array U8 4#usize → Result Bool)
    (Route : U32 → U32 → U32 → Answer → Prop)
    (Hop6 : U128 → core.result.Result (Option fictionet_core.addresses.Address) Answer → Prop) (most6 : U32) : Answer → Prop
  /-- An IPv4 destination and an IPv6 source: refused. -/
  | mixed {d : Std.Array U8 4#usize} {s : Std.Array U8 16#usize}
      (destination : send.destination = .V4 d) (source : send.source = .V6 s) :
      HeaderForRun host send Held Ours Route Hop6 most6 (.Never .Arguments)
  /-- A TTL of zero: refused. -/
  | zeroTtl {d s : Std.Array U8 4#usize}
      (destination : send.destination = .V4 d) (source : send.source = .V4 s)
      (ttl : ttl4 host send = 0#u8) : HeaderForRun host send Held Ours Route Hop6 most6 (.Never .Arguments)
  /-- A source in `0/8` of a send that is not an initializing host's broadcast: refused. -/
  | unspecifiedRefused {d s : Std.Array U8 4#usize} {top : U32}
      (destination : send.destination = .V4 d) (source : send.source = .V4 s)
      (ttl : ttl4 host send ≠ 0#u8)
      (sourceTop : core.num.U32.from_be_bytes s >>> 24#i32 = ok top) (zero : top = 0#u32)
      (initialization : initialization4 send (core.num.U32.from_be_bytes s)
        (core.num.U32.from_be_bytes d) = ok false) :
      HeaderForRun host send Held Ours Route Hop6 most6 (.Never .Arguments)
  /-- A source in `0/8` of an initializing host's broadcast: the IPv4 tail. -/
  | unspecified {d s : Std.Array U8 4#usize} {top : U32} {r : Answer}
      (destination : send.destination = .V4 d) (source : send.source = .V4 s)
      (ttl : ttl4 host send ≠ 0#u8)
      (sourceTop : core.num.U32.from_be_bytes s >>> 24#i32 = ok top) (zero : top = 0#u32)
      (initialization : initialization4 send (core.num.U32.from_be_bytes s)
        (core.num.U32.from_be_bytes d) = ok true)
      (route : Route top (core.num.U32.from_be_bytes s) (core.num.U32.from_be_bytes d) r) :
      HeaderForRun host send Held Ours Route Hop6 most6 r
  /-- A source the host holds: the IPv4 tail. -/
  | held {d s : Std.Array U8 4#usize} {top : U32} {r : Answer}
      (destination : send.destination = .V4 d) (source : send.source = .V4 s)
      (ttl : ttl4 host send ≠ 0#u8)
      (sourceTop : core.num.U32.from_be_bytes s >>> 24#i32 = ok top) (assigned : top ≠ 0#u32)
      (holds : Held s = ok true)
      (route : Route top (core.num.U32.from_be_bytes s) (core.num.U32.from_be_bytes d) r) :
      HeaderForRun host send Held Ours Route Hop6 most6 r
  /-- A source the host accepts under its any-IP rule: `Host.header_any_ip4`. -/
  | anyIp {d s : Std.Array U8 4#usize} {top : U32} {r : Answer}
      (destination : send.destination = .V4 d) (source : send.source = .V4 s)
      (ttl : ttl4 host send ≠ 0#u8)
      (sourceTop : core.num.U32.from_be_bytes s >>> 24#i32 = ok top) (assigned : top ≠ 0#u32)
      (holds : Held s = ok false)
      (ours : Ours s = ok true)
      (header : Host.header_any_ip4 mem host send (core.num.U32.from_be_bytes s) (core.num.U32.from_be_bytes d) = ok r) :
      HeaderForRun host send Held Ours Route Hop6 most6 r
  /-- Any other source: refused. -/
  | unowned {d s : Std.Array U8 4#usize} {top : U32}
      (destination : send.destination = .V4 d) (source : send.source = .V4 s)
      (ttl : ttl4 host send ≠ 0#u8)
      (sourceTop : core.num.U32.from_be_bytes s >>> 24#i32 = ok top) (assigned : top ≠ 0#u32)
      (holds : Held s = ok false)
      (ours : Ours s = ok false) :
      HeaderForRun host send Held Ours Route Hop6 most6 (.Never .Arguments)
  /-- An IPv6 destination with a next hop (or none): the header. -/
  | v6 {d : Std.Array U8 16#usize} {hop : Option fictionet_core.addresses.Address} {r : Answer}
      (destination : send.destination = .V6 d)
      (found : Hop6 (core.num.U128.from_be_bytes d) (.Ok hop))
      (header : header_to send v6.HEADER most6 hop = ok r) : HeaderForRun host send Held Ours Route Hop6 most6 r
  /-- An IPv6 destination `Hop6` refuses: its answer. -/
  | v6Refused {d : Std.Array U8 16#usize} {r : Answer} (destination : send.destination = .V6 d)
      (found : Hop6 (core.num.U128.from_be_bytes d) (.Err r)) :
      HeaderForRun host send Held Ours Route Hop6 most6 r

/-- What `Host.header_for mem host send` answers. -/
abbrev HeaderOutRun (host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (send : fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading) : Answer → Prop :=
  HeaderForRun mem host send (fun source => Host.holds4 mem host (core.num.U32.from_be_bytes source))
    (fun source => v4.Host.any_ip_ours4 mem host (core.num.U32.from_be_bytes source)) (Route4 mem host send)
    (fun destination found => Host.hop6_for mem host send destination = ok found) host.payload_max.2

/-- What `Host.header_local mem host send most` answers. -/
abbrev HeaderLocalRun (host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (send : fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading) (most : U32) : Answer → Prop :=
  HeaderForRun mem host send (fun _ => Host.takes_local mem host send.source) (fun _ => ok false)
    (fun _ _ => Inside4 send most) (InsideHop6 mem host send) most

/-- The next hop as an address, as the translation makes it. -/
private theorem address4_iff {hop : Option U32} {address : Option fictionet_core.addresses.Address} :
    (match hop with
      | none => ok none
      | some nextHop => do
        let a ← fictionet_core.addresses.Address.v4 nextHop
        ok (some a)) = ok address ↔ Address4 hop address := by
  constructor
  · intro run
    cases hop with
    | none => cases Library.ok_inj run; exact .none
    | some nextHop =>
      obtain ⟨a, made, run⟩ := Library.bind_ok_inv run
      cases Library.ok_inj run
      exact .some made
  · rintro (_ | made)
    · rfl
    · simp only [made, bind_ok]

/-- What `Host.header4_out` answers for a source whose first octet is `top`. -/
private theorem header4_out_effect {host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {send : fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading} {top source destination : U32} {r : Answer} :
    Host.header4_out mem host send source destination (top = 0#u32) = ok r ↔
      ∃ hop address, Hop4 mem host top source destination send.tos hop ∧ Address4 hop address ∧
        Host.header4 mem host send destination address = ok r := by
  unfold Host.header4_out
  constructor
  · intro run
    obtain ⟨⟨_, _, hop⟩, found, run⟩ := Library.bind_ok_inv run
    obtain ⟨address, made, header⟩ := Library.bind_ok_inv run
    refine ⟨hop, address, ?_⟩
    split at found
    next zero =>
      obtain ⟨_, route, found⟩ := Library.bind_ok_inv found
      cases Library.ok_inj found
      exact ⟨.lookup (.inl (of_decide_eq_true zero)) route, address4_iff.mp made, header⟩
    next assigned =>
      replace assigned : top ≠ 0#u32 := by simpa using assigned
      rcases last : host.last4 with ⟨lastDestination, lastHop⟩
      simp only [last, uncurry_apply_pair] at found
      obtain ⟨⟨_, _⟩, picked, found⟩ := Library.bind_ok_inv found
      cases Library.ok_inj found
      rw [← last] at header
      cases lastHop with
      | none =>
        obtain ⟨_, route, picked⟩ := Library.bind_ok_inv picked
        cases Library.ok_inj picked
        exact ⟨.lookup (.inr (by simp only [cachedHop4, last])) route, address4_iff.mp made, header⟩
      | some nextHop =>
        dsimp only at picked
        split at picked
        next hit =>
          cases Library.ok_inj picked
          exact ⟨.cached assigned (by simp only [cachedHop4, last, hit, ↓reduceIte]), address4_iff.mp made, header⟩
        next miss =>
          obtain ⟨_, route, picked⟩ := Library.bind_ok_inv picked
          cases Library.ok_inj picked
          exact ⟨.lookup (.inr (by simp only [cachedHop4, last, miss, ↓reduceIte])) route, address4_iff.mp made, header⟩
  · rintro ⟨hop, address, found, made, header⟩
    refine Library.bind_eq_ok.mpr ⟨(host.last4, send, hop), ?_, Library.bind_eq_ok.mpr ⟨_, address4_iff.mpr made, header⟩⟩
    rcases last : host.last4 with ⟨lastDestination, lastHop⟩
    cases found with
    | cached assigned cache => cases lastHop <;> simp_all [cachedHop4]
    | lookup fresh route =>
      by_cases zero : top = 0#u32
      · simp [zero, route]
      · have missing := fresh.resolve_left zero
        cases lastHop <;> simp_all [cachedHop4]

/-- The IPv4 tail of `decide_header`, which the translation writes three times. -/
private def tail4 (host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (send : fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading) (inside : Option U32) (top source destination : U32) :
    Result Answer := do
  let first ← destination >>> 24#i32
  if (first = 0#u32) || (first = 127#u32) then ok (.Never .Arguments)
  else
    match inside with
    | none => Host.header4_out mem host send source destination (top = 0#u32)
    | some most => header_to send v4.HEADER most (some send.destination)

private theorem tail4_outside {host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {send : fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading} {top source destination : U32} {r : Answer} :
    tail4 mem host send none top source destination = ok r ↔ Route4 mem host send top source destination r := by
  unfold tail4
  constructor
  · intro run
    obtain ⟨first, destinationTop, run⟩ := Library.bind_ok_inv run
    split at run
    next refused => cases Library.ok_inj run; exact .badDestination destinationTop (by simpa using refused)
    next allowed =>
      obtain ⟨notZero, notLoopback⟩ : first ≠ 0#u32 ∧ first ≠ 127#u32 := by simpa using allowed
      obtain ⟨hop, address, found, made, header⟩ := (header4_out_effect mem).mp run
      exact .routed destinationTop notZero notLoopback found made header
  · intro route
    cases route with
    | badDestination destinationTop refused => rcases refused with rfl | rfl <;> simp [destinationTop]
    | routed destinationTop notZero notLoopback found made header =>
      exact Library.bind_eq_ok.mpr ⟨_, destinationTop, (ite_eq_right (by simp [notZero, notLoopback])).trans
        ((header4_out_effect mem).mpr ⟨_, _, found, made, header⟩)⟩

private theorem tail4_inside {host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {send : fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading} {most top source destination : U32} {r : Answer} :
    tail4 mem host send (some most) top source destination = ok r ↔ Inside4 send most destination r := by
  unfold tail4
  constructor
  · intro run
    obtain ⟨first, destinationTop, run⟩ := Library.bind_ok_inv run
    split at run
    next refused => cases Library.ok_inj run; exact .badDestination destinationTop (by simpa using refused)
    next allowed =>
      obtain ⟨notZero, notLoopback⟩ : first ≠ 0#u32 ∧ first ≠ 127#u32 := by simpa using allowed
      exact .routed destinationTop notZero notLoopback run
  · intro route
    cases route with
    | badDestination destinationTop refused => rcases refused with rfl | rfl <;> simp [destinationTop]
    | routed destinationTop notZero notLoopback header =>
      exact Library.bind_eq_ok.mpr ⟨_, destinationTop, (ite_eq_right (by simp [notZero, notLoopback])).trans header⟩

/-- Which IPv4 sources each caller allows, as one question that both ask. -/
private theorem sender4_eq {inside : Bool} {own holds ours : Result Bool} {routed anyIp : Result Answer} :
    (if inside then do
        let own ← own
        if own then routed else ok (fictionet_core.layer.Sending.Never fictionet_interface_datagrams.SendRefusal.Arguments)
      else do
        let holds ← holds
        if holds then routed
        else do
          let ours ← ours
          if ours then anyIp else ok (fictionet_core.layer.Sending.Never fictionet_interface_datagrams.SendRefusal.Arguments)) = (do
      let held ← if inside then own else holds
      if held then routed
      else do
        let ours ← if inside then ok false else ours
        if ours then anyIp else ok (fictionet_core.layer.Sending.Never fictionet_interface_datagrams.SendRefusal.Arguments)) := by
  cases inside
  · simp
  · simp; rfl

/-- The run of `decide_header` for one of its two callers, given what each part of it answers for that caller. -/
private theorem decide_header_effect {host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {send : fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading} {inside : Option U32} {most6 : U32} {r : Answer}
    {Route : U32 → U32 → U32 → Answer → Prop}
    {Hop6 : U128 → core.result.Result (Option fictionet_core.addresses.Address) Answer → Prop}
    (route : ∀ {top source destination r}, tail4 mem host send inside top source destination = ok r ↔
      Route top source destination r)
    (hop6 : ∀ {destination most found}, (match inside with
      | none => do
        let (_, most) := host.payload_max
        let hop ← Host.hop6_for mem host send destination
        ok (most, hop)
      | some most => do
        let checked ← Host.check_send6 mem host send destination false
        match checked with
        | .Ok _ => do
          let own ← Host.takes_local mem host send.source
          let hop ← if own then ok (core.result.Result.Ok (some send.destination))
            else ok (core.result.Result.Err (fictionet_core.layer.Sending.Never
                fictionet_interface_datagrams.SendRefusal.Arguments))
          ok (most, hop)
        | .Err _ => ok (most, checked)) = ok (most, found) ↔ most = most6 ∧ Hop6 destination found) :
    Host.decide_header mem host send inside = ok r ↔ HeaderForRun mem host send
      (fun source => if core.option.Option.is_some inside then Host.takes_local mem host send.source
        else Host.holds4 mem host (core.num.U32.from_be_bytes source))
      (fun source => if core.option.Option.is_some inside then ok false
        else v4.Host.any_ip_ours4 mem host (core.num.U32.from_be_bytes source))
      Route Hop6 most6 r := by
  have limits : (match send.hop_limit with
      | none => ok (host, none, host.config.hop_limit)
      | some h => ok (host, send.hop_limit, h)) = ok (host, send.hop_limit, ttl4 host send) := by
    unfold ttl4
    split <;> simp_all
  unfold Host.decide_header
  constructor
  · intro run
    split at run
    next d destination =>
      split at run
      next s source =>
        obtain ⟨_, again, run⟩ := Library.bind_ok_inv run
        cases Library.ok_inj (limits.symm.trans again)
        simp only [uncurry_apply_pair] at run
        split at run
        next zero => cases Library.ok_inj run; exact .zeroTtl destination source zero
        next ttl =>
          simp only [lift, bind_ok] at run
          obtain ⟨top, sourceTop, run⟩ := Library.bind_ok_inv run
          by_cases zero : top = 0#u32
          · obtain ⟨initial, initialization, run⟩ := Library.bind_ok_inv ((ite_eq_left zero).symm.trans run)
            cases initial with
            | false => cases Library.ok_inj run; exact .unspecifiedRefused destination source ttl sourceTop zero initialization
            | true => exact .unspecified destination source ttl sourceTop zero initialization (route.mp run)
          · obtain ⟨isHeld, holds, run⟩ := Library.bind_ok_inv (sender4_eq.symm.trans ((ite_eq_right zero).symm.trans run))
            cases isHeld with
            | true => exact .held destination source ttl sourceTop zero holds (route.mp run)
            | false =>
              obtain ⟨accepted, ours, run⟩ := Library.bind_ok_inv run
              cases accepted with
              | true => exact .anyIp destination source ttl sourceTop zero holds ours run
              | false => cases Library.ok_inj run; exact .unowned destination source ttl sourceTop zero holds ours
      next s source => cases Library.ok_inj run; exact .mixed destination source
    next d destination =>
      simp only [lift, bind_ok] at run
      obtain ⟨⟨most, found⟩, hop, run⟩ := Library.bind_ok_inv run
      obtain ⟨is, hop⟩ : most = most6 ∧ Hop6 _ found := hop6.mp hop
      subst is
      cases found with
      | Ok hop' => exact .v6 destination hop run
      | Err refusal => cases Library.ok_inj run; exact .v6Refused destination hop
  · intro run
    rcases send with ⟨⟩
    cases run with
    | mixed destination source => cases destination; cases source; rfl
    | v6 destination found header =>
      cases destination
      simp only [lift, bind_ok]
      exact Library.bind_eq_ok.mpr ⟨_, hop6.mpr ⟨rfl, found⟩, header⟩
    | v6Refused destination found =>
      cases destination
      simp only [lift, bind_ok]
      exact Library.bind_eq_ok.mpr ⟨_, hop6.mpr ⟨rfl, found⟩, rfl⟩
    | zeroTtl destination source ttl =>
      cases destination
      cases source
      exact Library.bind_eq_ok.mpr ⟨_, limits, ite_eq_left ttl⟩
    | unspecifiedRefused destination source ttl sourceTop zero initialization =>
      cases destination
      cases source
      simp only [lift, bind_ok]
      exact Library.bind_eq_ok.mpr ⟨_, limits, (ite_eq_right ttl).trans (Library.bind_eq_ok.mpr ⟨_, sourceTop,
        (ite_eq_left zero).trans (Library.bind_eq_ok.mpr ⟨_, initialization, rfl⟩)⟩)⟩
    | unspecified destination source ttl sourceTop zero initialization run =>
      cases destination
      cases source
      simp only [lift, bind_ok]
      exact Library.bind_eq_ok.mpr ⟨_, limits, (ite_eq_right ttl).trans (Library.bind_eq_ok.mpr ⟨_, sourceTop,
        (ite_eq_left zero).trans (Library.bind_eq_ok.mpr ⟨_, initialization, route.mpr run⟩)⟩)⟩
    | held destination source ttl sourceTop assigned holds run =>
      cases destination
      cases source
      simp only [lift, bind_ok]
      refine Library.bind_eq_ok.mpr ⟨_, limits, (ite_eq_right ttl).trans (Library.bind_eq_ok.mpr ⟨_, sourceTop,
        (ite_eq_right assigned).trans (sender4_eq.trans ?_)⟩)⟩
      exact Library.bind_eq_ok.mpr ⟨_, holds, route.mpr run⟩
    | anyIp destination source ttl sourceTop assigned holds ours run =>
      cases destination
      cases source
      simp only [lift, bind_ok]
      refine Library.bind_eq_ok.mpr ⟨_, limits, (ite_eq_right ttl).trans (Library.bind_eq_ok.mpr ⟨_, sourceTop,
        (ite_eq_right assigned).trans (sender4_eq.trans ?_)⟩)⟩
      exact Library.bind_eq_ok.mpr ⟨_, holds, Library.bind_eq_ok.mpr ⟨_, ours, run⟩⟩
    | unowned destination source ttl sourceTop assigned holds ours =>
      cases destination
      cases source
      simp only [lift, bind_ok]
      refine Library.bind_eq_ok.mpr ⟨_, limits, (ite_eq_right ttl).trans (Library.bind_eq_ok.mpr ⟨_, sourceTop,
        (ite_eq_right assigned).trans (sender4_eq.trans ?_)⟩)⟩
      exact Library.bind_eq_ok.mpr ⟨_, holds, Library.bind_eq_ok.mpr ⟨_, ours, rfl⟩⟩

theorem header_for_effect (host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (send : fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading) (r : Answer) :
    Host.header_for mem host send = ok r ↔ HeaderOutRun mem host send r :=
  decide_header_effect mem (tail4_outside mem) ⟨fun run => by
    obtain ⟨_, found, run⟩ := Library.bind_ok_inv run
    cases Library.ok_inj run
    exact ⟨rfl, found⟩, fun ⟨is, found⟩ => is ▸ Library.bind_eq_ok.mpr ⟨_, found, rfl⟩⟩

theorem header_local_effect (host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (send : fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading) (most : U32) (r : Answer) :
    Host.header_local mem host send most = ok r ↔ HeaderLocalRun mem host send most r := by
  refine decide_header_effect mem (tail4_inside mem) ⟨fun run => ?_, fun run => ?_⟩
  · obtain ⟨checked, check, run⟩ := Library.bind_ok_inv run
    cases checked with
    | Ok hop =>
      obtain ⟨own, is, run⟩ := Library.bind_ok_inv run
      obtain ⟨_, picked, run⟩ := Library.bind_ok_inv run
      cases Library.ok_inj run
      cases own with
      | true => cases Library.ok_inj picked; exact ⟨rfl, .passed check is⟩
      | false => cases Library.ok_inj picked; exact ⟨rfl, .foreign check is⟩
    | Err refusal => cases Library.ok_inj run; exact ⟨rfl, .refused check⟩
  · obtain ⟨rfl, run⟩ := run
    cases run with
    | refused check => exact Library.bind_eq_ok.mpr ⟨_, check, rfl⟩
    | foreign check own | passed check own => exact Library.bind_eq_ok.mpr ⟨_, check, by simp [own]⟩

end IpEffect
