import StackProofs.Top.Glue.PollConfiguredNativeAdmissionCore
import StackProofs.Top.Glue.PollUdpColdWildcardPublicPrefixSources
import StackProofs.Top.Glue.PollUdpColdWildcardManyIngressLowerFrame
import StackProofs.Top.Glue.PollUdpColdWildcardPublicIngressFrame
import StackProofs.Top.Glue.PollEntryLinkClockSpec

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open IpLayerTop FictionetSpec.Ip.Host Machines Machines.Calls UdpLayerTop
open StackDriven.Prepare (linkTakes)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {E : Type} {linkBase : StackDriven.LinkState} {mtu : U32}
variable {cfg : fictionet_layer_ip.Config} {e4 : List fictionet_layer_ip.Cidr4}
variable {g4 : List U32} {g6 : List U128} {six : Whole.Six} {ctor : Whole.State → Prop}
variable {pack : LinkBundlePack linkBase mtu E}

/-- The real Link state may be behind its proved time target. This witness
records that state and its existing staged relation, with the same reached
native IP and its actual clock admission. -/
structure ColdWildcardStagedLower (pack : LinkBundlePack linkBase mtu E)
    (laws : LinkStagedClockLaws R MB pack.Rel₁)
    (cfg : fictionet_layer_ip.Config) (e4 : List fictionet_layer_ip.Cidr4)
    (g4 : List U32) (g6 : List U128) (six : Whole.Six) (ctor : Whole.State → Prop)
    (stack : Stack R MB) (target : U64) (ll : List E) (lh : List PollLinkEv)
    (il : List IpNativeRoutedEv) (ih : List IpEv) : Prop where
  link : laws.Stage stack.link target ll lh
  targetTime : target.val ≤ (Machines.callNow stack.last_now).val
  ip : IpNativeUnifiedRel cfg e4 g4 g6 six ctor stack.ip il ih
  clock : stack.ip.host.now.val ≤ callTime stack.last_now

/-- A native delivery overwrites Link with the result of its actual arrival
before any subsequent callback. The staged arrival bridge thus preserves
the entire native delivery, including UDP and the cached deadline. -/
theorem deliver_frame_eq_of_link_arrive_eq {S : Type} {upper : Upper S}
    {stack : Stack R MB} {link : StackDriven.LinkState} {sockets : S} {frame : Slice U8}
    (actual : linkTakes.arrive stack.link stack.last_now {bytes := frame} =
      linkTakes.arrive link stack.last_now {bytes := frame}) :
    Stack.deliver_frame upper stack sockets frame =
      Stack.deliver_frame upper {stack with link} sockets frame := by
  unfold Stack.deliver_frame
  change (_ : Result (Stack R MB × S)) =
    (do
      let (a, reached) ← linkTakes.arrive link stack.last_now {bytes := frame}
      let (s, out) ← match a with
        | .Done => Stack.link_took upper {stack with link := reached} sockets
        | .Up packet => do
          let (refused, ip, sockets') ← deliver_ip_packet upper stack.ip sockets stack.last_now packet
          match refused with
          | none => ok ({stack with link := reached, ip}, sockets')
          | some why => Stack.ip_refused upper {stack with link := reached, ip} sockets' stack.last_now why
        | .Held => do
          let out ← upper.unblocked sockets
          ok ({stack with link := reached}, out)
        | .Refused _ => ok ({stack with link := reached}, sockets)
      let final ← Stack.sync_link_due s
      ok (final, out))
  rw [← actual]
  rfl

section Sockets

variable {TM UM TE UE B G C O U P Rows Addr : Type}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr

/-- A frame arriving on the actual clock-staged Link recovers the reached
lower Link/IP relation and the exact UDP model in one native writeback. -/
theorem indexed_staged_deliver_frame
    (laws : LinkStagedClockLaws R MB pack.Rel₁)
    (hands : HandsOff (fun link h => ∃ l, pack.Rel₁ link l h)
      (evidenceOk (some (linkSixNoticeMtuOk mtu))))
    (ipMtu : cfg.mtu.val = mtu.val)
    {Rel : Socks → List RetainedUdpEvent → List UdpPullHistoryItem → Prop}
    (actions : SocketUdpIngress tcp udp Rel)
    {before after : Socks} {start final : Stack R MB} {frame : Slice U8} {target : U64}
    {ll : List E} {lh : List PollLinkEv} {il : List IpNativeRoutedEv} {ih : List IpEv}
    {l : List RetainedUdpEvent} {h : List UdpPullHistoryItem}
    (live : ColdWildcardStagedLower pack laws cfg e4 g4 g6 six ctor start target ll lh il ih)
    (udpLive : Rel before l h)
    (run : Stack.deliver_frame (socketUpper tcp udp) start before frame = ok (final, after)) :
    ∃ le lhe ie ihe es hs, pack.Rel₁ final.link (ll ++ le) (lh ++ lhe) ∧
      IpNativeUnifiedRel cfg e4 g4 g6 six ctor final.ip (il ++ ie) (ih ++ ihe) ∧
      final.ip.host.now.val ≤ callTime final.last_now ∧ Rel after (l ++ es) (h ++ hs) := by
  have arrival := laws.arrive_bridge { bytes := frame } live.link live.targetTime
  rw [deliver_frame_eq_of_link_arrive_eq arrival] at run
  obtain ⟨le, lhe, ie, ihe, lower⟩ := coldWildcardMany_ingress_lower_of_run tcp udp
    (start := {start with link := laws.atTarget start.link target})
    pack hands (laws.at_target live.link) live.ip ipMtu live.clock run
  obtain ⟨es, hs, udp'⟩ := udp_ingress_deliver_configured_frame tcp udp actions
    (start := {start with link := laws.atTarget start.link target})
    pack hands (laws.at_target live.link) live.ip ipMtu live.clock udpLive run
  exact ⟨le, lhe, ie, ihe, es, hs, lower.link, lower.ip, lower.clock, udp'⟩

/-- The actual first clock advance and route application yield the staged
Link witness when the stack's native configuration updated it. -/
theorem coldWildcardStagedLower.first_poll
    (laws : LinkStagedClockLaws R MB pack.Rel₁)
    {before timed cfgState : iface.InterfaceOf R MB} {timestamp tick : time.Instant} {sockets : Socks}
    {target : U64} {ll : List E} {lh : List PollLinkEv} {il : List IpNativeRoutedEv} {ih : List IpEv}
    (initial : ColdWildcardStagedLower pack laws cfg e4 g4 g6 six ctor before.stack target ll lh il ih)
    (valid : StackUdpSourcesValid before.stack)
    (maxTime : before.stack.last_now ≤ facade.MAX_INSTANT_MS)
    (timeRead : fictionet_core.clock.micros_to_ms before.now.micros = ok before.stack.last_now)
    (advance : iface.InterfaceOf.advance_time before timestamp = ok (tick, timed))
    (routes : (if timed.changed then iface.InterfaceOf.routes_due timed else ok timed) = ok cfgState) :
    ∃ target' le ie, ColdWildcardStagedLower pack laws cfg e4 g4 g6 six ctor
        cfgState.stack target' (ll ++ le) lh (il ++ ie) ih ∧
      StackUdpSourcesValid cfgState.stack ∧ cfgState.stack.link.medium = before.stack.link.medium := by
  obtain ⟨_, timed', later, _, _, _, stack, mono, _, bound, _⟩ :=
    advance_time_related before timestamp sockets (joined := joinedView before sockets initControl) rfl
  have reachedTime : timed' = timed := (Library.ok_pair_inj (later.symm.trans advance)).2
  subst timed'
  have timedMax := (bound maxTime timeRead).2.1
  have oldCall := callNow_eq_of_le_max_instant_ms maxTime
  have recentCall := callNow_eq_of_le_max_instant_ms timedMax
  have oldClock : before.stack.ip.host.now.val ≤ before.stack.last_now.val :=
    initial.clock.trans (Nat.min_le_left _ _)
  have recentClock : timed.stack.ip.host.now.val ≤ callTime timed.stack.last_now := by
    rw [show timed.stack.ip = before.stack.ip by rw [stack]]
    change before.stack.ip.host.now.val ≤ min timed.stack.last_now.val (U64.max - 1)
    exact Nat.le_min.mpr ⟨oldClock.trans mono, Nat.le_sub_one_of_lt ((oldClock.trans mono).trans_lt recentCall.1)⟩
  have recentStage : laws.Stage timed.stack.link target ll lh := by rw [stack]; exact initial.link
  have recentTarget : target.val ≤ (Machines.callNow timed.stack.last_now).val := by
    have le := initial.targetTime
    rw [recentCall.2]
    rw [oldCall.2] at le
    exact le.trans mono
  obtain ⟨valid', ie, ip'⟩ := initial.ip.first_poll_sources valid advance routes
  have oldMedium : timed.stack.link.medium = before.stack.link.medium := by rw [stack]
  cases changed : timed.changed with
  | false =>
    simp only [changed, Bool.false_eq_true, ↓reduceIte, ok.injEq] at routes
    subst cfgState
    exact ⟨target, [], ie, ⟨by simpa using recentStage, recentTarget, ip', recentClock⟩, valid', oldMedium⟩
  | true =>
    simp only [changed, ↓reduceIte] at routes
    unfold iface.InterfaceOf.routes_due at routes
    obtain ⟨⟨applied, reached⟩, wrote, routes⟩ := Library.bind_ok_inv routes
    obtain rfl := Library.ok_inj routes
    cases applied with
    | false =>
      obtain rfl := ((stack_configure_return_fields wrote).1 rfl).symm
      exact ⟨target, [], ie, ⟨by simpa using recentStage, recentTarget, ip', recentClock⟩, valid', oldMedium⟩
    | true =>
      obtain ⟨_, lFields, iFields, _, clock⟩ := stack_configure_factor wrote
      have targetLe : target.val ≤ timed.stack.last_now.val := by rwa [recentCall.2] at recentTarget
      have linkLe := (laws.clock_le recentStage).trans targetLe
      obtain ⟨newTarget, le, timeOk, stage⟩ :=
        laws.configure_batch recentStage targetLe linkLe wrote
      refine ⟨newTarget, le, ie, ⟨stage, ?_, ip', ?_⟩, valid', lFields.1.trans oldMedium⟩
      · change newTarget.val ≤ (Machines.callNow reached.last_now).val
        rw [clock, recentCall.2]
        simpa only [clock] using timeOk
      · change reached.ip.host.now.val ≤ callTime reached.last_now
        rw [iFields.2.2.2.2.1, clock]
        exact recentClock

end Sockets

#print axioms deliver_frame_eq_of_link_arrive_eq
#print axioms indexed_staged_deliver_frame
#print axioms coldWildcardStagedLower.first_poll

end StackGlue.Poll
