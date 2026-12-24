import StackProofs.Top.Glue.PollNetTraceStepQuietLower
import StackProofs.Top.Glue.PollPublicPollJoinRoutesCall
import StackProofs.Top.Glue.PollNativeGivenSetters
import StackProofs.Top.Glue.PollConfigureLinkConfigRel
import StackProofs.Top.Glue.PollConfigureDisabledV6Link
import StackProofs.Top.Glue.PollEntryLinkClockSpec
import StackProofs.Top.Glue.PollEntryDisabledV6LinkClock
import StackProofs.Top.Glue.PollEntryBareIpConfigRel
import StackProofs.Top.Glue.PollConfiguredEvolvingLinkLaws
import LinkLayer.Top.EmptySpaced.Calls

/-! # Exact Link and IP events of `setIpAddrs`

A refused `setIpAddrs` emits no Link or IP log events at all. An accepted `setIpAddrs` emits no IP
setting event, no Link station event, and no Link neighbour event; its sole IP log event is the
single configuration commit `commitOf before.ifaceState.stack next.stack`. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open fictionet_layer_ip
open IpLayerTop LinkLayerForm

set_option autoImplicit false

namespace StackGlue.Poll

private theorem drop_append_quiet {l a b : List LinkConfigEv}
    (ha : ∀ e ∈ a, LinkEvQuiet e) (hb : ∀ e ∈ b, LinkEvQuiet e) :
    ∀ e ∈ (l ++ a ++ b).drop l.length, LinkEvQuiet e := by
  rw [List.append_assoc, List.drop_left]
  intro e he
  rcases List.mem_append.mp he with h | h
  · exact ha e h
  · exact hb e h

private theorem drop_prefix_quiet {l full extra : List LinkConfigEv}
    (h1 : ∀ e ∈ full.drop l.length, LinkEvQuiet e) (hlen : l.length ≤ full.length)
    (h2 : ∀ e ∈ extra, LinkEvQuiet e) :
    ∀ e ∈ (full ++ extra).drop l.length, LinkEvQuiet e := by
  rw [List.drop_append_of_le_length hlen]
  intro e he
  rcases List.mem_append.mp he with h | h
  · exact h1 e h
  · exact h2 e h

private theorem quiet_normal (es : List _root_.Link.Calls.Ev) :
    ∀ e ∈ es.map LinkConfigEv.normal, LinkEvQuiet e := by
  intro e he
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp he
  exact ⟨nofun, nofun, nofun⟩

private theorem quiet_singleton_address4 (rq : StackBoundary.Address4Request) :
    ∀ e ∈ ([.directAddress4 rq] : List LinkConfigEv), LinkEvQuiet e := by
  intro e he
  obtain rfl := List.mem_singleton.mp he
  exact ⟨nofun, nofun, nofun⟩

private theorem quiet_singleton_broadcasts (bs : List _root_.Link.Bytes) :
    ∀ e ∈ ([.directSetIpv4Broadcasts bs] : List LinkConfigEv), LinkEvQuiet e := by
  intro e he
  obtain rfl := List.mem_singleton.mp he
  exact ⟨nofun, nofun, nofun⟩

private theorem quiet_withdraw6 (t : Nat) (a : List UInt8) (own' : List _root_.Link.Nd.Host.OwnAddress)
    (reports : List StackBoundary.AddressReport) :
    ∀ e ∈ ([.directRequest6 t (.withdraw a) own' reports] : List LinkConfigEv), LinkEvQuiet e := by
  intro e he
  obtain rfl := List.mem_singleton.mp he
  exact ⟨nofun, nofun, nofun⟩

private theorem quiet_install6 (t : Nat) (a : List UInt8) (own' : List _root_.Link.Nd.Host.OwnAddress)
    (reports : List StackBoundary.AddressReport) :
    ∀ e ∈ ([.directRequest6 t (.install a false none none) own' reports] : List LinkConfigEv), LinkEvQuiet e := by
  intro e he
  obtain rfl := List.mem_singleton.mp he
  exact ⟨nofun, nofun, nofun⟩

private theorem link_configure_bare_quiet {R MB : Usize} {c₀ : _root_.Link.Calls.Config}
    {before out : Stack R MB} {addrs4 : Array Cidr4 8#usize} {len4 : Usize}
    {addrs6 : Array Cidr6 8#usize} {len6 : Usize} {routing : fictionet_layer_ip.given.Routing}
    {ll : List LinkConfigEv} {lh : List PollLinkEv}
    (rel : BareIpConfigRel c₀ before.link ll lh)
    (ran : Stack.configure before addrs4 len4 addrs6 len6 routing = ok (true, out)) :
    ∃ le, BareIpConfigRel c₀ out.link (ll ++ le) lh ∧ ∀ e ∈ le, LinkEvQuiet e := by
  obtain ⟨stages⟩ := Stack_configure_native_stages ran
  obtain ⟨gone, added, calls⟩ := stages.linkCalls
  let P (s : StackDriven.LinkState) (l : List LinkConfigEv) : Prop :=
    BareIpConfigRel c₀ s l lh ∧ s.now = before.link.now ∧ ll.length ≤ l.length ∧
      ∀ e ∈ l.drop ll.length, LinkEvQuiet e
  obtain ⟨one, ⟨rel1, clock1, len1, q1⟩, _⟩ := calls.replay_withdrawn (time := before.link.now) (Rel := P)
    (fun rq ⟨r, clk, hlen, hq⟩ => by
      obtain ⟨next, native, after, _⟩ := r.address4_step rq
      refine ⟨next, _, native, ⟨after, (link_address4_native_frame native).2.1.trans clk,
        hlen.trans (by simp), drop_prefix_quiet hq hlen (quiet_singleton_address4 _)⟩, rfl⟩)
    (fun bs ⟨r, clk, hlen, hq⟩ => by
      obtain ⟨next, native, after, _⟩ := r.set_ipv4_broadcasts_step bs
      refine ⟨next, _, native, ⟨after, (set_ipv4_broadcasts_keeps native).1.2.1.trans clk,
        hlen.trans (by simp), drop_prefix_quiet hq hlen (quiet_singleton_broadcasts _)⟩, rfl⟩)
    (fun addr ⟨r, clk, hlen, hq⟩ => by
      obtain ⟨next, own', reports, native, after, _⟩ := r.request6_step before.last_now (.Withdraw addr)
      refine ⟨next, _, native, ⟨after, (request6_keeps native).1.2.1.trans clk,
        hlen.trans (by simp), drop_prefix_quiet hq hlen (quiet_withdraw6 _ _ _ _)⟩, by rw [clk]; rfl⟩)
    ⟨rel, rfl, le_rfl, by simp⟩
  obtain ⟨two, ⟨rel2, _, _, q2⟩, _⟩ := calls.installs.replay (time := before.link.now) (Rel := P)
    (fun addr ⟨r, clk, hlen, hq⟩ => by
      obtain ⟨next, own', reports, native, after, _⟩ := r.request6_step before.last_now (.Install addr false none none)
      refine ⟨next, _, native, ⟨after, (request6_keeps native).1.2.1.trans clk,
        hlen.trans (by simp), drop_prefix_quiet hq hlen (quiet_install6 _ _ _ _)⟩, by rw [clk]; rfl⟩)
    ⟨rel1, clock1, len1, q1⟩
  refine ⟨one ++ two, ?_, ?_⟩
  · rw [stages.returned_layers.1]
    simpa [List.append_assoc] using rel2
  · simpa [List.append_assoc] using q2

private theorem link_configure_ethernet_quiet {R MB : Usize} {c₀ : _root_.Link.Calls.Config}
    {before out : Stack R MB} {addrs4 : Array Cidr4 8#usize} {len4 : Usize}
    {addrs6 : Array Cidr6 8#usize} {len6 : Usize} {routing : fictionet_layer_ip.given.Routing}
    {target : U64} {ll : List LinkConfigEv} {lh : List PollLinkEv}
    (rel : LinkClockRel c₀ before.link target ll lh) (spaced : LinkLayerArp.EmptySpaced before.link)
    (early : target.val ≤ before.last_now.val)
    (ran : Stack.configure before addrs4 len4 addrs6 len6 routing = ok (true, out)) :
    ∃ nextTarget le, nextTarget.val ≤ out.last_now.val ∧
      LinkClockRel c₀ out.link nextTarget (ll ++ le) lh ∧ ∀ e ∈ le, LinkEvQuiet e := by
  obtain ⟨stages⟩ := Stack_configure_native_stages ran
  obtain ⟨gone, added, calls⟩ := stages.linkCalls
  let P (t : U64) (s : StackDriven.LinkState) (l : List LinkConfigEv) : Prop :=
    LinkClockRel c₀ s t l lh ∧ LinkLayerArp.EmptySpaced s ∧ s.now = before.link.now ∧ ll.length ≤ l.length ∧
      ∀ e ∈ l.drop ll.length, LinkEvQuiet e
  obtain ⟨one, ⟨rel1, _, clock1, len1, q1⟩, _⟩ := calls.replay_withdrawn (time := target) (Rel := P target)
    (fun rq ⟨r, sp, clk, hlen, hq⟩ => by
      obtain ⟨next, native, hnow, after⟩ := r.address4_step rq
      refine ⟨next, _, native, ⟨after, sp.address4 native, hnow.trans clk,
        hlen.trans (by simp), drop_prefix_quiet hq hlen (quiet_singleton_address4 _)⟩, rfl⟩)
    (fun bs ⟨r, sp, clk, hlen, hq⟩ => by
      obtain ⟨next, native, hnow, after⟩ := r.set_ipv4_broadcasts_step (fun _ => sp) bs
      refine ⟨next, _, native, ⟨after, sp.set_ipv4_broadcasts native, hnow.trans clk,
        hlen.trans (by simp), drop_prefix_quiet hq hlen (quiet_singleton_broadcasts _)⟩, rfl⟩)
    (fun addr ⟨r, sp, clk, hlen, hq⟩ => by
      obtain ⟨next, own', reports, native, hnow, after⟩ := r.request6_withdraw_step (reqNow := before.last_now) addr
      refine ⟨next, _, native, ⟨after, sp.request native, hnow.trans clk,
        hlen.trans (by simp), drop_prefix_quiet hq hlen (quiet_withdraw6 _ _ _ _)⟩, rfl⟩)
    ⟨rel, spaced, rfl, le_rfl, by simp⟩
  let Q (s : StackDriven.LinkState) (l : List LinkConfigEv) : Prop :=
    ∃ t, t.val ≤ before.last_now.val ∧ LinkClockRel c₀ s t l lh ∧ s.now = before.link.now ∧
      ll.length ≤ l.length ∧ ∀ e ∈ l.drop ll.length, LinkEvQuiet e
  obtain ⟨two, ⟨t2, ht2, rel2, _, _, q2⟩, _⟩ := calls.installs.replay (time := before.last_now) (Rel := Q)
    (fun addr ⟨t, ht, r, clk, hlen, hq⟩ => by
      obtain ⟨next, own', reports, es_tick, native, hnow, _, after⟩ := r.request6_step ht (.Install addr false none none)
      have qextra : ∀ e ∈ es_tick.map LinkConfigEv.normal ++ [.directRequest6 before.last_now.val
          (LinkLayerState.readAddressRequest (.Install addr false none none)) own' reports], LinkEvQuiet e := by
        intro e he
        rcases List.mem_append.mp he with h | h
        · exact quiet_normal es_tick e h
        · exact quiet_install6 _ _ own' reports e h
      refine ⟨next, es_tick.map LinkConfigEv.normal ++ [.directRequest6 before.last_now.val _ own' reports],
        native, ⟨before.last_now, le_rfl, by simpa [List.append_assoc] using after, hnow.trans clk,
          hlen.trans (by simp), drop_prefix_quiet hq hlen qextra⟩,
        by rw [linkRequests6_append, linkRequests6_normal, List.nil_append]; rfl⟩)
    ⟨target, early, rel1, clock1, len1, q1⟩
  refine ⟨t2, one ++ two, ?_, ?_, ?_⟩
  · rw [(stack_configure_factor ran).2.2.2.2]; exact ht2
  · rw [stages.returned_layers.1]
    simpa [List.append_assoc] using rel2
  · simpa [List.append_assoc] using q2

private theorem link_configure_disabledV6_quiet {R MB : Usize} {c₀ : _root_.Link.Calls.Config}
    {before out : Stack R MB} {addrs4 : Array Cidr4 8#usize} {len4 : Usize}
    {addrs6 : Array Cidr6 8#usize} {len6 : Usize} {routing : fictionet_layer_ip.given.Routing}
    {target : U64} {ll : List LinkConfigEv} {lh : List PollLinkEv}
    (rel : DisabledV6EthClockRel c₀ before.link target ll lh) (spaced : LinkLayerArp.EmptySpaced before.link)
    (early : target.val ≤ before.last_now.val)
    (ran : Stack.configure before addrs4 len4 addrs6 len6 routing = ok (true, out)) :
    ∃ nextTarget le, nextTarget.val ≤ out.last_now.val ∧
      DisabledV6EthClockRel c₀ out.link nextTarget (ll ++ le) lh ∧ ∀ e ∈ le, LinkEvQuiet e := by
  obtain ⟨stages⟩ := Stack_configure_native_stages ran
  obtain ⟨gone, added, calls⟩ := stages.linkCalls
  let P (s : StackDriven.LinkState) (l : List LinkConfigEv) : Prop :=
    DisabledV6EthClockRel c₀ s target l lh ∧ LinkLayerArp.EmptySpaced s ∧ s.now = before.link.now ∧
      ll.length ≤ l.length ∧ ∀ e ∈ l.drop ll.length, LinkEvQuiet e
  obtain ⟨one, ⟨rel1, sp1, clock1, len1, q1⟩, _⟩ := calls.replay_withdrawn (time := target) (Rel := P)
    (fun rq ⟨r, sp, clk, hlen, hq⟩ => by
      obtain ⟨next, native, after, hnow⟩ := r.address4_step rq
      refine ⟨next, _, native, ⟨after, sp.address4 native, hnow.trans clk,
        hlen.trans (by simp), drop_prefix_quiet hq hlen (quiet_singleton_address4 _)⟩, rfl⟩)
    (fun bs ⟨r, sp, clk, hlen, hq⟩ => by
      obtain ⟨next, native, after, hnow⟩ := r.set_ipv4_broadcasts_step (fun _ => sp) bs
      refine ⟨next, _, native, ⟨after, sp.set_ipv4_broadcasts native, hnow.trans clk,
        hlen.trans (by simp), drop_prefix_quiet hq hlen (quiet_singleton_broadcasts _)⟩, rfl⟩)
    (fun addr ⟨r, sp, clk, hlen, hq⟩ =>
      ⟨_, _, r.request6_run before.last_now (.Withdraw addr),
        ⟨r.request6_step before.last_now (.Withdraw addr),
          sp.request (r.request6_run before.last_now (.Withdraw addr)), clk,
          hlen.trans (by simp), drop_prefix_quiet hq hlen (quiet_withdraw6 _ _ _ _)⟩, rfl⟩)
    ⟨rel, spaced, rfl, le_rfl, by simp⟩
  obtain ⟨two, ⟨rel2, _, _, _, q2⟩, _⟩ := calls.installs.replay (time := target) (Rel := P)
    (fun addr ⟨r, sp, clk, hlen, hq⟩ =>
      ⟨_, _, r.request6_run before.last_now (.Install addr false none none),
        ⟨r.request6_step before.last_now (.Install addr false none none),
          sp.request (r.request6_run before.last_now (.Install addr false none none)), clk,
          hlen.trans (by simp), drop_prefix_quiet hq hlen (quiet_install6 _ _ _ _)⟩, rfl⟩)
    ⟨rel1, sp1, clock1, len1, q1⟩
  refine ⟨target, one ++ two, ?_, ?_, ?_⟩
  · rw [(stack_configure_factor ran).2.2.2.2]; exact early
  · rw [stages.returned_layers.1]
    simpa [List.append_assoc] using rel2
  · simpa [List.append_assoc] using q2

private theorem link_configure_staged_quiet {p : PublicProfile} {base : PublicBase p}
    {before out : Stack p.R p.MB} {addrs4 : Array Cidr4 8#usize} {len4 : Usize}
    {addrs6 : Array Cidr6 8#usize} {len6 : Usize} {routing : fictionet_layer_ip.given.Routing}
    {target : U64} {ll : List LinkConfigEv} {lh : List PollLinkEv}
    (stage : base.linkClock.Stage before.link target ll lh) (early : target.val ≤ before.last_now.val)
    (ran : Stack.configure before addrs4 len4 addrs6 len6 routing = ok (true, out)) :
    ∃ nextTarget le, nextTarget.val ≤ out.last_now.val ∧
      base.linkClock.Stage out.link nextTarget (ll ++ le) lh ∧ ∀ e ∈ le, LinkEvQuiet e := by
  have castStage : base.linkClock.Stage =
      (configuredLinkStagedClockLaws p.R p.MB base.linkCfg base.mtu base.medium).Stage :=
    LinkStagedClockLaws.cast_stage (configuredLinkStagedClockLaws p.R p.MB base.linkCfg base.mtu base.medium)
      base.linkRel.symm
  rw [castStage] at stage ⊢
  cases medium : base.medium with
  | Ip =>
    rw [medium] at stage
    change (BareIpConfigRel base.linkCfg before.link ll lh ∧ before.link.now = target) ∧
      before.link.receive_limit = core.num.Usize.MAX at stage
    obtain ⟨le, after, quiet⟩ := link_configure_bare_quiet stage.1.1 ran
    refine ⟨out.link.now, le, ?_, ⟨⟨after, rfl⟩, (stack_configure_unbounded ran).2.trans stage.2⟩, quiet⟩
    rw [(stack_configure_factor ran).2.1.2.1, (stack_configure_factor ran).2.2.2.2, stage.1.2]
    exact early
  | Ethernet =>
    rw [medium] at stage
    by_cases ipv6 : 1280 ≤ base.mtu.val
    · rw [configuredLinkStage_ethernet ipv6] at stage ⊢
      obtain ⟨nextTarget, le, htime, after, quiet⟩ := link_configure_ethernet_quiet stage.1.1 stage.1.2 early ran
      exact ⟨nextTarget, le, htime, ⟨⟨after, stack_configure_emptySpaced ran stage.1.2⟩,
        (stack_configure_unbounded ran).2.trans stage.2⟩, quiet⟩
    · rw [configuredLinkStage_disabledV6 ipv6] at stage ⊢
      obtain ⟨nextTarget, le, htime, after, quiet⟩ := link_configure_disabledV6_quiet stage.1.1 stage.1.2 early ran
      exact ⟨nextTarget, le, htime, ⟨⟨after, stack_configure_emptySpaced ran stage.1.2⟩,
        (stack_configure_unbounded ran).2.trans stage.2⟩, quiet⟩

/-- An accepted `Stack.configure` produces the exact singleton IP commit event and Link events
that contain no station or neighbour event and ask for no anycast address. -/
theorem PublicLowerReached.configured_exact {p : PublicProfile} {before next : p.Iface} {m : PublicModel p}
    (at_ : PublicLowerReached p before m) {requested : iface.Addressing} {deferred accepted : Bool}
    (ran : NativeInterfaceConfigureRun before next requested deferred accepted) :
    ∃ target link ip owed,
      IpCallsRan [⟨.configure requested.v4 requested.n4 requested.v6 requested.n6 requested.routing accepted,
          before.stack.last_now, before.stack.ip, next.stack.ip⟩] m.owed.ip owed.ip ∧
      PublicLowerReached p next (m.configured (if accepted then requested else m.applied) target link ip owed) ∧
      (∀ e ∈ link, LinkEvQuiet e) ∧
      (accepted = false → link = [] ∧ ip = []) ∧
      (accepted = true → ip = [.evolved (.commit (commitOf before.stack next.stack))]) := by
  have fields := ran.reached_fields at_.ready ⟨at_.maxTime, at_.timeRead, at_.ready.linkDue⟩ at_.installed
  have sources : StackUdpSourcesValid next.stack :=
    (IpNativeUnifiedRel.stack_configure_sources (before := before.stack) at_.lower.ip at_.sourcesValid ran.native).1
  have build : ∀ target link ip,
      ColdWildcardLowerAt m.base.link m.base.linkClock m.base.ipCfg [] [] [] publicInitialSix m.base.ipStart
        (unlimitedStack next.stack) target (m.linkLog ++ link) m.linkEvents (m.ipLog ++ ip) m.ipEvents →
      PublicLowerReached p next (m.configured (if accepted then requested else m.applied) target link ip ⟨next.stack.ip⟩) :=
    fun target link ip lower => {
      lower, marked := stack_configure_preserves_config_gen_marked at_.marked ran.native, ready := fields.ready
      sources := sources
      anyIpCopied := stack_configure_any_ip at_.anyIpCopied ran.native
      medium := fields.lower.1.trans at_.medium
      deviceMtu := fields.deviceMtu.trans at_.deviceMtu
      maxTime := by rw [fields.clock]; exact at_.maxTime
      timeRead := by rw [fields.ifaceTime, fields.clock]; exact at_.timeRead
      installed := fields.installed
      owed := ⟨rfl⟩ }
  cases accepted with
  | false =>
    have ⟨same, _⟩ := stack_configure_native_refused ran.native
    refine ⟨m.linkTarget, [], [], ⟨next.stack.ip⟩,
      by rw [at_.owed.layer]; exact .one (.configure ran.native),
      build m.linkTarget [] [] (by rw [same]; simpa using at_.lower),
      (fun _ h => nomatch h), (fun _ => ⟨rfl, rfl⟩), (fun h => nomatch h)⟩
  | true =>
    have unbounded := (stack_configure_unbounded ran.native).1
    have ready : LowerStackReady (unlimitedStack before.stack) :=
      ⟨at_.ready.linkDue, at_.ready.linkClock, at_.ready.ipClock⟩
    obtain ⟨target0, staged⟩ := at_.lower.staged ready at_.maxTime
    obtain ⟨_, _, ipKept, _, clock⟩ := stack_configure_factor unbounded
    have call := (callNow_eq_of_le_max_instant_ms at_.maxTime).2
    have targetLe : target0.val ≤ before.stack.last_now.val := by
      have le := staged.targetTime
      rwa [call] at le
    obtain ⟨nextTarget, le, time, stage, linkQuiet⟩ := link_configure_staged_quiet staged.link targetLe unbounded
    obtain ⟨_, _, _, _, _, _, atSt⟩ := staged.ip
    have ip := (atSt.commit_step unbounded).1
    have commitEq : commitOf (unlimitedStack before.stack) (unboundedStack next.stack) =
        commitOf before.stack next.stack := rfl
    rw [commitEq] at ip
    have lower : ColdWildcardLowerAt m.base.link m.base.linkClock m.base.ipCfg [] [] [] publicInitialSix m.base.ipStart
        (unlimitedStack next.stack) nextTarget (m.linkLog ++ le) m.linkEvents
        (m.ipLog ++ [.evolved (.commit (commitOf before.stack next.stack))]) m.ipEvents := by
      refine .inl ⟨stage, ?_, ⟨_, _, _, _, _, _, ip⟩, ?_⟩
      · change nextTarget.val ≤ (Machines.callNow (unboundedStack next.stack).last_now).val
        rw [clock]
        change nextTarget.val ≤ (Machines.callNow before.stack.last_now).val
        rw [call]
        exact clock ▸ time
      · change (unboundedStack next.stack).ip.host.now.val ≤ Machines.callTime (unboundedStack next.stack).last_now
        rw [ipKept.2.2.2.2.1, clock]; exact staged.clock
    exact ⟨nextTarget, le, [.evolved (.commit (commitOf before.stack next.stack))], ⟨next.stack.ip⟩,
      by rw [at_.owed.layer]; exact .one (.configure ran.native),
      build nextTarget le [.evolved (.commit (commitOf before.stack next.stack))] lower,
      linkQuiet, (fun h => nomatch h), (fun _ => rfl)⟩

/-- `setIpAddrs` emits no IP setting event, no Link station event, and no Link neighbour event.
When refused, it emits no Link or IP events at all; when accepted, its sole IP log event is the
single commit `commitOf before.ifaceState.stack next.stack`. -/
theorem PublicCall.setIpAddrs_shows {p : PublicProfile} {before : p.State} {model : PublicModel p}
    (reached : PublicReached p before model)
    {cidrs : Slice fictionet_layer_ip.given.GivenCidr} {answer : Bool} {next : p.Iface}
    (ran : iface.InterfaceOf.set_ip_addrs before.ifaceState cidrs = ok (answer, next)) :
    ∃ after seen,
      (PublicCall.setIpAddrs (p := p) (before := before) cidrs answer next ran :
        PublicCall p before (before.withIface next)).Valid p model after seen ∧
      PublicReached p (before.withIface next) after ∧
      (∀ e ∈ PublicObservation.ipSteps seen, ∀ ev, e ≠ .evolved (.setting ev)) ∧
      (∀ e ∈ PublicObservation.linkSteps seen, LinkEvQuiet e) ∧
      (answer = false → PublicObservation.linkSteps seen = [] ∧ PublicObservation.ipSteps seen = []) ∧
      (answer = true →
        PublicObservation.ipSteps seen = [.evolved (.commit (commitOf before.ifaceState.stack next.stack))]) := by
  rcases set_ip_addrs_made ran with
    ⟨refused, rfl, rfl⟩ | ⟨addrs, v4, n4, v6, n6, routing, mid, listed, split, fits, routed, configured, rfl⟩
  · refine ⟨model, [], .quiet _ rfl (.inl ⟨refused, rfl⟩), reached,
      (fun _ h => nomatch h), (fun _ h => nomatch h), (fun _ => ⟨rfl, rfl⟩), (fun h => nomatch h)⟩
  · have native := native_interface_configure_of_run configured
    obtain ⟨target, link, ip, owed, calls, lower, linkQuiet, whenFalse, whenTrue⟩ :=
      reached.lower.configured_exact native
    obtain ⟨device, read, over, frames⟩ := configurationSeen_quiet (p := p) link ip
    obtain ⟨linkRead, ipRead, _⟩ := configurationSeen_reads (p := p) link ip
    have follows := model.configured_follows
      (if answer then { v4, n4, v6, n6, routing } else model.applied) target link ip (owed := owed)
    have joined := lower.joined reached.crossed.lower.linked
    have midReached : PublicReached p (before.withIface mid)
        (model.configured (if answer then { v4, n4, v6, n6, routing } else model.applied) target link ip owed) :=
      reached.of_link_log_append rfl rfl rfl lower reached.tcp
        ⟨reached.udp.carrier, reached.udp.aligned, reached.udp.ledger, reached.udp.rooms⟩
        { lower := joined, ip := joined.upper, tcp := reached.crossed.tcp, udp := reached.crossed.udp
          upper := reached.crossed.upper }
        reached.synced
    have valid : (PublicCall.setIpAddrs (p := p) (before := before) cidrs answer
        (if answer then { mid with cx := { mid.cx with given_addrs := addrs } } else mid) ran).Valid
        p model (model.configured (if answer then { v4, n4, v6, n6, routing } else model.applied) target link ip owed)
        (configurationSeen link ip) := {
      follows := follows, device := by rw [device]; rfl, frames := frames
      ipSteps := ⟨[⟨⟨.own, [_]⟩, model, model⟩],
        .inr ⟨addrs, v4, n4, v6, n6, routing, listed, split, fits, routed, by cases answer <;> rfl⟩,
        .own follows calls rfl rfl rfl List.prefix_rfl⟩
      bypass := fun _ here => by simp [configurationSeen] at here
      read := fun _ here => by rw [read] at here; cases here
      overLimit := fun _ here => by rw [over] at here; cases here }
    have afterReached : PublicReached p
        (before.withIface (if answer then { mid with cx := { mid.cx with given_addrs := addrs } } else mid))
        (model.configured (if answer then { v4, n4, v6, n6, routing } else model.applied) target link ip owed) := by
      cases answer with
      | false => exact midReached
      | true => exact midReached.sameStack rfl rfl rfl
    refine ⟨_, configurationSeen link ip, valid, afterReached, ?_, ?_, ?_, ?_⟩
    · rw [ipRead]
      cases answer with
      | false =>
        rw [(whenFalse rfl).2]
        intro _ h; cases h
      | true =>
        rw [whenTrue rfl]
        intro e he ev h
        obtain rfl := List.mem_singleton.mp he
        cases h
    · rw [linkRead]; exact linkQuiet
    · intro h; rw [linkRead, ipRead]; exact whenFalse h
    · intro h
      rw [ipRead, whenTrue h]
      subst h
      rfl

#print axioms PublicCall.setIpAddrs_shows

end StackGlue.Poll
