import Library
import StackProofs.Acceptance.OnMemory
import StackProofs.Effect.Stack.KeptAddrs4
import StackProofs.Top.Glue.PollNetTraceReceiveLimitConfigureLoops

/-! # `Stack.configure` under any receive limit

The comparison stack is the actual one with its Link's receive limit at the maximum.
Configured alike, it answers alike and returns the comparison of the returned stack,
so every other field is the actual one. The actual Link keeps its limit. -/

open Aeneas Aeneas.Std Result
open _root_.Ip.Calls (IpMemory)
open fictionet_core fictionet_stack fictionet_layer_ip fictionet_layer_link

open LinkAddress4 (held4)

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

variable {im : IpMemory}

/-- The stack with no receive limit. The Link relation is of the link as it reads a frame
within the limit; a longer one never reaches its decoder. -/
abbrev unlimitedStack (s : stackOn! lm im) : stackOn! lm im :=
  { s with link := LinkLayerTop.limited core.num.Usize.MAX s.link }

def unboundedStack (stack : stackOn! lm im) : stackOn! lm im :=
  { stack with link := LinkLayerTop.limited core.num.Usize.MAX stack.link }

/-- The stack's copy of the IP addresses and sizes reads no receive limit. -/
private theorem copied_unbounded (stack : stackOn! lm im) :
    Stack.copied lm.mem im.mem (unboundedStack stack) = (Stack.copied lm.mem im.mem stack >>= fun out => ok (unboundedStack out)) := by
  unfold Stack.copied
  simp only [Std.bind_assoc, bind_tc_eq]
  refine Library.bind_congr_of_ok fun _ _ => Library.bind_congr_of_ok fun ⟨v4, v6⟩ _ => ?_
  iterate 3 refine Library.bind_congr_of_ok fun _ _ => ?_
  simp only [Std.bind_ok, unboundedStack, LinkLayerTop.ipv6_disabled_any_limit]

private theorem sync_link_due_unbounded (stack : stackOn! lm im) :
    Stack.sync_link_due lm.mem im.mem (unboundedStack stack) = (Stack.sync_link_due lm.mem im.mem stack >>= fun out => ok (unboundedStack out)) := by
  unfold Stack.sync_link_due
  simp only [unboundedStack, LinkLayerTop.limited_due, LinkLayerTop.limited_arp_due]
  split <;> rw [bind_tc_eq, Std.bind_ok]

/-- The IPv4 addresses that stay in front of Link, as many as Link holds or fewer. -/
theorem NativeStackConfigureStages.keeps {before after : stackOn! lm im} {v4 : Array Cidr4 8#usize} {n4 : Usize}
    {v6 : Array Cidr6 8#usize} {n6 : Usize} {routing : fictionet_layer_ip.given.Routing}
    (stages : NativeStackConfigureStages before v4 n4 v6 n6 routing after)
    (rows : before.link.addresses_len.val ≤ 4) :
    stages.linkKept4.addresses_len.val ≤ 4 ∧
      StackEffect.KeptAddrs4 stages.linkKept4 v4 stages.len4 stages.kept := by
  obtain ⟨_, clear, cleared⟩ := stages.withdraw4
  have few : stages.linkKept4.addresses_len.val ≤ 4 := cleared ▸ (configure_loop0_calls clear).few rows
  obtain ⟨_, keeps⟩ := StackEffect.kept_addrs4_spec few v4 (len := stages.len4) (by
    have := StackEffect.address_count_val stages.length4; omega)
  cases Library.ok_inj (stages.keeps4.symm.trans keeps.run)
  exact ⟨few, keeps⟩

/-- The Link calls of an accepted configuration, in order: IPv4 addresses are withdrawn and installed, the broadcasts
are set where Link does not hold them, the IPv6 addresses left out are withdrawn, and the new ones are installed. -/
def NativeStackConfigureStages.linkCallList {before after : stackOn! lm im} {v4 : Array Cidr4 8#usize} {n4 : Usize}
    {v6 : Array Cidr6 8#usize} {n6 : Usize} {routing : fictionet_layer_ip.given.Routing}
    (stages : NativeStackConfigureStages before v4 n4 v6 n6 routing after) (gone4 added4 : List U32)
    (gone added : List U128) : List ConfigureLinkCall :=
  (gone4.map fun address => .address4 (.Withdraw address)) ++
  (added4.map fun address => .address4 (.Install address)) ++
  (if stages.sameBroadcasts then [] else [.broadcasts stages.broadcastSlice]) ++
  (gone.map fun address => .request (.Withdraw address)) ++
  (added.map fun address => .request (.Install address false none none))

/-- Which IPv4 addresses an accepted configuration withdraws, `gone4`, and installs, `added4`: the ones left out, and,
once and in the order asked, each one asked for that is not in front of Link in its order. -/
structure NativeStackConfigureStages.Calls4 {before after : stackOn! lm im} {v4 : Array Cidr4 8#usize} {n4 : Usize}
    {v6 : Array Cidr6 8#usize} {n6 : Usize} {routing : fictionet_layer_ip.given.Routing}
    (stages : NativeStackConfigureStages before v4 n4 v6 n6 routing after) (gone4 added4 : List U32) : Prop where
  out : ∀ address ∈ gone4, address ∉ asked4 v4 stages.len4 0#usize
  none_out : (∀ address ∈ held4 before.link, address ∈ asked4 v4 stages.len4 0#usize) → gone4 = []
  added : before.link.addresses_len.val ≤ 4 → added4 = (installs4 v4 stages.len4 0#usize).filter fun address =>
    address ∉ (held4 stages.linkKept4).take stages.kept.val

/-- `calls` are the Link calls an accepted configuration made. -/
def ConfigureLinkCallsOf (before after : stackOn! lm im) (v4 : Array Cidr4 8#usize) (n4 : Usize)
    (v6 : Array Cidr6 8#usize) (n6 : Usize) (routing : fictionet_layer_ip.given.Routing)
    (calls : List ConfigureLinkCall) : Prop :=
  ∃ (stages : NativeStackConfigureStages (clocked before) v4 n4 v6 n6 routing after) (gone4 added4 : List U32)
    (gone added : List U128), stages.Calls4 gone4 added4 ∧ stages.LinkCalls gone added ∧
      calls = stages.linkCallList gone4 added4 gone added

/-- An accepted configuration asks Link for no anycast address. -/
theorem ConfigureLinkCallsOf.no_anycast {before after : stackOn! lm im} {v4 : Array Cidr4 8#usize} {n4 : Usize}
    {v6 : Array Cidr6 8#usize} {n6 : Usize} {routing : fictionet_layer_ip.given.Routing} {calls : List ConfigureLinkCall}
    (made : ConfigureLinkCallsOf before after v4 n4 v6 n6 routing calls) {address : U128} {anycast : Bool}
    {preferred valid : Option U32} (asks : .request (.Install address anycast preferred valid) ∈ calls) :
    anycast = false := by
  obtain ⟨stages, _, _, _, _, -, -, rfl⟩ := made
  unfold NativeStackConfigureStages.linkCallList at asks
  grind

/-- Every Link call of an accepted configuration, from the Link before it to the returned one. -/
theorem NativeStackConfigureStages.linkCourse {before after : stackOn! lm im} {v4 : Array Cidr4 8#usize} {n4 : Usize}
    {v6 : Array Cidr6 8#usize} {n6 : Usize} {routing : fictionet_layer_ip.given.Routing}
    (stages : NativeStackConfigureStages before v4 n4 v6 n6 routing after) {gone added : List U128}
    (calls : stages.LinkCalls gone added) :
    ∃ steps, ∃ gone4 added4 : List U32, ConfigureLinkCourse before.last_now before.link steps after.link ∧
      steps.map Prod.fst = stages.linkCallList gone4 added4 gone added ∧ stages.Calls4 gone4 added4 := by
  obtain ⟨_, clear, cleared⟩ := stages.withdraw4
  obtain ⟨steps0, gone4, course0, names0, out4, none4⟩ := configure_loop0_course before.last_now clear
  obtain ⟨steps1, added4, course1, names1, asked4⟩ := configure_loop1_course before.last_now stages.address4
  obtain ⟨steps2, course2, names2⟩ := calls.withdrawals.course
  obtain ⟨steps3, course3, names3⟩ := calls.installs.course
  obtain ⟨stepsB, bc, namesB⟩ : ∃ steps, ConfigureLinkCourse before.last_now stages.linkV4 steps stages.withBroadcasts ∧
      steps.map Prod.fst = if stages.sameBroadcasts then [] else [.broadcasts stages.broadcastSlice] := by
    have set := stages.setBroadcasts
    split at set
    · next same => exact ⟨[], Library.ok_inj set ▸ .done _, by rw [ite_eq_left same]; rfl⟩
    · next same =>
      exact ⟨_, .call (call := .broadcasts stages.broadcastSlice) set (.done _), by rw [ite_eq_right same]; rfl⟩
  refine ⟨steps0 ++ steps1 ++ stepsB ++ steps2 ++ steps3, gone4, added4, ?_,
    by simp only [NativeStackConfigureStages.linkCallList, List.map_append, names0, names1, namesB, names2, names3],
    out4, none4, fun rows => asked4 (stages.keeps rows).1 (stages.keeps rows).2.le⟩
  rw [cleared] at course1
  rw [stages.returned_layers.1]
  exact (((course0.append course1).append bc).append course2).append course3

/-- An accepted configuration on the actual stack and on the comparison one: one list
of calls, with the comparison of the actual Link at each return. -/
theorem stack_configure_unbounded_course {before after : stackOn! lm im} {v4 : Array Cidr4 8#usize} {n4 : Usize}
    {v6 : Array Cidr6 8#usize} {n6 : Usize} {routing : fictionet_layer_ip.given.Routing}
    (run : Stack.configure lm.mem im.mem before v4 n4 v6 n6 routing = ok (true, after)) :
    ∃ steps, ConfigureLinkCourse before.last_now before.link steps after.link ∧
      ConfigureLinkCourse before.last_now (LinkLayerTop.limited core.num.Usize.MAX before.link)
        (steps.map fun step => (step.1, LinkLayerTop.limited core.num.Usize.MAX step.2))
        (LinkLayerTop.limited core.num.Usize.MAX after.link) ∧
      ∀ step ∈ steps, step.2.receive_limit = before.link.receive_limit := by
  obtain ⟨stages⟩ := Stack_configure_native_stages run
  obtain ⟨gone, added, calls⟩ := stages.linkCalls
  obtain ⟨steps, _, _, course, _⟩ := stages.linkCourse calls
  obtain ⟨same, each, _⟩ := course.unbounded
  exact ⟨steps, course, same, each⟩

/-- Accepted or refused. -/
theorem stack_configure_unbounded {before after : stackOn! lm im} {v4 : Array Cidr4 8#usize} {n4 : Usize}
    {v6 : Array Cidr6 8#usize} {n6 : Usize} {routing : fictionet_layer_ip.given.Routing} {accepted : Bool}
    (run : Stack.configure lm.mem im.mem before v4 n4 v6 n6 routing = ok (accepted, after)) :
    Stack.configure lm.mem im.mem (unboundedStack before) v4 n4 v6 n6 routing = ok (accepted, unboundedStack after) ∧
      after.link.receive_limit = before.link.receive_limit := by
  have native := run
  unfold Stack.configure at run ⊢
  obtain ⟨len4, length4, run⟩ := Library.bind_ok_inv run
  obtain ⟨len6, length6, run⟩ := Library.bind_ok_inv run
  obtain ⟨valid4, prefix4, run⟩ := Library.bind_ok_inv run
  obtain ⟨valid6, prefix6, run⟩ := Library.bind_ok_inv run
  obtain ⟨valid, checked, run⟩ := Library.bind_ok_inv run
  rw [length4, Std.bind_ok, length6, Std.bind_ok, prefix4, Std.bind_ok, prefix6, Std.bind_ok, checked, Std.bind_ok]
  cases valid with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at run ⊢
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
    exact ⟨rfl, rfl⟩
  | true =>
    simp only [↓reduceIte] at run ⊢
    obtain ⟨_, moved, run⟩ := Library.bind_ok_inv run
    obtain ⟨⟨redirect, hostTaken⟩, takeRedirect, run⟩ := Library.bind_ok_inv run
    obtain ⟨cleared, withdraw4, run⟩ := Library.bind_ok_inv run
    obtain ⟨kept, keeps4, run⟩ := Library.bind_ok_inv run
    obtain ⟨⟨hostV4, linkV4, broadcasts, count⟩, address4, run⟩ := Library.bind_ok_inv run
    obtain ⟨broadcastSlice, broadcastPrefix, run⟩ := Library.bind_ok_inv run
    obtain ⟨sameBroadcasts, asksBroadcasts, run⟩ := Library.bind_ok_inv run
    obtain ⟨withBroadcasts, setBroadcasts, run⟩ := Library.bind_ok_inv run
    obtain ⟨withdrawn, withdraw6, run⟩ := Library.bind_ok_inv run
    obtain ⟨linkInstalled, install6, run⟩ := Library.bind_ok_inv run
    obtain ⟨routed, routes, run⟩ := Library.bind_ok_inv run
    obtain ⟨configured, configureIp, run⟩ := Library.bind_ok_inv run
    obtain ⟨gatewaySet, setGateway, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, prefix6', run⟩ := Library.bind_ok_inv run
    obtain rfl := Library.ok_inj (prefix6.symm.trans prefix6')
    obtain ⟨configuredV6, configure6, run⟩ := Library.bind_ok_inv run
    obtain ⟨copied, copy, run⟩ := Library.bind_ok_inv run
    obtain ⟨due, deadline, run⟩ := Library.bind_ok_inv run
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
    obtain ⟨cleared', clear', same0⟩ := configure_loop0_unbounded withdraw4
    have keeps' := StackEffect.kept_addrs4_same (link := unpackLoop0 cleared) (other := unpackLoop0 cleared')
      (by simp [same0]) (by simp [same0]) keeps4
    have address4' := (congrArg (Stack.configure_loop1 _ _ _ _ _ · _ _ _ _) same0).trans (configure_loop1_unbounded address4)
    have set' : (if sameBroadcasts then ok (LinkLayerTop.limited core.num.Usize.MAX linkV4)
        else Link.set_ipv4_broadcasts lm.mem (LinkLayerTop.limited core.num.Usize.MAX linkV4) broadcastSlice) =
          ok (LinkLayerTop.limited core.num.Usize.MAX withBroadcasts) := by
      by_cases same : sameBroadcasts = true
      · rw [ite_eq_left same] at setBroadcasts ⊢
        cases Library.ok_inj setBroadcasts; rfl
      · rw [ite_eq_right same] at setBroadcasts ⊢
        exact (ConfigureLinkCall.unbounded (call := .broadcasts broadcastSlice) (now := 0#u64) setBroadcasts).1
    obtain ⟨_, withdrawals⟩ := configure_loop2_calls withdraw6
    obtain ⟨withdrawn', withdraw6', same2⟩ := withdrawals.unbounded.runs
    obtain ⟨_, installs⟩ := configure_loop3_calls install6
    have install6' := (congrArg (Stack.configure_loop3 _ _ _ _ · _) same2).trans installs.unbounded.runs
    have copy' := copied_unbounded { before with link := linkInstalled, ip := configuredV6 }
    rw [copy, bind_tc_eq, Std.bind_ok] at copy'
    have due' := sync_link_due_unbounded copied
    rw [deadline, bind_tc_eq, Std.bind_ok] at due'
    constructor
    · refine ReceiveLimit.bind_ran moved ?_
      refine ReceiveLimit.bind_ran takeRedirect ?_
      refine ReceiveLimit.bind_ran clear' ?_
      refine ReceiveLimit.bind_ran keeps' ?_
      refine ReceiveLimit.bind_ran address4' ?_
      refine ReceiveLimit.bind_ran broadcastPrefix ?_
      refine ReceiveLimit.bind_ran ((LinkLayerTop.has_ipv4_broadcasts_any_limit ..).trans asksBroadcasts) ?_
      refine ReceiveLimit.bind_ran set' ?_
      refine ReceiveLimit.bind_ran withdraw6' ?_
      refine ReceiveLimit.bind_ran install6' ?_
      refine ReceiveLimit.bind_ran routes ?_
      refine ReceiveLimit.bind_ran configureIp ?_
      refine ReceiveLimit.bind_ran setGateway ?_
      refine ReceiveLimit.bind_ran rfl ?_
      refine ReceiveLimit.bind_ran configure6 ?_
      refine ReceiveLimit.bind_ran copy' ?_
      refine ReceiveLimit.bind_ran due' ?_
      rfl
    · obtain ⟨_, course, _⟩ := stack_configure_unbounded_course native
      exact course.unbounded.2.2

#print axioms stack_configure_unbounded
#print axioms NativeStackConfigureStages.linkCourse
#print axioms stack_configure_unbounded_course

end StackGlue.Poll
