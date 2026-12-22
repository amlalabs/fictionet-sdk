import StackProofs.Top.Glue.PollPublicPollJoinRoutesCall
import StackProofs.Top.Glue.PollNativeIpAdmissionOutCalls
import StackProofs.Top.Glue.PollNativeUnifiedIpSetting

/-! # The four calls that join and leave a group

Each is one event of IP's log and one native call in the book: the message it makes is
owed, and none goes out. Link, the transports and what passed between the layers stay. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines.Calls FictionetSpec.Ip.Host IpLayerTop

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile}

/-- A group call writes the two group tables and the ring of owed messages, whatever it
answers. -/
theorem ipNativeUnified_group_kept {R MB : Usize} {c₀ : fictionet_layer_ip.Config} {e4₀ : List fictionet_layer_ip.Cidr4}
    {g4 : List U32} {g6 : List U128} {six₀ : Whole.Six} {ctor : Whole.State → Prop} {l : List IpNativeRoutedEv}
    {h : List IpEv} {before out : Stack R MB} {call : MulticastCall} {answer : Bool}
    (live : IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor before.ip l h) (ran : call.run before = ok (answer, out)) :
    MulticastKept before out := by
  obtain ⟨_, _, _, _, _, st, at_⟩ := live
  have whole := at_.inv.toRoutedInv
  exact (stack_group_call_native ran at_.multicastReady (whole.live.1.trans at_.addrs4Eq.symm) whole.groups4Take
    whole.groups6Take whole.ringFrozen).2.1

/-- The book goes on by exactly one native call, which sends nothing. -/
theorem PublicOwedAt.called {ip after : StackDriven.IpState p.R p.MB} {l more : List IpNativeRoutedEv}
    {point : IpOwedPoint p.R p.MB} {op : IpOp} {now : U64} (owed : PublicOwedAt ip l point)
    (native : IpNativeCall op now ip after) (keeps : IpCallKeeps op now ip after) (silent : ipOwedOutputs more = []) :
    ∃ next, IpOwedCalls [⟨op, now, ip, after⟩] point.ip point.book next.ip next.book ∧ PublicOwedAt after (l ++ more) next := by
  obtain ⟨_, book⟩ := point
  obtain ⟨rfl, here, sent⟩ := owed
  obtain ⟨next, steps, there, _, none_⟩ := keeps book here (.inr (.inl rfl))
  refine ⟨⟨after, next⟩, .call (call := ⟨op, now, _, after⟩) ⟨native, steps, there⟩ (.none _ _), rfl, there, ?_⟩
  change next.sent = (l ++ more).flatMap ipOwedOutputsOf
  rw [List.flatMap_append, show more.flatMap ipOwedOutputsOf = [] from silent, List.append_nil, none_]
  exact sent

/-- The layers below, with the one event of IP. -/
theorem PublicLowerReached.grouped {before : p.Iface} {m : PublicModel p} (at_ : PublicLowerReached p before m)
    {out : Stack p.R p.MB} {call : MulticastCall} {answer : Bool} {op : IpOp} (ran : call.run before.stack = ok (answer, out))
    (native : IpNativeCall op before.stack.last_now before.stack.ip out.ip)
    (keeps : IpCallKeeps op before.stack.last_now before.stack.ip out.ip) :
    ∃ owed, IpOwedCalls [⟨op, before.stack.last_now, before.stack.ip, out.ip⟩] m.owed.ip m.owed.book owed.ip owed.book ∧
      PublicLowerReached p { before with stack := out } (m.configured m.applied m.linkTarget []
        [.evolved (.setting (.group (groupCallOf call before.stack out answer)))] owed) := by
  have live := at_.lower.ip
  have kept := ipNativeUnified_group_kept (before := before.stack) live ran
  have next := ipNativeUnifiedRel_group (before := before.stack) live ran
  obtain ⟨owed, calls, book⟩ := at_.owed.called
    (more := [.evolved (.setting (.group (groupCallOf call before.stack out answer)))]) native keeps rfl
  refine ⟨owed, calls, ?_⟩
  unfold MulticastKept at kept
  generalize out.ip.host.groups4 = a4, out.ip.host.groups4_len = n4, out.ip.host.groups6 = a6,
    out.ip.host.groups6_len = n6, out.ip.host.icmp = ring at kept
  subst kept
  refine { at_ with
    lower := ?_
    ready := ⟨at_.ready.linkDue, at_.ready.linkClock, at_.ready.ipClock⟩
    sources := ⟨at_.sources.1, at_.sources.2, at_.sources.3, at_.sources.4⟩
    installed := at_.installed.of_same ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    owed := book }
  simp only [PublicModel.configured, List.append_nil]
  rcases at_.lower with staged | aligned
  · exact .inl ⟨staged.link, staged.targetTime, next, staged.clock⟩
  · exact .inr ⟨aligned.link, next, aligned.clock⟩

/-- The call shows one event of IP, the group call with its answer, and nothing else. -/
theorem PublicReached.grouped {before : p.State} {m : PublicModel p} (reached : PublicReached p before m)
    {out : Stack p.R p.MB} {call : MulticastCall} {answer : Bool} {op : IpOp}
    (ran : call.run before.ifaceState.stack = ok (answer, out))
    (native : IpNativeCall op before.ifaceState.stack.last_now before.ifaceState.stack.ip out.ip)
    (keeps : IpCallKeeps op before.ifaceState.stack.last_now before.ifaceState.stack.ip out.ip)
    {made : PublicCall p before (before.withStack out)} (device : made.DeviceCalls [])
    (one : made.IpSteps [⟨.own, [stackCall op before.ifaceState.stack out]⟩])
    (quiet_ : ∀ room written, op ≠ .emit room written)
    (given : ipCallUnit (stackCall op before.ifaceState.stack out) = none) :
    ∃ next, made.Valid p m next
        (configurationSeen [] [.evolved (.setting (.group (groupCallOf call before.ifaceState.stack out answer)))]) ∧
      PublicReached p (before.withStack out) next := by
  obtain ⟨owed, calls, lower⟩ := reached.lower.grouped ran native keeps
  generalize ([.evolved (.setting (.group (groupCallOf call before.ifaceState.stack out answer)))] :
    List IpNativeRoutedEv) = ip at lower ⊢
  have linked : LinkedRecords (m.linkEvents) (m.ipEvents) := reached.crossed.lower.linked
  have joined := lower.joined linked
  obtain ⟨quiet, read, over, frames⟩ := configurationSeen_quiet (p := p) [] ip
  exact ⟨_, {
    follows := m.configured_follows _ _ [] ip ⟨_, calls⟩
    device := quiet ▸ device, frames := frames
    ipSteps := ⟨[⟨⟨.own, [_]⟩, m, m⟩], one, .own (m.configured_follows _ _ [] ip ⟨_, calls⟩) calls quiet_ given rfl rfl List.prefix_rfl⟩
    bypass := fun _ here => by simp [configurationSeen] at here
    read := fun _ here => by rw [read] at here; cases here
    overLimit := fun _ here => by rw [over] at here; cases here }, {
    lower, tcp := reached.tcp
    udp := ⟨reached.udp.carrier, reached.udp.aligned, reached.udp.ledger, reached.udp.rooms⟩
    crossed := { lower := joined, ip := joined.upper, tcp := reached.crossed.tcp, udp := reached.crossed.udp
                 upper := reached.crossed.upper }
    synced := reached.synced }⟩

#print axioms ipNativeUnified_group_kept
#print axioms PublicOwedAt.called
#print axioms PublicReached.grouped

end StackGlue.Poll
