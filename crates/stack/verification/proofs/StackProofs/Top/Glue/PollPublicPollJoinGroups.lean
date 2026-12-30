import StackProofs.Top.Glue.PollPublicPollJoinRoutesCall
import StackProofs.Top.Glue.PollNativeIpAdmissionKept
import StackProofs.Top.Glue.PollNativeUnifiedIpSetting
import StackProofs.Top.Glue.StaysInsideGrown

/-! # The four calls that join and leave a group

Each is one event of IP's log and one native call. Link, the transports and what passed between
the layers stay. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open _root_.Ip.Calls (IpMemory)
open Machines.Calls FictionetSpec.Ip.Host IpLayerTop

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

variable {p : PublicProfile}

/-- A group call writes the two group tables and the ring of owed messages, whatever it
answers. -/
theorem ipNativeUnified_group_kept {im : IpMemory} {c₀ : fictionet_layer_ip.Config} {e4₀ : List fictionet_layer_ip.Cidr4}
    {g4 : List U32} {g6 : List U128} {six₀ : StartSix} {ctor : Whole.State → Prop} {l : List IpNativeRoutedEv}
    {h : List IpEv} {before out : stackOn! lm im} {call : MulticastCall} {answer : Bool}
    (live : IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor before.ip l h) (ran : call.run before = ok (answer, out)) :
    MulticastKept before out := by
  obtain ⟨_, _, _, _, _, st, at_⟩ := live
  have whole := at_.inv
  exact (stack_group_call_native ran at_.multicastReady (whole.live.1.trans at_.addrs4Eq.symm) whole.groups4Take
    whole.groups6Take whole.ringFrozen).2.1

/-- The layers below, with the one event of IP. -/
theorem PublicLowerReached.grouped {before : p.Iface} {m : PublicModel p} (at_ : PublicLowerReached p before m)
    {out : stackOn! p.link p.ip} {call : MulticastCall} {answer : Bool} {op : IpOp} (ran : call.run before.stack = ok (answer, out))
    (native : IpNativeCall op before.stack.last_now before.stack.ip out.ip) :
    ∃ owed, IpCallsRan [⟨op, before.stack.last_now, before.stack.ip, out.ip⟩] m.owed.ip owed.ip ∧
      PublicLowerReached p { before with stack := out } (m.configured m.applied m.linkTarget []
        [.evolved (.setting (.group (groupCallOf call before.stack out answer)))] owed) := by
  have live := at_.lower.ip
  have kept := ipNativeUnified_group_kept (before := before.stack) live ran
  have next := ipNativeUnifiedRel_group (before := before.stack) live ran
  refine ⟨⟨out.ip⟩, by rw [at_.owed.layer]; exact .one native, ?_⟩
  unfold MulticastKept at kept
  generalize out.ip.host.groups4 = a4, out.ip.host.groups4_len = n4, out.ip.host.groups6 = a6,
    out.ip.host.groups6_len = n6, out.ip.host.icmp = ring at kept
  subst kept
  refine { at_ with
    lower := ?_
    ready := ⟨at_.ready.linkDue, at_.ready.linkClock, at_.ready.ipClock⟩
    sources := ⟨at_.sources.1, at_.sources.2, at_.sources.3, at_.sources.4⟩
    installed := at_.installed
    owed := ⟨rfl⟩
    held := at_.held.same_link rfl
    arp := at_.arp.frame rfl (List.append_nil _) rfl }
  simp only [PublicModel.configured, List.append_nil]
  rcases at_.lower with staged | aligned
  · exact .inl ⟨staged.link, staged.targetTime, next, staged.clock⟩
  · exact .inr ⟨aligned.link, next, aligned.clock⟩

/-- The call shows one event of IP, the group call with its answer, and nothing else. -/
theorem PublicReached.grouped {before : p.State} {m : PublicModel p} (reached : PublicReached p before m)
    {out : stackOn! p.link p.ip} {call : MulticastCall} {answer : Bool} {op : IpOp}
    (ran : call.run before.ifaceState.stack = ok (answer, out))
    (native : IpNativeCall op before.ifaceState.stack.last_now before.ifaceState.stack.ip out.ip)
    {made : PublicCall p before (before.withStack out)} (device : made.DeviceCalls [])
    (one : made.IpSteps [⟨.own, [stackCall op before.ifaceState.stack out]⟩])
    (given : ipCallUnit (stackCall op before.ifaceState.stack out) = none)
    (still : (stackCall op before.ifaceState.stack out).Still := by exact nofun) :
    made.Valid p m (m.configured m.applied m.linkTarget [] [.evolved (.setting (.group (groupCallOf call
      before.ifaceState.stack out answer)))] ⟨out.ip⟩)
        (configurationSeen [] [.evolved (.setting (.group (groupCallOf call before.ifaceState.stack out answer)))]) ∧
      PublicReached p (before.withStack out)
        (m.configured m.applied m.linkTarget [] [.evolved (.setting (.group (groupCallOf call before.ifaceState.stack
          out answer)))] ⟨out.ip⟩) := by
  obtain ⟨⟨layer⟩, calls, lower⟩ := reached.lower.grouped ran native
  obtain rfl : layer = out.ip := lower.owed.layer
  have silent : ipOwedOutputs [.evolved (.setting (.group (groupCallOf call before.ifaceState.stack out answer)))] = [] := rfl
  have stays := StaysInside.quiet reached.crossed.inside
    (es := [.evolved (.setting (.group (groupCallOf call before.ifaceState.stack out answer)))]) (List.forall_mem_singleton.mpr rfl)
  generalize ([.evolved (.setting (.group (groupCallOf call before.ifaceState.stack out answer)))] :
    List IpNativeRoutedEv) = ip at lower silent stays ⊢
  have linked : LinkedRecords (m.linkEvents) (m.ipEvents) := reached.crossed.lower.linked
  have joined := lower.joined linked
  obtain ⟨quiet, read, over, frames⟩ := configurationSeen_quiet (p := p) [] ip
  exact ⟨{
    follows := m.configured_follows _ _ [] ip (owed := ⟨out.ip⟩)
    device := quiet ▸ device, frames := frames
    ipSteps := ⟨[⟨⟨.own, [_]⟩, m, m⟩], one,
      .own (m.configured_follows _ _ [] ip (owed := ⟨out.ip⟩)) (.same (List.append_nil _)) calls given (.same rfl)
      rfl List.prefix_rfl (configurationSeen_reads [] ip).2.2.1 (.more rfl silent) still⟩
    bypass := fun _ here => by simp [configurationSeen] at here
    read := fun _ here => by rw [read] at here; cases here
    overLimit := fun _ here => by rw [over] at here; cases here },
    reached.of_link_log_append rfl rfl rfl lower reached.tcp
      { reached.udp with }
      { lower := joined, ip := joined.upper, tcp := reached.crossed.tcp, udp := reached.crossed.udp
        upper := reached.crossed.upper, inside := stays }
      reached.synced⟩

#print axioms ipNativeUnified_group_kept
#print axioms PublicReached.grouped

end StackGlue.Poll
