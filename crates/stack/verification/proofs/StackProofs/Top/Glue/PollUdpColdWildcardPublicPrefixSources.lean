import StackProofs.Top.Glue.PollBuilderOrderInit
import StackProofs.Top.Glue.PollConfiguredEvolvingUdpSync
import StackProofs.Top.Glue.PollNativeUnifiedIpConfigure
import StackProofs.Top.Glue.PollUdpSourceCacheIngress
import StackProofs.Effect.Iface.RoutesDue

/-! # Valid UDP sources at the first socket sync

`InterfaceOf.advance_time` and the optional `InterfaceOf.routes_due` run before
the first `sync_sockets_slow`. The unified native IP relation at the start of
the poll supplies valid cached UDP sources on the stack those two calls reach.
The constructor and `InterfaceOf.configure` supply the starting facts. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open _root_.Ip.Calls (IpMemory)
open FictionetSpec.Ip FictionetSpec.Ip.Host
open Machines
open IpLayerTop

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory} {arenas : lm.Arenas}

namespace StackGlue.Poll

variable {im : IpMemory} {ipArenas : im.Arenas} {packetBytes : Usize}

/-- Advancing the interface clock changes only the stack's clock field. -/
theorem iface_advance_time_stack
    {s s1 : ifaceOn! lm im} {timestamp eff : time.Instant}
    (advance : iface.InterfaceOf.advance_time lm.mem im.mem s timestamp = ok (eff, s1)) :
    s1.stack = { s.stack with last_now := s1.stack.last_now } := by
  unfold iface.InterfaceOf.advance_time time.Instant.total_micros Stack.impl.last_now
    time.Instant.from_micros at advance
  simp only [Std.bind_ok] at advance
  by_cases same : timestamp.micros = s.now.micros
  · rw [ite_eq_left same] at advance
    obtain ⟨_, rfl⟩ := Library.ok_pair_inj advance
    rfl
  · rw [ite_eq_right same] at advance
    obtain ⟨clamped, _, advance⟩ := Library.bind_ok_inv advance
    obtain ⟨timed, clock, advance⟩ := Library.bind_ok_inv advance
    obtain ⟨_, rfl⟩ := Library.ok_pair_inj advance
    change timed = { s.stack with last_now := timed.last_now }
    cases moved : clamped.ms_advanced with
    | false =>
      simp only [moved, Bool.false_eq_true, ↓reduceIte] at clock
      cases Library.ok_inj clock
      rfl
    | true =>
      simp only [moved, ↓reduceIte] at clock
      obtain ⟨⟨_, next⟩, ran, clock⟩ := Library.bind_ok_inv clock
      simp only [Std.uncurry_apply_pair] at clock
      cases Library.ok_inj clock
      unfold Stack.advance_clock Stack.clamped_now at ran
      split at ran <;>
        (simp only [Std.bind_ok] at ran; obtain ⟨_, rfl⟩ := Library.ok_pair_inj ran; rfl)

/-- A native `Stack.configure` return, applied or rejected, keeps the unified
IP relation and leaves valid cached UDP sources. -/
theorem IpNativeUnifiedRel.stack_configure_sources
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : StartSix} {ctor : Whole.State → Prop}
    {before out : stackOn! lm im} {applied : Bool}
    {addrs4 : Std.Array Cidr4 8#usize} {addrs4Len : Usize}
    {addrs6 : Std.Array Cidr6 8#usize} {addrs6Len : Usize} {routing : fictionet_layer_ip.given.Routing}
    {log : List IpNativeRoutedEv} {history : List IpLayerTop.IpEv}
    (ip : IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor before.ip log history)
    (valid : StackUdpSourcesValid before)
    (returned : Stack.configure lm.mem im.mem before addrs4 addrs4Len addrs6 addrs6Len routing = ok (applied, out)) :
    StackUdpSourcesValid out ∧
      ∃ events, IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor out.ip (log ++ events) history := by
  cases applied with
  | false =>
    rw [(stack_configure_return_fields returned).1 rfl]
    exact ⟨valid, [], by simpa using ip⟩
  | true =>
    obtain ⟨_, _, reached, _⟩ := ipNativeUnifiedRel_configure_commit ip returned
    refine ⟨valid.configure returned (fun same copied => ?_), _, reached⟩
    rw [← same] at reached
    exact reached.stack_copied_udpSourcesValid copied

/-- The poll's actual clock update and optional deferred route update keep the
unified IP relation and reach a stack with valid cached UDP sources. -/
theorem IpNativeUnifiedRel.first_poll_sources
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : StartSix} {ctor : Whole.State → Prop}
    {s s1 s2 : ifaceOn! lm im} {timestamp eff : time.Instant}
    {log : List IpNativeRoutedEv} {history : List IpLayerTop.IpEv}
    (ip : IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor s.stack.ip log history)
    (valid : StackUdpSourcesValid s.stack)
    (advance : iface.InterfaceOf.advance_time lm.mem im.mem s timestamp = ok (eff, s1))
    (routes : (if s1.changed then iface.InterfaceOf.routes_due lm.mem im.mem s1 else ok s1) = ok s2) :
    StackUdpSourcesValid s2.stack ∧
      ∃ events, IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor s2.stack.ip (log ++ events) history := by
  have timed := iface_advance_time_stack advance
  have timedIp : IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor s1.stack.ip log history := by
    rw [timed]; exact ip
  have timedValid : StackUdpSourcesValid s1.stack :=
    valid.of_cache_eq (by rw [timed]) (by rw [timed])
  cases changed : s1.changed with
  | false =>
    simp only [changed, Bool.false_eq_true, ↓reduceIte, ok.injEq] at routes
    subst s2
    exact ⟨timedValid, [], by simpa using timedIp⟩
  | true =>
    simp only [changed, ↓reduceIte] at routes
    rw [StackEffect.routes_due_eq] at routes
    obtain ⟨⟨applied, stack⟩, wrote, routes⟩ := Library.bind_ok_inv routes
    cases Library.ok_inj routes
    exact timedIp.stack_configure_sources timedValid wrote

/-- The public `InterfaceOf.configure` call keeps all three interface facts
the first poll reads. -/
theorem IpNativeUnifiedRel.iface_configure_first_poll_ready
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : StartSix} {ctor : Whole.State → Prop}
    {s out : ifaceOn! lm im} {addressing : iface.Addressing} {applied : Bool}
    {log : List IpNativeRoutedEv} {history : List IpLayerTop.IpEv}
    (ip : IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor s.stack.ip log history)
    (valid : StackUdpSourcesValid s.stack)
    (marked : StackConfigGenMarked s.stack.config_gen)
    (returned : iface.InterfaceOf.configure lm.mem im.mem s addressing = ok (applied, out)) :
    StackConfigGenMarked out.stack.config_gen ∧ StackUdpSourcesValid out.stack ∧
      ∃ events, IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor out.stack.ip (log ++ events) history := by
  refine ⟨iface_configure_preserves_config_gen_marked marked returned, ?_⟩
  unfold iface.InterfaceOf.configure at returned
  obtain ⟨⟨done, stack⟩, wrote, returned⟩ := Library.bind_ok_inv returned
  have reached := ip.stack_configure_sources valid wrote
  simp only [Std.uncurry_apply_pair] at returned
  cases done <;>
    (simp only [Bool.false_eq_true, ↓reduceIte] at returned
     obtain ⟨_, rfl⟩ := Library.ok_pair_inj returned
     exact reached)

/-- The native constructor supplies all three interface facts the first poll
reads. -/
theorem ipNativeUnifiedRel_first_poll_ready_of_new {D : Type}
    {driver : device.Device D} {address : Option (Std.Array U8 6#usize)}
    {linkSources : fictionet_layer_link.Sources} {ports : fictionet_core.entropy.PortSource} {ipv4Ids : fictionet_core.entropy.Ipv4IdKey}
    {dev dev' : D} {now : time.Instant} {s : ifaceOn! lm im}
    (new : iface.InterfaceOf.new lm.mem im.mem driver arenas ipArenas address linkSources ports ipv4Ids packetBytes dev now = ok (some s, dev')) :
    StackConfigGenMarked s.stack.config_gen ∧ StackUdpSourcesValid s.stack ∧
      ∃ c₀ ctor, IpNativeUnifiedRel c₀ [] [] [] publicInitialSix ctor s.stack.ip [] [] := by
  obtain ⟨_, _, _, _, _, _, _, _, ip⟩ :=
    ipNativeUnifiedRel_start_of_iface_new driver address linkSources ports ipv4Ids dev dev' now s new
  exact ⟨iface_new_config_gen_marked new, iface_new_udpSourcesValid new, _, _, ip⟩

#print axioms iface_advance_time_stack
#print axioms IpNativeUnifiedRel.stack_configure_sources
#print axioms IpNativeUnifiedRel.first_poll_sources
#print axioms IpNativeUnifiedRel.iface_configure_first_poll_ready
#print axioms ipNativeUnifiedRel_first_poll_ready_of_new

end StackGlue.Poll
