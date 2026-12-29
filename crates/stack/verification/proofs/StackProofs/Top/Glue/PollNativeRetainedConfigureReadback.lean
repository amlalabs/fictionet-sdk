import StackProofs.Acceptance.OnMemory
import FictionetStack.Groups.Stack_configure_loop0
import IpLayer.Effect.Configured
import Library
import StackProofs.Lemmas.StackMemory

/-! Exact IPv4 host and IP changes at the native configure stages. -/

open Aeneas Aeneas.Std Result fictionet_stack fictionet_layer_ip

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

local notation "IpMem" => IpArena.Insts.Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64ArrayRoute48ArrayRoute68ArraySlot4ArrayU8RArrayMessage16ArrayU8MBArrayPathMtu461ArrayPmtu661

/-- The Redirect held is handed out while the routes give the router in whose place it stands, and held no more. -/
theorem take_redirect4_host_readback {R MB : Usize} {host after}
    {now : U64} {learned : Option Redirect4}
    (run : Host.take_redirect4 (IpMem R MB) host now = ok (learned, after)) :
    (host.redirect4_set = false ∧ learned = none ∧ after = host) ∨
    (host.redirect4_set = true ∧
      after = { host with redirect4_set := false } ∧
      ∃ routed, Host.routes4_by (IpMem R MB) after host.redirect4_router host.redirect4_dst now = ok routed ∧
        learned = if routed then some {
          source := host.redirect4_src
          destination := host.redirect4_dst
          tos := host.redirect4_tos
          gateway := host.redirect4_gw
          router := host.redirect4_router } else none) := by
  unfold Host.take_redirect4 at run
  split at run
  · rename_i active
    obtain ⟨routed, gives, run⟩ := Library.bind_ok_inv run
    cases routed <;>
      (obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
       exact .inr ⟨active, rfl, _, gives, rfl⟩)
  · rename_i inactive
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
    exact .inl ⟨Bool.eq_false_of_not_eq_true inactive, rfl, rfl⟩

/-- `take_redirect4_host_readback` on the hosts of two stacks. -/
theorem native_configure_take_redirect4_readback {R MB : Usize} {before after : stackOn! lm R MB}
    {now : U64} {learned : Option Redirect4}
    (run : Host.take_redirect4 (IpMem R MB) before.ip.host now = ok (learned, after.ip.host)) :
    (before.ip.host.redirect4_set = false ∧ learned = none ∧ after.ip.host = before.ip.host) ∨
    (before.ip.host.redirect4_set = true ∧
      after.ip.host = { before.ip.host with redirect4_set := false } ∧
      ∃ routed, Host.routes4_by (IpMem R MB) after.ip.host before.ip.host.redirect4_router before.ip.host.redirect4_dst now = ok routed ∧
        learned = if routed then some {
          source := before.ip.host.redirect4_src
          destination := before.ip.host.redirect4_dst
          tos := before.ip.host.redirect4_tos
          gateway := before.ip.host.redirect4_gw
          router := before.ip.host.redirect4_router } else none) :=
  take_redirect4_host_readback run

/-- Configuration resets the route read caches, recalculates payload limits and ends the wait of a message put off.
The full record equality also gives unchanged PMTU tables, owed slots, and reports. -/
theorem native_configured_readback {R MB : Usize} {ip out : StackEffect.StackIp R MB}
    (run : Ip.configured (IpMem R MB) ip = ok out) :
    ∃ payload4 payload6, out =
      { ip with
        host := { ip.host with
          last4 := (0#u32, none)
          last6 := (0#u128, 0#u128, none)
          last4_until := core.num.U64.MAX
          last6_until := core.num.U64.MAX
          payload_max := (payload4, payload6)
          redirect4_set := false
          redirect4_gw := 0#u32 }
        deferred_at := core.num.U64.MAX
        retry := none } :=
  have ⟨_, run⟩ := IpEffect.configured_to_run _ _ _ run
  ⟨_, _, run.outEq⟩

/-- A changed host holds the Redirect handed in, which passed every check: the host sends from its source, its gateway
is on a network of the host, no broadcast address and no address of the host, the routes give the router in whose
place it stands, and its path is off the link. -/
theorem keep_redirect4_host_readback {R MB : Usize} {host after}
    {now : U64} {learned : Option Redirect4}
    (run : Host.keep_redirect4 (IpMem R MB) host now learned = ok after) :
    after = host ∨
      ∃ r, learned = some r ∧
        Host.sends_from4 (IpMem R MB) host r.source = ok true ∧
        v4.on_arrival_net (IpMem R MB) host r.gateway = ok true ∧
        v4.broadcast_hop4 (IpMem R MB) host r.gateway = ok false ∧
        Host.sends_from4 (IpMem R MB) host r.gateway = ok false ∧
        Host.routes4_by (IpMem R MB) host r.router r.destination now = ok true ∧
        Host.is_direct4 (IpMem R MB) host r.source r.destination = ok false ∧
        after = {
          host with
          redirect4_src := r.source
          redirect4_dst := r.destination
          redirect4_tos := r.tos
          redirect4_set := true
          redirect4_gw := r.gateway
          redirect4_router := r.router } := by
  cases learned with
  | none => exact .inl (Result.ok_injective run).symm
  | some r =>
    unfold Host.keep_redirect4 at run
    obtain ⟨sends, source, run⟩ := Library.bind_ok_inv run
    cases sends
    · exact .inl (Result.ok_injective run).symm
    obtain ⟨near, connected, run⟩ := Library.bind_ok_inv run
    cases near
    · exact .inl (Result.ok_injective run).symm
    obtain ⟨wide, unicast, run⟩ := Library.bind_ok_inv run
    cases wide
    swap
    · exact .inl (Result.ok_injective run).symm
    obtain ⟨ours, another, run⟩ := Library.bind_ok_inv run
    cases ours
    swap
    · exact .inl (Result.ok_injective run).symm
    obtain ⟨routes, routed, run⟩ := Library.bind_ok_inv run
    cases routes
    · exact .inl (Result.ok_injective run).symm
    obtain ⟨direct, remote, run⟩ := Library.bind_ok_inv run
    cases direct
    swap
    · exact .inl (Result.ok_injective run).symm
    exact .inr ⟨r, rfl, source, connected, unicast, another, routed, remote, (Result.ok_injective run).symm⟩

/-- One native family pass writes only its ICMP ring, even when it drops
or reroutes queued packets. In particular it leaves the stored clock unchanged. -/
theorem revalidate_owed_host_frame {R MB : Usize} {host after}
    {now : U64} {family : reasm.Version}
    (run : Host.revalidate_owed (IpMem R MB) host now family = ok after) :
    after = { host with icmp := after.icmp } := by
  unfold Host.revalidate_owed at run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨⟨_, _, _, _, _, _⟩, _, run⟩ := Library.bind_ok_inv run
  have hostEq := (Result.ok_injective run).symm
  rw [hostEq]

/-- `revalidate_owed_host_frame` on the hosts of two stacks. -/
theorem native_revalidate_owed_host_frame {R MB : Usize} {before after : stackOn! lm R MB}
    {now : U64} {family : reasm.Version}
    (run : Host.revalidate_owed (IpMem R MB) before.ip.host now family = ok after.ip.host) :
    after.ip.host = { before.ip.host with icmp := after.ip.host.icmp } :=
  revalidate_owed_host_frame run

theorem native_revalidated_owed_hop_other_family {R MB : Usize}
    (stack : stackOn! lm R MB) (slot : Usize) (now : U64)
    (family : reasm.Version) (old : fictionet_core.addresses.Address)
    (other : match family, old with
      | .V4, .V6 _ | .V6, .V4 _ => True
      | _, _ => False) :
    Host.revalidated_owed_hop (IpMem R MB) stack.ip.host family slot old now = ok (some old) := by
  cases family <;> cases old <;> first | exact rfl | exact other.elim

end StackGlue.Poll
