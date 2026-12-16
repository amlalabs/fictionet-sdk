import FictionetStack.Groups.Stack_configure_loop0
import Library

/-! Exact IPv4 host and IP changes at the native configure stages. -/

open Aeneas Aeneas.Std Result fictionet_stack fictionet_layer_ip

set_option autoImplicit false

namespace StackGlue.Poll

local notation "IpMem" => IpArena.Insts.Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64ArrayRoute48ArrayRoute68ArraySlot4ArrayU8RArrayMessage4ArrayU8MBArrayPathMtu461ArrayPmtu661

/-- The route is read using the original redirect key, with redirect lookup disabled. -/
theorem native_configure_take_redirect4_readback {R MB : Usize} {before after : Stack R MB}
    {now : U64} {learned : Option Redirect4}
    (run : Host.take_redirect4 (IpMem R MB) before.ip.host now = ok (learned, after.ip.host)) :
    (before.ip.host.redirect4_set = false ∧ learned = none ∧ after.ip.host = before.ip.host) ∨
    (before.ip.host.redirect4_set = true ∧
      after.ip.host = { before.ip.host with redirect4_set := false } ∧
      ∃ router, Host.next_hop4_for_at (IpMem R MB) after.ip.host before.ip.host.redirect4_src
        before.ip.host.redirect4_dst before.ip.host.redirect4_tos now = ok router ∧
        learned = some {
          source := before.ip.host.redirect4_src
          destination := before.ip.host.redirect4_dst
          tos := before.ip.host.redirect4_tos
          gateway := before.ip.host.redirect4_gw
          router := router }) := by
  unfold Host.take_redirect4 at run
  split at run
  · rename_i active
    obtain ⟨router, routed, run⟩ := Library.bind_ok_inv run
    have result := Result.ok_injective run
    have hostEq : after.ip.host = { before.ip.host with redirect4_set := false } :=
      (congrArg Prod.snd result).symm
    exact .inr ⟨active, hostEq, router, by rw [hostEq]; exact routed, (congrArg Prod.fst result).symm⟩
  · rename_i inactive
    have result := Result.ok_injective run
    exact .inl ⟨Bool.eq_false_of_not_eq_true inactive,
      (congrArg Prod.fst result).symm, (congrArg Prod.snd result).symm⟩

/-- Configuration resets the route read caches and recalculates payload limits.
The full record equality also gives unchanged PMTU tables, owed slots, and reports. -/
theorem native_configured_readback {R MB : Usize} {before after : Stack R MB}
    (run : Ip.configured (IpMem R MB) before.ip = ok after.ip) :
    ∃ payload4 payload6, after.ip =
      { before.ip with host :=
        { before.ip.host with
          last4 := (0#u32, none)
          last6 := (0#u128, 0#u128, none)
          last4_until := core.num.U64.MAX
          last6_until := core.num.U64.MAX
          payload_max := (payload4, payload6)
          redirect4_set := false
          redirect4_gw := 0#u32 } } := by
  unfold Ip.configured at run
  obtain ⟨⟨payload4, _⟩, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨⟨_, payload6⟩, _, run⟩ := Library.bind_ok_inv run
  exact ⟨payload4, payload6, (Result.ok_injective run).symm⟩

end StackGlue.Poll
