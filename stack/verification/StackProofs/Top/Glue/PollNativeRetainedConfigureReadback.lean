import FictionetStack.Groups.Stack_configure_loop0
import Library

/-! Exact IPv4 host and IP changes at the native configure stages. -/

open Aeneas Aeneas.Std Result fictionet_stack fictionet_layer_ip

set_option autoImplicit false

namespace StackGlue.Poll

local notation "IpMem" => IpArena.Insts.Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64ArrayRoute48ArrayRoute68ArraySlot4ArrayU8RArrayMessage4ArrayU8MBArrayPathMtu461ArrayPmtu661

/-- The route is read using the original redirect key, with redirect lookup disabled. -/
theorem take_redirect4_host_readback {R MB : Usize} {host after}
    {now : U64} {learned : Option Redirect4}
    (run : Host.take_redirect4 (IpMem R MB) host now = ok (learned, after)) :
    (host.redirect4_set = false ∧ learned = none ∧ after = host) ∨
    (host.redirect4_set = true ∧
      after = { host with redirect4_set := false } ∧
      ∃ router, Host.next_hop4_for_at (IpMem R MB) after host.redirect4_src
        host.redirect4_dst host.redirect4_tos now = ok router ∧
        learned = some {
          source := host.redirect4_src
          destination := host.redirect4_dst
          tos := host.redirect4_tos
          gateway := host.redirect4_gw
          router := router }) := by
  unfold Host.take_redirect4 at run
  split at run
  · rename_i active
    obtain ⟨router, routed, run⟩ := Library.bind_ok_inv run
    have result := Result.ok_injective run
    have hostEq : after = { host with redirect4_set := false } :=
      (congrArg Prod.snd result).symm
    exact .inr ⟨active, hostEq, router, by rw [hostEq]; exact routed, (congrArg Prod.fst result).symm⟩
  · rename_i inactive
    have result := Result.ok_injective run
    exact .inl ⟨Bool.eq_false_of_not_eq_true inactive,
      (congrArg Prod.fst result).symm, (congrArg Prod.snd result).symm⟩

/-- `take_redirect4_host_readback` on the hosts of two stacks. -/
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
          router := router }) :=
  take_redirect4_host_readback run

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

private theorem redirect4_same_first_hop {old new : Option U32} {direct : Result Bool}
    (same : (match old with
      | none => ok false
      | some before => match new with
                       | none => ok false
                       | some after => if before = after then direct else ok false) =
        (ok true : Result Bool)) :
    old = new := by
  cases old <;> cases new <;>
    simp only [ok.injEq, Bool.false_eq_true, Option.some.injEq] at same ⊢
  split at same
  · assumption
  · simp only [ok.injEq, Bool.false_eq_true] at same

/-- A changed host reinstalls exactly the original redirect key and gateway
after reading source admission, connected unicast, and the unredirected hop. -/
theorem keep_redirect4_host_readback {R MB : Usize} {host after}
    {now : U64} {learned : Option Redirect4}
    (run : Host.keep_redirect4 (IpMem R MB) host now learned = ok after) :
    after = host ∨
      ∃ r, learned = some r ∧
        Host.sends_from4 (IpMem R MB) host r.source = ok true ∧
        v4.on_arrival_net (IpMem R MB) host r.gateway = ok true ∧
        v4.broadcast_hop4 (IpMem R MB) host r.gateway = ok false ∧
        Host.sends_from4 (IpMem R MB) host r.gateway = ok false ∧
        Host.next_hop4_for_at (IpMem R MB) host r.source r.destination r.tos now =
          ok r.router ∧
        after = {
          host with
          redirect4_src := r.source
          redirect4_dst := r.destination
          redirect4_tos := r.tos
          redirect4_set := true
          redirect4_gw := r.gateway } := by
  cases learned with
  | none =>
    exact .inl (Result.ok_injective run).symm
  | some r =>
    unfold Host.keep_redirect4 at run
    obtain ⟨_, sourceRead, run⟩ := Library.bind_ok_inv run
    split at run
    · rename_i sourceOk
      obtain ⟨_, connectedRead, run⟩ := Library.bind_ok_inv run
      split at run
      · rename_i connectedOk
        obtain ⟨_, broadcastRead, run⟩ := Library.bind_ok_inv run
        split at run
        · exact .inl (Result.ok_injective run).symm
        · rename_i unicast
          obtain ⟨_, oursRead, run⟩ := Library.bind_ok_inv run
          split at run
          · exact .inl (Result.ok_injective run).symm
          rename_i another
          obtain ⟨next, routed, run⟩ := Library.bind_ok_inv run
          obtain ⟨_, compared, run⟩ := Library.bind_ok_inv run
          split at run
          · rename_i same
            rw [same] at compared
            have hopEq : r.router = next := redirect4_same_first_hop compared
            exact .inr ⟨r, rfl, by simpa [sourceOk] using sourceRead,
              by simpa [connectedOk] using connectedRead,
              by simpa [Bool.eq_false_of_not_eq_true unicast] using broadcastRead,
              by simpa [Bool.eq_false_of_not_eq_true another] using oursRead,
              hopEq ▸ routed, (Result.ok_injective run).symm⟩
          · exact .inl (Result.ok_injective run).symm
      · exact .inl (Result.ok_injective run).symm
    · exact .inl (Result.ok_injective run).symm

/-- `keep_redirect4_host_readback` on the hosts of two stacks. -/
theorem native_configure_keep_redirect4_readback {R MB : Usize} {before after : Stack R MB}
    {now : U64} {learned : Option Redirect4}
    (run : Host.keep_redirect4 (IpMem R MB) before.ip.host now learned = ok after.ip.host) :
    after.ip.host = before.ip.host ∨
      ∃ r, learned = some r ∧
        Host.sends_from4 (IpMem R MB) before.ip.host r.source = ok true ∧
        v4.on_arrival_net (IpMem R MB) before.ip.host r.gateway = ok true ∧
        v4.broadcast_hop4 (IpMem R MB) before.ip.host r.gateway = ok false ∧
        Host.sends_from4 (IpMem R MB) before.ip.host r.gateway = ok false ∧
        Host.next_hop4_for_at (IpMem R MB) before.ip.host r.source r.destination r.tos now =
          ok r.router ∧
        after.ip.host = {
          before.ip.host with
          redirect4_src := r.source
          redirect4_dst := r.destination
          redirect4_tos := r.tos
          redirect4_set := true
          redirect4_gw := r.gateway } :=
  keep_redirect4_host_readback run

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
theorem native_revalidate_owed_host_frame {R MB : Usize} {before after : Stack R MB}
    {now : U64} {family : reasm.Version}
    (run : Host.revalidate_owed (IpMem R MB) before.ip.host now family = ok after.ip.host) :
    after.ip.host = { before.ip.host with icmp := after.ip.host.icmp } :=
  revalidate_owed_host_frame run

theorem native_revalidated_owed_hop_other_family {R MB : Usize}
    (stack : Stack R MB) (slot : Usize) (now : U64)
    (family : reasm.Version) (old : fictionet_core.addresses.Address)
    (other : match family, old with
      | .V4, .V6 _ | .V6, .V4 _ => True
      | _, _ => False) :
    Host.revalidated_owed_hop (IpMem R MB) stack.ip.host family slot old now = ok (some old) := by
  cases family <;> cases old <;> first | exact rfl | exact other.elim

end StackGlue.Poll
