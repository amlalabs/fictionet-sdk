import StackProofs.Top.Glue.PollNativeConfigureOwed

/-! The effective redirect returned by the actual native configuration. -/

open Aeneas Aeneas.Std Result
open fictionet_stack fictionet_layer_ip IpLayerDropTo
open StackEffect.Tx (ipMem)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}

private def redirectKey (host : StackDifftest.StackHost R MB) :
    Option (U32 × U32 × U8 × U32) :=
  if host.redirect4_set then
    some (host.redirect4_src, host.redirect4_dst, host.redirect4_tos, host.redirect4_gw)
  else none

/-- Sufficient exact checks for the native redirect keep branch. They use
the configured host with the redirect disabled during the first-hop lookup. -/
private theorem keep_redirect4_of_checks (host : StackDifftest.StackHost R MB)
    (now : U64) (r : Redirect4)
    (source : Host.sends_from4 (ipMem R MB) host r.source = ok true)
    (connected : fictionet_layer_ip.v4.on_arrival_net (ipMem R MB) host r.gateway = ok true)
    (unicast : fictionet_layer_ip.v4.broadcast_hop4 (ipMem R MB) host r.gateway = ok false)
    (another : Host.sends_from4 (ipMem R MB) host r.gateway = ok false)
    (sameHop : Host.next_hop4_for_at (ipMem R MB) host r.source r.destination r.tos now =
      ok r.router) :
    Host.keep_redirect4 (ipMem R MB) host now (some r) = ok
      { host with
        redirect4_src := r.source, redirect4_dst := r.destination, redirect4_tos := r.tos,
        redirect4_set := true, redirect4_gw := r.gateway } := by
  unfold Host.keep_redirect4
  cases oldHop : r.router <;> simp [source, connected, unicast, another, sameHop, oldHop]

/-- The actual returned Stack reinstalls the saved redirect iff all five
checks succeed at the reached configured host. In particular a same-prefix
route replacement alone does not justify keeping an old redirect. -/
theorem NativeStackConfigureStages.returned_redirect_iff {before out : Stack R MB}
    {v4 : Array Cidr4 8#usize} {n4 : Usize} {v6 : Array Cidr6 8#usize} {n6 : Usize}
    {routing : fictionet_layer_ip.given.Routing} (stages : NativeStackConfigureStages before v4 n4 v6 n6 routing out)
    (src dst : U32) (tos : U8) (gateway : U32) :
    (out.ip.host.redirect4_set = true ∧ out.ip.host.redirect4_src = src ∧
      out.ip.host.redirect4_dst = dst ∧ out.ip.host.redirect4_tos = tos ∧
      out.ip.host.redirect4_gw = gateway) ↔
    ∃ firstHop, stages.redirect = some ⟨src, dst, tos, gateway, firstHop⟩ ∧
      Host.sends_from4 (ipMem R MB) stages.configured.host src = ok true ∧
      fictionet_layer_ip.v4.on_arrival_net (ipMem R MB) stages.configured.host gateway = ok true ∧
      fictionet_layer_ip.v4.broadcast_hop4 (ipMem R MB) stages.configured.host gateway = ok false ∧
      Host.sends_from4 (ipMem R MB) stages.configured.host gateway = ok false ∧
      Host.next_hop4_for_at (ipMem R MB) stages.configured.host src dst tos before.last_now =
        ok firstHop := by
  obtain ⟨_, _, configured⟩ := native_configured_readback
    (before := { before with ip := { before.ip with host := stages.routed } })
    (after := { before with ip := stages.configured }) stages.configureIp
  have disabled : stages.configured.host.redirect4_set = false := by
    have field := congrArg (fun ip : StackEffect.StackIp R MB => ip.host.redirect4_set) configured
    exact field
  have rechecked := native_revalidate_owed_host_frame
    (before := { before with ip := { before.ip with host := stages.keptRedirect } })
    (after := { before with ip := { before.ip with host := stages.recheckedV4 } }) stages.recheckV4
  have k4 := congrArg redirectKey rechecked
  have configuredV6 := native_configure6_field_frame (ipMem R MB) before.last_now
    stages.valid6 routing.gateway6 stages.configure6
  have k6 : redirectKey stages.configuredV6.host = redirectKey stages.recheckedV4 :=
    congrArg (fun ip : StackEffect.StackIp R MB => redirectKey ip.host) configuredV6
  have keyReturned : redirectKey out.ip.host = redirectKey stages.keptRedirect := by
    rw [stages.returned_layers.2.1, k6]
    exact k4
  have isKey {host : StackDifftest.StackHost R MB} :
      redirectKey host = some (src, dst, tos, gateway) ↔
      host.redirect4_set = true ∧ host.redirect4_src = src ∧ host.redirect4_dst = dst ∧
        host.redirect4_tos = tos ∧ host.redirect4_gw = gateway := by
    unfold redirectKey
    cases host.redirect4_set <;> simp
  rw [← isKey, keyReturned]
  constructor
  · intro key
    have kept := native_configure_keep_redirect4_readback
      (before := { before with ip := stages.configured })
      (after := { before with ip := { before.ip with host := stages.keptRedirect } })
      stages.keepRedirect
    rcases kept with unchanged | ⟨r, learned, source, connected, unicast, another, next, installed⟩
    · have same := congrArg redirectKey unchanged
      rw [same] at key
      simp [redirectKey, disabled] at key
    · have chosen := congrArg redirectKey installed
      rw [chosen] at key
      simp only [redirectKey, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at key
      obtain ⟨rfl, rfl, rfl, rfl⟩ := key
      exact ⟨r.router, learned, source, connected, unicast, another, next⟩
  · rintro ⟨firstHop, learned, source, connected, unicast, another, sameHop⟩
    have keeps := stages.keepRedirect
    rw [learned] at keeps
    have rerun := keep_redirect4_of_checks stages.configured.host before.last_now
      ⟨src, dst, tos, gateway, firstHop⟩ source connected unicast another sameHop
    have installed := Library.ok_inj (keeps.symm.trans rerun)
    rw [installed]
    rfl

end StackGlue.Poll
