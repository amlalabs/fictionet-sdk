import StackProofs.Top.Glue.PollNativeConfigureOwed
import StackProofs.Top.Glue.PollNativeConfigureGateway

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

/-- The native keep step installs the Redirect key exactly when every check of
`Host.keep_redirect4` passes on the host it runs on, read from the generated
body. -/
private theorem keep_redirect4_key_iff {host after : StackDifftest.StackHost R MB}
    {now : U64} {learned : Option Redirect4}
    (run : Host.keep_redirect4 (ipMem R MB) host now learned = ok after)
    (off : host.redirect4_set = false) (src dst : U32) (tos : U8) (gateway : U32) :
    redirectKey after = some (src, dst, tos, gateway) ↔
    ∃ hop, learned = some ⟨src, dst, tos, gateway, some hop⟩ ∧
      Host.sends_from4 (ipMem R MB) host src = ok true ∧
      fictionet_layer_ip.v4.on_arrival_net (ipMem R MB) host gateway = ok true ∧
      fictionet_layer_ip.v4.broadcast_hop4 (ipMem R MB) host gateway = ok false ∧
      Host.sends_from4 (ipMem R MB) host gateway = ok false ∧
      Host.next_hop4_for_at (ipMem R MB) host src dst tos now = ok (some hop) ∧
      Host.is_direct4 (ipMem R MB) host src dst = ok false := by
  have unchanged : redirectKey host = none := by simp [redirectKey, off]
  cases learned with
  | none =>
    have same : after = host := (Result.ok_injective run).symm
    rw [same, unchanged]
    simp
  | some r =>
    rcases r with ⟨s, d, t, g, router⟩
    constructor
    · intro key
      unfold Host.keep_redirect4 at run
      obtain ⟨_, sourceRead, run⟩ := Library.bind_ok_inv run
      split at run
      case isFalse => rw [← Result.ok_injective run, unchanged] at key; cases key
      rename_i sourceOk
      obtain ⟨_, connectedRead, run⟩ := Library.bind_ok_inv run
      split at run
      case isFalse => rw [← Result.ok_injective run, unchanged] at key; cases key
      rename_i connectedOk
      obtain ⟨_, broadcastRead, run⟩ := Library.bind_ok_inv run
      split at run
      case isTrue => rw [← Result.ok_injective run, unchanged] at key; cases key
      rename_i unicast
      obtain ⟨_, oursRead, run⟩ := Library.bind_ok_inv run
      split at run
      case isTrue => rw [← Result.ok_injective run, unchanged] at key; cases key
      rename_i another
      obtain ⟨next, routed, run⟩ := Library.bind_ok_inv run
      obtain ⟨same, compared, run⟩ := Library.bind_ok_inv run
      split at run
      case isFalse => rw [← Result.ok_injective run, unchanged] at key; cases key
      rename_i sameOk
      rw [← Result.ok_injective run] at key
      simp only [redirectKey, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at key
      obtain ⟨rfl, rfl, rfl, rfl⟩ := key
      rw [sameOk] at compared
      cases router with
      | none => cases Library.ok_inj compared
      | some b =>
        cases next with
        | none => cases Library.ok_inj compared
        | some a =>
          simp only at compared
          split at compared
          case isFalse => cases Library.ok_inj compared
          rename_i hopEq
          obtain ⟨direct, directRead, notDirect⟩ := Library.bind_ok_inv compared
          have directOff : direct = false := by
            cases direct
            · rfl
            · exact absurd (Library.ok_inj notDirect) (by decide)
          subst hopEq
          exact ⟨b, rfl, by simpa [sourceOk] using sourceRead,
            by simpa [connectedOk] using connectedRead,
            by simpa [Bool.eq_false_of_not_eq_true unicast] using broadcastRead,
            by simpa [Bool.eq_false_of_not_eq_true another] using oursRead,
            routed, directOff ▸ directRead⟩
    · rintro ⟨hop, learned, source, connected, unicast, another, next, direct⟩
      cases learned
      unfold Host.keep_redirect4 at run
      simp [source, connected, unicast, another, next, direct] at run
      rw [← run]
      simp [redirectKey]

/-- The actual returned Stack reinstalls the saved redirect iff all the checks
of `Host.keep_redirect4` succeed on the host `Ip.set_gateway4` runs it on. -/
theorem NativeStackConfigureStages.returned_redirect_iff {before out : Stack R MB}
    {v4 : Array Cidr4 8#usize} {n4 : Usize} {v6 : Array Cidr6 8#usize} {n6 : Usize}
    {routing : fictionet_layer_ip.given.Routing} (stages : NativeStackConfigureStages before v4 n4 v6 n6 routing out)
    (src dst : U32) (tos : U8) (gateway : U32) :
    (out.ip.host.redirect4_set = true ∧ out.ip.host.redirect4_src = src ∧
      out.ip.host.redirect4_dst = dst ∧ out.ip.host.redirect4_tos = tos ∧
      out.ip.host.redirect4_gw = gateway) ↔
    ∃ hop, stages.redirect = some ⟨src, dst, tos, gateway, some hop⟩ ∧
      Host.sends_from4 (ipMem R MB) stages.written src = ok true ∧
      fictionet_layer_ip.v4.on_arrival_net (ipMem R MB) stages.written gateway = ok true ∧
      fictionet_layer_ip.v4.broadcast_hop4 (ipMem R MB) stages.written gateway = ok false ∧
      Host.sends_from4 (ipMem R MB) stages.written gateway = ok false ∧
      Host.next_hop4_for_at (ipMem R MB) stages.written src dst tos before.last_now =
        ok (some hop) ∧
      Host.is_direct4 (ipMem R MB) stages.written src dst = ok false := by
  obtain ⟨_, _, configured⟩ := native_configured_readback
    (before := { before with ip := { before.ip with host := stages.routed } })
    (after := { before with ip := stages.configured }) stages.configureIp
  have disabled : stages.configured.host.redirect4_set = false := by
    have field := congrArg (fun ip : StackEffect.StackIp R MB => ip.host.redirect4_set) configured
    exact field
  have off : stages.written.redirect4_set = false := by
    rw [stages.written_eq]; exact disabled
  have rechecked := revalidate_owed_host_frame stages.recheckKept
  have k4 : redirectKey stages.gatewaySet.host = redirectKey stages.gw.kept := by
    rw [rechecked]; rfl
  have configuredV6 := native_configure6_field_frame (ipMem R MB) before.last_now
    stages.valid6 routing.gateway6 stages.configure6
  have k6 : redirectKey stages.configuredV6.host = redirectKey stages.gatewaySet.host := by
    have e := congrArg (fun ip : StackEffect.StackIp R MB => redirectKey ip.host) configuredV6
    exact e
  have keyReturned : redirectKey out.ip.host = redirectKey stages.gw.kept := by
    rw [stages.returned_layers.2.1, k6]
    exact k4
  have isKey {host : StackDifftest.StackHost R MB} :
      redirectKey host = some (src, dst, tos, gateway) ↔
      host.redirect4_set = true ∧ host.redirect4_src = src ∧ host.redirect4_dst = dst ∧
        host.redirect4_tos = tos ∧ host.redirect4_gw = gateway := by
    unfold redirectKey
    cases host.redirect4_set <;> simp
  rw [← isKey, keyReturned]
  exact keep_redirect4_key_iff stages.keepWritten off src dst tos gateway

end StackGlue.Poll
