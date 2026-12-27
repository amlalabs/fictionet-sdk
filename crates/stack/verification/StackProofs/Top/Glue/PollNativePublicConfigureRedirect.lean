import StackProofs.Top.Glue.PollNativeConfigureRedirect
import StackProofs.Top.Glue.PollNativePublicConfigure

/-! Follow an IPv4 Redirect from the actual public configure input to its return. -/

open Aeneas Aeneas.Std Result
open fictionet_stack fictionet_layer_ip
open StackEffect.Tx (ipMem)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}

/-- The exact effective Redirect key and its gateway on this native host. -/
def HasNativeRedirect4 (host : StackDifftest.StackHost R MB)
    (source destination : U32) (tos : U8) (gateway : U32) : Prop :=
  host.redirect4_set = true ∧ host.redirect4_src = source ∧
    host.redirect4_dst = destination ∧ host.redirect4_tos = tos ∧ host.redirect4_gw = gateway

theorem NativeStackConfigureStages.captured_redirect_iff {before after : Stack R MB}
    {v4 : Array Cidr4 8#usize} {n4 : Usize} {v6 : Array Cidr6 8#usize} {n6 : Usize}
    {routing : fictionet_layer_ip.given.Routing} (stages : NativeStackConfigureStages before v4 n4 v6 n6 routing after)
    (source destination : U32) (tos : U8) (gateway : U32) (hop : Option U32) :
    stages.redirect = some ⟨source, destination, tos, gateway, hop⟩ ↔
      HasNativeRedirect4 before.ip.host source destination tos gateway ∧
      Host.next_hop4_for_at (ipMem R MB) { before.ip.host with redirect4_set := false }
        source destination tos before.last_now = ok hop := by
  have taken := native_configure_take_redirect4_readback
    (before := before) (after := { before with ip := { before.ip with host := stages.hostTaken } })
    stages.takeRedirect
  rcases taken with ⟨inactive, learned, _⟩ | ⟨active, disabled, router, oldHop, learned⟩
  · simp [HasNativeRedirect4, inactive, learned]
  · change stages.hostTaken = _ at disabled
    rw [disabled] at oldHop
    rw [learned]
    constructor
    · intro same
      have fields := Option.some.inj same
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := Redirect4.mk.inj fields
      exact ⟨⟨active, rfl, rfl, rfl, rfl⟩, oldHop⟩
    · rintro ⟨⟨_, sourceEq, destinationEq, tosEq, gatewayEq⟩, hopEq⟩
      subst source destination tos gateway
      have equalHop := Library.ok_inj (oldHop.symm.trans hopEq)
      cases equalHop
      rfl

/-- Retention uses the input key and compares two unredirected first-hop reads
at the native configure clock, the second on the host with the new gateway
written, with fresh admission and gateway checks, and drops a Redirect whose
destination is now on a connected network. -/
def NativeStackConfigureStages.redirect_survives {before after : Stack R MB}
    {v4 : Array Cidr4 8#usize} {n4 : Usize} {v6 : Array Cidr6 8#usize} {n6 : Usize}
    {routing : fictionet_layer_ip.given.Routing} (stages : NativeStackConfigureStages before v4 n4 v6 n6 routing after)
    (source destination : U32) (tos : U8) (gateway : U32) : Prop :=
  ∃ hop,
    (HasNativeRedirect4 before.ip.host source destination tos gateway ∧
      Host.next_hop4_for_at (ipMem R MB) { before.ip.host with redirect4_set := false }
        source destination tos before.last_now = ok (some hop)) ∧
    Host.sends_from4 (ipMem R MB) stages.written source = ok true ∧
    fictionet_layer_ip.v4.on_arrival_net (ipMem R MB) stages.written gateway = ok true ∧
    fictionet_layer_ip.v4.broadcast_hop4 (ipMem R MB) stages.written gateway = ok false ∧
    Host.sends_from4 (ipMem R MB) stages.written gateway = ok false ∧
    Host.next_hop4_for_at (ipMem R MB) stages.written source destination tos before.last_now =
      ok (some hop) ∧
    Host.is_direct4 (ipMem R MB) stages.written source destination = ok false

theorem NativeStackConfigureStages.returned_redirect_of_original_iff {before after : Stack R MB}
    {v4 : Array Cidr4 8#usize} {n4 : Usize} {v6 : Array Cidr6 8#usize} {n6 : Usize}
    {routing : fictionet_layer_ip.given.Routing} (stages : NativeStackConfigureStages before v4 n4 v6 n6 routing after)
    (source destination : U32) (tos : U8) (gateway : U32) :
    HasNativeRedirect4 after.ip.host source destination tos gateway ↔
      stages.redirect_survives source destination tos gateway := by
  change (_ ∧ _ ∧ _ ∧ _ ∧ _) ↔ _
  rw [stages.returned_redirect_iff]
  simp only [NativeStackConfigureStages.redirect_survives, stages.captured_redirect_iff]

/-- Accepted public configuration checks the original active Redirect again.
An explicit or deferred refusal leaves the effective Redirect untouched. -/
theorem NativeInterfaceConfigureRun.returned_redirect_iff {before after : iface.InterfaceOf R MB}
    {requested : iface.Addressing} {deferred accepted : Bool}
    (step : NativeInterfaceConfigureRun before after requested deferred accepted)
    (source destination : U32) (tos : U8) (gateway : U32) :
    HasNativeRedirect4 after.stack.ip.host source destination tos gateway ↔
      if accepted then
        ∃ stages : NativeStackConfigureStages before.stack requested.v4 requested.n4
            requested.v6 requested.n6 requested.routing after.stack,
          stages.redirect_survives source destination tos gateway
      else HasNativeRedirect4 before.stack.ip.host source destination tos gateway := by
  cases accepted with
  | false =>
    rw [(stack_configure_native_refused step.native).1]
    rfl
  | true =>
    obtain ⟨actual⟩ := Stack_configure_native_stages step.native
    constructor
    · intro returned
      exact ⟨actual, (actual.returned_redirect_of_original_iff source destination tos gateway).1 returned⟩
    · rintro ⟨stages, survives⟩
      exact (stages.returned_redirect_of_original_iff source destination tos gateway).2 survives

end StackGlue.Poll
