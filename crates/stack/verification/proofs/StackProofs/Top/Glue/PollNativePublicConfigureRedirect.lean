import StackProofs.Acceptance.OnMemory
import StackProofs.Top.Glue.PollNativeConfigureRedirect
import StackProofs.Top.Glue.PollNativePublicConfigure

/-! Follow an IPv4 Redirect from the actual public configure input to its return. -/

open Aeneas Aeneas.Std Result
open _root_.Ip.Calls (IpMemory)
open fictionet_stack fictionet_layer_ip
open StackEffect.Tx (ipMem)

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

variable {im : IpMemory}

/-- The exact effective Redirect key and its gateway on this native host. -/
def HasNativeRedirect4 (host : StackDifftest.StackHost im)
    (source destination : U32) (tos : U8) (gateway : U32) : Prop :=
  host.redirect4_set = true ∧ host.redirect4_src = source ∧
    host.redirect4_dst = destination ∧ host.redirect4_tos = tos ∧ host.redirect4_gw = gateway

theorem redirOf_some {host : StackDifftest.StackHost im} (r : U32 × U32 × U8 × U32) :
    IpLayerHost.redirOf host = some r ↔ HasNativeRedirect4 host r.1 r.2.1 r.2.2.1 r.2.2.2 := by
  obtain ⟨_, _, _, _⟩ := r
  simp [IpLayerHost.redirOf, HasNativeRedirect4]

theorem NativeStackConfigureStages.captured_redirect_iff {before after : stackOn! lm im}
    {v4 : Array Cidr4 8#usize} {n4 : Usize} {v6 : Array Cidr6 8#usize} {n6 : Usize}
    {routing : fictionet_layer_ip.given.Routing} (stages : NativeStackConfigureStages before v4 n4 v6 n6 routing after)
    (source destination : U32) (tos : U8) (gateway router : U32) :
    stages.redirect = some ⟨source, destination, tos, gateway, router⟩ ↔
      HasNativeRedirect4 before.ip.host source destination tos gateway ∧
      before.ip.host.redirect4_router = router ∧
      Host.routes4_by (ipMem im) { before.ip.host with redirect4_set := false } router destination
        before.last_now = ok true := by
  have taken := native_configure_take_redirect4_readback
    (before := before) (after := { before with ip := { before.ip with host := stages.hostTaken } })
    stages.takeRedirect
  rcases taken with ⟨inactive, learned, _⟩ | ⟨active, disabled, routed, gives, learned⟩
  · simp [HasNativeRedirect4, inactive, learned]
  · change stages.hostTaken = _ at disabled
    change Host.routes4_by _ stages.hostTaken _ _ _ = _ at gives
    rw [disabled] at gives
    rw [learned]
    constructor
    · intro same
      cases routed with
      | false => cases same
      | true =>
        cases same
        exact ⟨⟨active, rfl, rfl, rfl, rfl⟩, rfl, gives⟩
    · rintro ⟨⟨_, rfl, rfl, rfl, rfl⟩, rfl, yes⟩
      cases Library.ok_inj (gives.symm.trans yes)
      rfl

/-- The Redirect held before stands after: before and after, at the configuration's clock, the routes give the router in
whose place it stands, and on the host with the new gateway written it passes the other checks of
`Host.keep_redirect4`. -/
def NativeStackConfigureStages.redirect_survives {before after : stackOn! lm im}
    {v4 : Array Cidr4 8#usize} {n4 : Usize} {v6 : Array Cidr6 8#usize} {n6 : Usize}
    {routing : fictionet_layer_ip.given.Routing} (stages : NativeStackConfigureStages before v4 n4 v6 n6 routing after)
    (source destination : U32) (tos : U8) (gateway : U32) : Prop :=
  HasNativeRedirect4 before.ip.host source destination tos gateway ∧
    Host.routes4_by (ipMem im) { before.ip.host with redirect4_set := false } before.ip.host.redirect4_router
      destination before.last_now = ok true ∧
    Host.sends_from4 (ipMem im) stages.written source = ok true ∧
    fictionet_layer_ip.v4.on_arrival_net (ipMem im) stages.written gateway = ok true ∧
    fictionet_layer_ip.v4.broadcast_hop4 (ipMem im) stages.written gateway = ok false ∧
    Host.sends_from4 (ipMem im) stages.written gateway = ok false ∧
    Host.routes4_by (ipMem im) stages.written before.ip.host.redirect4_router destination before.last_now = ok true ∧
    Host.is_direct4 (ipMem im) stages.written source destination = ok false

theorem NativeStackConfigureStages.returned_redirect_of_original_iff {before after : stackOn! lm im}
    {v4 : Array Cidr4 8#usize} {n4 : Usize} {v6 : Array Cidr6 8#usize} {n6 : Usize}
    {routing : fictionet_layer_ip.given.Routing} (stages : NativeStackConfigureStages before v4 n4 v6 n6 routing after)
    (source destination : U32) (tos : U8) (gateway : U32) :
    HasNativeRedirect4 after.ip.host source destination tos gateway ↔
      stages.redirect_survives source destination tos gateway := by
  change (_ ∧ _ ∧ _ ∧ _ ∧ _) ↔ _
  rw [stages.returned_redirect_iff]
  simp only [NativeStackConfigureStages.redirect_survives, stages.captured_redirect_iff, and_assoc, exists_and_left,
    exists_eq_left']

/-- Accepted public configuration checks the original active Redirect again.
An explicit or deferred refusal leaves the effective Redirect untouched. -/
theorem NativeInterfaceConfigureRun.returned_redirect_iff {before after : ifaceOn! lm im}
    {requested : iface.Addressing} {deferred accepted : Bool}
    (step : NativeInterfaceConfigureRun before after requested deferred accepted)
    (source destination : U32) (tos : U8) (gateway : U32) :
    HasNativeRedirect4 after.stack.ip.host source destination tos gateway ↔
      if accepted then
        ∃ stages : NativeStackConfigureStages (clocked before.stack) requested.v4 requested.n4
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
