import StackProofs.Top.Glue.PollNativeConfigureOwed

/-! The host actually read by the IPv6 owed check of an accepted configuration. -/

open Aeneas Aeneas.Std Result
open fictionet_stack fictionet_layer_ip IpLayerWire IpLayerQueue IpLayerDropTo
open StackEffect.Tx (ipMem)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}

/-- The IPv6 route reading uses the host after both held-address passes. -/
private def configured6RouteHost (host : StackDifftest.StackHost R MB) : StackDifftest.StackHost R MB :=
  { host with
    config := { host.config with
      gateway6 := if host.six.gateway != 0#u128 then host.six.gateway else host.six.router }
    last6 := (0#u128, 0#u128, none)
    last6_until := core.num.U64.MAX }

/-- The configure-six writer's input and both native address passes, through
the actual intermediate host on which a nonempty ring is checked. -/
structure NativeConfigureSixOwedRoute (before after : StackEffect.StackIp R MB)
    (now : U64) (addresses : Slice Cidr6) (gateway : U128)
    (routed : StackDifftest.StackHost R MB) : Prop where
  addressStages : ∃ six length preferred installed,
    Ip.configure6_loop addresses before.host.six before.host.six 0#usize = ok (six, length) ∧
    Host.hold6 (ipMem R MB) { before.host with
      six := { six with len := length, gateway }, v6_len := 0#usize } false = ok preferred ∧
    Host.hold6 (ipMem R MB) preferred true = ok installed ∧
    routed = configured6RouteHost installed
  sameRing : routed.icmp = before.host.icmp
  check : (routed.icmp.len = 0#usize ∧ after.host.icmp = routed.icmp) ∨
    (routed.icmp.len ≠ 0#usize ∧ ∃ checked,
      Host.revalidate_owed (ipMem R MB) routed now .V6 = ok checked ∧ after.host.icmp = checked.icmp)

/-- Read the operative IPv6 routing host of the same literal call. -/
theorem native_configure_six_owed_route {before after : StackEffect.StackIp R MB}
    {now : U64} {addresses : Slice Cidr6} {gateway : U128}
    (ran : Ip.configure6 (ipMem R MB) before now addresses gateway = ok after) :
    ∃ routed, NativeConfigureSixOwedRoute before after now addresses gateway routed := by
  unfold Ip.configure6 at ran
  obtain ⟨⟨six, length⟩, copied, applied⟩ := Library.bind_ok_inv ran
  obtain ⟨preferred, installed, first, second, sameRing, check⟩ :=
    native_apply6_owed_stages (ipMem R MB) now applied
  exact ⟨configured6RouteHost installed, ⟨six, length, preferred, installed, copied, first, second, rfl⟩,
    sameRing, check⟩

/-- An accepted stack configuration's IPv6 stage supplies the ordered physical
survivors, using exactly the route host exposed by its own configure-six call. -/
theorem NativeStackConfigureStages.owed_six_route
    {Id : Type} {before out : Stack R MB} {v4 : Array Cidr4 8#usize} {n4 : Usize}
    {v6 : Array Cidr6 8#usize} {n6 : Usize} {routing : fictionet_layer_ip.given.Routing}
    (stages : NativeStackConfigureStages before v4 n4 v6 n6 routing out)
    (laws : MemLaws (ipMem R MB)) (pending : List (Id × StackBoundary.Frame))
    (owed : Owes (ipMem R MB) stages.recheckedV4.icmp (pending.map Prod.snd))
    (countBound : stages.recheckedV4.icmp.count.val + stages.recheckedV4.icmp.count.val ≤ Usize.max) :
    ∃ routed results,
      NativeConfigureSixOwedRoute { stages.configured with host := stages.recheckedV4 }
        stages.configuredV6 before.last_now stages.valid6 routing.gateway6 routed ∧
      Owes (ipMem R MB) out.ip.host.icmp (results.map Prod.snd) ∧
      ((routed.icmp.len = 0#usize ∧ results = pending) ∨
        (routed.icmp.len ≠ 0#usize ∧ results = nativeOwedSurvivors
          (nativeObservedHop (ipMem R MB) routed .V6
            (core.cmp.impls.OrdU64.max before.last_now routed.now)) pending)) := by
  obtain ⟨routed, actual⟩ := native_configure_six_owed_route stages.configure6
  rcases actual.check with ⟨empty, returned⟩ | ⟨nonempty, checked, ran, returned⟩
  · refine ⟨routed, pending, actual, ?_, .inl ⟨empty, rfl⟩⟩
    rw [stages.returned_layers.2.1, returned, actual.sameRing]
    exact owed
  · have surviving := native_revalidate_owed_occurrences_of_run (ipMem R MB) laws
      before.last_now .V6 pending (by rw [actual.sameRing]; exact owed)
      (by rw [actual.sameRing]; exact countBound) ran
    refine ⟨routed, _, actual, ?_, .inr ⟨nonempty, rfl⟩⟩
    rw [stages.returned_layers.2.1, returned]
    exact surviving

#print axioms native_configure_six_owed_route
#print axioms NativeStackConfigureStages.owed_six_route

end StackGlue.Poll
