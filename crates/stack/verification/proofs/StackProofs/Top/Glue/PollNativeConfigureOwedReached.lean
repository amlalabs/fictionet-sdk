import StackProofs.Acceptance.OnMemory
import StackProofs.Top.Glue.PollNativeConfigureOwedOrigins
import StackProofs.Top.Glue.PollNativeConfigureGateway

/-! The same host states passed to both native configuration rechecks. -/

open Aeneas Aeneas.Std Result fictionet_stack fictionet_layer_ip
open IpLayerWire IpLayerQueue IpLayerDropTo
open StackEffect.Tx (ipMem)

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

variable {R MB : Usize}

private def configured6RouteHost (installed : StackDifftest.StackHost R MB) :
    StackDifftest.StackHost R MB :=
  { installed with
    config := { installed.config with
      gateway6 := if installed.six.gateway != 0#u128 then installed.six.gateway else installed.six.router }
    last6 := (0#u128, 0#u128, none)
    last6_until := core.num.U64.MAX }

/-- The IPv6 address copy and both holds identify the full host at the
recheck boundary. An empty ring skips the check at that same host. -/
structure Configure6OwedStages (before after : StackEffect.StackIp R MB)
    (now : U64) (addresses : Slice Cidr6) (gateway : U128) where
  six : Configured6
  length : Usize
  preferred : StackDifftest.StackHost R MB
  installed : StackDifftest.StackHost R MB
  copy : Ip.configure6_loop addresses before.host.six before.host.six 0#usize = ok (six, length)
  preferredHeld : Host.hold6 (ipMem R MB)
    { before.host with six := { six with len := length, gateway }, v6_len := 0#usize } false = ok preferred
  installedHeld : Host.hold6 (ipMem R MB) preferred true = ok installed
  ring : installed.icmp = before.host.icmp
  checked :
    let routed := configured6RouteHost installed
    (routed.icmp.len = 0#usize ∧ after.host.icmp = routed.icmp) ∨
      (routed.icmp.len ≠ 0#usize ∧ ∃ checked,
        Host.revalidate_owed (ipMem R MB) routed now .V6 = ok checked ∧ after.host.icmp = checked.icmp)

def Configure6OwedStages.routed {before after : StackEffect.StackIp R MB}
    {now : U64} {addresses : Slice Cidr6} {gateway : U128}
    (stages : Configure6OwedStages before after now addresses gateway) : StackDifftest.StackHost R MB :=
  configured6RouteHost stages.installed

theorem configure6_owed_stages_of_run {before after : StackEffect.StackIp R MB}
    {now : U64} {addresses : Slice Cidr6} {gateway : U128}
    (run : Ip.configure6 (ipMem R MB) before now addresses gateway = ok after) :
    Nonempty (Configure6OwedStages before after now addresses gateway) := by
  unfold Ip.configure6 at run
  obtain ⟨⟨six, length⟩, copy, applied⟩ := Library.bind_ok_inv run
  obtain ⟨preferred, installed, held, heldAgain, ring, checked⟩ :=
    native_apply6_owed_stages (ipMem R MB) now applied
  exact ⟨⟨six, length, preferred, installed, copy, held, heldAgain, ring, checked⟩⟩

/-- The ordered route steps used by the native public configuration. Lookup
by an original ID identifies its returned frame, including the new hop, or
its actual removal. The IPv6 route host is built from the same address-copy
and hold results used by the entered configure call. -/
theorem NativeInterfaceConfigureRun.owed_reached {Id : Type} [BEq Id] [LawfulBEq Id]
    {before after : ifaceOn! lm R MB} {requested : iface.Addressing}
    {deferred accepted : Bool} (step : NativeInterfaceConfigureRun before after requested deferred accepted)
    (laws : MemLaws (ipMem R MB)) (pending : List (Id × StackBoundary.Frame))
    (owed : Owes (ipMem R MB) before.stack.ip.host.icmp (pending.map Prod.snd))
    (countBound : before.stack.ip.host.icmp.count.val + before.stack.ip.host.icmp.count.val ≤ Usize.max)
    (unique : (pending.map Prod.fst).Nodup) :
    ∃ survivors : List (Id × StackBoundary.Frame),
      Owes (ipMem R MB) after.stack.ip.host.icmp (survivors.map Prod.snd) ∧
      if accepted then
        ∃ stages : NativeStackConfigureStages (clocked before.stack) requested.v4 requested.n4
            requested.v6 requested.n6 requested.routing after.stack,
        ∃ six : Configure6OwedStages stages.gatewaySet
            stages.configuredV6 before.stack.last_now stages.valid6 requested.routing.gateway6,
        let v4 := nativeObservedHop (ipMem R MB) stages.gw.kept .V4
          (core.cmp.impls.OrdU64.max before.stack.last_now stages.gw.kept.now)
        let afterV4 := nativeOwedSurvivors v4 pending
        Owes (ipMem R MB) stages.gatewaySet.host.icmp (afterV4.map Prod.snd) ∧
        ((six.routed.icmp.len = 0#usize ∧ survivors = afterV4 ∧
            ∀ id, survivors.lookup id = (pending.lookup id).bind (recheckedOwedFrame v4)) ∨
          ∃ rechecked,
            six.routed.icmp.len ≠ 0#usize ∧
            Host.revalidate_owed (ipMem R MB) six.routed before.stack.last_now .V6 = ok rechecked ∧
            after.stack.ip.host.icmp = rechecked.icmp ∧
            let v6 := nativeObservedHop (ipMem R MB) six.routed .V6
              (core.cmp.impls.OrdU64.max before.stack.last_now six.routed.now)
            survivors = nativeOwedSurvivors v6 afterV4 ∧
            ∀ id, survivors.lookup id =
              ((pending.lookup id).bind (recheckedOwedFrame v4)).bind (recheckedOwedFrame v6))
      else survivors = pending := by
  cases accepted with
  | false =>
    have unchanged := (stack_configure_native_refused step.native).1
    exact ⟨pending, by rw [unchanged]; exact owed, rfl⟩
  | true =>
    obtain ⟨stages⟩ := Stack_configure_native_stages step.native
    obtain ⟨six⟩ := configure6_owed_stages_of_run stages.configure6
    let v4 := nativeObservedHop (ipMem R MB) stages.gw.kept .V4
      (core.cmp.impls.OrdU64.max before.stack.last_now stages.gw.kept.now)
    let afterV4 := nativeOwedSurvivors v4 pending
    have before4 := (stages.keeps_owed_before_recheck stages.gw)
    have owes4 : Owes (ipMem R MB) stages.gw.kept.icmp (pending.map Prod.snd) := by
      rw [before4]; exact owed
    have usable4 : stages.gw.kept.icmp.count.val + stages.gw.kept.icmp.count.val ≤ Usize.max := by
      rw [before4]; exact countBound
    have after4 : Owes (ipMem R MB) stages.gatewaySet.host.icmp (afterV4.map Prod.snd) :=
      native_revalidate_owed_occurrences_of_run (ipMem R MB) laws before.stack.last_now .V4 pending
        owes4 usable4 stages.recheckKept
    have v4Read := nativeOwedSurvivors_lookup v4 pending unique
    have v6Ring : six.routed.icmp = stages.gatewaySet.host.icmp := six.ring
    have returned := stages.returned_layers.2.1
    rcases six.checked with ⟨empty, kept⟩ | ⟨nonempty, rechecked, ran, ring⟩
    · refine ⟨afterV4, ?_, stages, six, after4, .inl ⟨empty, rfl, v4Read⟩⟩
      rw [returned, kept]
      change Owes (ipMem R MB) six.routed.icmp (afterV4.map Prod.snd)
      rwa [v6Ring]
    · have counts := (native_revalidate_owed_of_run (ipMem R MB) laws before.stack.last_now .V4 _
        owes4 usable4 stages.recheckKept).2.2.1
      have usable6 : six.routed.icmp.count.val + six.routed.icmp.count.val ≤ Usize.max := by
        rw [v6Ring, counts]; exact usable4
      let v6 := nativeObservedHop (ipMem R MB) six.routed .V6
        (core.cmp.impls.OrdU64.max before.stack.last_now six.routed.now)
      let survivors := nativeOwedSurvivors v6 afterV4
      have kept6 : Owes (ipMem R MB) rechecked.icmp (survivors.map Prod.snd) :=
        native_revalidate_owed_occurrences_of_run (ipMem R MB) laws before.stack.last_now .V6 afterV4
          (by rw [v6Ring]; exact after4) usable6 ran
      have returnedRing : after.stack.ip.host.icmp = rechecked.icmp :=
        (congrArg (fun state : StackEffect.StackIp R MB => state.host.icmp) returned).trans ring
      refine ⟨survivors, ?_, stages, six, after4, .inr ⟨rechecked, nonempty, ran, returnedRing, rfl, ?_⟩⟩
      · rwa [returnedRing]
      · intro id
        rw [nativeOwedSurvivors_lookup v6 afterV4 ((nativeOwedSurvivors_ids_sublist v4 pending).nodup unique), v4Read]

#print axioms configure6_owed_stages_of_run
#print axioms NativeInterfaceConfigureRun.owed_reached

end StackGlue.Poll
