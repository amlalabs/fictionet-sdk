import StackProofs.Top.Glue.PollEntryNativeConfigureStages
import StackProofs.Top.Glue.PollNativeRetainedConfigureReadback
import StackProofs.Effect.Stack.InstallRoutes
import IpLayer.Lemmas.NativeApply6Owed

/-! The original owed queue follows both native family passes and the exact
returned Stack of one successful configuration call. -/

open Aeneas Aeneas.Std Result
open fictionet_stack fictionet_layer_ip IpLayerWire IpLayerQueue IpLayerDropTo
open StackEffect.Tx (ipMem)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}

private theorem configure_add4_keeps_owed {before after : StackDifftest.StackHost R MB}
    {cidr : Cidr4} {added : Bool} (run : Host.add4 (ipMem R MB) before cidr = ok (added, after)) :
    after.icmp = before.icmp := by
  unfold Host.add4 at run
  obtain ⟨⟨_, _⟩, _, run⟩ := Library.bind_ok_inv run
  cases limits : before.address_limits
  simp [limits] at run
  split at run
  · cases (Library.ok_pair_inj run).2
    rfl
  · iterate 6 obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    split at run
    · cases (Library.ok_pair_inj run).2
      rfl
    · obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      cases (Library.ok_pair_inj run).2
      rfl

private theorem configure_loop1_keeps_owed (addrs : Array Cidr4 8#usize) (len : Usize) :
    ∀ (fuel : Nat) (host : StackDifftest.StackHost R MB)
      (link : _) (broadcasts : Array U32 4#usize) (broadcastCount cursor : Usize) {out : _},
      len.val - cursor.val ≤ fuel →
      Stack.configure_loop1 addrs len host link broadcasts broadcastCount cursor = ok out →
      out.1.icmp = host.icmp := by
  intro fuel
  induction fuel using Nat.strong_induction_on with
  | h fuel ih =>
    intro host link broadcasts broadcastCount cursor out enough run
    rw [Stack.configure_loop1] at run
    split at run
    · rename_i active
      obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      obtain ⟨⟨added, afterAdd⟩, addedRun, run⟩ := Library.bind_ok_inv run
      obtain ⟨⟨after, broadcastNext, countNext, _⟩, prepared, run⟩ := Library.bind_ok_inv run
      obtain ⟨linkNext, _, run⟩ := Library.bind_ok_inv run
      obtain ⟨next, increment, run⟩ := Library.bind_ok_inv run
      have same : after = afterAdd := by
        cases added
        · exact (congrArg Prod.fst (Library.ok_inj prepared)).symm
        · simp only [↓reduceIte] at prepared
          obtain ⟨⟨assembled, _, _⟩, assembledRun, prepared⟩ := Library.bind_ok_inv prepared
          have reads : assembled = afterAdd := by
            split at assembledRun
            · obtain ⟨_, _, assembledRun⟩ := Library.bind_ok_inv assembledRun
              obtain ⟨⟨_, _⟩, _, assembledRun⟩ := Library.bind_ok_inv assembledRun
              exact (congrArg Prod.fst (Library.ok_inj assembledRun)).symm
            · exact (congrArg Prod.fst (Library.ok_inj assembledRun)).symm
          rw [← reads]
          exact (congrArg Prod.fst (Library.ok_inj prepared)).symm
      have nextVal : next.val = cursor.val + 1 := by
        obtain ⟨nextFound, increments, val⟩ := ok_of_spec
          (Usize.add_spec (x := cursor) (y := 1#usize) (by scalar_tac))
        have eq := Library.ok_inj (increment.symm.trans increments)
        exact eq ▸ val
      have less : len.val - next.val < fuel := by
        have activeVal : cursor.val < len.val := active
        rw [nextVal]
        omega
      exact (ih _ less after linkNext broadcastNext countNext next (Nat.le_refl _) run).trans
        ((congrArg (fun host : StackDifftest.StackHost R MB => host.icmp) same).trans
          (configure_add4_keeps_owed addedRun))
    · cases Library.ok_inj run
      rfl

theorem NativeStackConfigureStages.keeps_owed_before_recheck {before out : Stack R MB}
    {v4 : Array Cidr4 8#usize} {n4 : Usize} {v6 : Array Cidr6 8#usize} {n6 : Usize}
    {routing : Routing} (stages : NativeStackConfigureStages before v4 n4 v6 n6 routing out) :
    stages.keptRedirect.icmp = before.ip.host.icmp := by
  have took := native_configure_take_redirect4_readback
    (before := before) (after := { before with ip := { before.ip with host := stages.hostTaken } })
    stages.takeRedirect
  have tookFrame : stages.hostTaken.icmp = before.ip.host.icmp := by
    rcases took with ⟨_, _, hostEq⟩ | ⟨_, hostEq, _⟩
    · have queueEq := congrArg (fun host : StackDifftest.StackHost R MB => host.icmp) hostEq
      exact queueEq
    · have queueEq := congrArg (fun host : StackDifftest.StackHost R MB => host.icmp) hostEq
      exact queueEq
  have addrsFrame : stages.hostV4.icmp = stages.hostTaken.icmp :=
    configure_loop1_keeps_owed v4 stages.len4 stages.len4.val _ _ _ _ 0#usize
      (by simp) stages.address4
  obtain ⟨_, _, _, _, routeRun, _⟩ := StackEffect.install_routes_readback
    { stages.hostV4 with config := { stages.hostV4.config with gateway4 := routing.gateway4 } } routing
  have routeEq := Library.ok_inj (stages.routes.symm.trans routeRun)
  have routeFrame : stages.routed.icmp = stages.hostV4.icmp := by
    rw [routeEq]
    rfl
  obtain ⟨_, _, configured⟩ := native_configured_readback
    (before := { before with ip := { before.ip with host := stages.routed } })
    (after := { before with ip := stages.configured }) stages.configureIp
  have configuredFrame : stages.configured.host.icmp = stages.routed.icmp :=
    congrArg (fun ip : StackEffect.StackIp R MB => ip.host.icmp) configured
  have kept := native_configure_keep_redirect4_readback
    (before := { before with ip := stages.configured })
    (after := { before with ip := { before.ip with host := stages.keptRedirect } }) stages.keepRedirect
  have keptFrame : stages.keptRedirect.icmp = stages.configured.host.icmp := by
    rcases kept with unchanged | ⟨_, _, _, _, _, _, updated⟩
    · exact congrArg (fun host : StackDifftest.StackHost R MB => host.icmp) unchanged
    · have queueEq := congrArg (fun host : StackDifftest.StackHost R MB => host.icmp) updated
      exact queueEq
  exact keptFrame.trans (configuredFrame.trans (routeFrame.trans (addrsFrame.trans tookFrame)))

/-- A successful Stack.configure rechecks the original owed messages through
IPv4 and then IPv6 on the same actual return. The ring retains the original IDs
in the surviving FIFO order. -/
theorem stack_configure_owed_occurrences_of_run {Id : Type} {before out : Stack R MB}
    {v4 : Array Cidr4 8#usize} {n4 : Usize} {v6 : Array Cidr6 8#usize} {n6 : Usize}
    {routing : Routing} (laws : MemLaws (ipMem R MB))
    (pending : List (Id × StackBoundary.Frame))
    (owed : Owes (ipMem R MB) before.ip.host.icmp (pending.map Prod.snd))
    (countBound : before.ip.host.icmp.count.val + before.ip.host.icmp.count.val ≤ Usize.max)
    (run : Stack.configure before v4 n4 v6 n6 routing = ok (true, out)) :
    ∃ (stages : NativeStackConfigureStages before v4 n4 v6 n6 routing out)
      (survivors : List (Id × StackBoundary.Frame)),
      let afterV4 := nativeOwedSurvivors
        (nativeObservedHop (ipMem R MB) stages.keptRedirect .V4
          (core.cmp.impls.OrdU64.max before.last_now stages.keptRedirect.now)) pending
      Owes (ipMem R MB) stages.recheckedV4.icmp (afterV4.map Prod.snd) ∧
      Owes (ipMem R MB) out.ip.host.icmp (survivors.map Prod.snd) ∧
      ((stages.recheckedV4.icmp.len = 0#usize ∧ survivors = afterV4) ∨
        ∃ routed rechecked : StackDifftest.StackHost R MB,
          routed.icmp = stages.recheckedV4.icmp ∧ routed.icmp.len ≠ 0#usize ∧
          Host.revalidate_owed (ipMem R MB) routed before.last_now .V6 = ok rechecked ∧
          out.ip.host.icmp = rechecked.icmp ∧
          survivors = nativeOwedSurvivors (nativeObservedHop (ipMem R MB) routed .V6
            (core.cmp.impls.OrdU64.max before.last_now routed.now)) afterV4) := by
  obtain ⟨stages⟩ := Stack_configure_native_stages run
  have precheck := stages.keeps_owed_before_recheck
  have owesV4 := native_revalidate_owed_occurrences_of_run (ipMem R MB) laws before.last_now .V4 pending
    (by rw [precheck]; exact owed) (by rw [precheck]; exact countBound) stages.recheckV4
  have hostV4 := native_revalidate_owed_of_run (ipMem R MB) laws before.last_now .V4 _
    (show Owes (ipMem R MB) stages.keptRedirect.icmp (pending.map Prod.snd) by
      rw [precheck]; exact owed)
    (by rw [precheck]; exact countBound) stages.recheckV4
  have count := hostV4.2.2.1
  have countV6 : stages.recheckedV4.icmp.count.val + stages.recheckedV4.icmp.count.val ≤ Usize.max := by
    rw [count, precheck]
    exact countBound
  obtain ⟨survivors, owesV6, receipt⟩ := native_configure6_owed_occurrences
    (ipMem R MB) laws before.last_now stages.valid6 routing.gateway6 _ owesV4 countV6 stages.configure6
  exact ⟨stages, survivors, owesV4, by rw [stages.returned_layers.2.1]; exact owesV6, by
    rw [stages.returned_layers.2.1]
    exact receipt⟩

end StackGlue.Poll
