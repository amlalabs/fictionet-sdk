import StackProofs.Top.Glue.PollNativeIpAdmissionPass
import StackProofs.Top.Glue.PollNativeIpAdmissionStack
import StackProofs.Top.Glue.PollNativeIpAdmissionCounts
import StackProofs.Top.Glue.PollNativeConfigureOwed
import StackProofs.Top.Glue.PollNativeConfigureOwedReached
import IpLayer.Lemmas.NativeApply6Owed

/-! `Stack::configure` rechecks the owed IPv4 messages at the host it has after the
IPv4 addresses, the routes and the Redirect, and the owed IPv6 messages at the host
it has after the IPv6 addresses and the router. Each check is the same as one at the
host it returns. -/

open Aeneas Aeneas.Std Result
open fictionet_stack fictionet_layer_ip IpLayerWire IpLayerHost IpLayerQueue
open StackEffect.Tx (ipMem)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}

/-- The host at which a run of `configure6` rechecks the owed IPv6 messages. -/
structure NativeConfigure6Recheck (before after : StackEffect.StackIp R MB) (now : U64)
    (routed : StackDifftest.StackHost R MB) : Prop where
  ring : routed.icmp = before.host.icmp
  clock : routed.now = before.host.now
  fits : routed.v6_len.val ≤ 4
  count4 : routed.v4_len = before.host.v4_len
  returnedCounts : after.host.v4_len = routed.v4_len ∧ after.host.v6_len = routed.v6_len
  /-- The reading there is the reading of the returned host. -/
  reading : ipAdmissionView routed = ipAdmissionView after.host
  /-- The check ran there, or nothing was owed. -/
  ran : (before.host.icmp.len = 0#usize ∧ after.host.icmp = routed.icmp) ∨
    (before.host.icmp.len ≠ 0#usize ∧ ∃ rechecked,
      Host.revalidate_owed (ipMem R MB) routed now .V6 = ok rechecked ∧
        after.host.icmp = rechecked.icmp)

/-- The recheck writes the ring only. -/
theorem revalidate_ring_only {host after : StackDifftest.StackHost R MB} {now : U64}
    {family : reasm.Version} (run : Host.revalidate_owed (ipMem R MB) host now family = ok after) :
    after = { host with icmp := after.icmp } := by
  unfold Host.revalidate_owed at run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨⟨_, _, _, _, _, _⟩, _, run⟩ := Library.bind_ok_inv run
  rw [← Library.ok_inj run]

theorem native_configure6_recheck_stages {before after : StackEffect.StackIp R MB} {now : U64}
    {addresses : Slice Cidr6} {gateway : U128}
    (run : Ip.configure6 (ipMem R MB) before now addresses gateway = ok after) :
    ∃ stages : Configure6OwedStages before after now addresses gateway,
      NativeConfigure6Recheck before after now stages.routed ∧
      ∃ checked, (Host.revalidate_owed (ipMem R MB) stages.routed now .V6 = ok checked ∨
          (stages.routed.icmp.len = 0#usize ∧ checked = stages.routed)) ∧
        after.host = { checked with six := { checked.six with
          changes := core.num.U64.wrapping_add checked.six.changes 1#u64 } } := by
  unfold Ip.configure6 at run
  obtain ⟨⟨six, places⟩, copy, run⟩ := Library.bind_ok_inv run
  unfold Ip.apply6 at run
  obtain ⟨preferred, prefers, run⟩ := Library.bind_ok_inv run
  obtain ⟨installed, installs, run⟩ := Library.bind_ok_inv run
  have fits := native_hold6_fits (native_hold6_fits (by exact Nat.zero_le 4) prefers) installs
  have installedFrame := IpLayerDropTo.native_hold6_address_frame (ipMem R MB) installs
  rw [IpLayerDropTo.native_hold6_address_frame (ipMem R MB) prefers] at installedFrame
  obtain ⟨gateway6, choice, run⟩ := Library.bind_ok_inv run
  have chosen : gateway6 = if installed.six.gateway != 0#u128 then installed.six.gateway else installed.six.router := by
    split at choice <;> rename_i is <;> rw [← Library.ok_inj choice] <;> simp only [is, ↓reduceIte, Bool.false_eq_true]
  obtain ⟨rechecked, recheck, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, counting, returned⟩ := Library.bind_ok_inv run
  have afterEq := (Library.ok_inj returned).symm
  let routed : StackDifftest.StackHost R MB := { installed with
    config := { installed.config with gateway6 := gateway6 },
    last6 := (0#u128, 0#u128, none), last6_until := core.num.U64.MAX }
  have ring : routed.icmp = before.host.icmp := by
    change installed.icmp = _
    rw [installedFrame]
  have clock : routed.now = before.host.now := by
    change installed.now = _
    rw [installedFrame]
  have length : installed.icmp.len = before.host.icmp.len := congrArg icmp.Icmp.len ring
  have count4 : routed.v4_len = before.host.v4_len := by
    change installed.v4_len = _
    rw [installedFrame]
  have ringOnly : rechecked = { routed with icmp := rechecked.icmp } := by
    split at recheck
    · exact revalidate_ring_only recheck
    · rw [← Library.ok_inj recheck]
  have facts : NativeConfigure6Recheck before after now routed := by
    refine ⟨ring, clock, fits, count4, ?_, ?_, ?_⟩
    · rw [afterEq, ringOnly]
      exact ⟨rfl, rfl⟩
    · rw [afterEq, ringOnly]
      rfl
    · split at recheck
      · rename_i owes
        refine .inr ⟨fun none_ => ?_, rechecked, recheck, by rw [afterEq]⟩
        rw [length, none_] at owes
        exact Bool.false_ne_true owes
      · rename_i empty
        refine .inl ⟨?_, by rw [afterEq, ← Library.ok_inj recheck]⟩
        rw [← length]
        exact UScalar.eq_of_val_eq (by simpa using empty)
  have route : routed = { installed with
      config := { installed.config with
        gateway6 := if installed.six.gateway != 0#u128 then installed.six.gateway else installed.six.router }
      last6 := (0#u128, 0#u128, none), last6_until := core.num.U64.MAX } := by
    simp only [routed, chosen]
  let stages : Configure6OwedStages before after now addresses gateway :=
    { six, length := places, preferred, installed, copy, preferredHeld := prefers, installedHeld := installs, ring
      checked := by
        have ran := facts.ran
        rw [← ring] at ran
        rw [route] at ran
        exact ran }
  have last : Host.revalidate_owed (ipMem R MB) routed now .V6 = ok rechecked ∨
      (routed.icmp.len = 0#usize ∧ rechecked = routed) := by
    split at recheck
    · exact .inl recheck
    · rename_i empty
      exact .inr ⟨UScalar.eq_of_val_eq (by simpa using empty), (Library.ok_inj recheck).symm⟩
  have counted : after.host = { rechecked with six := { rechecked.six with
      changes := core.num.U64.wrapping_add rechecked.six.changes 1#u64 } } := by
    rw [afterEq, ← Library.ok_inj counting]
  rw [route] at facts last
  exact ⟨stages, facts, rechecked, last, counted⟩

theorem native_configure6_recheck {before after : StackEffect.StackIp R MB} {now : U64}
    {addresses : Slice Cidr6} {gateway : U128}
    (run : Ip.configure6 (ipMem R MB) before now addresses gateway = ok after) :
    ∃ routed, NativeConfigure6Recheck before after now routed := by
  obtain ⟨stages, facts, _⟩ := native_configure6_recheck_stages run
  exact ⟨stages.routed, facts⟩


/-- The host at which the IPv4 recheck of `configure` ran reads for IPv4 as the
returned host does: the two differ only in the IPv6 addresses and router. -/
theorem NativeStackConfigureStages.reading4 {before out : Stack R MB}
    {v4 : Array Cidr4 8#usize} {n4 : Usize} {v6 : Array Cidr6 8#usize} {n6 : Usize}
    {routing : fictionet_layer_ip.given.Routing} (stages : NativeStackConfigureStages before v4 n4 v6 n6 routing out)
    (clock : U64) :
    (ipAdmissionView stages.keptRedirect).recheck .V4 clock =
      (ipAdmissionView out.ip.host).recheck .V4 clock := by
  have rechecked := revalidate_ring_only stages.recheckV4
  have configured := IpLayerDropTo.native_configure6_field_frame (ipMem R MB) before.last_now
    stages.valid6 routing.gateway6 stages.configure6
  have same : ipAdmissionView out.ip.host = { ipAdmissionView stages.keptRedirect with
      config := { stages.keptRedirect.config with gateway6 := stages.configuredV6.host.config.gateway6 }
      addresses6 := (ipAdmissionView stages.configuredV6.host).addresses6 } := by
    rw [stages.returned_layers.2.1, configured, rechecked]
    rfl
  rw [same]
  exact (IpAdmissionView.recheck_v4_ignores6 (ipAdmissionView stages.keptRedirect) _
    (ipAdmissionView stages.keptRedirect).routes6 _ clock).symm

private def lengths (host : StackDifftest.StackHost R MB) : Usize × Usize := (host.v4_len, host.v6_len)

/-- The IPv4 recheck of `configure` runs on a host with at most four IPv4 addresses, with
the IPv6 addresses it had before, and at the clock it had before. -/
theorem NativeStackConfigureStages.recheck4_host {before out : Stack R MB}
    {v4 : Array Cidr4 8#usize} {n4 : Usize} {v6 : Array Cidr6 8#usize} {n6 : Usize}
    {routing : fictionet_layer_ip.given.Routing} (stages : NativeStackConfigureStages before v4 n4 v6 n6 routing out) :
    stages.keptRedirect.v4_len.val ≤ 4 ∧ stages.keptRedirect.v6_len = before.ip.host.v6_len ∧
      stages.keptRedirect.now = before.ip.host.now := by
  have took := native_configure_take_redirect4_readback
    (before := before) (after := { before with ip := { before.ip with host := stages.hostTaken } })
    stages.takeRedirect
  have takenLen : stages.hostTaken.v6_len = before.ip.host.v6_len := by
    rcases took with ⟨_, _, hostEq⟩ | ⟨_, hostEq, _⟩
    · have projected := congrArg (fun host : StackDifftest.StackHost R MB => host.v6_len) hostEq
      exact projected
    · have projected := congrArg (fun host : StackDifftest.StackHost R MB => host.v6_len) hostEq
      exact projected
  have added := native_configure_loop1_fits (by exact Nat.zero_le 4) stages.address4
  obtain ⟨_, _, _, _, routeRun, _⟩ := StackEffect.install_routes_readback
    { stages.hostV4 with config := { stages.hostV4.config with gateway4 := routing.gateway4 } } routing
  have routeEq := Library.ok_inj (stages.routes.symm.trans routeRun)
  have routed : lengths stages.routed = lengths stages.hostV4 := by rw [routeEq]; rfl
  obtain ⟨_, _, configured⟩ := native_configured_readback
    (before := { before with ip := { before.ip with host := stages.routed } })
    (after := { before with ip := stages.configured }) stages.configureIp
  have configuredLen : lengths stages.configured.host = lengths stages.routed :=
    congrArg (fun ip : StackEffect.StackIp R MB => lengths ip.host) configured
  have kept := native_configure_keep_redirect4_readback
    (before := { before with ip := stages.configured })
    (after := { before with ip := { before.ip with host := stages.keptRedirect } }) stages.keepRedirect
  have keptLen : lengths stages.keptRedirect = lengths stages.configured.host := by
    rcases kept with unchanged | ⟨_, _, _, _, _, _, _, updated⟩
    · have projected := congrArg lengths unchanged
      exact projected
    · have projected := congrArg lengths updated
      exact projected
  have same := keptLen.trans (configuredLen.trans routed)
  have same4 : stages.keptRedirect.v4_len = stages.hostV4.v4_len := congrArg Prod.fst same
  have same6 : stages.keptRedirect.v6_len = stages.hostV4.v6_len := congrArg Prod.snd same
  refine ⟨by rw [same4]; exact added.1, same6.trans (added.2.trans takenLen), ?_⟩
  have returned := (stages.keeps_learned_mtu).2.2.2.2.2
  have rechecked := revalidate_ring_only stages.recheckV4
  have clock4 : stages.recheckedV4.now = stages.keptRedirect.now := by
    have projected := congrArg (fun host : StackDifftest.StackHost R MB => host.now) rechecked
    exact projected
  have configured6 := IpLayerDropTo.native_configure6_field_frame (ipMem R MB) before.last_now
    stages.valid6 routing.gateway6 stages.configure6
  have clock6 : stages.configuredV6.host.now = stages.recheckedV4.now :=
    congrArg (fun ip : StackEffect.StackIp R MB => ip.host.now) configured6
  rw [← returned, stages.returned_layers.2.1, clock6, clock4]

/-- A `configure` that answers true. The ring on return holds exactly the messages the
returned host's reading keeps at the later of the two clocks, each with its name, its octets
and its order. The two stages at which the native checks ran are given, each with its own
equality to the returned reading for its family. -/
theorem stack_configure_admission {Id : Type} {before out : Stack R MB}
    {v4 : Array Cidr4 8#usize} {n4 : Usize} {v6 : Array Cidr6 8#usize} {n6 : Usize}
    {routing : fictionet_layer_ip.given.Routing} (laws : MemLaws (ipMem R MB)) (fits6 : before.ip.host.v6_len.val ≤ 4)
    (pending : List (Id × StackBoundary.Frame))
    (owed : Owes (ipMem R MB) before.ip.host.icmp (pending.map Prod.snd))
    (countBound : before.ip.host.icmp.count.val + before.ip.host.icmp.count.val ≤ Usize.max)
    (run : Stack.configure before v4 n4 v6 n6 routing = ok (true, out)) :
    let clock := core.cmp.impls.OrdU64.max before.last_now before.ip.host.now
    ∃ (stages : NativeStackConfigureStages before v4 n4 v6 n6 routing out)
      (routed6 : StackDifftest.StackHost R MB),
      NativeConfigure6Recheck { stages.configured with host := stages.recheckedV4 } out.ip
        before.last_now routed6 ∧
      stages.keptRedirect.icmp = before.ip.host.icmp ∧
      stages.keptRedirect.now = before.ip.host.now ∧ routed6.now = before.ip.host.now ∧
      (∀ at_, (ipAdmissionView stages.keptRedirect).recheck .V4 at_ =
        (ipAdmissionView out.ip.host).recheck .V4 at_) ∧
      ipAdmissionView routed6 = ipAdmissionView out.ip.host ∧
      Owes (ipMem R MB) stages.recheckedV4.icmp ((IpAdmissionView.survivors
        ((ipAdmissionView out.ip.host).recheck .V4 clock) pending).map Prod.snd) ∧
      Owes (ipMem R MB) out.ip.host.icmp ((IpAdmissionView.survivors
        ((ipAdmissionView out.ip.host).recheckBoth clock) pending).map Prod.snd) := by
  intro clock
  obtain ⟨stages⟩ := Stack_configure_native_stages run
  obtain ⟨routed6, there⟩ := native_configure6_recheck stages.configure6
  have precheck := stages.keeps_owed_before_recheck
  have reading4 := stages.reading4
  obtain ⟨fits4, len6, clock4⟩ := stages.recheck4_host
  have rechecked4 := revalidate_ring_only stages.recheckV4
  have after4 : stages.recheckedV4.now = stages.keptRedirect.now := by
    have projected := congrArg (fun host : StackDifftest.StackHost R MB => host.now) rechecked4
    exact projected
  have count4 : stages.recheckedV4.v4_len = stages.keptRedirect.v4_len := by
    have projected := congrArg (fun host : StackDifftest.StackHost R MB => host.v4_len) rechecked4
    exact projected
  have reads4 := ipAdmissionView_reads stages.keptRedirect fits4 (by rw [len6]; exact fits6)
  obtain ⟨host4, run4, _, places4, _, _, owes4, _⟩ :=
    reads4.recheck_run laws before.last_now .V4 pending (by rw [precheck]; exact owed)
      (by rw [precheck]; exact countBound)
  obtain rfl := Library.ok_inj (run4.symm.trans stages.recheckV4)
  rw [clock4, reading4] at owes4
  refine ⟨stages, routed6, ⟨there.ring, there.clock, there.fits, there.count4,
      by rw [stages.returned_layers.2.1]; exact there.returnedCounts,
      by rw [stages.returned_layers.2.1]; exact there.reading,
      by rw [stages.returned_layers.2.1]; exact there.ran⟩, precheck, clock4, ?_, reading4,
    by rw [stages.returned_layers.2.1]; exact there.reading, owes4, ?_⟩
  · exact there.clock.trans (after4.trans clock4)
  · have clock6 : routed6.now = before.ip.host.now :=
      there.clock.trans (after4.trans clock4)
    have both : IpAdmissionView.survivors ((ipAdmissionView out.ip.host).recheck .V6 clock)
        (IpAdmissionView.survivors ((ipAdmissionView out.ip.host).recheck .V4 clock) pending) =
        IpAdmissionView.survivors ((ipAdmissionView out.ip.host).recheckBoth clock) pending := by
      rw [IpAdmissionView.survivors_then]
      exact congrArg (IpAdmissionView.survivors · pending)
        (funext fun frame => (ipAdmissionView out.ip.host).recheck_both clock frame)
    rw [← both, stages.returned_layers.2.1]
    rcases there.ran with ⟨empty, ring⟩ | ⟨_, rechecked, recheck, ring⟩
    · have nothing : IpAdmissionView.survivors ((ipAdmissionView out.ip.host).recheck .V4 clock)
          pending = [] := by
        have length := owes4.frames_len
        rw [show stages.recheckedV4.icmp.len = 0#usize from empty] at length
        exact List.map_eq_nil_iff.mp (List.eq_nil_of_length_eq_zero length)
      rw [stages.returned_layers.2.1] at nothing owes4
      rw [nothing] at owes4 ⊢
      rw [ring, there.ring]
      exact owes4
    · have four6 : routed6.v4_len.val ≤ 4 := by
        rw [there.count4, show stages.recheckedV4.v4_len = _ from count4]
        exact fits4
      have reads6 := ipAdmissionView_reads routed6 four6 there.fits
      obtain ⟨host6, run6, _, _, _, _, owes6, _⟩ :=
        reads6.recheck_run laws before.last_now .V6 _ (by rw [there.ring]; exact owes4)
          (by rw [there.ring, show stages.recheckedV4.icmp.count = _ from places4, precheck]; exact countBound)
      obtain rfl := Library.ok_inj (run6.symm.trans recheck)
      rw [clock6, show ipAdmissionView routed6 = ipAdmissionView out.ip.host by
        rw [stages.returned_layers.2.1]; exact there.reading] at owes6
      rw [ring, ← stages.returned_layers.2.1]
      exact owes6

#print axioms native_configure6_recheck
#print axioms NativeStackConfigureStages.reading4
#print axioms NativeStackConfigureStages.recheck4_host
#print axioms stack_configure_admission

end StackGlue.Poll
