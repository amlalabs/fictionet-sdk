import StackProofs.Top.Glue.PollPublicReassemblyTimeoutReachedReceive
import StackProofs.Top.Glue.PollEntryNativeConfigureStages
import StackProofs.Top.Glue.PollNativeSetGateway4Stages

/-! # Configuration keeps the times

`configure` changes addresses, routes, the Redirect and the messages owed. No stage of it writes the
reassembly table, the identification table, the setting or IP's clock. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open LinkLayerState
open StackEffect.Tx (ipMem)

set_option autoImplicit false

namespace StackGlue.Poll

theorem host_add4_kept {R MB : Usize}
    {h h' : StackIpHost R MB} {cidr : fictionet_layer_ip.Cidr4} {b : Bool}
    (ha : fictionet_layer_ip.Host.add4 (ipMem R MB) h cidr = ok (b, h')) : HostKept h h' := by
  rw [IpEffect.add4_eq] at ha
  obtain ⟨⟨_, _⟩, -, ha⟩ := Library.bind_ok_inv ha
  simp only [Std.uncurry_apply_pair] at ha
  split at ha
  · cases (Library.ok_pair_inj ha).2; exact HostKept.refl _
  · iterate 4 obtain ⟨_, -, ha⟩ := Library.bind_ok_inv ha
    obtain ⟨valid, -, ha⟩ := Library.bind_ok_inv ha
    cases valid with
    | true => cases (Library.ok_pair_inj ha).2; exact HostKept.refl _
    | false =>
      obtain ⟨_, -, ha⟩ := Library.bind_ok_inv ha
      cases (Library.ok_pair_inj ha).2; exact HostKept.refl _

theorem install_routes_kept {R MB : Usize}
    {h h' : StackIpHost R MB} {routing : fictionet_layer_ip.given.Routing}
    (hi : install_routes h routing = ok h') : HostKept h h' := by
  have hadd4 : ∀ {a b : StackIpHost R MB} {r okB},
      fictionet_layer_ip.Host.add_route4 (ipMem R MB) a r = ok (okB, b) → HostKept a b := by
    intro a b r okB ha
    unfold fictionet_layer_ip.Host.add_route4 at ha
    obtain ⟨⟨places, back⟩, -, ha⟩ := Library.bind_ok_inv ha
    simp only [Std.uncurry_apply_pair] at ha
    change (if ((a.routes4_len >= Slice.len places) || (a.routes4_len >= a.route_limits.1)) = true
      then ok (false, { a with routes4 := back places })
      else do
        let places1 ← Slice.update places a.routes4_len r
        let i2 ← a.routes4_len + 1#usize
        ok (true,
          { a with
            last4 := (0#u32, none), routes4_len := i2,
            last4_until := core.num.U64.MAX, routes4 := back places1 })) = ok (okB, b) at ha
    split at ha
    · cases (Library.ok_pair_inj ha).2; exact HostKept.refl _
    · iterate 2 obtain ⟨_, -, ha⟩ := Library.bind_ok_inv ha
      cases (Library.ok_pair_inj ha).2; exact HostKept.refl _
  have hadd6 : ∀ {a b : StackIpHost R MB} {r okB},
      fictionet_layer_ip.Host.add_route6 (ipMem R MB) a r = ok (okB, b) → HostKept a b := by
    intro a b r okB ha
    unfold fictionet_layer_ip.Host.add_route6 at ha
    obtain ⟨⟨places, back⟩, -, ha⟩ := Library.bind_ok_inv ha
    simp only [Std.uncurry_apply_pair] at ha
    change (if ((a.routes6_len >= Slice.len places) || (a.routes6_len >= a.route_limits.2)) = true
      then ok (false, { a with routes6 := back places })
      else do
        let places1 ← Slice.update places a.routes6_len r
        let i2 ← a.routes6_len + 1#usize
        ok (true,
          { a with
            last6 := (0#u128, 0#u128, none), routes6_len := i2,
            last6_until := core.num.U64.MAX, routes6 := back places1 })) = ok (okB, b) at ha
    split at ha
    · cases (Library.ok_pair_inj ha).2; exact HostKept.refl _
    · iterate 2 obtain ⟨_, -, ha⟩ := Library.bind_ok_inv ha
      cases (Library.ok_pair_inj ha).2; exact HostKept.refl _
  have hloop0 : ∀ (a : StackIpHost R MB) at_ res,
      install_routes_loop0 a routing at_ = ok res → HostKept a res.1 := by
    apply install_routes_loop0.fixpoint_induct
      (motive := fun f => ∀ a at_ res, f a at_ = ok res → HostKept a res.1)
    · exact Loop.answers_admissible2 _
    · intro f ih a at_ res hl
      dsimp only at hl
      split at hl
      · obtain ⟨_, -, hl⟩ := Library.bind_ok_inv hl
        obtain ⟨⟨_, a1⟩, ha, hl⟩ := Library.bind_ok_inv hl
        simp only [Std.uncurry_apply_pair] at hl
        obtain ⟨at1, -, hl⟩ := Library.bind_ok_inv hl
        exact (hadd4 ha).trans (ih a1 at1 res hl)
      · cases Library.ok_inj hl; exact HostKept.refl _
  have hloop1 : ∀ (a : StackIpHost R MB) rs len at_ b,
      install_routes_loop1 a rs len at_ = ok b → HostKept a b := by
    intro a rs len at_ b hl
    revert a at_ b hl
    apply install_routes_loop1.fixpoint_induct
      (motive := fun f => ∀ a at_ b, f a at_ = ok b → HostKept a b)
    · exact Loop.answers_admissible2 _
    · intro f ih a at_ b hl
      dsimp only at hl
      split at hl
      · obtain ⟨_, -, hl⟩ := Library.bind_ok_inv hl
        obtain ⟨⟨_, a1⟩, ha, hl⟩ := Library.bind_ok_inv hl
        simp only [Std.uncurry_apply_pair] at hl
        obtain ⟨at1, -, hl⟩ := Library.bind_ok_inv hl
        exact (hadd6 ha).trans (ih a1 at1 b hl)
      · cases Library.ok_inj hl; exact HostKept.refl _
  unfold install_routes at hi
  obtain ⟨h1, hc4, hi⟩ := Library.bind_ok_inv hi
  have h1eq : HostKept h h1 := by
    unfold fictionet_layer_ip.Host.clear_routes4 at hc4
    cases Library.ok_inj hc4; exact HostKept.refl _
  obtain ⟨⟨h2, r6, n6⟩, hl0, hi⟩ := Library.bind_ok_inv hi
  simp only [Std.uncurry_apply_pair] at hi
  have h2eq : HostKept h h2 := h1eq.trans (hloop0 h1 0#usize (h2, r6, n6) hl0)
  obtain ⟨h3, hc6, hi⟩ := Library.bind_ok_inv hi
  have h3eq : HostKept h h3 := by
    unfold fictionet_layer_ip.Host.clear_routes6 at hc6
    cases Library.ok_inj hc6; exact h2eq
  exact h3eq.trans (hloop1 h3 r6 n6 0#usize h' hi)

theorem host_take_redirect4_kept {R MB : Usize} {h h' : StackIpHost R MB} {now : U64}
    {o : Option Redirect4} (ran : Host.take_redirect4 (ipMem R MB) h now = ok (o, h')) :
    HostKept h h' := by
  unfold Host.take_redirect4 at ran
  split at ran
  · obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
    cases (Library.ok_pair_inj ran).2; exact HostKept.refl _
  · cases (Library.ok_pair_inj ran).2; exact HostKept.refl _

theorem host_keep_redirect4_kept {R MB : Usize} {h h' : StackIpHost R MB} {now : U64}
    {o : Option Redirect4} (ran : Host.keep_redirect4 (ipMem R MB) h now o = ok h') :
    HostKept h h' := by
  unfold Host.keep_redirect4 at ran
  cases o with
  | none => cases Library.ok_inj ran; exact HostKept.refl _
  | some _ =>
    dsimp only at ran
    obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
    split at ran
    · obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
      split at ran
      · obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
        split at ran
        · cases Library.ok_inj ran; exact HostKept.refl _
        · obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
          split at ran
          · cases Library.ok_inj ran; exact HostKept.refl _
          · iterate 2 obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
            split at ran <;> (cases Library.ok_inj ran; exact HostKept.refl _)
      · cases Library.ok_inj ran; exact HostKept.refl _
    · cases Library.ok_inj ran; exact HostKept.refl _

variable {R MB : Usize}

theorem configure_loop1_kept {v4 : Std.Array Cidr4 8#usize} {n : Usize} {h : StackIpHost R MB}
    {l : ArrayLink} {bc : Std.Array U32 4#usize} {bcN i : Usize} {res}
    (hl : Stack.configure_loop1 v4 n h l bc bcN i = ok res) : HostKept h res.1 := by
  revert h l bc bcN i res hl
  apply Stack.configure_loop1.fixpoint_induct
    (motive := fun f => ∀ h l bc bcN i res, f h l bc bcN i = ok res → HostKept h res.1)
  · exact Loop.answers_admissible5 _
  · intro f ih h l bc bcN i res hl
    dsimp only at hl
    split at hl
    · obtain ⟨_, -, hl⟩ := Library.bind_ok_inv hl
      obtain ⟨⟨added, h1⟩, hadd, hl⟩ := Library.bind_ok_inv hl
      simp only [Std.uncurry_apply_pair] at hl
      obtain ⟨⟨h2, bc1, bcN1, _⟩, hbranch, hl⟩ := Library.bind_ok_inv hl
      simp only [Std.uncurry_apply_pair] at hl
      have h2eq : h2 = h1 := by
        cases added with
        | false => cases Library.ok_inj hbranch; rfl
        | true =>
          obtain ⟨⟨h3, _, _⟩, hsub, hbranch⟩ := Library.bind_ok_inv hbranch
          cases Library.ok_inj hbranch
          split at hsub
          · obtain ⟨_, -, hsub⟩ := Library.bind_ok_inv hsub
            obtain ⟨⟨_, _⟩, -, hsub⟩ := Library.bind_ok_inv hsub
            cases Library.ok_inj hsub; rfl
          · cases Library.ok_inj hsub; rfl
      rw [h2eq] at hl
      obtain ⟨_, _, hl⟩ := Library.bind_ok_inv hl
      obtain ⟨l1, -, hl⟩ := Library.bind_ok_inv hl
      obtain ⟨i1, -, hl⟩ := Library.bind_ok_inv hl
      exact (host_add4_kept hadd).trans (ih h1 l1 bc1 bcN1 i1 res hl)
    · cases Library.ok_inj hl; exact HostKept.refl _

theorem ip_configured_timed {t : U64} {ip ip' : StackEffect.StackIp R MB}
    (ran : Ip.configured (ipMem R MB) ip = ok ip') : IpTimed t ip ip' := by
  obtain ⟨_, run⟩ := (IpEffect.configured_effect (ipMem R MB) ip ip').mp ran
  rw [run.outEq]; exact .of_host (HostTimed.refl _) rfl

theorem ip_configure6_timed {t now : U64} {ip ip' : StackEffect.StackIp R MB} {addresses : Slice Cidr6}
    {gateway : U128} (ran : Ip.configure6 (ipMem R MB) ip now addresses gateway = ok ip') :
    IpTimed t ip ip' := by
  unfold Ip.configure6 at ran
  obtain ⟨⟨_, _⟩, _, ran⟩ := Library.bind_ok_inv ran
  simp only [Std.uncurry_apply_pair] at ran
  refine .trans ?_ (ip_apply6_timed ran)
  exact .of_host (HostTimed.refl _) rfl

/-- Accepted or refused, the returned stack has the same times. -/
theorem stack_configure_timed {before out : Stack R MB} {v4 : Std.Array Cidr4 8#usize} {n4 : Usize}
    {v6 : Std.Array Cidr6 8#usize} {n6 : Usize} {routing : fictionet_layer_ip.given.Routing} {accepted : Bool}
    (ran : Stack.configure before v4 n4 v6 n6 routing = ok (accepted, out)) : StackTimed before out := by
  cases accepted with
  | false => rw [(stack_configure_native_refused ran).1]; exact .refl _
  | true =>
    obtain ⟨s⟩ := Stack_configure_native_stages ran
    have copied := copied_preserves_layers s.copy
    have sync := sync_link_due_keeps s.deadline
    refine .to (b := { before with ip := s.configuredV6 }) ⟨rfl, ?_⟩
      ⟨sync.1.trans copied.2.1, sync.2.trans copied.2.2.2.1⟩
    have taken := host_take_redirect4_kept s.takeRedirect
    have addressed := configure_loop1_kept s.address4
    have routed := install_routes_kept s.routes
    have toRouted : HostKept before.ip.host s.routed := (taken.trans addressed).trans routed
    obtain ⟨gw⟩ := set_gateway4_stages s.setGateway
    have gatewayKept : HostKept s.configured.host s.gatewaySet.host := by
      have timeout := congrArg (fun h : StackIpHost R MB => h.config.reassembly_timeout_ms) gw.host_frame
      have ident := congrArg (fun h : StackIpHost R MB => h.ident4) gw.host_frame
      have clock := congrArg (fun h : StackIpHost R MB => h.now) gw.host_frame
      exact ⟨timeout, ident, clock⟩
    have six := s.configure6
    rw [gw.shape] at six
    exact (((IpTimed.of_host (b := { before.ip with host := s.routed }) toRouted.timed rfl).trans
      (ip_configured_timed s.configureIp)).trans
      (.of_host (b := { s.configured with host := s.gatewaySet.host }) gatewayKept.timed rfl)).trans
      (ip_configure6_timed six)

end StackGlue.Poll
