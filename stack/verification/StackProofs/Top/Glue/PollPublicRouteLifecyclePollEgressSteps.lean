import StackProofs.Top.Glue.PollPublicRouteLifecyclePollPullRoutes
import StackProofs.Top.Glue.PollEgressLowerReadinessLeaves
import StackProofs.Effect.Tx.PrepareUdpIp
import StackProofs.Effect.Tx.PrepareTcpIp
import StackProofs.Effect.Tx.SendTcpIp
import StackProofs.Effect.Tx.SendUdpIp
import StackProofs.Effect.Tx.PrepareTcpEth
import StackProofs.Effect.Tx.PrepareUdpEth
import StackProofs.Effect.Tx.DeferTcpEth
import StackProofs.Effect.Tx.DeferUdpEth
import StackProofs.Effect.Tx.SendTcpEth
import StackProofs.Effect.Tx.SendUdpEth

/-! # Installed static-route preservation across egress steps

Lifts `SameSettled` (`routes4`, `routes4_len`, `routes6`, `routes6_len`,
`route_limits`) unconditionally across `lower_step`, `LowerDrain`, `tcp_step`,
and `udp_step`. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open LinkLayerState
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipTakes)

set_option autoImplicit false

namespace StackGlue.Poll

local macro "pop" h:ident : tactic =>
  `(tactic| obtain ⟨_, _, $h⟩ := Library.bind_ok_inv $h)

local macro "pop2" h:ident : tactic =>
  `(tactic| (obtain ⟨⟨_, _⟩, _, $h⟩ := Library.bind_ok_inv $h; simp only [Std.uncurry_apply_pair] at $h:ident))

section PollEgressStepsInstalledRoutes

variable {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr : Type}

local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr

private theorem prepare_link_keeps_ip {s mid : Stack R MB} {o : Option tx.LinkPlan}
    (h : tx.Stack.prepare_link s = ok (o, mid)) : mid.ip = s.ip := by
  unfold tx.Stack.prepare_link at h
  obtain ⟨⟨next, _⟩, -, h⟩ := Library.bind_ok_inv h
  simp only [Std.uncurry_apply_pair] at h
  obtain ⟨_, hsync, h⟩ := Library.bind_ok_inv h
  cases next with
  | none =>
    cases (Library.ok_pair_inj h).2
    have hEq := sync_link_due_keeps_ip_routes hsync; exact hEq
  | some _ =>
    dsimp only at h
    split at h <;> (cases (Library.ok_pair_inj h).2; have hEq := sync_link_due_keeps_ip_routes hsync; exact hEq)

private theorem prepare_ip_keeps_installed_routes {s mid : Stack R MB} {o : Option tx.IpStep}
    (h : tx.Stack.prepare_ip s = ok (o, mid)) :
    SameSettled s.ip mid.ip := by
  unfold tx.Stack.prepare_ip at h
  obtain ⟨⟨oi, ip1⟩, hprep, h⟩ := Library.bind_ok_inv h
  simp only [Std.uncurry_apply_pair] at h
  have h1 := (SameFitted.of (IpLayerTop.prepare_reads StackDriven.ipMem_laws hprep)).settled
  cases oi with
  | none => cases (Library.ok_pair_inj h).2; exact h1
  | some _ =>
    obtain ⟨⟨sending, _⟩, -, h⟩ := Library.bind_ok_inv h
    simp only [Std.uncurry_apply_pair] at h
    obtain ⟨⟨_, ip2, _⟩, hbranch, h⟩ := Library.bind_ok_inv h
    simp only [Std.uncurry_apply_pair] at h
    have h2 : SameSettled s.ip ip2 := by
      cases sending with
      | Now _ =>
        dsimp only at hbranch; pop hbranch; pop hbranch
        simp only [ok.injEq, Prod.mk.injEq] at hbranch
        obtain ⟨-, rfl, -⟩ := hbranch; exact h1
      | Later =>
        dsimp only at hbranch; pop2 hbranch
        simp only [ok.injEq, Prod.mk.injEq] at hbranch
        obtain ⟨-, rfl, -⟩ := hbranch; exact h1
      | Never why =>
        dsimp only at hbranch
        obtain ⟨_, huns, hbranch⟩ := Library.bind_ok_inv hbranch
        simp only [ok.injEq, Prod.mk.injEq] at hbranch
        obtain ⟨-, rfl, -⟩ := hbranch
        exact h1.trans ((SameFitted.of (IpLayerTop.unsent_reads (now := s.last_now) (why := why) StackDriven.ipMem_laws huns)).settled)
    obtain ⟨_, hsync, h⟩ := Library.bind_ok_inv h
    cases (Library.ok_pair_inj h).2
    rw [sync_link_due_keeps_ip_routes hsync]
    exact h2

private theorem prepare_lower_ip_keeps_installed_routes {s mid : Stack R MB} {o : Option tx.LowerStep}
    (h : tx.Stack.prepare_lower_ip s = ok (o, mid)) :
    SameSettled s.ip mid.ip := by
  unfold tx.Stack.prepare_lower_ip at h
  obtain ⟨⟨o1, s1⟩, h1, h⟩ := Library.bind_ok_inv h
  simp only [Std.uncurry_apply_pair] at h
  have hr1 := prepare_ip_keeps_installed_routes h1
  cases o1 with
  | none => cases (Library.ok_pair_inj h).2; exact hr1
  | some step =>
    cases step with
    | Emit _ => cases (Library.ok_pair_inj h).2; exact hr1
    | DrainLink retry =>
      obtain ⟨⟨next, s2⟩, hpl, h⟩ := Library.bind_ok_inv h
      simp only [Std.uncurry_apply_pair] at h
      have hs2Ip := prepare_link_keeps_ip hpl
      obtain ⟨s3, hs3, h⟩ := Library.bind_ok_inv h
      have hr3 : SameSettled s2.ip s3.ip := by
        cases retry with
        | none => cases Library.ok_inj hs3; exact SameSettled.refl _
        | some _ =>
          obtain ⟨⟨s4, _⟩, hs4, hs3'⟩ := Library.bind_ok_inv hs3
          have hs4Eq : s4 = s2 := by
            split_ifs at hs4
            · pop hs4; split_ifs at hs4
              · pop hs4; pop hs4; exact (Library.ok_pair_inj hs4).1.symm
              · exact (Library.ok_pair_inj hs4).1.symm
            · exact (Library.ok_pair_inj hs4).1.symm
          subst hs4Eq
          obtain ⟨_, hdef, hs3''⟩ := Library.bind_ok_inv hs3'
          cases Library.ok_inj hs3''
          exact (SameFitted.of (IpLayerTop.deferred_for_reads StackDriven.ipMem_laws hdef)).settled
      cases next <;> (cases (Library.ok_pair_inj h).2; exact hr1.trans (hs2Ip ▸ hr3))

theorem lower_step_keeps_installed_routes {driver : device.Device D} {now : time.Instant}
    {s next : Stack R MB} {dev nextDev : D} {ans : iface.Went}
    (step : iface.egress.InterfaceOf.lower_step driver s now dev = ok (ans, next, nextDev)) :
    SameSettled s.ip next.ip := by
  have hPrep : ∀ {a b : Stack R MB} {o : Option tx.LowerStep},
      tx.Stack.prepare_lower a = ok (o, b) → SameSettled a.ip b.ip := by
    intro a b o hp
    unfold tx.Stack.prepare_lower at hp
    obtain ⟨flag, -, hp⟩ := Library.bind_ok_inv hp
    cases flag with
    | true =>
      rw [ite_eq_left rfl] at hp
      unfold tx.Stack.prepare_lower_link at hp
      obtain ⟨⟨o1, _⟩, hpl, hp⟩ := Library.bind_ok_inv hp
      simp only [Std.uncurry_apply_pair] at hp
      have hplIp := prepare_link_keeps_ip hpl
      cases o1 with
      | some _ => cases (Library.ok_pair_inj hp).2; rw [hplIp]; exact SameSettled.refl _
      | none =>
        obtain ⟨b1, -, hp⟩ := Library.bind_ok_inv hp
        cases b1 with
        | true =>
          rw [ite_eq_left rfl] at hp
          rw [← hplIp]; exact prepare_lower_ip_keeps_installed_routes hp
        | false =>
          rw [ite_eq_right Bool.false_ne_true] at hp
          obtain ⟨_, hpmtu, hp⟩ := Library.bind_ok_inv hp
          cases (Library.ok_pair_inj hp).2
          rw [← hplIp]; exact (SameFitted.of (IpLayerTop.path_mtu_clock_reads StackDriven.ipMem_laws hpmtu)).settled
    | false =>
      rw [ite_eq_right Bool.false_ne_true] at hp
      pop hp
      obtain ⟨b1, -, hp⟩ := Library.bind_ok_inv hp
      cases b1 with
      | true =>
        rw [ite_eq_left rfl] at hp
        have hr := prepare_lower_ip_keeps_installed_routes hp; exact hr
      | false =>
        rw [ite_eq_right Bool.false_ne_true] at hp
        obtain ⟨_, hpmtu, hp⟩ := Library.bind_ok_inv hp
        cases (Library.ok_pair_inj hp).2
        exact (SameFitted.of (IpLayerTop.path_mtu_clock_reads StackDriven.ipMem_laws hpmtu)).settled
  have hEmit : ∀ {a b : Stack R MB} {st : tx.LowerStep} {buf out' : Slice U8},
      tx.Stack.emit_lower a st buf = ok (b, out') → SameSettled a.ip b.ip := by
    intro a b st buf out' he
    unfold tx.Stack.emit_lower at he
    cases st with
    | Link _ =>
      unfold tx.Stack.emit_link at he; dsimp only at he
      split at he
      · pop2 he; pop2 he
        obtain ⟨_, hlp, he⟩ := Library.bind_ok_inv he
        pop he
        obtain ⟨_, hsync, he⟩ := Library.bind_ok_inv he
        cases (Library.ok_pair_inj he).1
        rw [sync_link_due_keeps_ip_routes hsync]
        exact (SameFitted.of (IpLayerTop.lower_progress_reads StackDriven.ipMem_laws hlp)).settled
      · cases (Library.ok_pair_inj he).1; exact SameSettled.refl _
    | Ip _ =>
      unfold tx.Stack.emit_ip at he; dsimp only at he
      split at he
      · pop2 he
        obtain ⟨⟨_, _⟩, hemit, he⟩ := Library.bind_ok_inv he
        simp only [Std.uncurry_apply_pair] at he
        pop2 he; pop2 he; pop he
        obtain ⟨_, hsync, he⟩ := Library.bind_ok_inv he
        cases (Library.ok_pair_inj he).1
        rw [sync_link_due_keeps_ip_routes hsync]
        exact (SameFitted.of (IpLayerTop.emit_reads StackDriven.ipMem_laws hemit)).settled
      · cases (Library.ok_pair_inj he).1; exact SameSettled.refl _
  unfold iface.egress.InterfaceOf.lower_step at step
  obtain ⟨⟨plan, mid⟩, hprep, step⟩ := Library.bind_ok_inv step
  simp only [Std.uncurry_apply_pair] at step
  have hr1 := hPrep hprep
  cases plan with
  | none => cases Library.ok_inj step; exact hr1
  | some lowerStep =>
    change iface.egress.InterfaceOf.lower_send driver mid now dev lowerStep = _ at step
    unfold iface.egress.InterfaceOf.lower_send at step
    pop step
    obtain ⟨⟨lent, _⟩, _, step⟩ := Library.bind_ok_inv step
    simp only [Std.uncurry_apply_pair] at step
    cases lent with
    | none => cases Library.ok_inj step; exact hr1
    | some _ =>
      obtain ⟨⟨_, _⟩, hemit, step⟩ := Library.bind_ok_inv step
      simp only [Std.uncurry_apply_pair] at step
      pop step; cases Library.ok_inj step
      exact hr1.trans (hEmit hemit)

theorem lower_drain_keeps_installed_routes {driver : device.Device D} {now : time.Instant}
    {s out : Stack R MB} {dev outDev : D} {before continues marked : Bool}
    (run : LowerDrain driver now s dev before out outDev continues marked) :
    SameSettled s.ip out.ip := by
  induction run with
  | idle step | blocked step | retry step => exact lower_step_keeps_installed_routes step
  | sent step _ ih => exact (lower_step_keeps_installed_routes step).trans ih

theorem tcp_step_keeps_installed_routes (isIp : Bool) (driver : device.Device D)
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    {s s' : iface.InterfaceOf R MB} {ts : time.Instant} {dev dev' : D}
    {set set' : Socks} {went : iface.Went}
    (step : iface.egress.InterfaceOf.tcp_step isIp driver tcp udp s ts dev set =
      ok (went, s', dev', set')) :
    SameSettled s.stack.ip s'.stack.ip ∧ s'.cx = s.cx ∧ s'.changed = s.changed := by
  have hDefer : ∀ {a b : Stack R MB} {t t' : fictionet_layer_tcp.Tcp TM B G C O} {n req},
      tx.Stack.defer_tcp_eth tcp.fictionet_layer_tcpmemoryMemoryInst a t n req = ok (b, t') →
      b.ip = a.ip := by
    intro a b t t' n req hd
    cases StackEffect.Tx.DeferTcpEth.of_run hd with
    | waits _ _ _ hsync _ => exact (sync_link_due_keeps_ip_routes hsync :)
  have hPrepIp : ∀ {a b : Stack R MB} {t t' : fictionet_layer_tcp.Tcp TM B G C O} {st},
      tx.Stack.prepare_tcp_ip tcp.fictionet_layer_tcpmemoryMemoryInst a t = ok (st, b, t') →
      SameSettled a.ip b.ip := by
    intro a b t t' st hp
    cases StackEffect.Tx.PrepareTcpIp.of_run hp with
    | idle _ | emit _ _ _ | never _ _ _ => exact SameSettled.refl _
    | later _ _ asked _ => exact (SameFitted.of (IpLayerTop.want_reads StackDriven.ipMem_laws asked)).settled
  have hPrepEth : ∀ {a b : Stack R MB} {t t' : fictionet_layer_tcp.Tcp TM B G C O} {st},
      tx.Stack.prepare_tcp_eth tcp.fictionet_layer_tcpmemoryMemoryInst a t = ok (st, b, t') →
      SameSettled a.ip b.ip := by
    intro a b t t' st hp
    cases StackEffect.Tx.PrepareTcpEth.of_run hp with
    | idle _ | emit _ _ _ _ _ | refused _ _ _ _ _ | never _ _ _ => exact SameSettled.refl _
    | unresolved _ _ _ hdef =>
      rw [hDefer hdef.run]
      exact SameSettled.refl _
    | later _ _ hw _ => exact (SameFitted.of (IpLayerTop.want_reads StackDriven.ipMem_laws hw)).settled
  have hEmitIp : ∀ {a b : Stack R MB} {t t' : fictionet_layer_tcp.Tcp TM B G C O} {plan buf out'},
      tx.Stack.emit_tcp_ip tcp.fictionet_layer_tcpmemoryMemoryInst a t plan buf = ok (b, t', out') →
      SameSettled a.ip b.ip := by
    intro a b t t' plan buf out' he
    unfold tx.Stack.emit_tcp_ip at he; dsimp only at he
    split at he
    · pop2 he; split at he
      · pop2 he; pop2 he; pop2 he
        obtain ⟨⟨_, _⟩, hwrap, he⟩ := Library.bind_ok_inv he
        simp only [Std.uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at he
        obtain ⟨rfl, -⟩ := he; exact (SameFitted.of ((IpLayerTop.wrap_reads StackDriven.ipMem_laws hwrap).mono fun _ _ => IpLayerTop.Wrapped.fitted)).settled
      · obtain ⟨rfl, -⟩ := Prod.mk.inj (Library.ok_inj he); exact SameSettled.refl _
    · obtain ⟨rfl, -⟩ := Prod.mk.inj (Library.ok_inj he); exact SameSettled.refl _
  have hEmitEth : ∀ {a b : Stack R MB} {t t' : fictionet_layer_tcp.Tcp TM B G C O} {plan buf out'},
      tx.Stack.emit_tcp_eth tcp.fictionet_layer_tcpmemoryMemoryInst a t plan buf = ok (b, t', out') →
      SameSettled a.ip b.ip := by
    intro a b t t' plan buf out' he
    unfold tx.Stack.emit_tcp_eth at he; dsimp only at he
    split at he
    · pop2 he; pop2 he; pop2 he; pop2 he
      obtain ⟨⟨ip1, _⟩, hwrap, he⟩ := Library.bind_ok_inv he
      simp only [Std.uncurry_apply_pair] at he
      have hw := (SameFitted.of ((IpLayerTop.wrap_reads StackDriven.ipMem_laws hwrap).mono fun _ _ => IpLayerTop.Wrapped.fitted)).settled
      obtain ⟨⟨st1, _⟩, haddr, he⟩ := Library.bind_ok_inv he
      simp only [Std.uncurry_apply_pair] at he
      have hst1Ip : st1.ip = ip1 := by
        cases hnh : plan.link_request.next_hop with
        | V4 _ =>
          rw [hnh] at haddr; pop2 haddr; pop haddr; pop haddr; pop2 haddr; pop haddr; pop haddr
          pop2 haddr; pop haddr; pop haddr; cases (Library.ok_pair_inj haddr).1; rfl
        | V6 _ =>
          rw [hnh] at haddr; pop2 haddr; pop2 haddr
          obtain ⟨_, hsync, haddr⟩ := Library.bind_ok_inv haddr
          cases (Library.ok_pair_inj haddr).1; exact sync_link_due_keeps_ip_routes hsync
      split at he
      · pop2 he; pop he; cases (Library.ok_pair_inj he).1; rw [hst1Ip]; exact hw
      · cases (Library.ok_pair_inj he).1; rw [hst1Ip]; exact hw
    · cases (Library.ok_pair_inj he).1; exact SameSettled.refl _
  unfold iface.egress.InterfaceOf.tcp_step at step
  cases isIp with
  | true =>
    simp only [↓reduceIte] at step
    obtain ⟨⟨tis, _, _⟩, hprep, step⟩ := Library.bind_ok_inv step; simp only [Std.uncurry_apply_pair] at step
    have hr1 := hPrepIp hprep
    cases tis with
    | None | Retry => obtain ⟨-, rfl, -⟩ := Prod.mk.inj (Library.ok_inj step); exact ⟨hr1, rfl, rfl⟩
    | Emit _ =>
      obtain ⟨⟨_, _, _, _⟩, hsend, step⟩ := Library.bind_ok_inv step; simp only [Std.uncurry_apply_pair] at step
      cases StackEffect.Tx.SendTcpIp.of_run hsend with
      | refused _ =>
        split at step <;> (obtain ⟨-, rfl, -⟩ := Prod.mk.inj (Library.ok_inj step); exact ⟨hr1, rfl, rfl⟩)
      | sent _ hemit _ =>
        have hr2 := hr1.trans (hEmitIp hemit)
        split at step <;> (obtain ⟨-, rfl, -⟩ := Prod.mk.inj (Library.ok_inj step); exact ⟨hr2, rfl, rfl⟩)
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at step
    obtain ⟨⟨tes, _, _⟩, hprep, step⟩ := Library.bind_ok_inv step; simp only [Std.uncurry_apply_pair] at step
    have hr1 := hPrepEth hprep
    cases tes with
    | None | Retry => obtain ⟨-, rfl, -⟩ := Prod.mk.inj (Library.ok_inj step); exact ⟨hr1, rfl, rfl⟩
    | Emit _ =>
      obtain ⟨⟨_, _, _, _⟩, hsend, step⟩ := Library.bind_ok_inv step; simp only [Std.uncurry_apply_pair] at step
      cases StackEffect.Tx.SendTcpEth.of_run hsend with
      | refused _ =>
        split at step <;> (obtain ⟨-, rfl, -⟩ := Prod.mk.inj (Library.ok_inj step); exact ⟨hr1, rfl, rfl⟩)
      | sent _ hemit _ =>
        have hr2 := hr1.trans (hEmitEth hemit)
        split at step <;> (obtain ⟨-, rfl, -⟩ := Prod.mk.inj (Library.ok_inj step); exact ⟨hr2, rfl, rfl⟩)

theorem udp_step_keeps_installed_routes (isIp : Bool) (driver : device.Device D)
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    {s s' : iface.InterfaceOf R MB} {ts : time.Instant} {dev dev' : D}
    {set set' : Socks} {went : iface.Went}
    (step : iface.egress.InterfaceOf.udp_step isIp driver tcp udp s ts dev set =
      ok (went, s', dev', set')) :
    SameSettled s.stack.ip s'.stack.ip ∧ s'.cx = s.cx ∧ s'.changed = s.changed := by
  have hUnres : ∀ {a b : Stack R MB} {u u' : fictionet_layer_udp.Udp UM U P Rows Addr} {n req},
      tx.Stack.prepare_udp_unresolved_eth udp.fictionet_layer_udpmemoryMemoryInst a u n req = ok (b, u') →
      b.ip = a.ip := by
    intro a b u u' n req hd
    cases StackEffect.Tx.DeferUdpEth.of_run hd with
    | waits _ _ _ hsync _ => exact (sync_link_due_keeps_ip_routes hsync :)
  have hPrepIp : ∀ {a b : Stack R MB} {u u' : fictionet_layer_udp.Udp UM U P Rows Addr} {st},
      tx.Stack.prepare_udp_ip udp.fictionet_layer_udpmemoryMemoryInst a u = ok (st, b, u') →
      SameSettled a.ip b.ip := by
    intro a b u u' st hp
    cases StackEffect.Tx.PrepareUdpIp.of_run hp with
    | idle _ | emit _ _ _ | never _ _ _ => exact SameSettled.refl _
    | later _ _ asked _ => exact (SameFitted.of (IpLayerTop.want_reads StackDriven.ipMem_laws asked)).settled
  have hPrepEth : ∀ {a b : Stack R MB} {u u' : fictionet_layer_udp.Udp UM U P Rows Addr} {st},
      tx.Stack.prepare_udp_eth udp.fictionet_layer_udpmemoryMemoryInst a u = ok (st, b, u') →
      SameSettled a.ip b.ip := by
    intro a b u u' st hp
    cases StackEffect.Tx.PrepareUdpEth.of_run hp with
    | idle _ => exact SameSettled.refl _
    | @emit _ _ _ ip0 _ _ _ _ _ hhdr _ _ _ =>
      have hip0 : ip0 = a.ip := ip_header_keeps_ip hhdr
      subst hip0
      exact SameSettled.refl _
    | @unresolved _ _ _ _ ip0 _ _ _ hhdr _ hdef =>
      have hip0 : ip0 = a.ip := ip_header_keeps_ip hhdr
      subst hip0
      rw [hUnres hdef.run]
      exact SameSettled.refl _
    | @refused _ _ _ _ ip0 _ _ _ _ hhdr _ _ _ =>
      have hip0 : ip0 = a.ip := ip_header_keeps_ip hhdr
      subst hip0
      exact SameSettled.refl _
    | @later _ _ _ ip0 _ _ hhdr hw _ =>
      have hip0 : ip0 = a.ip := ip_header_keeps_ip hhdr
      subst hip0
      exact (SameFitted.of (IpLayerTop.want_reads StackDriven.ipMem_laws hw)).settled
    | @never _ _ _ ip0 _ _ hhdr _ =>
      have hip0 : ip0 = a.ip := ip_header_keeps_ip hhdr
      subst hip0
      exact SameSettled.refl _
  have hEmitIp : ∀ {a b : Stack R MB} {u u' : fictionet_layer_udp.Udp UM U P Rows Addr} {plan buf out'},
      tx.Stack.emit_udp_ip udp.fictionet_layer_udpmemoryMemoryInst a u plan buf = ok (b, u', out') →
      SameSettled a.ip b.ip := by
    intro a b u u' plan buf out' he
    unfold tx.Stack.emit_udp_ip at he; dsimp only at he
    split at he
    · pop2 he; pop2 he; pop2 he
      obtain ⟨⟨_, _⟩, hwrap, he⟩ := Library.bind_ok_inv he
      simp only [Std.uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at he
      obtain ⟨rfl, -⟩ := he; exact (SameFitted.of ((IpLayerTop.wrap_reads StackDriven.ipMem_laws hwrap).mono fun _ _ => IpLayerTop.Wrapped.fitted)).settled
    · obtain ⟨rfl, -⟩ := Prod.mk.inj (Library.ok_inj he); exact SameSettled.refl _
  have hEmitEth : ∀ {a b : Stack R MB} {u u' : fictionet_layer_udp.Udp UM U P Rows Addr} {plan buf out'},
      tx.Stack.emit_udp_eth udp.fictionet_layer_udpmemoryMemoryInst a u plan buf = ok (b, u', out') →
      SameSettled a.ip b.ip := by
    intro a b u u' plan buf out' he
    unfold tx.Stack.emit_udp_eth at he; dsimp only at he
    split at he
    · pop2 he; pop2 he; pop2 he
      obtain ⟨⟨ip1, _⟩, hwrap, he⟩ := Library.bind_ok_inv he; simp only [Std.uncurry_apply_pair] at he
      have hw := (SameFitted.of ((IpLayerTop.wrap_reads StackDriven.ipMem_laws hwrap).mono fun _ _ => IpLayerTop.Wrapped.fitted)).settled
      pop2 he; pop2 he
      obtain ⟨⟨_, _⟩, hb, he⟩ := Library.bind_ok_inv he; simp only [Std.uncurry_apply_pair] at he
      obtain ⟨st1, hst1, he⟩ := Library.bind_ok_inv he
      have hst1Ip : st1.ip = ip1 := by
        cases hnh : plan.link_request.next_hop with
        | V4 _ =>
          rw [hnh] at hb; cases (Library.ok_pair_inj hb).2
          simp only [Bool.false_eq_true, ↓reduceIte] at hst1; cases Library.ok_inj hst1; rfl
        | V6 _ =>
          rw [hnh] at hb; cases (Library.ok_pair_inj hb).2
          simp only [↓reduceIte] at hst1; exact sync_link_due_keeps_ip_routes hst1
      split at he
      · pop2 he; pop he; cases (Library.ok_pair_inj he).1; rw [hst1Ip]; exact hw
      · cases (Library.ok_pair_inj he).1; rw [hst1Ip]; exact hw
    · cases (Library.ok_pair_inj he).1; exact SameSettled.refl _
  unfold iface.egress.InterfaceOf.udp_step at step
  cases isIp with
  | true =>
    simp only [↓reduceIte] at step
    obtain ⟨⟨uis, _, _⟩, hprep, step⟩ := Library.bind_ok_inv step; simp only [Std.uncurry_apply_pair] at step
    have hr1 := hPrepIp hprep
    cases uis with
    | None | Retry => obtain ⟨-, rfl, -⟩ := Prod.mk.inj (Library.ok_inj step); exact ⟨hr1, rfl, rfl⟩
    | Emit _ =>
      obtain ⟨⟨_, _, _, _⟩, hsend, step⟩ := Library.bind_ok_inv step; simp only [Std.uncurry_apply_pair] at step
      cases StackEffect.Tx.SendUdpIp.of_run hsend with
      | refused _ =>
        split at step <;> (obtain ⟨-, rfl, -⟩ := Prod.mk.inj (Library.ok_inj step); exact ⟨hr1, rfl, rfl⟩)
      | sent _ hemit _ =>
        have hr2 := hr1.trans (hEmitIp hemit)
        split at step <;> (obtain ⟨-, rfl, -⟩ := Prod.mk.inj (Library.ok_inj step); exact ⟨hr2, rfl, rfl⟩)
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at step
    obtain ⟨⟨ues, _, _⟩, hprep, step⟩ := Library.bind_ok_inv step; simp only [Std.uncurry_apply_pair] at step
    have hr1 := hPrepEth hprep
    cases ues with
    | None | Retry => obtain ⟨-, rfl, -⟩ := Prod.mk.inj (Library.ok_inj step); exact ⟨hr1, rfl, rfl⟩
    | Emit _ =>
      obtain ⟨⟨_, _, _, _⟩, hsend, step⟩ := Library.bind_ok_inv step; simp only [Std.uncurry_apply_pair] at step
      cases StackEffect.Tx.SendUdpEth.of_run hsend with
      | refused _ =>
        split at step <;> (obtain ⟨-, rfl, -⟩ := Prod.mk.inj (Library.ok_inj step); exact ⟨hr1, rfl, rfl⟩)
      | sent _ hemit _ =>
        have hr2 := hr1.trans (hEmitEth hemit)
        split at step <;> (obtain ⟨-, rfl, -⟩ := Prod.mk.inj (Library.ok_inj step); exact ⟨hr2, rfl, rfl⟩)

end PollEgressStepsInstalledRoutes

#print axioms lower_step_keeps_installed_routes
#print axioms lower_drain_keeps_installed_routes
#print axioms tcp_step_keeps_installed_routes
#print axioms udp_step_keeps_installed_routes

end StackGlue.Poll
