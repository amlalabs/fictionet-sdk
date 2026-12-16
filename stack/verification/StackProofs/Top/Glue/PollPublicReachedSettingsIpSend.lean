import StackProofs.Top.Glue.PollPublicReachedSettingsIpReceive
import StackProofs.Top.Glue.PollEgressLowerReadinessLeaves

/-! # Every send step keeps what every IP call keeps -/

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

variable {R MB : Usize} {P : StackEffect.StackIp R MB → Prop} {D TM UM TE UE B G C O U P' Rows Addr : Type}

local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P' Rows Addr

private theorem prepare_link_keeps_ip {s mid : Stack R MB} {o : Option tx.LinkPlan}
    (h : tx.Stack.prepare_link s = ok (o, mid)) : mid.ip = s.ip := by
  unfold tx.Stack.prepare_link at h
  obtain ⟨⟨next, _⟩, -, h⟩ := Library.bind_ok_inv h
  simp only [Std.uncurry_apply_pair] at h
  obtain ⟨_, hsync, h⟩ := Library.bind_ok_inv h
  cases next with
  | none =>
    cases (Library.ok_pair_inj h).2
    have hEq := sync_link_due_keeps_ip_state hsync; exact hEq
  | some _ =>
    dsimp only at h
    split at h <;> (cases (Library.ok_pair_inj h).2; have hEq := sync_link_due_keeps_ip_state hsync; exact hEq)

private theorem prepare_ip_keeps_ip_property (keep : IpKeeper P) {s mid : Stack R MB} {o : Option tx.IpStep}
    (h : tx.Stack.prepare_ip s = ok (o, mid)) :
    IpKept P s.ip mid.ip := by
  unfold tx.Stack.prepare_ip at h
  obtain ⟨⟨oi, ip1⟩, hprep, h⟩ := Library.bind_ok_inv h
  simp only [Std.uncurry_apply_pair] at h
  have h1 := keep.prepare hprep
  cases oi with
  | none => cases (Library.ok_pair_inj h).2; exact h1
  | some _ =>
    obtain ⟨⟨sending, _⟩, -, h⟩ := Library.bind_ok_inv h
    simp only [Std.uncurry_apply_pair] at h
    obtain ⟨⟨_, ip2, _⟩, hbranch, h⟩ := Library.bind_ok_inv h
    simp only [Std.uncurry_apply_pair] at h
    have h2 : IpKept P s.ip ip2 := by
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
        exact h1.trans (keep.unsent (now := s.last_now) (why := why) huns)
    obtain ⟨_, hsync, h⟩ := Library.bind_ok_inv h
    cases (Library.ok_pair_inj h).2
    rw [sync_link_due_keeps_ip_state hsync]
    exact h2

private theorem prepare_lower_ip_keeps_ip_property (keep : IpKeeper P) {s mid : Stack R MB} {o : Option tx.LowerStep}
    (h : tx.Stack.prepare_lower_ip s = ok (o, mid)) :
    IpKept P s.ip mid.ip := by
  unfold tx.Stack.prepare_lower_ip at h
  obtain ⟨⟨o1, s1⟩, h1, h⟩ := Library.bind_ok_inv h
  simp only [Std.uncurry_apply_pair] at h
  have hr1 := prepare_ip_keeps_ip_property keep h1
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
      have hr3 : IpKept P s2.ip s3.ip := by
        cases retry with
        | none => cases Library.ok_inj hs3; exact IpKept.refl _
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
          exact keep.deferred_for hdef
      cases next <;> (cases (Library.ok_pair_inj h).2; exact hr1.trans (hs2Ip ▸ hr3))

theorem lower_step_keeps_ip_property (keep : IpKeeper P) {driver : device.Device D} {now : time.Instant}
    {s next : Stack R MB} {dev nextDev : D} {ans : iface.Went}
    (step : iface.egress.InterfaceOf.lower_step driver s now dev = ok (ans, next, nextDev)) :
    IpKept P s.ip next.ip := by
  have hPrep : ∀ {a b : Stack R MB} {o : Option tx.LowerStep},
      tx.Stack.prepare_lower a = ok (o, b) → IpKept P a.ip b.ip := by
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
      | some _ => cases (Library.ok_pair_inj hp).2; rw [hplIp]; exact IpKept.refl _
      | none =>
        obtain ⟨b1, -, hp⟩ := Library.bind_ok_inv hp
        cases b1 with
        | true =>
          rw [ite_eq_left rfl] at hp
          rw [← hplIp]; exact prepare_lower_ip_keeps_ip_property keep hp
        | false =>
          rw [ite_eq_right Bool.false_ne_true] at hp
          obtain ⟨_, hpmtu, hp⟩ := Library.bind_ok_inv hp
          cases (Library.ok_pair_inj hp).2
          rw [← hplIp]; exact keep.path_mtu_clock hpmtu
    | false =>
      rw [ite_eq_right Bool.false_ne_true] at hp
      pop hp
      obtain ⟨b1, -, hp⟩ := Library.bind_ok_inv hp
      cases b1 with
      | true =>
        rw [ite_eq_left rfl] at hp
        have hr := prepare_lower_ip_keeps_ip_property keep hp; exact hr
      | false =>
        rw [ite_eq_right Bool.false_ne_true] at hp
        obtain ⟨_, hpmtu, hp⟩ := Library.bind_ok_inv hp
        cases (Library.ok_pair_inj hp).2
        exact keep.path_mtu_clock hpmtu
  have hEmit : ∀ {a b : Stack R MB} {st : tx.LowerStep} {buf out' : Slice U8},
      tx.Stack.emit_lower a st buf = ok (b, out') → IpKept P a.ip b.ip := by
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
        rw [sync_link_due_keeps_ip_state hsync]
        exact keep.lower_progress hlp
      · cases (Library.ok_pair_inj he).1; exact IpKept.refl _
    | Ip _ =>
      unfold tx.Stack.emit_ip at he; dsimp only at he
      split at he
      · pop2 he
        obtain ⟨⟨_, _⟩, hemit, he⟩ := Library.bind_ok_inv he
        simp only [Std.uncurry_apply_pair] at he
        pop2 he; pop2 he; pop he
        obtain ⟨_, hsync, he⟩ := Library.bind_ok_inv he
        cases (Library.ok_pair_inj he).1
        rw [sync_link_due_keeps_ip_state hsync]
        exact keep.emit hemit
      · cases (Library.ok_pair_inj he).1; exact IpKept.refl _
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

theorem lower_drain_keeps_ip_property (keep : IpKeeper P) {driver : device.Device D} {now : time.Instant}
    {s out : Stack R MB} {dev outDev : D} {before continues marked : Bool}
    (run : LowerDrain driver now s dev before out outDev continues marked) :
    IpKept P s.ip out.ip := by
  induction run with
  | idle step | blocked step | retry step => exact lower_step_keeps_ip_property keep step
  | sent step _ ih => exact (lower_step_keeps_ip_property keep step).trans ih

theorem tcp_step_keeps_ip_property (keep : IpKeeper P) (isIp : Bool) (driver : device.Device D)
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P' Rows Addr)
    {s s' : iface.InterfaceOf R MB} {ts : time.Instant} {dev dev' : D}
    {set set' : Socks} {went : iface.Went}
    (step : iface.egress.InterfaceOf.tcp_step isIp driver tcp udp s ts dev set =
      ok (went, s', dev', set')) :
    IpKept P s.stack.ip s'.stack.ip ∧ s'.cx = s.cx ∧ s'.changed = s.changed := by
  have hDefer : ∀ {a b : Stack R MB} {t t' : fictionet_layer_tcp.Tcp TM B G C O} {n req},
      tx.Stack.defer_tcp_eth tcp.fictionet_layer_tcpmemoryMemoryInst a t n req = ok (b, t') →
      b.ip = a.ip := by
    intro a b t t' n req hd
    unfold tx.Stack.defer_tcp_eth at hd
    pop hd; pop2 hd; pop hd
    obtain ⟨_, hsync, hd⟩ := Library.bind_ok_inv hd
    pop hd; cases (Library.ok_pair_inj hd).1
    have hEq := sync_link_due_keeps_ip_state hsync; exact hEq
  have hPrepIp : ∀ {a b : Stack R MB} {t t' : fictionet_layer_tcp.Tcp TM B G C O} {st},
      tx.Stack.prepare_tcp_ip tcp.fictionet_layer_tcpmemoryMemoryInst a t = ok (st, b, t') →
      IpKept P a.ip b.ip := by
    intro a b t t' st hp
    unfold tx.Stack.prepare_tcp_ip at hp
    obtain ⟨⟨o, _⟩, -, hp⟩ := Library.bind_ok_inv hp; simp only [Std.uncurry_apply_pair] at hp
    cases o with
    | none => obtain ⟨-, rfl, -⟩ := Prod.mk.inj (Library.ok_inj hp); exact IpKept.refl _
    | some _ =>
      obtain ⟨sending, -, hp⟩ := Library.bind_ok_inv hp
      cases sending with
      | Now _ | Never _ =>
        pop hp; obtain ⟨-, rfl, -⟩ := Prod.mk.inj (Library.ok_inj hp); exact IpKept.refl _
      | Later =>
        obtain ⟨_, hw, hp⟩ := Library.bind_ok_inv hp
        pop hp; obtain ⟨-, rfl, -⟩ := Prod.mk.inj (Library.ok_inj hp)
        exact keep.want hw
  have hPrepEth : ∀ {a b : Stack R MB} {t t' : fictionet_layer_tcp.Tcp TM B G C O} {st},
      tx.Stack.prepare_tcp_eth tcp.fictionet_layer_tcpmemoryMemoryInst a t = ok (st, b, t') →
      IpKept P a.ip b.ip := by
    intro a b t t' st hp
    unfold tx.Stack.prepare_tcp_eth at hp
    obtain ⟨⟨o, _⟩, -, hp⟩ := Library.bind_ok_inv hp; simp only [Std.uncurry_apply_pair] at hp
    cases o with
    | none => obtain ⟨-, rfl, -⟩ := Prod.mk.inj (Library.ok_inj hp); exact IpKept.refl _
    | some _ =>
      obtain ⟨sending, -, hp⟩ := Library.bind_ok_inv hp
      cases sending with
      | Now _ =>
        obtain ⟨⟨st_to, _⟩, -, hp⟩ := Library.bind_ok_inv hp; simp only [Std.uncurry_apply_pair] at hp
        cases st_to with
        | Now _ =>
          pop hp; pop hp
          split at hp <;> (obtain ⟨-, rfl, -⟩ := Prod.mk.inj (Library.ok_inj hp); exact IpKept.refl _)
        | Later =>
          obtain ⟨⟨_, _⟩, hdef, hp⟩ := Library.bind_ok_inv hp
          simp only [Std.uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at hp
          obtain ⟨-, rfl, -⟩ := hp
          rw [hDefer hdef]; exact IpKept.refl _
        | Never _ =>
          pop hp; pop hp; obtain ⟨-, rfl, -⟩ := Prod.mk.inj (Library.ok_inj hp); exact IpKept.refl _
      | Later =>
        obtain ⟨_, hw, hp⟩ := Library.bind_ok_inv hp
        pop hp; obtain ⟨-, rfl, -⟩ := Prod.mk.inj (Library.ok_inj hp)
        exact keep.want hw
      | Never _ =>
        pop hp; obtain ⟨-, rfl, -⟩ := Prod.mk.inj (Library.ok_inj hp); exact IpKept.refl _
  have hEmitIp : ∀ {a b : Stack R MB} {t t' : fictionet_layer_tcp.Tcp TM B G C O} {plan buf out'},
      tx.Stack.emit_tcp_ip tcp.fictionet_layer_tcpmemoryMemoryInst a t plan buf = ok (b, t', out') →
      IpKept P a.ip b.ip := by
    intro a b t t' plan buf out' he
    unfold tx.Stack.emit_tcp_ip at he; dsimp only at he
    split at he
    · pop2 he; split at he
      · pop2 he; pop2 he; pop2 he
        obtain ⟨⟨_, _⟩, hwrap, he⟩ := Library.bind_ok_inv he
        simp only [Std.uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at he
        obtain ⟨rfl, -⟩ := he; exact keep.wrap hwrap
      · obtain ⟨rfl, -⟩ := Prod.mk.inj (Library.ok_inj he); exact IpKept.refl _
    · obtain ⟨rfl, -⟩ := Prod.mk.inj (Library.ok_inj he); exact IpKept.refl _
  have hEmitEth : ∀ {a b : Stack R MB} {t t' : fictionet_layer_tcp.Tcp TM B G C O} {plan buf out'},
      tx.Stack.emit_tcp_eth tcp.fictionet_layer_tcpmemoryMemoryInst a t plan buf = ok (b, t', out') →
      IpKept P a.ip b.ip := by
    intro a b t t' plan buf out' he
    unfold tx.Stack.emit_tcp_eth at he; dsimp only at he
    split at he
    · pop2 he; pop2 he; pop2 he; pop2 he
      obtain ⟨⟨ip1, _⟩, hwrap, he⟩ := Library.bind_ok_inv he
      simp only [Std.uncurry_apply_pair] at he
      have hw := keep.wrap hwrap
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
          cases (Library.ok_pair_inj haddr).1; exact sync_link_due_keeps_ip_state hsync
      split at he
      · pop2 he; pop he; cases (Library.ok_pair_inj he).1; rw [hst1Ip]; exact hw
      · cases (Library.ok_pair_inj he).1; rw [hst1Ip]; exact hw
    · cases (Library.ok_pair_inj he).1; exact IpKept.refl _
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
      unfold iface.egress.InterfaceOf.send_tcp_ip at hsend
      obtain ⟨⟨obuf, _⟩, -, hsend⟩ := Library.bind_ok_inv hsend; simp only [Std.uncurry_apply_pair] at hsend
      cases obuf with
      | none =>
        obtain ⟨-, rfl, -⟩ := Prod.mk.inj (Library.ok_inj hsend)
        split at step <;> (obtain ⟨-, rfl, -⟩ := Prod.mk.inj (Library.ok_inj step); exact ⟨hr1, rfl, rfl⟩)
      | some _ =>
        obtain ⟨⟨_, _, _⟩, hemit, hsend⟩ := Library.bind_ok_inv hsend
        simp only [Std.uncurry_apply_pair] at hsend; pop hsend
        obtain ⟨-, rfl, -⟩ := Prod.mk.inj (Library.ok_inj hsend)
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
      unfold iface.egress.InterfaceOf.send_tcp_eth at hsend
      obtain ⟨⟨obuf, _⟩, -, hsend⟩ := Library.bind_ok_inv hsend; simp only [Std.uncurry_apply_pair] at hsend
      cases obuf with
      | none =>
        obtain ⟨-, rfl, -⟩ := Prod.mk.inj (Library.ok_inj hsend)
        split at step <;> (obtain ⟨-, rfl, -⟩ := Prod.mk.inj (Library.ok_inj step); exact ⟨hr1, rfl, rfl⟩)
      | some _ =>
        obtain ⟨⟨_, _, _⟩, hemit, hsend⟩ := Library.bind_ok_inv hsend
        simp only [Std.uncurry_apply_pair] at hsend; pop hsend
        obtain ⟨-, rfl, -⟩ := Prod.mk.inj (Library.ok_inj hsend)
        have hr2 := hr1.trans (hEmitEth hemit)
        split at step <;> (obtain ⟨-, rfl, -⟩ := Prod.mk.inj (Library.ok_inj step); exact ⟨hr2, rfl, rfl⟩)

theorem udp_step_keeps_ip_property (keep : IpKeeper P) (isIp : Bool) (driver : device.Device D)
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P' Rows Addr)
    {s s' : iface.InterfaceOf R MB} {ts : time.Instant} {dev dev' : D}
    {set set' : Socks} {went : iface.Went}
    (step : iface.egress.InterfaceOf.udp_step isIp driver tcp udp s ts dev set =
      ok (went, s', dev', set')) :
    IpKept P s.stack.ip s'.stack.ip ∧ s'.cx = s.cx ∧ s'.changed = s.changed := by
  have hUnres : ∀ {a b : Stack R MB} {u u' : fictionet_layer_udp.Udp UM U P' Rows Addr} {n req},
      tx.Stack.prepare_udp_unresolved_eth udp.fictionet_layer_udpmemoryMemoryInst a u n req = ok (b, u') →
      b.ip = a.ip := by
    intro a b u u' n req hd
    unfold tx.Stack.prepare_udp_unresolved_eth at hd
    pop hd; pop2 hd; pop hd
    obtain ⟨_, hsync, hd⟩ := Library.bind_ok_inv hd
    pop hd; cases (Library.ok_pair_inj hd).1
    have hEq := sync_link_due_keeps_ip_state hsync; exact hEq
  have hPrepIp : ∀ {a b : Stack R MB} {u u' : fictionet_layer_udp.Udp UM U P' Rows Addr} {st},
      tx.Stack.prepare_udp_ip udp.fictionet_layer_udpmemoryMemoryInst a u = ok (st, b, u') →
      IpKept P a.ip b.ip := by
    intro a b u u' st hp
    unfold tx.Stack.prepare_udp_ip at hp
    obtain ⟨⟨o, _⟩, -, hp⟩ := Library.bind_ok_inv hp; simp only [Std.uncurry_apply_pair] at hp
    cases o with
    | none => obtain ⟨-, rfl, -⟩ := Prod.mk.inj (Library.ok_inj hp); exact IpKept.refl _
    | some _ =>
      obtain ⟨sending, -, hp⟩ := Library.bind_ok_inv hp
      cases sending with
      | Now _ | Never _ =>
        pop hp; obtain ⟨-, rfl, -⟩ := Prod.mk.inj (Library.ok_inj hp); exact IpKept.refl _
      | Later =>
        obtain ⟨_, hw, hp⟩ := Library.bind_ok_inv hp
        pop hp; obtain ⟨-, rfl, -⟩ := Prod.mk.inj (Library.ok_inj hp)
        exact keep.want hw
  have hPrepEth : ∀ {a b : Stack R MB} {u u' : fictionet_layer_udp.Udp UM U P' Rows Addr} {st},
      tx.Stack.prepare_udp_eth udp.fictionet_layer_udpmemoryMemoryInst a u = ok (st, b, u') →
      IpKept P a.ip b.ip := by
    intro a b u u' st hp
    unfold tx.Stack.prepare_udp_eth at hp
    obtain ⟨⟨o, _⟩, -, hp⟩ := Library.bind_ok_inv hp; simp only [Std.uncurry_apply_pair] at hp
    cases o with
    | none => obtain ⟨-, rfl, -⟩ := Prod.mk.inj (Library.ok_inj hp); exact IpKept.refl _
    | some _ =>
      unfold tx.Stack.prepare_udp_eth_unit at hp
      obtain ⟨⟨sending, ip0⟩, hhdr, hp⟩ := Library.bind_ok_inv hp; simp only [Std.uncurry_apply_pair] at hp
      have hip0 : ip0 = a.ip := ip_header_keeps_ip hhdr
      subst hip0
      cases sending with
      | Now _ =>
        obtain ⟨⟨st_to, _⟩, -, hp⟩ := Library.bind_ok_inv hp; simp only [Std.uncurry_apply_pair] at hp
        cases st_to with
        | Now _ =>
          pop hp; pop hp
          split at hp <;> (obtain ⟨-, rfl, -⟩ := Prod.mk.inj (Library.ok_inj hp); exact IpKept.refl _)
        | Later =>
          obtain ⟨⟨_, _⟩, hdef, hp⟩ := Library.bind_ok_inv hp
          simp only [Std.uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at hp
          obtain ⟨-, rfl, -⟩ := hp
          rw [hUnres hdef]; exact IpKept.refl _
        | Never _ =>
          pop hp; pop hp; obtain ⟨-, rfl, -⟩ := Prod.mk.inj (Library.ok_inj hp); exact IpKept.refl _
      | Later =>
        obtain ⟨_, hw, hp⟩ := Library.bind_ok_inv hp
        pop hp; obtain ⟨-, rfl, -⟩ := Prod.mk.inj (Library.ok_inj hp)
        exact keep.want hw
      | Never _ =>
        pop hp; obtain ⟨-, rfl, -⟩ := Prod.mk.inj (Library.ok_inj hp); exact IpKept.refl _
  have hEmitIp : ∀ {a b : Stack R MB} {u u' : fictionet_layer_udp.Udp UM U P' Rows Addr} {plan buf out'},
      tx.Stack.emit_udp_ip udp.fictionet_layer_udpmemoryMemoryInst a u plan buf = ok (b, u', out') →
      IpKept P a.ip b.ip := by
    intro a b u u' plan buf out' he
    unfold tx.Stack.emit_udp_ip at he; dsimp only at he
    split at he
    · pop2 he; pop2 he; pop2 he
      obtain ⟨⟨_, _⟩, hwrap, he⟩ := Library.bind_ok_inv he
      simp only [Std.uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at he
      obtain ⟨rfl, -⟩ := he; exact keep.wrap hwrap
    · obtain ⟨rfl, -⟩ := Prod.mk.inj (Library.ok_inj he); exact IpKept.refl _
  have hEmitEth : ∀ {a b : Stack R MB} {u u' : fictionet_layer_udp.Udp UM U P' Rows Addr} {plan buf out'},
      tx.Stack.emit_udp_eth udp.fictionet_layer_udpmemoryMemoryInst a u plan buf = ok (b, u', out') →
      IpKept P a.ip b.ip := by
    intro a b u u' plan buf out' he
    unfold tx.Stack.emit_udp_eth at he; dsimp only at he
    split at he
    · pop2 he; pop2 he; pop2 he
      obtain ⟨⟨ip1, _⟩, hwrap, he⟩ := Library.bind_ok_inv he; simp only [Std.uncurry_apply_pair] at he
      have hw := keep.wrap hwrap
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
          simp only [↓reduceIte] at hst1; exact sync_link_due_keeps_ip_state hst1
      split at he
      · pop2 he; pop he; cases (Library.ok_pair_inj he).1; rw [hst1Ip]; exact hw
      · cases (Library.ok_pair_inj he).1; rw [hst1Ip]; exact hw
    · cases (Library.ok_pair_inj he).1; exact IpKept.refl _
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
      unfold iface.egress.InterfaceOf.send_udp_ip at hsend
      obtain ⟨⟨obuf, _⟩, -, hsend⟩ := Library.bind_ok_inv hsend; simp only [Std.uncurry_apply_pair] at hsend
      cases obuf with
      | none =>
        obtain ⟨-, rfl, -⟩ := Prod.mk.inj (Library.ok_inj hsend)
        split at step <;> (obtain ⟨-, rfl, -⟩ := Prod.mk.inj (Library.ok_inj step); exact ⟨hr1, rfl, rfl⟩)
      | some _ =>
        obtain ⟨⟨_, _, _⟩, hemit, hsend⟩ := Library.bind_ok_inv hsend
        simp only [Std.uncurry_apply_pair] at hsend; pop hsend
        obtain ⟨-, rfl, -⟩ := Prod.mk.inj (Library.ok_inj hsend)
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
      unfold iface.egress.InterfaceOf.send_udp_eth at hsend
      obtain ⟨⟨obuf, _⟩, -, hsend⟩ := Library.bind_ok_inv hsend; simp only [Std.uncurry_apply_pair] at hsend
      cases obuf with
      | none =>
        obtain ⟨-, rfl, -⟩ := Prod.mk.inj (Library.ok_inj hsend)
        split at step <;> (obtain ⟨-, rfl, -⟩ := Prod.mk.inj (Library.ok_inj step); exact ⟨hr1, rfl, rfl⟩)
      | some _ =>
        obtain ⟨⟨_, _, _⟩, hemit, hsend⟩ := Library.bind_ok_inv hsend
        simp only [Std.uncurry_apply_pair] at hsend; pop hsend
        obtain ⟨-, rfl, -⟩ := Prod.mk.inj (Library.ok_inj hsend)
        have hr2 := hr1.trans (hEmitEth hemit)
        split at step <;> (obtain ⟨-, rfl, -⟩ := Prod.mk.inj (Library.ok_inj step); exact ⟨hr2, rfl, rfl⟩)

end StackGlue.Poll
