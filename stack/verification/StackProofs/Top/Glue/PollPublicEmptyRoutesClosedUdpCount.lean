import StackProofs.Top.Glue.PollPublicEmptyRoutesClosedUdpSync

/-! # `udp.count` preservation across frame delivery, pull phase, egress, and `InterfaceOf.poll` -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

local macro "pop" h:ident : tactic =>
  `(tactic| obtain ⟨_, _, $h⟩ := Library.bind_ok_inv $h)

local macro "pop2" h:ident : tactic =>
  `(tactic| (obtain ⟨⟨_, _⟩, _, $h⟩ := Library.bind_ok_inv $h; simp only [Std.uncurry_apply_pair] at $h:ident))

section UdpCountPreservationTail

variable {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr : Type}

local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "State" => EgressState R MB D TM UM TE UE B G C O U P Rows Addr

theorem deliver_frame_keeps_udp_count
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    (entries : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    {st st' : Stack R MB} {ss after : Socks} {frame}
    (run : Stack.deliver_frame (socketUpper tcp udp) st ss frame = ok (st', after)) :
    after.udp.count = ss.udp.count := by
  have hErr : ∀ {i i' : StackDriven.IpState R MB} {tick} {b a : Socks},
      error_taken (socketUpper tcp udp) i b tick = ok (i', a) → a.udp.count = b.udp.count := by
    intro i i' tick b a he
    unfold error_taken at he
    obtain ⟨⟨lesson, m⟩, hread, he⟩ := Library.bind_ok_inv he
    have h1 := socket_learned_keeps_udp_count hread
    cases lesson with
    | none => cases (Library.ok_pair_inj he).2; exact h1
    | some =>
      obtain ⟨_, _, he⟩ := Library.bind_ok_inv he
      cases (Library.ok_pair_inj he).2; exact h1
  have hHeld : ∀ {i i' : StackDriven.IpState R MB} {tick} {b a : Socks},
      deliver_ip_held (socketUpper tcp udp) i b tick = ok (i', a) → a.udp.count = b.udp.count := by
    intro i i' tick b a hh
    unfold deliver_ip_held at hh
    obtain ⟨held, _, hh⟩ := Library.bind_ok_inv hh
    obtain ⟨⟨mid, _⟩, hoff, hh⟩ := Library.bind_ok_inv hh
    obtain ⟨⟨_, _⟩, hread, hh⟩ := Library.bind_ok_inv hh
    obtain ⟨_, _, hh⟩ := Library.bind_ok_inv hh
    cases (Library.ok_pair_inj hh).2
    refine (hErr hread).trans ?_
    cases held with
    | none => cases (Library.ok_pair_inj hoff).1; rfl
    | some =>
      obtain ⟨⟨_, _⟩, harr, hoff⟩ := Library.bind_ok_inv hoff
      obtain ⟨_, _, hoff⟩ := Library.bind_ok_inv hoff
      cases (Library.ok_pair_inj hoff).1
      exact socket_arrive_keeps_udp_count entries harr
  have hPkt : ∀ {i i' : StackDriven.IpState R MB} {tick p answer} {b a : Socks},
      deliver_ip_packet (socketUpper tcp udp) i b tick p = ok (answer, i', a) → a.udp.count = b.udp.count := by
    intro i i' tick p answer b a hp
    unfold deliver_ip_packet at hp
    obtain ⟨⟨act, _⟩, _, hp⟩ := Library.bind_ok_inv hp
    cases act with
    | Done =>
      obtain ⟨_, hunb, hp⟩ := Library.bind_ok_inv hp
      cases (Prod.mk.inj (Library.ok_pair_inj hp).2).2
      exact socket_unblocked_keeps_udp_count hunb
    | Up =>
      obtain ⟨isErr, _, hp⟩ := Library.bind_ok_inv hp
      obtain ⟨⟨_, _⟩, harr, hp⟩ := Library.bind_ok_inv hp
      obtain ⟨_, _, hp⟩ := Library.bind_ok_inv hp
      have h1 := socket_arrive_keeps_udp_count entries harr
      cases isErr with
      | false => cases (Prod.mk.inj (Library.ok_pair_inj hp).2).2; exact h1
      | true =>
        obtain ⟨⟨_, _⟩, hread, hp⟩ := Library.bind_ok_inv hp
        cases (Prod.mk.inj (Library.ok_pair_inj hp).2).2
        exact (hErr hread).trans h1
    | Held =>
      obtain ⟨⟨_, _⟩, hdel, hp⟩ := Library.bind_ok_inv hp
      cases (Prod.mk.inj (Library.ok_pair_inj hp).2).2
      exact hHeld hdel
    | Refused => cases (Prod.mk.inj (Library.ok_pair_inj hp).2).2; rfl
  unfold Stack.deliver_frame at run
  obtain ⟨⟨a, _⟩, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨⟨_, _⟩, step, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  cases (Library.ok_pair_inj run).2
  cases a with
  | Done =>
    unfold Stack.link_took at step
    obtain ⟨_, _, step⟩ := Library.bind_ok_inv step
    obtain ⟨_, hunb, step⟩ := Library.bind_ok_inv step
    cases (Library.ok_pair_inj step).2
    exact socket_unblocked_keeps_udp_count hunb
  | Up =>
    obtain ⟨⟨o, _, _⟩, hdel, step⟩ := Library.bind_ok_inv step
    have h1 := hPkt hdel
    cases o with
    | none => cases (Library.ok_pair_inj step).2; exact h1
    | some =>
      unfold Stack.ip_refused at step
      obtain ⟨_, _, step⟩ := Library.bind_ok_inv step
      obtain ⟨_, hunb, step⟩ := Library.bind_ok_inv step
      cases (Library.ok_pair_inj step).2
      exact (socket_unblocked_keeps_udp_count hunb).trans h1
  | Held =>
    obtain ⟨_, hunb, step⟩ := Library.bind_ok_inv step
    cases (Library.ok_pair_inj step).2
    exact socket_unblocked_keeps_udp_count hunb
  | Refused => cases (Library.ok_pair_inj step).2; rfl

theorem receive_frames_keeps_udp_count
    {isIp acquiring : Bool} {driver : device.Device D}
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    (entries : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    {s next : iface.InterfaceOf R MB} {tick : time.Instant} {d d' : D}
    {before after : Socks} {received : Bool}
    (medium : acquiring = false → (isIp = true → s.stack.link.medium = .Ip) ∧
      (isIp = false → s.stack.link.medium = .Ethernet))
    (run : iface.ingress.InterfaceOf.receive_frames isIp acquiring driver tcp udp s tick d before =
      ok (received, next, d', after)) :
    after.udp.count = before.udp.count := by
  have hLoop : ∀ {s0 : iface.InterfaceOf R MB} {d0 : D} {b0 : Socks} {rec0 : Bool} {res},
      ReceiveLoopRun isIp acquiring driver tcp udp tick s0 d0 b0 rec0 res →
      (acquiring = false → (isIp = true → s0.stack.link.medium = .Ip) ∧
        (isIp = false → s0.stack.link.medium = .Ethernet)) →
      res.2.2.2.udp.count = b0.udp.count := by
    intro s0 d0 b0 rec0 res hrun
    induction hrun with
    | stop _ => intro _; rfl
    | @step s1 next1 _ _ _ b1 _ _ frame _ _ delivered _ _ ih =>
      intro hMed
      rw [deliver_branch_eq isIp acquiring tcp udp s1.stack b1 frame hMed] at delivered
      have hDel := deliver_frame_keeps_udp_count entries delivered
      obtain ⟨_, _, sameMed⟩ := deliver_frame_keeps_fields (socketUpper tcp udp) delivered
      have hMed' : acquiring = false → (isIp = true → next1.link.medium = .Ip) ∧
          (isIp = false → next1.link.medium = .Ethernet) := by
        intro h; obtain ⟨hi, he⟩ := hMed h
        exact ⟨fun y => sameMed.trans (hi y), fun n => sameMed.trans (he n)⟩
      exact (ih hMed').trans hDel
  exact hLoop ((receive_frames_loop_iff isIp acquiring driver tcp udp tick s d before false _).mp run) medium

theorem pull_phase_keeps_udp_count
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    (udpRows : RowsLawful udp.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst)
    (entries : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    {s s' : iface.InterfaceOf R MB} {ss after : Socks} {udpEmpty : Bool}
    (ready : PrefixUdp.socketReady udp ss)
    (run : iface.InterfaceOf.pull_phase tcp udp s ss = ok (udpEmpty, s', after)) :
    after.udp.count = ss.udp.count := by
  have hDrain : ∀ {start ip out tick} {b : Socks},
      StackEffect.DrainRun (R := R) (MB := MB) (socketUpper tcp udp) tick start ip b out →
      out.2.2.udp.count = b.udp.count := by
    intro start ip out tick b hd
    induction hd with
    | stop => rfl
    | taken _ told _ ih => exact ih.trans (socket_unblocked_keeps_udp_count told)
    | @up _ _ _ _ _ _ _ _ _ failure _ _ _ _ handed told _ ih =>
      cases failure with
      | none => cases Library.ok_inj handed; exact ih.trans (socket_unblocked_keeps_udp_count told)
      | some _ =>
        obtain ⟨_, _, _, _, hCount⟩ := socket_failed_v6_fields tcp udp entries handed
        exact ih.trans ((socket_unblocked_keeps_udp_count told).trans hCount)
  have hMaint : ∀ {changed} {st : Stack R MB} {mid : Socks},
      Stack.poll_maintenance_now (socketUpper tcp udp) s.stack ss = ok (changed, st, mid) →
      mid.udp.count = ss.udp.count := by
    intro changed st mid hm
    rw [poll_maintenance_now_eq] at hm
    obtain ⟨⟨_, m1⟩, hbr, hm⟩ := Library.bind_ok_inv hm
    obtain ⟨m2, hpull, hm⟩ := Library.bind_ok_inv hm
    pop2 hm
    have eq := Library.ok_inj hm
    simp only [Prod.mk.injEq] at eq
    obtain ⟨_, _, rfl⟩ := eq
    have hm1 : m1.udp.count = ss.udp.count := by
      split at hbr
      · unfold Stack.drain_link_up at hbr
        obtain ⟨⟨l, i, last⟩, hd, hbr⟩ := Library.bind_ok_inv hbr
        pop hbr
        cases (Library.ok_pair_inj hbr).2
        exact hDrain ((StackEffect.drain_link_up_loop_iff (socketUpper tcp udp) s.stack.link s.stack.ip ss s.stack.last_now (l, i, m1)).1 hd)
      · cases (Library.ok_pair_inj hbr).2; rfl
    unfold sockets.upper.SocketSet.pull_transports at hpull
    pop hpull; pop hpull; obtain ⟨q, -, hpull⟩ := Library.bind_ok_inv hpull
    cases q with
    | true => cases Library.ok_inj hpull; exact hm1
    | false =>
      obtain ⟨_, hpall, hpull⟩ := Library.bind_ok_inv hpull
      cases Library.ok_inj hpull
      exact (udp_pull_all_keeps_count udp hpall).trans hm1
  have native := run
  unfold iface.InterfaceOf.pull_phase at native
  obtain ⟨⟨changed, stack, mid⟩, hmaint, _⟩ := Library.bind_ok_inv native
  have hMidCount := hMaint hmaint
  have hMidReady := PrefixUdp.maintenance_ready udpRows entries (s := s) ready hmaint
  rw [pull_phase_eq tcp udp s ss hmaint] at run
  cases changed with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at run
    obtain ⟨_, _, rfl⟩ := run; exact hMidCount
  | true =>
    simp only [↓reduceIte] at run
    obtain ⟨needs, -, run⟩ := Library.bind_ok_inv run
    cases needs with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at run
      obtain ⟨_, _, rfl⟩ := run; exact hMidCount
    | true =>
      simp only [↓reduceIte] at run
      obtain ⟨ss2, hsync, run⟩ := Library.bind_ok_inv run
      simp only [ok.injEq, Prod.mk.injEq] at run
      obtain ⟨_, _, rfl⟩ := run
      exact (sync_socket_fields udpRows hMidReady hsync).2.1.trans hMidCount

private theorem tcp_step_keeps_udp_count {isIp : Bool}
    {driver : device.Device D} {tcp : sockets.TcpMemory TM TE B G C O}
    {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {s s' : iface.InterfaceOf R MB} {ts : time.Instant} {dev dev' : D}
    {set set' : Socks} {went : iface.Went}
    (step : iface.egress.InterfaceOf.tcp_step isIp driver tcp udp s ts dev set =
      ok (went, s', dev', set')) :
    set'.udp.count = set.udp.count := by
  have hSendIp : ∀ {st st' : Stack R MB} {b b' : Socks} {plan} {d d' : D} {sent : Bool},
      iface.egress.InterfaceOf.send_tcp_ip driver tcp udp st b plan ts d =
        ok (sent, st', b', d') → b'.udp = b.udp := by
    intro st st' b b' plan d d' sent hs
    unfold iface.egress.InterfaceOf.send_tcp_ip at hs
    obtain ⟨⟨ob, _⟩, -, hs⟩ := Library.bind_ok_inv hs; simp only [Std.uncurry_apply_pair] at hs
    cases ob with
    | none => simp only [ok.injEq, Prod.mk.injEq] at hs; obtain ⟨-, -, rfl, -⟩ := hs; rfl
    | some _ => pop hs; pop hs; simp only [ok.injEq, Prod.mk.injEq] at hs; obtain ⟨-, -, rfl, -⟩ := hs; rfl
  have hSendEth : ∀ {st st' : Stack R MB} {b b' : Socks} {plan} {d d' : D} {sent : Bool},
      iface.egress.InterfaceOf.send_tcp_eth driver tcp udp st b plan ts d =
        ok (sent, st', b', d') → b'.udp = b.udp := by
    intro st st' b b' plan d d' sent hs
    unfold iface.egress.InterfaceOf.send_tcp_eth at hs
    obtain ⟨⟨ob, _⟩, -, hs⟩ := Library.bind_ok_inv hs; simp only [Std.uncurry_apply_pair] at hs
    cases ob with
    | none => simp only [ok.injEq, Prod.mk.injEq] at hs; obtain ⟨-, -, rfl, -⟩ := hs; rfl
    | some _ => pop hs; pop hs; simp only [ok.injEq, Prod.mk.injEq] at hs; obtain ⟨-, -, rfl, -⟩ := hs; rfl
  unfold iface.egress.InterfaceOf.tcp_step at step
  cases isIp with
  | true =>
    simp only [↓reduceIte] at step
    obtain ⟨⟨tis, _, _⟩, -, step⟩ := Library.bind_ok_inv step; simp only [Std.uncurry_apply_pair] at step
    cases tis with
    | None | Retry => simp only [ok.injEq, Prod.mk.injEq] at step; obtain ⟨-, -, -, rfl⟩ := step; rfl
    | Emit _ =>
      obtain ⟨⟨_, _, _, _⟩, hs, step⟩ := Library.bind_ok_inv step; simp only [Std.uncurry_apply_pair] at step
      have hU := hSendIp hs
      split at step <;> (simp only [ok.injEq, Prod.mk.injEq] at step; obtain ⟨-, -, -, rfl⟩ := step; exact congrArg (·.count) hU)
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at step
    obtain ⟨⟨tes, _, _⟩, -, step⟩ := Library.bind_ok_inv step; simp only [Std.uncurry_apply_pair] at step
    cases tes with
    | None | Retry => simp only [ok.injEq, Prod.mk.injEq] at step; obtain ⟨-, -, -, rfl⟩ := step; rfl
    | Emit _ =>
      obtain ⟨⟨_, _, _, _⟩, hs, step⟩ := Library.bind_ok_inv step; simp only [Std.uncurry_apply_pair] at step
      have hU := hSendEth hs
      split at step <;> (simp only [ok.injEq, Prod.mk.injEq] at step; obtain ⟨-, -, -, rfl⟩ := step; exact congrArg (·.count) hU)

private theorem udp_step_keeps_udp_count {isIp : Bool}
    {driver : device.Device D} {tcp : sockets.TcpMemory TM TE B G C O}
    {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {s s' : iface.InterfaceOf R MB} {ts : time.Instant} {dev dev' : D}
    {set set' : Socks} {went : iface.Went}
    (step : iface.egress.InterfaceOf.udp_step isIp driver tcp udp s ts dev set =
      ok (went, s', dev', set')) :
    set'.udp.count = set.udp.count := by
  have hSendIp : ∀ {st st' : Stack R MB} {b b' : Socks} {plan} {d d' : D} {sent : Bool},
      iface.egress.InterfaceOf.send_udp_ip driver tcp udp st b plan ts d =
        ok (sent, st', b', d') → b'.udp.count = b.udp.count := by
    intro st st' b b' plan d d' sent hs
    unfold iface.egress.InterfaceOf.send_udp_ip at hs
    obtain ⟨⟨ob, _⟩, -, hs⟩ := Library.bind_ok_inv hs; simp only [Std.uncurry_apply_pair] at hs
    cases ob with
    | none => simp only [ok.injEq, Prod.mk.injEq] at hs; obtain ⟨-, -, rfl, -⟩ := hs; rfl
    | some _ => pop hs; pop hs; simp only [ok.injEq, Prod.mk.injEq] at hs; obtain ⟨-, -, rfl, -⟩ := hs; rfl
  have hSendEth : ∀ {st st' : Stack R MB} {b b' : Socks} {plan} {d d' : D} {sent : Bool},
      iface.egress.InterfaceOf.send_udp_eth driver tcp udp st b plan ts d =
        ok (sent, st', b', d') → b'.udp.count = b.udp.count := by
    intro st st' b b' plan d d' sent hs
    unfold iface.egress.InterfaceOf.send_udp_eth at hs
    obtain ⟨⟨ob, _⟩, -, hs⟩ := Library.bind_ok_inv hs; simp only [Std.uncurry_apply_pair] at hs
    cases ob with
    | none => simp only [ok.injEq, Prod.mk.injEq] at hs; obtain ⟨-, -, rfl, -⟩ := hs; rfl
    | some _ => pop hs; pop hs; simp only [ok.injEq, Prod.mk.injEq] at hs; obtain ⟨-, -, rfl, -⟩ := hs; rfl
  unfold iface.egress.InterfaceOf.udp_step at step
  cases isIp with
  | true =>
    simp only [↓reduceIte] at step
    obtain ⟨⟨uis, _, _⟩, -, step⟩ := Library.bind_ok_inv step; simp only [Std.uncurry_apply_pair] at step
    cases uis with
    | None | Retry => simp only [ok.injEq, Prod.mk.injEq] at step; obtain ⟨-, -, -, rfl⟩ := step; rfl
    | Emit _ =>
      obtain ⟨⟨_, _, _, _⟩, hs, step⟩ := Library.bind_ok_inv step; simp only [Std.uncurry_apply_pair] at step
      have hU := hSendIp hs
      split at step <;> (simp only [ok.injEq, Prod.mk.injEq] at step; obtain ⟨-, -, -, rfl⟩ := step; exact hU)
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at step
    obtain ⟨⟨ues, _, _⟩, -, step⟩ := Library.bind_ok_inv step; simp only [Std.uncurry_apply_pair] at step
    cases ues with
    | None | Retry => simp only [ok.injEq, Prod.mk.injEq] at step; obtain ⟨-, -, -, rfl⟩ := step; rfl
    | Emit _ =>
      obtain ⟨⟨_, _, _, _⟩, hs, step⟩ := Library.bind_ok_inv step; simp only [Std.uncurry_apply_pair] at step
      have hU := hSendEth hs
      split at step <;> (simp only [ok.injEq, Prod.mk.injEq] at step; obtain ⟨-, -, -, rfl⟩ := step; exact hU)

theorem turn_keeps_udp_count {isIp : Bool}
    {driver : device.Device D} {tcp : sockets.TcpMemory TM TE B G C O}
    {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {s s' : iface.InterfaceOf R MB} {ts : time.Instant} {dev dev' : D}
    {set set' : Socks} {tcpDue udpMay changed marked : Bool} {went : iface.Went}
    (hTurn : iface.egress.InterfaceOf.turn isIp driver tcp udp s ts dev set (tcpDue, udpMay) changed =
      ok (went, s', dev', set', marked)) :
    set'.udp.count = set.udp.count := by
  have hTcpRun : ∀ {udpMay' : Bool} {s0 s1 : iface.InterfaceOf R MB} {dev0 dev1 : D}
      {set0 set1 : Socks} {sent0 sent1 : Bool} {w : iface.Went},
      TcpTurnRun isIp driver tcp udp ts udpMay' s0 dev0 set0 sent0 s1 dev1 set1 sent1 w →
      set1.udp.count = set0.udp.count := by
    intro _ _ _ _ _ _ _ _ _ _ hr
    induction hr with
    | stop _ step | sentYield step _ _ =>
      exact tcp_step_keeps_udp_count step
    | sentIdle step _ _ _ | sentYieldWake step _ _ _ _ =>
      have h := tcp_step_keeps_udp_count step; exact h
    | sentMore step _ _ _ ih =>
      exact ih.trans (tcp_step_keeps_udp_count step)
    | sentMoreWake step _ _ _ _ _ ih =>
      have h := tcp_step_keeps_udp_count step; exact ih.trans h
  have hUdpRun : ∀ {tcpDue' : Bool} {s0 s1 : iface.InterfaceOf R MB} {dev0 dev1 : D}
      {set0 set1 : Socks} {sent0 sent1 : Bool} {w : iface.Went},
      UdpTurnRun isIp driver tcp udp ts tcpDue' s0 dev0 set0 sent0 s1 dev1 set1 sent1 w →
      set1.udp.count = set0.udp.count := by
    intro _ _ _ _ _ _ _ _ _ _ hr
    induction hr with
    | stop _ step | sentYield step _ => exact udp_step_keeps_udp_count step
    | sentMore step _ _ ih => exact ih.trans (udp_step_keeps_udp_count step)
  unfold iface.egress.InterfaceOf.turn at hTurn
  obtain ⟨firstTcp, -, hTurn⟩ := Library.bind_ok_inv hTurn
  cases firstTcp with
  | true =>
    simp only [↓reduceIte] at hTurn
    obtain ⟨⟨s1, dev1, set1, _, w1⟩, hFirst, hTurn⟩ := Library.bind_ok_inv hTurn
    simp only [Std.uncurry_apply_pair] at hTurn
    have h1 : set1.udp.count = set.udp.count := by
      cases tcpDue with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at hFirst
        obtain ⟨-, -, rfl, -⟩ := hFirst; rfl
      | true =>
        simp only [↓reduceIte] at hFirst
        obtain ⟨⟨w', s2, dev2, set2, _⟩, hrun, hFirst⟩ := Library.bind_ok_inv hFirst
        simp only [Std.uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at hFirst
        obtain ⟨-, -, rfl, -⟩ := hFirst
        obtain ⟨setMid, _, _, hRun, _, rfl, -⟩ := tcp_turn_to_run hrun
        have h := hTcpRun hRun; exact h
    cases w1 with
    | Sent | Retry | Full =>
      simp only [ok.injEq, Prod.mk.injEq] at hTurn; obtain ⟨-, -, -, rfl, -⟩ := hTurn; exact h1
    | Nothing =>
      cases udpMay with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at hTurn
        obtain ⟨-, -, -, rfl, -⟩ := hTurn; exact h1
      | true =>
        simp only [↓reduceIte] at hTurn
        obtain ⟨_, hRun, _⟩ := udp_turn_to_run hTurn
        exact (hUdpRun hRun).trans h1
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hTurn
    obtain ⟨⟨s1, dev1, set1, _, w1⟩, hFirst, hTurn⟩ := Library.bind_ok_inv hTurn
    simp only [Std.uncurry_apply_pair] at hTurn
    have h1 : set1.udp.count = set.udp.count := by
      cases udpMay with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at hFirst
        obtain ⟨-, -, rfl, -⟩ := hFirst; rfl
      | true =>
        simp only [↓reduceIte] at hFirst
        obtain ⟨⟨w', s2, dev2, set2, _⟩, hrun, hFirst⟩ := Library.bind_ok_inv hFirst
        simp only [Std.uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at hFirst
        obtain ⟨-, -, rfl, -⟩ := hFirst
        obtain ⟨_, hRun, _⟩ := udp_turn_to_run hrun
        exact hUdpRun hRun
    cases w1 with
    | Sent | Retry | Full =>
      simp only [ok.injEq, Prod.mk.injEq] at hTurn; obtain ⟨-, -, -, rfl, -⟩ := hTurn; exact h1
    | Nothing =>
      cases tcpDue with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at hTurn
        obtain ⟨-, -, -, rfl, -⟩ := hTurn; exact h1
      | true =>
        simp only [↓reduceIte] at hTurn
        obtain ⟨setMid, _, _, hRun, _, rfl, -⟩ := tcp_turn_to_run hTurn
        have h := hTcpRun hRun; exact h.trans h1

theorem egress_loop_keeps_udp_count {isIp udpEmpty : Bool}
    {driver : device.Device D} {now : time.Instant}
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {start out : State} {before changed : Bool}
    (run : EgressLoopRun driver now tcp udp isIp udpEmpty start out before changed) :
    out.sockets.udp.count = start.sockets.udp.count := by
  have hRound : ∀ {tcpIdle : Bool} {s : State} {b : Bool} {adv},
      egressRound isIp udpEmpty tcpIdle driver now tcp udp s b = ok adv →
      match adv with
      | .next s' _ => s'.sockets.udp.count = s.sockets.udp.count
      | .stop s' _ _ => s'.sockets.udp.count = s.sockets.udp.count := by
    intro tcpIdle s b adv hr
    unfold egressRound egressRoundBody at hr
    pop hr; pop hr; obtain ⟨⟨uSt, waits⟩, huSt, hr⟩ := Library.bind_ok_inv hr
    simp only [Std.uncurry_apply_pair] at hr
    have huEq : uSt = s.sockets.udp := by
      cases udpEmpty with
      | true => simp only [↓reduceIte, ok.injEq, Prod.mk.injEq] at huSt; exact huSt.1.symm
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at huSt
        pop huSt; simp only [ok.injEq, Prod.mk.injEq] at huSt; exact huSt.1.symm
    split at hr
    · obtain ⟨⟨went, _, _, set1, _⟩, hturn, hr⟩ := Library.bind_ok_inv hr
      simp only [Std.uncurry_apply_pair] at hr
      have h1 : set1.udp.count = s.sockets.udp.count := by
        simpa only [huEq] using turn_keeps_udp_count hturn
      cases went with
      | Sent | Nothing | Full => cases Library.ok_inj hr; exact h1
      | Retry =>
        obtain ⟨⟨lw, _, _⟩, -, hr⟩ := Library.bind_ok_inv hr; simp only [Std.uncurry_apply_pair] at hr
        cases lw with
        | Retry | Nothing | Full => cases Library.ok_inj hr; exact h1
        | Sent =>
          obtain ⟨⟨cont, _, _, _⟩, -, hr⟩ := Library.bind_ok_inv hr; simp only [Std.uncurry_apply_pair] at hr
          cases cont with
          | false => simp only [Bool.false_eq_true, ↓reduceIte] at hr; cases Library.ok_inj hr; exact h1
          | true =>
            simp only [↓reduceIte] at hr
            obtain ⟨tf, -, hr⟩ := Library.bind_ok_inv hr
            cases tf with
            | false => simp only [Bool.false_eq_true, ↓reduceIte] at hr; cases Library.ok_inj hr; exact h1
            | true =>
              simp only [↓reduceIte] at hr; pop hr
              obtain ⟨us, hpall, hr⟩ := Library.bind_ok_inv hr
              cases Library.ok_inj hr
              exact (udp_pull_all_keeps_count udp hpall).trans h1
    · cases Library.ok_inj hr; exact congrArg (·.count) huEq
  have hUntil : ∀ {tcpIdle : Bool} {s0 out0 : State} {b0 ch0 res0 : Bool},
      UntilRun (egressRound isIp udpEmpty tcpIdle driver now tcp udp) s0 b0 out0 ch0 res0 →
      out0.sockets.udp.count = s0.sockets.udp.count := by
    intro tcpIdle s0 out0 b0 ch0 res0 hu
    induction hu with
    | stop h => exact hRound h
    | next h _ ih => exact ih.trans (hRound h)
  have hPhase : ∀ {tcpIdle : Bool} {s0 out0 : State} {b0 ch0 res0 : Bool},
      UntilBlockedRun driver now tcp udp isIp udpEmpty tcpIdle s0 b0 out0 ch0 res0 →
      out0.sockets.udp.count = s0.sockets.udp.count := by
    intro tcpIdle s0 out0 b0 ch0 res0 hp
    cases hp with
    | full _ => rfl
    | ready _ turns => simpa only using hUntil turns
  have hPullAfter : ∀ {s0 : State} {r0 : Socks},
      pullAfterRetry udp s0 = ok r0 → r0.udp.count = s0.sockets.udp.count := by
    intro s0 r0 hp
    unfold pullAfterRetry at hp
    obtain ⟨tf, -, hp⟩ := Library.bind_ok_inv hp
    cases tf with
    | false => simp only [Bool.false_eq_true, ↓reduceIte] at hp; cases Library.ok_inj hp; rfl
    | true =>
      simp only [↓reduceIte] at hp; pop hp
      obtain ⟨_, hpall, hp⟩ := Library.bind_ok_inv hp
      cases Library.ok_inj hp; exact udp_pull_all_keeps_count udp hpall
  have hResume : ∀ {tcpIdle : Bool} {s0 out0 : State},
      ResumeRun driver now tcp udp isIp udpEmpty tcpIdle s0 out0 →
      out0.sockets.udp.count = s0.sockets.udp.count := by
    intro tcpIdle s0 out0 hres
    induction hres with
    | @stop st _ ready _ pulled phase =>
      exact (hPhase (egress_phase_to_run (start := { st with sockets := ready }) phase)).trans
        (hPullAfter pulled)
    | @again st _ _ ready _ pulled phase _ ih =>
      exact ih.trans ((hPhase (egress_phase_to_run (start := { st with sockets := ready }) phase)).trans
        (hPullAfter pulled))
  obtain ⟨tcpIdle, mid, resume, _, phase, finish⟩ := run
  have hMid := hPhase phase
  cases resume with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at finish
    rw [finish]; exact hMid
  | true =>
    simp only [↓reduceIte] at finish
    exact (hResume finish).trans hMid

theorem finish_frame_cycle_keeps_udp_count {isIp : Bool}
    {driver : device.Device D} {now : time.Instant}
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    (tcpRows : RowsLawful tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    {start out : State} {received udpEmpty : Bool} {answer : iface.PollResult}
    (h : iface.InterfaceOf.finish_frame_cycle isIp driver tcp udp
      start.ifaceState now start.dev start.sockets received udpEmpty = ok (answer, out.toTuple)) :
    out.sockets.udp.count = start.sockets.udp.count := by
  obtain ⟨mid, _, _, loop, sweep, _, _, _⟩ := finish_frame_cycle_iff.mp h
  have h1 := egress_loop_keeps_udp_count loop
  have h2 := (finish_egress_poll_keeps_too_big tcpRows sweep).2
  exact (congrArg (·.count) h2).trans h1


end UdpCountPreservationTail

#print axioms udpConfiguredStable_sending_nil_of_zero_named
#print axioms stagedUdpSyncBatchStep_of_zero_named
#print axioms udp_pull_all_keeps_count
#print axioms prepare_sockets_bootstrap_keeps_udp_count
#print axioms deliver_frame_keeps_udp_count
#print axioms receive_frames_keeps_udp_count
#print axioms pull_phase_keeps_udp_count
#print axioms turn_keeps_udp_count
#print axioms egress_loop_keeps_udp_count
#print axioms finish_frame_cycle_keeps_udp_count

end StackGlue.Poll
