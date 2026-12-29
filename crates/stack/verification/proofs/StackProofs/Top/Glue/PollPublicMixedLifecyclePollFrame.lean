import StackProofs.Effect.Sockets.PullTransports
import StackProofs.Top.Glue.PollPublicMixedLifecyclePollFrameBase
import StackProofs.Effect.Tx.PrepareUdpIp
import StackProofs.Effect.Tx.SendUdpIp
import StackProofs.Effect.Tx.PrepareUdpEth
import StackProofs.Effect.Tx.DeferUdpEth
import StackProofs.Effect.Tx.SendUdpEth

/-! # `UdpSocketsPollFrame` across the maintenance of a poll, `pull_phase` and `turn` -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open _root_.Ip.Calls (IpMemory)
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

local macro "pop" h:ident : tactic =>
  `(tactic| obtain ⟨_, _, $h⟩ := Library.bind_ok_inv $h)

local macro "pop2" h:ident : tactic =>
  `(tactic| (obtain ⟨⟨_, _⟩, _, $h⟩ := Library.bind_ok_inv $h; simp only [Std.uncurry_apply_pair] at $h:ident))

section PollPhaseFrames

variable {im : IpMemory} {D TM UM TE UE B G C O U P Rows Addr : Type}

local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "Udp" => fictionet_layer_udp.Udp UM U P Rows Addr

/-- `Stack.poll_maintenance_now` preserves `UdpSocketsPollFrame`. -/
theorem poll_maintenance_now_pollFrame
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    (udpRows : RowsLawful (udpRowsOf udp))
    (entries : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    {st st' : stackOn! lm im} {ss ss' : Socks} {changed : Bool}
    (maintained : Stack.poll_maintenance_now lm.mem im.mem (socketUpper tcp udp) st ss = ok (changed, st', ss')) :
    UdpSocketsPollFrame udp ss.udp ss'.udp := by
  have hDrain : ∀ {start ip out tick} {b : Socks},
      StackEffect.DrainRun (lm := lm) (im := im) (socketUpper tcp udp) tick start ip b out →
      UdpSocketsPollFrame udp b.udp out.2.2.udp := by
    intro start ip out tick b hd
    induction hd with
    | stop => exact .refl _
    | taken _ told _ ih => exact (socket_unblocked_pollFrame udpRows told).trans ih
    | @up _ _ _ _ _ _ _ _ _ failure _ _ _ _ handed told _ ih =>
      have h1 := match failure, handed with
        | none, h => by cases Library.ok_inj h; exact UdpSocketsPollFrame.refl _
        | some _, h => socket_failed_v6_pollFrame udpRows entries h
      exact (h1.trans (socket_unblocked_pollFrame udpRows told)).trans ih
  rw [poll_maintenance_now_eq] at maintained
  obtain ⟨⟨_, m1⟩, hbr, maintained⟩ := Library.bind_ok_inv maintained
  obtain ⟨m2, hpull, maintained⟩ := Library.bind_ok_inv maintained
  pop2 maintained
  have eq := Library.ok_inj maintained
  simp only [Prod.mk.injEq] at eq
  obtain ⟨_, _, rfl⟩ := eq
  have hm1 : UdpSocketsPollFrame udp ss.udp m1.udp := by
    split at hbr
    · unfold Stack.drain_link_up at hbr
      obtain ⟨⟨l, i, last⟩, hd, hbr⟩ := Library.bind_ok_inv hbr
      pop hbr; cases (Library.ok_pair_inj hbr).2
      exact hDrain ((StackEffect.drain_link_up_loop_iff (socketUpper tcp udp) st.link st.ip ss st.last_now (l, i, m1)).1 hd)
    · cases (Library.ok_pair_inj hbr).2; exact .refl _
  obtain ⟨_, first, rest⟩ := StackEffect.socketSet_pull_transports_iff.mp hpull
  obtain ⟨_, _, _, rfl⟩ := StackEffect.socketSet_pull_tcp_iff.mp first
  rcases rest with ⟨_, _, rfl⟩ | ⟨_, _, _, hpall, rfl⟩
  · exact hm1
  · exact hm1.trans (udp_pull_all_pollFrame udpRows entries hpall)

theorem pull_phase_pollFrame
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    (udpRows : RowsLawful (udpRowsOf udp))
    (entries : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    {s s' : ifaceOn! lm im} {ss after : Socks} {udpEmpty : Bool}
    (run : iface.InterfaceOf.pull_phase lm.mem im.mem tcp udp s ss = ok (udpEmpty, s', after)) :
    UdpSocketsPollFrame udp ss.udp after.udp := by
  have native := run
  unfold iface.InterfaceOf.pull_phase at native
  obtain ⟨⟨changed, stack, mid⟩, hmaint, _⟩ := Library.bind_ok_inv native
  have hMidFr := poll_maintenance_now_pollFrame udpRows entries hmaint
  rw [pull_phase_eq tcp udp s ss hmaint] at run
  cases changed with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at run
    obtain ⟨_, _, rfl⟩ := run; exact hMidFr
  | true =>
    simp only [↓reduceIte] at run
    obtain ⟨needs, -, run⟩ := Library.bind_ok_inv run
    cases needs with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at run
      obtain ⟨_, _, rfl⟩ := run; exact hMidFr
    | true =>
      simp only [↓reduceIte] at run
      obtain ⟨ss2, hsync, run⟩ := Library.bind_ok_inv run
      simp only [ok.injEq, Prod.mk.injEq] at run
      obtain ⟨_, _, rfl⟩ := run
      exact hMidFr.trans (sync_sockets_slow_pollFrame udpRows hsync)

private theorem tcp_step_keeps_udp_eq {isIp : Bool}
    {driver : device.Device D} {tcp : sockets.TcpMemory TM TE B G C O}
    {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {s s' : ifaceOn! lm im} {ts : time.Instant} {dev dev' : D}
    {set set' : Socks} {went : iface.Went}
    (step : iface.egress.InterfaceOf.tcp_step isIp lm.mem im.mem driver tcp udp s ts dev set =
      ok (went, s', dev', set')) :
    set'.udp = set.udp := by
  unfold iface.egress.InterfaceOf.tcp_step at step
  cases isIp with
  | true =>
    simp only [↓reduceIte] at step
    obtain ⟨⟨tis, _, _⟩, -, step⟩ := Library.bind_ok_inv step; simp only [Std.uncurry_apply_pair] at step
    cases tis with
    | None | Retry => simp only [ok.injEq, Prod.mk.injEq] at step; obtain ⟨-, -, -, rfl⟩ := step; rfl
    | Emit _ =>
      obtain ⟨⟨_, _, _, _⟩, hs, step⟩ := Library.bind_ok_inv step; simp only [Std.uncurry_apply_pair] at step
      have hU := (send_tcp_ip_calls driver tcp udp hs).2
      split at step <;> (simp only [ok.injEq, Prod.mk.injEq] at step; obtain ⟨-, -, -, rfl⟩ := step; exact hU)
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at step
    obtain ⟨⟨tes, _, _⟩, -, step⟩ := Library.bind_ok_inv step; simp only [Std.uncurry_apply_pair] at step
    cases tes with
    | None | Retry => simp only [ok.injEq, Prod.mk.injEq] at step; obtain ⟨-, -, -, rfl⟩ := step; rfl
    | Emit _ =>
      obtain ⟨⟨_, _, _, _⟩, hs, step⟩ := Library.bind_ok_inv step; simp only [Std.uncurry_apply_pair] at step
      have hU := (send_tcp_eth_calls driver tcp udp hs).2
      split at step <;> (simp only [ok.injEq, Prod.mk.injEq] at step; obtain ⟨-, -, -, rfl⟩ := step; exact hU)

private theorem prepare_udp_ip_txMonotone {mem : memory.Memory UM U P Rows Addr}
    (law : RowsLawful mem.fictionet_corelayerRowsSelf_RowsSocketInst)
    {st st' : stackOn! lm im} {u u' : Udp} {step : tx.UdpIpStep}
    (h : tx.Stack.prepare_udp_ip lm.mem im.mem mem st u = ok (step, st', u')) :
    UdpRowsTxEmptyMonotone mem u u' := by
  cases StackEffect.Tx.PrepareUdpIp.of_run h with
  | idle offered | emit offered _ _ => exact (prepare_aged law offered).1.rows.txMonotone law
  | later offered _ _ deferred => exact ((prepare_aged law offered).1.rows.txMonotone law).trans ((deferred_aged law deferred).rows.txMonotone law)
  | never offered _ unsent => exact ((prepare_aged law offered).1.rows.txMonotone law).trans ((unsent_rows_aged law unsent).txMonotone law)

private theorem prepare_udp_eth_txMonotone {mem : memory.Memory UM U P Rows Addr}
    (law : RowsLawful mem.fictionet_corelayerRowsSelf_RowsSocketInst)
    {st st' : stackOn! lm im} {u u' : Udp} {step : tx.UdpEthStep}
    (h : tx.Stack.prepare_udp_eth lm.mem im.mem mem st u = ok (step, st', u')) :
    UdpRowsTxEmptyMonotone mem u u' := by
  have hUnres : ∀ {st0 st1 : stackOn! lm im} {u0 u1 : Udp} {now : U64} {req : fictionet_interface_packets.Frame U32},
      tx.Stack.prepare_udp_unresolved_eth lm.mem im.mem mem st0 u0 now req = ok (st1, u1) →
      UdpRowsTxEmptyMonotone mem u0 u1 := by
    intro st0 st1 u0 u1 now req hu
    cases StackEffect.Tx.DeferUdpEth.of_run hu with
    | @waits _ _ o ua _ _ _ _ hw _ hdef =>
      have h1 : UdpRowsTxEmptyMonotone mem u0 ua := by
        cases o with
        | none => cases Library.ok_inj hw; exact .refl _
        | some _ => exact (waiting_for_v6_aged law hw).rows.txMonotone law
      exact h1.trans ((deferred_aged law hdef).rows.txMonotone law)
  cases StackEffect.Tx.PrepareUdpEth.of_run h with
  | idle hprep | emit hprep _ _ _ _ => exact (prepare_aged law hprep).1.rows.txMonotone law
  | unresolved hprep _ _ hdef =>
    have h1 := (prepare_aged law hprep).1.rows.txMonotone law
    exact h1.trans (hUnres hdef.run)
  | refused hprep _ _ _ huns | never hprep _ huns =>
    have h1 := (prepare_aged law hprep).1.rows.txMonotone law
    exact h1.trans ((unsent_rows_aged law huns).txMonotone law)
  | later hprep _ _ hdef =>
    have h1 := (prepare_aged law hprep).1.rows.txMonotone law
    exact h1.trans ((deferred_aged law hdef).rows.txMonotone law)

private theorem udp_step_pollFrame {isIp : Bool}
    {driver : device.Device D} {tcp : sockets.TcpMemory TM TE B G C O}
    {udp : sockets.UdpMemory UM UE U P Rows Addr}
    (udpRows : RowsLawful (udpRowsOf udp))
    {s s' : ifaceOn! lm im} {ts : time.Instant} {dev dev' : D}
    {set set' : Socks} {went : iface.Went}
    (step : iface.egress.InterfaceOf.udp_step isIp lm.mem im.mem driver tcp udp s ts dev set =
      ok (went, s', dev', set')) :
    UdpSocketsPollFrame udp set.udp set'.udp := by
  have hEmitIp : ∀ {st st' : stackOn! lm im} {u u' : Udp} {plan buf out'},
      tx.Stack.emit_udp_ip lm.mem im.mem (udpMemOf udp) st u plan buf = ok (st', u', out') →
      UdpRowsTxEmptyMonotone (udpMemOf udp) u u' := by
    intro st st' u u' plan buf out' h
    unfold tx.Stack.emit_udp_ip at h; dsimp only at h; split at h
    · pop2 h; obtain ⟨⟨u1, _⟩, hemit, h⟩ := Library.bind_ok_inv h
      simp only [Std.uncurry_apply_pair] at h; pop2 h; pop2 h
      simp only [ok.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl, -⟩ := h
      exact (emit_aged udpRows hemit).rows.txMonotone udpRows
    · simp only [ok.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl, -⟩ := h; exact .refl _
  have hEmitEth : ∀ {st st' : stackOn! lm im} {u u' : Udp} {plan buf out'},
      tx.Stack.emit_udp_eth lm.mem im.mem (udpMemOf udp) st u plan buf = ok (st', u', out') →
      UdpRowsTxEmptyMonotone (udpMemOf udp) u u' := by
    intro st st' u u' plan buf out' h
    unfold tx.Stack.emit_udp_eth at h; dsimp only at h; split at h
    · pop2 h; obtain ⟨⟨u1, _⟩, hemit, h⟩ := Library.bind_ok_inv h
      simp only [Std.uncurry_apply_pair] at h; pop2 h; pop2 h; pop2 h; pop2 h; pop2 h; pop h
      split at h
      · pop2 h; pop h; simp only [ok.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl, -⟩ := h
        exact (emit_aged udpRows hemit).rows.txMonotone udpRows
      · simp only [ok.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl, -⟩ := h
        exact (emit_aged udpRows hemit).rows.txMonotone udpRows
    · simp only [ok.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl, -⟩ := h; exact .refl _
  have hSendIp : ∀ {st st' : stackOn! lm im} {b b' : Socks} {plan} {d d' : D} {sent : Bool},
      iface.egress.InterfaceOf.send_udp_ip lm.mem im.mem driver tcp udp st b plan ts d =
        ok (sent, st', b', d') → UdpSocketsPollFrame udp b.udp b'.udp := by
    intro st st' b b' plan d d' sent hs
    cases StackEffect.Tx.SendUdpIp.of_run hs with
    | refused _ =>
      exact .refl _
    | @sent _ _ _ u' _ _ _ hemit _ =>
      exact ⟨rfl, rfl, fun es hRef => ⟨es, hRef, rfl, fun _ _ _ h1 h2 => by
        cases Option.some.inj (h1.symm.trans h2)
        exact ⟨rfl, rfl, rfl⟩⟩, hEmitIp hemit⟩
  have hSendEth : ∀ {st st' : stackOn! lm im} {b b' : Socks} {plan} {d d' : D} {sent : Bool},
      iface.egress.InterfaceOf.send_udp_eth lm.mem im.mem driver tcp udp st b plan ts d =
        ok (sent, st', b', d') → UdpSocketsPollFrame udp b.udp b'.udp := by
    intro st st' b b' plan d d' sent hs
    cases StackEffect.Tx.SendUdpEth.of_run hs with
    | refused _ => exact .refl _
    | sent _ hemit _ =>
      exact ⟨rfl, rfl, fun es hRef => ⟨es, hRef, rfl, fun _ _ _ h1 h2 => by
        cases Option.some.inj (h1.symm.trans h2); exact ⟨rfl, rfl, rfl⟩⟩, hEmitEth hemit⟩
  unfold iface.egress.InterfaceOf.udp_step at step
  cases isIp with
  | true =>
    simp only [↓reduceIte] at step
    obtain ⟨⟨uis, _, u1⟩, hprep, step⟩ := Library.bind_ok_inv step; simp only [Std.uncurry_apply_pair] at step
    have hFr1 : UdpSocketsPollFrame udp set.udp { set.udp with udp := u1 } :=
      ⟨rfl, rfl, fun es hRef => ⟨es, hRef, rfl, fun _ _ _ h1 h2 => by
        cases Option.some.inj (h1.symm.trans h2); exact ⟨rfl, rfl, rfl⟩⟩,
        prepare_udp_ip_txMonotone udpRows hprep⟩
    cases uis with
    | None | Retry => simp only [ok.injEq, Prod.mk.injEq] at step; obtain ⟨-, -, -, rfl⟩ := step; exact hFr1
    | Emit _ =>
      obtain ⟨⟨_, _, _, _⟩, hs, step⟩ := Library.bind_ok_inv step; simp only [Std.uncurry_apply_pair] at step
      have hFr2 := hSendIp hs
      split at step <;> (simp only [ok.injEq, Prod.mk.injEq] at step; obtain ⟨-, -, -, rfl⟩ := step; exact hFr1.trans hFr2)
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at step
    obtain ⟨⟨ues, _, u1⟩, hprep, step⟩ := Library.bind_ok_inv step; simp only [Std.uncurry_apply_pair] at step
    have hFr1 : UdpSocketsPollFrame udp set.udp { set.udp with udp := u1 } :=
      ⟨rfl, rfl, fun es hRef => ⟨es, hRef, rfl, fun _ _ _ h1 h2 => by
        cases Option.some.inj (h1.symm.trans h2); exact ⟨rfl, rfl, rfl⟩⟩,
        prepare_udp_eth_txMonotone udpRows hprep⟩
    cases ues with
    | None | Retry => simp only [ok.injEq, Prod.mk.injEq] at step; obtain ⟨-, -, -, rfl⟩ := step; exact hFr1
    | Emit _ =>
      obtain ⟨⟨_, _, _, _⟩, hs, step⟩ := Library.bind_ok_inv step; simp only [Std.uncurry_apply_pair] at step
      have hFr2 := hSendEth hs
      split at step <;> (simp only [ok.injEq, Prod.mk.injEq] at step; obtain ⟨-, -, -, rfl⟩ := step; exact hFr1.trans hFr2)

theorem turn_pollFrame {isIp : Bool}
    {driver : device.Device D} {tcp : sockets.TcpMemory TM TE B G C O}
    {udp : sockets.UdpMemory UM UE U P Rows Addr}
    (udpRows : RowsLawful (udpRowsOf udp))
    {s s' : ifaceOn! lm im} {ts : time.Instant} {dev dev' : D}
    {set set' : Socks} {tcpDue udpMay changed marked : Bool} {went : iface.Went}
    (hTurn : iface.egress.InterfaceOf.turn isIp lm.mem im.mem driver tcp udp s ts dev set (tcpDue, udpMay) changed =
      ok (went, s', dev', set', marked)) :
    UdpSocketsPollFrame udp set.udp set'.udp := by
  have hTcpRun : ∀ {udpMay' : Bool} {s0 s1 : ifaceOn! lm im} {dev0 dev1 : D}
      {set0 set1 : Socks} {sent0 sent1 : Bool} {w : iface.Went},
      TcpTurnRun isIp driver tcp udp ts udpMay' s0 dev0 set0 sent0 s1 dev1 set1 sent1 w →
      set1.udp = set0.udp := by
    intro _ _ _ _ _ _ _ _ _ _ hr
    induction hr with
    | stop _ step | sentYield step _ _ => exact tcp_step_keeps_udp_eq step
    | sentIdle step _ _ _ | sentYieldWake step _ _ _ _ => dsimp only; exact tcp_step_keeps_udp_eq step
    | sentMore step _ _ _ ih => exact ih.trans (tcp_step_keeps_udp_eq step)
    | sentMoreWake step _ _ _ _ _ ih => dsimp only at ih ⊢; exact ih.trans (tcp_step_keeps_udp_eq step)
  have hUdpRun : ∀ {tcpDue' : Bool} {s0 s1 : ifaceOn! lm im} {dev0 dev1 : D}
      {set0 set1 : Socks} {sent0 sent1 : Bool} {w : iface.Went},
      UdpTurnRun isIp driver tcp udp ts tcpDue' s0 dev0 set0 sent0 s1 dev1 set1 sent1 w →
      UdpSocketsPollFrame udp set0.udp set1.udp := by
    intro _ _ _ _ _ _ _ _ _ _ hr
    induction hr with
    | stop _ step | sentYield step _ => exact udp_step_pollFrame udpRows step
    | sentMore step _ _ ih => exact (udp_step_pollFrame udpRows step).trans ih
  unfold iface.egress.InterfaceOf.turn at hTurn
  obtain ⟨firstTcp, -, hTurn⟩ := Library.bind_ok_inv hTurn
  cases firstTcp with
  | true =>
    simp only [↓reduceIte] at hTurn
    obtain ⟨⟨s1, dev1, set1, _, w1⟩, hFirst, hTurn⟩ := Library.bind_ok_inv hTurn
    simp only [Std.uncurry_apply_pair] at hTurn
    have h1 : set1.udp = set.udp := by
      cases tcpDue with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at hFirst
        obtain ⟨-, -, rfl, -⟩ := hFirst; rfl
      | true =>
        simp only [↓reduceIte] at hFirst
        obtain ⟨⟨w', s2, dev2, set2, _⟩, hrun, hFirst⟩ := Library.bind_ok_inv hFirst
        simp only [Std.uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at hFirst
        obtain ⟨-, -, rfl, -⟩ := hFirst
        obtain ⟨_, _, _, hRun, _, rfl, -⟩ := tcp_turn_to_run hrun
        dsimp only; exact hTcpRun hRun
    cases w1 with
    | Sent | Retry | Full =>
      simp only [ok.injEq, Prod.mk.injEq] at hTurn; obtain ⟨-, -, -, rfl, -⟩ := hTurn
      rw [h1]; exact .refl _
    | Nothing =>
      cases udpMay with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at hTurn
        obtain ⟨-, -, -, rfl, -⟩ := hTurn; rw [h1]; exact .refl _
      | true =>
        simp only [↓reduceIte] at hTurn
        obtain ⟨_, hRun, _⟩ := udp_turn_to_run hTurn
        have hFr := hUdpRun hRun
        rw [h1] at hFr; exact hFr
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hTurn
    obtain ⟨⟨s1, dev1, set1, _, w1⟩, hFirst, hTurn⟩ := Library.bind_ok_inv hTurn
    simp only [Std.uncurry_apply_pair] at hTurn
    have h1 : UdpSocketsPollFrame udp set.udp set1.udp := by
      cases udpMay with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at hFirst
        obtain ⟨-, -, rfl, -⟩ := hFirst; exact .refl _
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
        obtain ⟨_, _, _, hRun, _, rfl, -⟩ := tcp_turn_to_run hTurn
        have hEq := hTcpRun hRun
        rw [hEq]; exact h1

end PollPhaseFrames

end StackGlue.Poll
