import StackProofs.Top.Glue.PollPublicMixedLifecyclePollFrameBase
import StackProofs.Top.Glue.PollPublicEmptyRoutesClosedBatch

/-! # `pull_phase`, `turn`, and `PollFrameInvariant` over `UdpSocketsPollFrame`

Lifts `UdpSocketsPollFrame` across `pull_phase` and `turn`, and packages
`PollFrameInvariant` covering `UdpCountInvariant`, `UdpSocketTableInv`,
`UdpAllRowsTxEmpty`, and their conjunctions. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

local macro "pop" h:ident : tactic =>
  `(tactic| obtain ⟨_, _, $h⟩ := Library.bind_ok_inv $h)

local macro "pop2" h:ident : tactic =>
  `(tactic| (obtain ⟨⟨_, _⟩, _, $h⟩ := Library.bind_ok_inv $h; simp only [Std.uncurry_apply_pair] at $h:ident))

section PollPhaseFrames

variable {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr : Type}

local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "UdpSocks" => sockets.udp.UdpSockets UM UE U P Rows Addr
local notation "Udp" => fictionet_layer_udp.Udp UM U P Rows Addr

theorem pull_phase_pollFrame
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    (udpRows : RowsLawful (udpRowsOf udp))
    (entries : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    {s s' : iface.InterfaceOf R MB} {ss after : Socks} {udpEmpty : Bool}
    (hRead : ∃ n, (udpRowsOf udp).count ss.udp.udp.rows = ok n)
    (run : iface.InterfaceOf.pull_phase tcp udp s ss = ok (udpEmpty, s', after)) :
    UdpSocketsPollFrame udp ss.udp after.udp := by
  have hDrain : ∀ {start ip out tick} {b : Socks},
      (∃ n, (udpRowsOf udp).count b.udp.udp.rows = ok n) →
      StackEffect.DrainRun (R := R) (MB := MB) (socketUpper tcp udp) tick start ip b out →
      UdpSocketsPollFrame udp b.udp out.2.2.udp := by
    intro start ip out tick b hRb hd
    induction hd with
    | stop => exact .refl _
    | taken _ told _ ih =>
      have h1 := socket_unblocked_pollFrame udpRows hRb told
      obtain ⟨n, hn⟩ := hRb
      exact h1.trans (ih ⟨n, h1.2.2.2.1.trans hn⟩)
    | @up _ _ _ _ _ _ _ _ _ failure _ _ _ _ handed told _ ih =>
      have h1 := match failure, handed with
        | none, h => by cases Library.ok_inj h; exact UdpSocketsPollFrame.refl _
        | some _, h => socket_failed_v6_pollFrame udpRows entries hRb h
      obtain ⟨n, hn⟩ := hRb
      have h2 := socket_unblocked_pollFrame udpRows ⟨n, h1.2.2.2.1.trans hn⟩ told
      exact (h1.trans h2).trans (ih ⟨n, h2.2.2.2.1.trans (h1.2.2.2.1.trans hn)⟩)
  have hMaint : ∀ {changed} {st : Stack R MB} {mid : Socks},
      Stack.poll_maintenance_now (socketUpper tcp udp) s.stack ss = ok (changed, st, mid) →
      UdpSocketsPollFrame udp ss.udp mid.udp := by
    intro changed st mid hm
    rw [poll_maintenance_now_eq] at hm
    obtain ⟨⟨_, m1⟩, hbr, hm⟩ := Library.bind_ok_inv hm
    obtain ⟨m2, hpull, hm⟩ := Library.bind_ok_inv hm
    pop2 hm
    have eq := Library.ok_inj hm
    simp only [Prod.mk.injEq] at eq
    obtain ⟨_, _, rfl⟩ := eq
    have hm1 : UdpSocketsPollFrame udp ss.udp m1.udp := by
      split at hbr
      · unfold Stack.drain_link_up at hbr
        obtain ⟨⟨l, i, last⟩, hd, hbr⟩ := Library.bind_ok_inv hbr
        pop hbr; cases (Library.ok_pair_inj hbr).2
        exact hDrain hRead
          ((StackEffect.drain_link_up_loop_iff (socketUpper tcp udp) s.stack.link s.stack.ip ss s.stack.last_now (l, i, m1)).1 hd)
      · cases (Library.ok_pair_inj hbr).2; exact .refl _
    obtain ⟨n, hn⟩ := hRead
    unfold sockets.upper.SocketSet.pull_transports at hpull
    pop hpull; pop hpull; obtain ⟨q, -, hpull⟩ := Library.bind_ok_inv hpull
    cases q with
    | true => cases Library.ok_inj hpull; exact hm1
    | false =>
      obtain ⟨_, hpall, hpull⟩ := Library.bind_ok_inv hpull
      cases Library.ok_inj hpull
      exact hm1.trans (udp_pull_all_pollFrame udpRows entries ⟨n, hm1.2.2.2.1.trans hn⟩ hpall)
  have native := run
  unfold iface.InterfaceOf.pull_phase at native
  obtain ⟨⟨changed, stack, mid⟩, hmaint, _⟩ := Library.bind_ok_inv native
  have hMidFr := hMaint hmaint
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
      obtain ⟨n, hn⟩ := hRead
      exact hMidFr.trans (sync_sockets_slow_pollFrame udpRows entries ⟨n, hMidFr.2.2.2.1.trans hn⟩ hsync)

private theorem tcp_step_keeps_udp_eq {isIp : Bool}
    {driver : device.Device D} {tcp : sockets.TcpMemory TM TE B G C O}
    {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {s s' : iface.InterfaceOf R MB} {ts : time.Instant} {dev dev' : D}
    {set set' : Socks} {went : iface.Went}
    (step : iface.egress.InterfaceOf.tcp_step isIp driver tcp udp s ts dev set =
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
      have hU := (send_tcp_ip_keeps_too_big driver tcp udp hs).2
      split at step <;> (simp only [ok.injEq, Prod.mk.injEq] at step; obtain ⟨-, -, -, rfl⟩ := step; exact hU)
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at step
    obtain ⟨⟨tes, _, _⟩, -, step⟩ := Library.bind_ok_inv step; simp only [Std.uncurry_apply_pair] at step
    cases tes with
    | None | Retry => simp only [ok.injEq, Prod.mk.injEq] at step; obtain ⟨-, -, -, rfl⟩ := step; rfl
    | Emit _ =>
      obtain ⟨⟨_, _, _, _⟩, hs, step⟩ := Library.bind_ok_inv step; simp only [Std.uncurry_apply_pair] at step
      have hU := (send_tcp_eth_keeps_too_big driver tcp udp hs).2
      split at step <;> (simp only [ok.injEq, Prod.mk.injEq] at step; obtain ⟨-, -, -, rfl⟩ := step; exact hU)

private theorem prepare_udp_ip_txMonotone {mem : memory.Memory UM U P Rows Addr}
    (law : RowsLawful mem.fictionet_corelayerRowsSelf_RowsSocketInst)
    {st st' : Stack R MB} {u u' : Udp} {step : tx.UdpIpStep}
    (hRead : ∃ n, mem.fictionet_corelayerRowsSelf_RowsSocketInst.count u.rows = ok n)
    (h : tx.Stack.prepare_udp_ip mem st u = ok (step, st', u')) :
    UdpRowsTxEmptyMonotone mem u u' := by
  unfold tx.Stack.prepare_udp_ip at h
  obtain ⟨⟨o, u1⟩, hprep, h⟩ := Library.bind_ok_inv h; simp only [Std.uncurry_apply_pair] at h
  have h1 := udp_prepare_txMonotone law hRead hprep
  cases o with
  | none => simp only [ok.injEq, Prod.mk.injEq] at h; obtain ⟨-, -, rfl⟩ := h; exact h1
  | some _ =>
    obtain ⟨sending, _, h⟩ := Library.bind_ok_inv h
    cases sending with
    | Now _ => pop h; simp only [ok.injEq, Prod.mk.injEq] at h; obtain ⟨-, -, rfl⟩ := h; exact h1
    | Later =>
      pop h; obtain ⟨u2, hdef, h⟩ := Library.bind_ok_inv h
      simp only [ok.injEq, Prod.mk.injEq] at h; obtain ⟨-, -, rfl⟩ := h
      exact h1.trans (udp_deferred_txMonotone law hdef)
    | Never _ =>
      obtain ⟨u2, huns, h⟩ := Library.bind_ok_inv h
      simp only [ok.injEq, Prod.mk.injEq] at h; obtain ⟨-, -, rfl⟩ := h
      exact h1.trans (udp_unsent_txMonotone law huns)

private theorem prepare_udp_eth_txMonotone {mem : memory.Memory UM U P Rows Addr}
    (law : RowsLawful mem.fictionet_corelayerRowsSelf_RowsSocketInst)
    {st st' : Stack R MB} {u u' : Udp} {step : tx.UdpEthStep}
    (hRead : ∃ n, mem.fictionet_corelayerRowsSelf_RowsSocketInst.count u.rows = ok n)
    (h : tx.Stack.prepare_udp_eth mem st u = ok (step, st', u')) :
    UdpRowsTxEmptyMonotone mem u u' := by
  have hUnres : ∀ {st0 st1 : Stack R MB} {u0 u1 : Udp} {now : U64} {req : fictionet_interface_packets.Frame U32},
      tx.Stack.prepare_udp_unresolved_eth mem st0 u0 now req = ok (st1, u1) →
      UdpRowsTxEmptyMonotone mem u0 u1 := by
    intro st0 st1 u0 u1 now req hu
    unfold tx.Stack.prepare_udp_unresolved_eth at hu
    pop hu; obtain ⟨⟨o, _⟩, _, hu⟩ := Library.bind_ok_inv hu; simp only [Std.uncurry_apply_pair] at hu
    obtain ⟨ua, hw, hu⟩ := Library.bind_ok_inv hu
    have h1 : UdpRowsTxEmptyMonotone mem u0 ua := by
      cases o with
      | none => cases Library.ok_inj hw; exact .refl _
      | some _ => exact udp_waiting_for_v6_txMonotone law hw
    pop hu; obtain ⟨ub, hdef, hu⟩ := Library.bind_ok_inv hu
    simp only [ok.injEq, Prod.mk.injEq] at hu; obtain ⟨-, rfl⟩ := hu
    exact h1.trans (udp_deferred_txMonotone law hdef)
  unfold tx.Stack.prepare_udp_eth at h
  obtain ⟨⟨o, u1⟩, hprep, h⟩ := Library.bind_ok_inv h; simp only [Std.uncurry_apply_pair] at h
  have h1 := udp_prepare_txMonotone law hRead hprep
  cases o with
  | none => simp only [ok.injEq, Prod.mk.injEq] at h; obtain ⟨-, -, rfl⟩ := h; exact h1
  | some _ =>
    unfold tx.Stack.prepare_udp_eth_unit at h
    obtain ⟨⟨sending, _⟩, _, h⟩ := Library.bind_ok_inv h; simp only [Std.uncurry_apply_pair] at h
    cases sending with
    | Now _ =>
      obtain ⟨⟨st_to, _⟩, _, h⟩ := Library.bind_ok_inv h; simp only [Std.uncurry_apply_pair] at h
      cases st_to with
      | Now _ =>
        pop h; pop h
        split at h <;> (simp only [ok.injEq, Prod.mk.injEq] at h; obtain ⟨-, -, rfl⟩ := h; exact h1)
      | Later =>
        obtain ⟨⟨_, u2⟩, hdef, h⟩ := Library.bind_ok_inv h
        simp only [Std.uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at h
        obtain ⟨-, -, rfl⟩ := h; exact h1.trans (hUnres hdef)
      | Never _ =>
        pop h; obtain ⟨u2, huns, h⟩ := Library.bind_ok_inv h
        simp only [ok.injEq, Prod.mk.injEq] at h; obtain ⟨-, -, rfl⟩ := h
        exact h1.trans (udp_unsent_txMonotone law huns)
    | Later =>
      pop h; obtain ⟨u2, hdef, h⟩ := Library.bind_ok_inv h
      simp only [ok.injEq, Prod.mk.injEq] at h; obtain ⟨-, -, rfl⟩ := h
      exact h1.trans (udp_deferred_txMonotone law hdef)
    | Never _ =>
      obtain ⟨u2, huns, h⟩ := Library.bind_ok_inv h
      simp only [ok.injEq, Prod.mk.injEq] at h; obtain ⟨-, -, rfl⟩ := h
      exact h1.trans (udp_unsent_txMonotone law huns)

private theorem udp_step_pollFrame {isIp : Bool}
    {driver : device.Device D} {tcp : sockets.TcpMemory TM TE B G C O}
    {udp : sockets.UdpMemory UM UE U P Rows Addr}
    (udpRows : RowsLawful (udpRowsOf udp))
    {s s' : iface.InterfaceOf R MB} {ts : time.Instant} {dev dev' : D}
    {set set' : Socks} {went : iface.Went}
    (hRead : ∃ n, (udpRowsOf udp).count set.udp.udp.rows = ok n)
    (step : iface.egress.InterfaceOf.udp_step isIp driver tcp udp s ts dev set =
      ok (went, s', dev', set')) :
    UdpSocketsPollFrame udp set.udp set'.udp := by
  have hEmitIp : ∀ {st st' : Stack R MB} {u u' : Udp} {plan buf out'},
      tx.Stack.emit_udp_ip (udpMemOf udp) st u plan buf = ok (st', u', out') →
      UdpRowsTxEmptyMonotone (udpMemOf udp) u u' := by
    intro st st' u u' plan buf out' h
    unfold tx.Stack.emit_udp_ip at h; dsimp only at h; split at h
    · pop2 h; obtain ⟨⟨u1, _⟩, hemit, h⟩ := Library.bind_ok_inv h
      simp only [Std.uncurry_apply_pair] at h; pop2 h; pop2 h
      simp only [ok.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl, -⟩ := h
      exact udp_emit_txMonotone udpRows hemit
    · simp only [ok.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl, -⟩ := h; exact .refl _
  have hEmitEth : ∀ {st st' : Stack R MB} {u u' : Udp} {plan buf out'},
      tx.Stack.emit_udp_eth (udpMemOf udp) st u plan buf = ok (st', u', out') →
      UdpRowsTxEmptyMonotone (udpMemOf udp) u u' := by
    intro st st' u u' plan buf out' h
    unfold tx.Stack.emit_udp_eth at h; dsimp only at h; split at h
    · pop2 h; obtain ⟨⟨u1, _⟩, hemit, h⟩ := Library.bind_ok_inv h
      simp only [Std.uncurry_apply_pair] at h; pop2 h; pop2 h; pop2 h; pop2 h; pop2 h; pop h
      split at h
      · pop2 h; pop h; simp only [ok.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl, -⟩ := h
        exact udp_emit_txMonotone udpRows hemit
      · simp only [ok.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl, -⟩ := h
        exact udp_emit_txMonotone udpRows hemit
    · simp only [ok.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl, -⟩ := h; exact .refl _
  have hSendIp : ∀ {st st' : Stack R MB} {b b' : Socks} {plan} {d d' : D} {sent : Bool},
      iface.egress.InterfaceOf.send_udp_ip driver tcp udp st b plan ts d =
        ok (sent, st', b', d') → UdpSocketsPollFrame udp b.udp b'.udp := by
    intro st st' b b' plan d d' sent hs
    unfold iface.egress.InterfaceOf.send_udp_ip at hs
    obtain ⟨⟨ob, _⟩, -, hs⟩ := Library.bind_ok_inv hs; simp only [Std.uncurry_apply_pair] at hs
    cases ob with
    | none => simp only [ok.injEq, Prod.mk.injEq] at hs; obtain ⟨-, -, rfl, -⟩ := hs; exact .refl _
    | some _ =>
      obtain ⟨⟨_, u', _⟩, hemit, hs⟩ := Library.bind_ok_inv hs
      simp only [Std.uncurry_apply_pair] at hs; pop hs
      simp only [ok.injEq, Prod.mk.injEq] at hs; obtain ⟨-, -, rfl, -⟩ := hs
      exact ⟨rfl, rfl, fun es hRef => ⟨es, hRef, rfl, fun _ _ _ h1 h2 => by
        cases Option.some.inj (h1.symm.trans h2); exact ⟨rfl, rfl, rfl⟩⟩, hEmitIp hemit⟩
  have hSendEth : ∀ {st st' : Stack R MB} {b b' : Socks} {plan} {d d' : D} {sent : Bool},
      iface.egress.InterfaceOf.send_udp_eth driver tcp udp st b plan ts d =
        ok (sent, st', b', d') → UdpSocketsPollFrame udp b.udp b'.udp := by
    intro st st' b b' plan d d' sent hs
    unfold iface.egress.InterfaceOf.send_udp_eth at hs
    obtain ⟨⟨ob, _⟩, -, hs⟩ := Library.bind_ok_inv hs; simp only [Std.uncurry_apply_pair] at hs
    cases ob with
    | none => simp only [ok.injEq, Prod.mk.injEq] at hs; obtain ⟨-, -, rfl, -⟩ := hs; exact .refl _
    | some _ =>
      obtain ⟨⟨_, u', _⟩, hemit, hs⟩ := Library.bind_ok_inv hs
      simp only [Std.uncurry_apply_pair] at hs; pop hs
      simp only [ok.injEq, Prod.mk.injEq] at hs; obtain ⟨-, -, rfl, -⟩ := hs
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
        prepare_udp_ip_txMonotone udpRows hRead hprep⟩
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
        prepare_udp_eth_txMonotone udpRows hRead hprep⟩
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
    {s s' : iface.InterfaceOf R MB} {ts : time.Instant} {dev dev' : D}
    {set set' : Socks} {tcpDue udpMay changed marked : Bool} {went : iface.Went}
    (hRead : ∃ n, (udpRowsOf udp).count set.udp.udp.rows = ok n)
    (hTurn : iface.egress.InterfaceOf.turn isIp driver tcp udp s ts dev set (tcpDue, udpMay) changed =
      ok (went, s', dev', set', marked)) :
    UdpSocketsPollFrame udp set.udp set'.udp := by
  have hTcpRun : ∀ {udpMay' : Bool} {s0 s1 : iface.InterfaceOf R MB} {dev0 dev1 : D}
      {set0 set1 : Socks} {sent0 sent1 : Bool} {w : iface.Went},
      TcpTurnRun isIp driver tcp udp ts udpMay' s0 dev0 set0 sent0 s1 dev1 set1 sent1 w →
      set1.udp = set0.udp := by
    intro _ _ _ _ _ _ _ _ _ _ hr
    induction hr with
    | stop _ step | sentYield step _ _ => exact tcp_step_keeps_udp_eq step
    | sentIdle step _ _ _ | sentYieldWake step _ _ _ _ => dsimp only; exact tcp_step_keeps_udp_eq step
    | sentMore step _ _ _ ih => exact ih.trans (tcp_step_keeps_udp_eq step)
    | sentMoreWake step _ _ _ _ _ ih => dsimp only at ih ⊢; exact ih.trans (tcp_step_keeps_udp_eq step)
  have hUdpRun : ∀ {tcpDue' : Bool} {s0 s1 : iface.InterfaceOf R MB} {dev0 dev1 : D}
      {set0 set1 : Socks} {sent0 sent1 : Bool} {w : iface.Went},
      (∃ n, (udpRowsOf udp).count set0.udp.udp.rows = ok n) →
      UdpTurnRun isIp driver tcp udp ts tcpDue' s0 dev0 set0 sent0 s1 dev1 set1 sent1 w →
      UdpSocketsPollFrame udp set0.udp set1.udp := by
    intro _ _ _ _ _ _ _ _ _ _ hR0 hr
    induction hr with
    | stop _ step | sentYield step _ => exact udp_step_pollFrame udpRows hR0 step
    | sentMore step _ _ ih =>
      have h1 := udp_step_pollFrame udpRows hR0 step
      obtain ⟨n, hn⟩ := hR0
      exact h1.trans (ih ⟨n, h1.2.2.2.1.trans hn⟩)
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
        have hFr := hUdpRun (h1.symm ▸ hRead) hRun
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
        exact hUdpRun hRead hRun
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

/-- Predicate invariance under `UdpSocketsPollFrame`: strictly generalizes
`UdpCountInvariant` to cover `UdpSocketTableInv`, `UdpAllRowsTxEmpty`, any
`UdpCountInvariant` predicate, and their conjunctions. -/
def PollFrameInvariant (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (P : Socks → Prop) : Prop :=
  ∀ {ss ss' : Socks}, P ss → UdpSocketsPollFrame udp ss.udp ss'.udp → P ss'

theorem PollFrameInvariant.of_udpCountInvariant {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {P : Socks → Prop} (h : UdpCountInvariant P) : PollFrameInvariant udp P :=
  fun hp hFr => h hp hFr.2.1

theorem PollFrameInvariant.of_tableInv (udp : sockets.UdpMemory UM UE U P Rows Addr) :
    PollFrameInvariant udp (fun ss : Socks => UdpSocketTableInv udp ss.udp) :=
  fun inv hFr => hFr.preserves_tableInv inv

theorem PollFrameInvariant.of_allRowsTxEmpty (udp : sockets.UdpMemory UM UE U P Rows Addr) :
    PollFrameInvariant udp (fun ss : Socks => UdpAllRowsTxEmpty udp ss.udp.udp) :=
  fun hEmp hFr => hFr.preserves_allRowsTxEmpty hEmp

theorem PollFrameInvariant.and {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {P Q : Socks → Prop} (hP : PollFrameInvariant udp P) (hQ : PollFrameInvariant udp Q) :
    PollFrameInvariant udp (fun ss => P ss ∧ Q ss) :=
  fun ⟨hp, hq⟩ hFr => ⟨hP hp hFr, hQ hq hFr⟩

end PollPhaseFrames

#print axioms udp_pull_all_pollFrame
#print axioms sync_sockets_slow_pollFrame
#print axioms prepare_sockets_bootstrap_pollFrame
#print axioms socket_arrive_pollFrame
#print axioms socket_unblocked_pollFrame
#print axioms socket_learned_pollFrame
#print axioms socket_failed_v6_pollFrame
#print axioms deliver_frame_pollFrame
#print axioms receive_frames_pollFrame
#print axioms pull_phase_pollFrame
#print axioms turn_pollFrame
#print axioms PollFrameInvariant.of_tableInv
#print axioms PollFrameInvariant.of_allRowsTxEmpty

end StackGlue.Poll
