import StackProofs.Top.Glue.PollPublicUdpRoomLifetimeUpper
import StackProofs.Top.Glue.PollTcpTurn
import StackProofs.Top.Glue.PollUdpTurn
import StackProofs.Top.Glue.PollEgressPathNoticeSpec

/-! # The turns of a poll's egress keep every UDP reservation -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

local macro "pop2" h:ident : tactic =>
  `(tactic| (obtain ⟨⟨_, _⟩, _, $h⟩ := Library.bind_ok_inv $h; simp only [Std.uncurry_apply_pair] at $h:ident))

local macro "pop" h:ident : tactic => `(tactic| obtain ⟨_, _, $h⟩ := Library.bind_ok_inv $h)

variable {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr : Type}
local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "UdpSocks" => sockets.udp.UdpSockets UM UE U P Rows Addr
local notation "memOf" udp => sockets.UdpMemory.fictionet_layer_udpmemoryMemoryInst udp
local notation "EntriesLaw" udp => SliceLawful (sockets.UdpMemory.coreconvertAsRefSelf_EntriesSliceUdpEntryInst udp) (sockets.UdpMemory.coreconvertAsMutSelf_EntriesSliceUdpEntryInst udp)
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}

local notation "Udp" => fictionet_layer_udp.Udp UM U P Rows Addr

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

private theorem prepare_udp_ip_aged {mem : memory.Memory UM U P Rows Addr} (storage : UdpStorageLaws mem)
    {st st' : Stack R MB} {u u' : Udp} {step : tx.UdpIpStep}
    (h : tx.Stack.prepare_udp_ip mem st u = ok (step, st', u')) : UdpRowsAged mem u.rows u'.rows := by
  unfold tx.Stack.prepare_udp_ip at h
  obtain ⟨⟨o, u1⟩, prepared, h⟩ := Library.bind_ok_inv h; simp only [Std.uncurry_apply_pair] at h
  have first := udpPrepare_aged storage prepared
  cases o with
  | none => simp only [ok.injEq, Prod.mk.injEq] at h; obtain ⟨-, -, rfl⟩ := h; exact first
  | some _ =>
    obtain ⟨sending, _, h⟩ := Library.bind_ok_inv h
    cases sending with
    | Now _ => pop h; simp only [ok.injEq, Prod.mk.injEq] at h; obtain ⟨-, -, rfl⟩ := h; exact first
    | Later =>
      pop h; obtain ⟨u2, deferred, h⟩ := Library.bind_ok_inv h
      simp only [ok.injEq, Prod.mk.injEq] at h; obtain ⟨-, -, rfl⟩ := h
      exact first.trans (udpDeferred_aged storage deferred)
    | Never _ =>
      obtain ⟨u2, unsent, h⟩ := Library.bind_ok_inv h
      simp only [ok.injEq, Prod.mk.injEq] at h; obtain ⟨-, -, rfl⟩ := h
      exact first.trans (udpUnsent_aged storage unsent)

private theorem prepare_udp_eth_aged {mem : memory.Memory UM U P Rows Addr} (storage : UdpStorageLaws mem)
    {st st' : Stack R MB} {u u' : Udp} {step : tx.UdpEthStep}
    (h : tx.Stack.prepare_udp_eth mem st u = ok (step, st', u')) : UdpRowsAged mem u.rows u'.rows := by
  have unresolved : ∀ {st0 st1 : Stack R MB} {u0 u1 : Udp} {now : U64} {req : fictionet_interface_packets.Frame U32},
      tx.Stack.prepare_udp_unresolved_eth mem st0 u0 now req = ok (st1, u1) → UdpRowsAged mem u0.rows u1.rows := by
    intro st0 st1 u0 u1 now req hu
    unfold tx.Stack.prepare_udp_unresolved_eth at hu
    pop hu; obtain ⟨⟨o, _⟩, _, hu⟩ := Library.bind_ok_inv hu; simp only [Std.uncurry_apply_pair] at hu
    obtain ⟨ua, waits, hu⟩ := Library.bind_ok_inv hu
    have first : UdpRowsAged mem u0.rows ua.rows := by
      cases o with
      | none => cases Library.ok_inj waits; exact .refl _
      | some _ => exact udpWaitingForV6_aged storage waits
    pop hu; obtain ⟨ub, deferred, hu⟩ := Library.bind_ok_inv hu
    simp only [ok.injEq, Prod.mk.injEq] at hu; obtain ⟨-, rfl⟩ := hu
    exact first.trans (udpDeferred_aged storage deferred)
  unfold tx.Stack.prepare_udp_eth at h
  obtain ⟨⟨o, u1⟩, prepared, h⟩ := Library.bind_ok_inv h; simp only [Std.uncurry_apply_pair] at h
  have first := udpPrepare_aged storage prepared
  cases o with
  | none => simp only [ok.injEq, Prod.mk.injEq] at h; obtain ⟨-, -, rfl⟩ := h; exact first
  | some _ =>
    unfold tx.Stack.prepare_udp_eth_unit at h
    obtain ⟨⟨sending, _⟩, _, h⟩ := Library.bind_ok_inv h; simp only [Std.uncurry_apply_pair] at h
    cases sending with
    | Now _ =>
      obtain ⟨⟨to_, _⟩, _, h⟩ := Library.bind_ok_inv h; simp only [Std.uncurry_apply_pair] at h
      cases to_ with
      | Now _ =>
        pop h; pop h
        split at h <;> (simp only [ok.injEq, Prod.mk.injEq] at h; obtain ⟨-, -, rfl⟩ := h; exact first)
      | Later =>
        obtain ⟨⟨_, u2⟩, deferred, h⟩ := Library.bind_ok_inv h
        simp only [Std.uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at h
        obtain ⟨-, -, rfl⟩ := h; exact first.trans (unresolved deferred)
      | Never _ =>
        pop h; obtain ⟨u2, unsent, h⟩ := Library.bind_ok_inv h
        simp only [ok.injEq, Prod.mk.injEq] at h; obtain ⟨-, -, rfl⟩ := h
        exact first.trans (udpUnsent_aged storage unsent)
    | Later =>
      pop h; obtain ⟨u2, deferred, h⟩ := Library.bind_ok_inv h
      simp only [ok.injEq, Prod.mk.injEq] at h; obtain ⟨-, -, rfl⟩ := h
      exact first.trans (udpDeferred_aged storage deferred)
    | Never _ =>
      obtain ⟨u2, unsent, h⟩ := Library.bind_ok_inv h
      simp only [ok.injEq, Prod.mk.injEq] at h; obtain ⟨-, -, rfl⟩ := h
      exact first.trans (udpUnsent_aged storage unsent)

private theorem udp_step_aged {isIp : Bool}
    {driver : device.Device D} {tcp : sockets.TcpMemory TM TE B G C O}
    {udp : sockets.UdpMemory UM UE U P Rows Addr}
    (storage : UdpStorageLaws (memOf udp))
    {s s' : iface.InterfaceOf R MB} {ts : time.Instant} {dev dev' : D}
    {set set' : Socks} {went : iface.Went}
    (step : iface.egress.InterfaceOf.udp_step isIp driver tcp udp s ts dev set =
      ok (went, s', dev', set')) :
    UdpTableAged udp set.udp set'.udp := by
  have hEmitIp : ∀ {st st' : Stack R MB} {u u' : Udp} {plan buf out'},
      tx.Stack.emit_udp_ip (memOf udp) st u plan buf = ok (st', u', out') →
      UdpRowsAged (memOf udp) u.rows u'.rows := by
    intro st st' u u' plan buf out' h
    unfold tx.Stack.emit_udp_ip at h; dsimp only at h; split at h
    · pop2 h; obtain ⟨⟨u1, _⟩, hemit, h⟩ := Library.bind_ok_inv h
      simp only [Std.uncurry_apply_pair] at h; pop2 h; pop2 h
      simp only [ok.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl, -⟩ := h
      exact udpEmit_aged storage hemit
    · simp only [ok.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl, -⟩ := h; exact .refl _
  have hEmitEth : ∀ {st st' : Stack R MB} {u u' : Udp} {plan buf out'},
      tx.Stack.emit_udp_eth (memOf udp) st u plan buf = ok (st', u', out') →
      UdpRowsAged (memOf udp) u.rows u'.rows := by
    intro st st' u u' plan buf out' h
    unfold tx.Stack.emit_udp_eth at h; dsimp only at h; split at h
    · pop2 h; obtain ⟨⟨u1, _⟩, hemit, h⟩ := Library.bind_ok_inv h
      simp only [Std.uncurry_apply_pair] at h; pop2 h; pop2 h; pop2 h; pop2 h; pop2 h; pop h
      split at h
      · pop2 h; pop h; simp only [ok.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl, -⟩ := h
        exact udpEmit_aged storage hemit
      · simp only [ok.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl, -⟩ := h
        exact udpEmit_aged storage hemit
    · simp only [ok.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl, -⟩ := h; exact .refl _
  have hSendIp : ∀ {st st' : Stack R MB} {b b' : Socks} {plan} {d d' : D} {sent : Bool},
      iface.egress.InterfaceOf.send_udp_ip driver tcp udp st b plan ts d =
        ok (sent, st', b', d') → UdpTableAged udp b.udp b'.udp := by
    intro st st' b b' plan d d' sent hs
    unfold iface.egress.InterfaceOf.send_udp_ip at hs
    obtain ⟨⟨ob, _⟩, -, hs⟩ := Library.bind_ok_inv hs; simp only [Std.uncurry_apply_pair] at hs
    cases ob with
    | none => simp only [ok.injEq, Prod.mk.injEq] at hs; obtain ⟨-, -, rfl, -⟩ := hs; exact .refl _
    | some _ =>
      obtain ⟨⟨_, u', _⟩, hemit, hs⟩ := Library.bind_ok_inv hs
      simp only [Std.uncurry_apply_pair] at hs; pop hs
      simp only [ok.injEq, Prod.mk.injEq] at hs; obtain ⟨-, -, rfl, -⟩ := hs
      exact .of_rows rfl rfl rfl (hEmitIp hemit)
  have hSendEth : ∀ {st st' : Stack R MB} {b b' : Socks} {plan} {d d' : D} {sent : Bool},
      iface.egress.InterfaceOf.send_udp_eth driver tcp udp st b plan ts d =
        ok (sent, st', b', d') → UdpTableAged udp b.udp b'.udp := by
    intro st st' b b' plan d d' sent hs
    unfold iface.egress.InterfaceOf.send_udp_eth at hs
    obtain ⟨⟨ob, _⟩, -, hs⟩ := Library.bind_ok_inv hs; simp only [Std.uncurry_apply_pair] at hs
    cases ob with
    | none => simp only [ok.injEq, Prod.mk.injEq] at hs; obtain ⟨-, -, rfl, -⟩ := hs; exact .refl _
    | some _ =>
      obtain ⟨⟨_, u', _⟩, hemit, hs⟩ := Library.bind_ok_inv hs
      simp only [Std.uncurry_apply_pair] at hs; pop hs
      simp only [ok.injEq, Prod.mk.injEq] at hs; obtain ⟨-, -, rfl, -⟩ := hs
      exact .of_rows rfl rfl rfl (hEmitEth hemit)
  unfold iface.egress.InterfaceOf.udp_step at step
  cases isIp with
  | true =>
    simp only [↓reduceIte] at step
    obtain ⟨⟨uis, _, u1⟩, hprep, step⟩ := Library.bind_ok_inv step; simp only [Std.uncurry_apply_pair] at step
    have hFr1 : UdpTableAged udp set.udp { set.udp with udp := u1 } :=
      .of_rows rfl rfl rfl (prepare_udp_ip_aged storage hprep)
    cases uis with
    | None | Retry => simp only [ok.injEq, Prod.mk.injEq] at step; obtain ⟨-, -, -, rfl⟩ := step; exact hFr1
    | Emit _ =>
      obtain ⟨⟨_, _, _, _⟩, hs, step⟩ := Library.bind_ok_inv step; simp only [Std.uncurry_apply_pair] at step
      have hFr2 := hSendIp hs
      split at step <;> (simp only [ok.injEq, Prod.mk.injEq] at step; obtain ⟨-, -, -, rfl⟩ := step; exact hFr1.trans hFr2)
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at step
    obtain ⟨⟨ues, _, u1⟩, hprep, step⟩ := Library.bind_ok_inv step; simp only [Std.uncurry_apply_pair] at step
    have hFr1 : UdpTableAged udp set.udp { set.udp with udp := u1 } :=
      .of_rows rfl rfl rfl (prepare_udp_eth_aged storage hprep)
    cases ues with
    | None | Retry => simp only [ok.injEq, Prod.mk.injEq] at step; obtain ⟨-, -, -, rfl⟩ := step; exact hFr1
    | Emit _ =>
      obtain ⟨⟨_, _, _, _⟩, hs, step⟩ := Library.bind_ok_inv step; simp only [Std.uncurry_apply_pair] at step
      have hFr2 := hSendEth hs
      split at step <;> (simp only [ok.injEq, Prod.mk.injEq] at step; obtain ⟨-, -, -, rfl⟩ := step; exact hFr1.trans hFr2)

/-- One turn of the scheduler. -/
theorem udpTurn_aged {isIp : Bool}
    {driver : device.Device D} {tcp : sockets.TcpMemory TM TE B G C O}
    {udp : sockets.UdpMemory UM UE U P Rows Addr}
    (storage : UdpStorageLaws (memOf udp))
    {s s' : iface.InterfaceOf R MB} {ts : time.Instant} {dev dev' : D}
    {set set' : Socks} {tcpDue udpMay changed marked : Bool} {went : iface.Went}
    (hTurn : iface.egress.InterfaceOf.turn isIp driver tcp udp s ts dev set (tcpDue, udpMay) changed =
      ok (went, s', dev', set', marked)) :
    UdpTableAged udp set.udp set'.udp := by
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
      UdpTurnRun isIp driver tcp udp ts tcpDue' s0 dev0 set0 sent0 s1 dev1 set1 sent1 w →
      UdpTableAged udp set0.udp set1.udp := by
    intro _ _ _ _ _ _ _ _ _ _ hr
    induction hr with
    | stop _ step | sentYield step _ => exact udp_step_aged storage step
    | sentMore step _ _ ih =>
      exact (udp_step_aged storage step).trans ih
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
    have h1 : UdpTableAged udp set.udp set1.udp := by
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

end StackGlue.Poll
