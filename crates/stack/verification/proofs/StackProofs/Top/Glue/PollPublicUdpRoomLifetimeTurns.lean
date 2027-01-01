import StackProofs.Top.Glue.PollPublicUdpRoomLifetimeUpper
import StackProofs.Top.Glue.InsideTurns
import TcpLayer.Effect.Tcp.TakeGeneralLesson
import TcpLayer.Effect.Tcp.OfferAfterTick
import TcpLayer.Effect.Tcp.OfferReset
import TcpLayer.Effect.Tcp.LayerPrepare
import TcpLayer.Effect.Tcp.LayerEmit
import TcpLayer.Effect.Tcp.WriteChosen
import TcpLayer.Effect.Tcp.WriteReset
import TcpLayer.Effect.Tcp.DeferredChosen
import TcpLayer.Effect.Tcp.LayerUnsent
import TcpLayer.Effect.Tcp.UnsentChosen
import TcpLayer.Effect.Tcp.TooLargeChosen
import FictionetLayerTcp.Groups.Tcp_Insts_Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal_deferred
import FictionetLayerTcp.Groups.Tcp_Insts_Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal_waiting_for_v6
import StackProofs.Top.Glue.PollTcpStepCalls
import StackProofs.Effect.Tx.PrepareUdpIp
import StackProofs.Effect.Tx.SendUdpIp
import StackProofs.Effect.Tx.PrepareUdpEth
import StackProofs.Effect.Tx.DeferUdpEth
import StackProofs.Effect.Tx.SendUdpEth

/-! # The turns of a poll's egress keep every UDP reservation -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open _root_.Ip.Calls (IpMemory)
open UdpLayerSim UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec
open UdpLayerTop

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

local macro "pop2" h:ident : tactic =>
  `(tactic| (obtain ⟨⟨_, _⟩, _, $h⟩ := Library.bind_ok_inv $h; simp only [Std.uncurry_apply_pair] at $h:ident))

local macro "pop" h:ident : tactic => `(tactic| obtain ⟨_, _, $h⟩ := Library.bind_ok_inv $h)

variable {im : IpMemory} {D TM UM TE UE B G C O U P Rows Addr : Type}
local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "UdpSocks" => sockets.udp.UdpSockets UM UE U P Rows Addr
local notation "memOf" udp => sockets.UdpMemory.fictionet_layer_udpmemoryMemoryInst udp
local notation "EntriesLaw" udp => SliceLawful (sockets.UdpMemory.coreconvertAsRefSelf_EntriesSliceUdpEntryInst udp) (sockets.UdpMemory.coreconvertAsMutSelf_EntriesSliceUdpEntryInst udp)
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}

local notation "Udp" => fictionet_layer_udp.Udp UM U P Rows Addr

private theorem prepare_udp_ip_aged {mem : memory.Memory UM U P Rows Addr} (storage : UdpStorageLaws mem)
    {st st' : stackOn! lm im} {u u' : Udp} {step : tx.UdpIpStep}
    (h : tx.Stack.prepare_udp_ip lm.mem im.mem mem st u = ok (step, st', u')) : UdpAged mem u u' := by
  cases StackEffect.Tx.PrepareUdpIp.of_run h with
  | idle offered | emit offered _ _ _ | inside offered _ _ => exact (prepare_aged storage.rows offered).1
  | later offered _ _ deferred => exact (prepare_aged storage.rows offered).1.trans (deferred_aged storage.rows deferred)
  | never offered _ unsent =>
    obtain ⟨first, waits⟩ := prepare_aged storage.rows offered
    exact first.trans (unsent_aged storage.rows (waits rfl) unsent)

private theorem prepare_udp_eth_aged {mem : memory.Memory UM U P Rows Addr} (storage : UdpStorageLaws mem)
    {st st' : stackOn! lm im} {u u' : Udp} {step : tx.UdpEthStep}
    (h : tx.Stack.prepare_udp_eth lm.mem im.mem mem st u = ok (step, st', u')) : UdpAged mem u u' := by
  have unresolved : ∀ {st0 st1 : stackOn! lm im} {u0 u1 : Udp} {now : U64} {req : fictionet_interface_packets.Frame U32},
      tx.Stack.prepare_udp_unresolved_eth lm.mem im.mem mem st0 u0 now req = ok (st1, u1) → UdpAged mem u0 u1 := by
    intro st0 st1 u0 u1 now req hu
    cases StackEffect.Tx.DeferUdpEth.of_run hu with
    | @waits _ _ o ua _ _ _ _ waits _ deferred =>
      have first : UdpAged mem u0 ua := by
        cases o with
        | none => cases Library.ok_inj waits; exact .refl _
        | some _ => exact waiting_for_v6_aged storage.rows waits
      exact first.trans (deferred_aged storage.rows deferred)
  cases StackEffect.Tx.PrepareUdpEth.of_run h with
  | idle prepared | emit prepared _ _ _ _ _ | inside prepared _ _ => exact (prepare_aged storage.rows prepared).1
  | unresolved prepared _ _ deferred => exact (prepare_aged storage.rows prepared).1.trans (unresolved deferred.run)
  | refused prepared _ _ _ unsent | never prepared _ unsent =>
    obtain ⟨first, waits⟩ := prepare_aged storage.rows prepared
    exact first.trans (unsent_aged storage.rows (waits rfl) unsent)
  | later prepared _ _ deferred =>
    exact (prepare_aged storage.rows prepared).1.trans (deferred_aged storage.rows deferred)

/-- A step of TCP changes UDP's table only by what the sockets hear of a segment that stays inside. -/
theorem udpTcpStep_aged {isIp : Bool} {driver : device.Device D} {tcp : sockets.TcpMemory TM TE B G C O}
    {udp : sockets.UdpMemory UM UE U P Rows Addr} (storage : UdpStorageLaws (memOf udp)) (entriesLaw : EntriesLaw udp)
    {s s' : ifaceOn! lm im} {ts : fictionet_core.Time} {dev dev' : D} {set set' : Socks} {went : iface.Went}
    (step : iface.egress.InterfaceOf.tcp_step isIp lm.mem im.mem driver tcp udp s ts dev set = ok (went, s', dev', set')) :
    UdpTableAged udp set.udp set'.udp :=
  have ⟨_, heard⟩ := tcp_step_sockets step
  have aged := udpReceiveUpper_aged storage entriesLaw heard
  aged

theorem udpStep_aged {isIp : Bool}
    {driver : device.Device D} {tcp : sockets.TcpMemory TM TE B G C O}
    {udp : sockets.UdpMemory UM UE U P Rows Addr}
    (storage : UdpStorageLaws (memOf udp)) (entriesLaw : EntriesLaw udp)
    {s s' : ifaceOn! lm im} {ts : fictionet_core.Time} {dev dev' : D}
    {set set' : Socks} {went : iface.Went}
    (step : iface.egress.InterfaceOf.udp_step isIp lm.mem im.mem driver tcp udp s ts dev set =
      ok (went, s', dev', set')) :
    UdpTableAged udp set.udp set'.udp := by
  have hEmitIp : ∀ {st st' : stackOn! lm im} {u u' : Udp} {plan buf out'},
      tx.Stack.emit_udp_ip lm.mem im.mem (memOf udp) st u plan buf = ok (st', u', out') →
      UdpAged (memOf udp) u u' := by
    intro st st' u u' plan buf out' h
    unfold tx.Stack.emit_udp_ip at h; dsimp only at h; split at h
    · pop2 h; obtain ⟨⟨u1, _⟩, hemit, h⟩ := Library.bind_ok_inv h
      simp only [Std.uncurry_apply_pair] at h; pop2 h; pop2 h
      simp only [ok.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl, -⟩ := h
      exact emit_aged storage.rows hemit
    · simp only [ok.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl, -⟩ := h; exact .refl _
  have hEmitEth : ∀ {st st' : stackOn! lm im} {u u' : Udp} {plan buf out'},
      tx.Stack.emit_udp_eth lm.mem im.mem (memOf udp) st u plan buf = ok (st', u', out') →
      UdpAged (memOf udp) u u' := by
    intro st st' u u' plan buf out' h
    unfold tx.Stack.emit_udp_eth at h; dsimp only at h; split at h
    · pop2 h; obtain ⟨⟨u1, _⟩, hemit, h⟩ := Library.bind_ok_inv h
      simp only [Std.uncurry_apply_pair] at h; pop2 h; pop2 h; pop2 h; pop2 h; pop2 h; pop h
      split at h
      · pop2 h; pop h; simp only [ok.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl, -⟩ := h
        exact emit_aged storage.rows hemit
      · simp only [ok.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl, -⟩ := h
        exact emit_aged storage.rows hemit
    · simp only [ok.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl, -⟩ := h; exact .refl _
  have hSendIp : ∀ {st st' : stackOn! lm im} {b b' : Socks} {plan} {d d' : D} {sent : Bool},
      iface.egress.InterfaceOf.send_udp_ip lm.mem im.mem driver tcp udp st b plan ts d =
        ok (sent, st', b', d') → UdpTableAged udp b.udp b'.udp := by
    intro st st' b b' plan d d' sent hs
    cases StackEffect.Tx.SendUdpIp.of_run hs with
    | refused _ => exact .refl _
    | sent _ hemit _ => exact .of_rows rfl rfl rfl (hEmitIp hemit)
  have hSendEth : ∀ {st st' : stackOn! lm im} {b b' : Socks} {plan} {d d' : D} {sent : Bool},
      iface.egress.InterfaceOf.send_udp_eth lm.mem im.mem driver tcp udp st b plan ts d =
        ok (sent, st', b', d') → UdpTableAged udp b.udp b'.udp := by
    intro st st' b b' plan d d' sent hs
    cases StackEffect.Tx.SendUdpEth.of_run hs with
    | refused _ => exact .refl _
    | sent _ hemit _ => exact .of_rows rfl rfl rfl (hEmitEth hemit)
  have hInside : ∀ {i i' : ifaceOn! lm im} {b b' : Socks} {plan} {w : iface.Went},
      iface.egress.InterfaceOf.turn_back_udp lm.mem im.mem tcp udp i b plan = ok (w, i', b') → UdpTableAged udp b.udp b'.udp := by
    intro i i' b b' plan w turned
    cases StackEffect.Iface.TurnBackUdp.of_run turned with
    | full => exact .refl _
    | sent _ _ emitted delivered rest =>
      cases emitted with
      | wrote _ _ emitted _ =>
        refine .trans ?_ (udpReceiveUpper_aged storage entriesLaw
          (InsideRun.sockets ((StackEffect.Tx.deliver_local_packet_run delivered).trans rest.run)))
        exact .of_rows rfl rfl rfl (emit_aged storage.rows emitted)
  unfold iface.egress.InterfaceOf.udp_step at step
  cases isIp with
  | true =>
    simp only [↓reduceIte] at step
    obtain ⟨⟨uis, _, u1⟩, hprep, step⟩ := Library.bind_ok_inv step; simp only [Std.uncurry_apply_pair] at step
    have hFr1 : UdpTableAged udp set.udp { set.udp with udp := u1 } :=
      .of_rows rfl rfl rfl (prepare_udp_ip_aged storage hprep)
    cases uis with
    | None | Retry => simp only [ok.injEq, Prod.mk.injEq] at step; obtain ⟨-, -, -, rfl⟩ := step; exact hFr1
    | Local _ =>
      obtain ⟨⟨_, _, _⟩, turned, step⟩ := Library.bind_ok_inv step
      cases Library.ok_inj step
      exact hFr1.trans (hInside turned)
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
    | Local _ =>
      obtain ⟨⟨_, _, _⟩, turned, step⟩ := Library.bind_ok_inv step
      cases Library.ok_inj step
      exact hFr1.trans (hInside turned)
    | Emit _ =>
      obtain ⟨⟨_, _, _, _⟩, hs, step⟩ := Library.bind_ok_inv step; simp only [Std.uncurry_apply_pair] at step
      have hFr2 := hSendEth hs
      split at step <;> (simp only [ok.injEq, Prod.mk.injEq] at step; obtain ⟨-, -, -, rfl⟩ := step; exact hFr1.trans hFr2)

/-- One turn of the scheduler. -/
theorem udpTurn_aged {isIp : Bool}
    {driver : device.Device D} {tcp : sockets.TcpMemory TM TE B G C O}
    {udp : sockets.UdpMemory UM UE U P Rows Addr}
    (storage : UdpStorageLaws (memOf udp)) (entriesLaw : EntriesLaw udp)
    {s s' : ifaceOn! lm im} {ts : fictionet_core.Time} {dev dev' : D}
    {set set' : Socks} {tcpDue udpMay changed marked : Bool} {went : iface.Went}
    (hTurn : iface.egress.InterfaceOf.turn isIp lm.mem im.mem driver tcp udp s ts dev set (tcpDue, udpMay) changed =
      ok (went, s', dev', set', marked)) :
    UdpTableAged udp set.udp set'.udp := by
  have hTcp : ∀ {start : UdpSocks} {may before after : Bool} {s0 s1 : ifaceOn! lm im} {dev0 dev1 : D}
      {set0 set1 : Socks} {w : iface.Went},
      iface.egress.InterfaceOf.tcp_turn isIp lm.mem im.mem driver tcp udp s0 ts dev0 set0 may before =
        ok (w, s1, dev1, set1, after) → UdpTableAged udp start set0.udp → UdpTableAged udp start set1.udp :=
    fun turn aged => tcp_turn_keeps_udp (Kept := UdpTableAged udp _)
      (fun heard aged => aged.trans (udpReceiveUpper_aged storage entriesLaw heard)) turn aged
  have hUdpRun : ∀ {tcpDue' : Bool} {s0 s1 : ifaceOn! lm im} {dev0 dev1 : D}
      {set0 set1 : Socks} {sent0 sent1 : Bool} {w : iface.Went},
      UdpTurnRun isIp driver tcp udp ts tcpDue' s0 dev0 set0 sent0 s1 dev1 set1 sent1 w →
      UdpTableAged udp set0.udp set1.udp := by
    intro _ _ _ _ _ _ _ _ _ _ hr
    induction hr with
    | stop _ step | sentYield step _ => exact udpStep_aged storage entriesLaw step
    | sentMore step _ _ ih =>
      exact (udpStep_aged storage entriesLaw step).trans ih
  unfold iface.egress.InterfaceOf.turn at hTurn
  obtain ⟨firstTcp, -, hTurn⟩ := Library.bind_ok_inv hTurn
  cases firstTcp with
  | true =>
    simp only [↓reduceIte] at hTurn
    obtain ⟨⟨s1, dev1, set1, _, w1⟩, hFirst, hTurn⟩ := Library.bind_ok_inv hTurn
    simp only [Std.uncurry_apply_pair] at hTurn
    have h1 : UdpTableAged udp set.udp set1.udp := by
      cases tcpDue with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at hFirst
        obtain ⟨-, -, rfl, -⟩ := hFirst; exact .refl _
      | true =>
        simp only [↓reduceIte] at hFirst
        obtain ⟨⟨w', s2, dev2, set2, _⟩, hrun, hFirst⟩ := Library.bind_ok_inv hFirst
        simp only [Std.uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at hFirst
        obtain ⟨-, -, rfl, -⟩ := hFirst
        exact hTcp hrun (.refl _)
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
        exact h1.trans (hUdpRun hRun)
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
        exact hTcp hTurn h1

end StackGlue.Poll
