import StackProofs.Acceptance.OnMemory
import StackProofs.Top.Glue.PollRelation
import StackProofs.Top.Glue.TcpPrepare
import StackProofs.Top.Glue.TcpBareEmit
import StackProofs.Top.Glue.TcpEthernetEmit
import StackProofs.Top.Driven.IfaceChain
import FictionetStack.Groups.tx_UdpIpStep
import FictionetStack.Groups.tx_Stack_defer_tcp_eth
import FictionetStack.Groups.tx_Stack_prepare_udp_unresolved_eth
import FictionetStack.Groups.tx_UdpEthStep
import FictionetStack.Groups.tx_UdpIpStep_Insts_CoreCloneClone_clone
import FictionetStack.Groups.tx_transport_refusal
import FictionetStack.Groups.tx_UdpEthStep_Insts_CoreCloneClone_clone
import StackProofs.Effect.Tx.PrepareUdpIp
import StackProofs.Effect.Tx.PrepareUdpEth
import FictionetStack.Groups.tx_Stack_prepare_udp_eth
import FictionetStack.Groups.tx_Stack_prepare_tcp_eth
import CoreProofs.Lemmas.Loop.Admissible
import FictionetStack.Groups.iface_egress_InterfaceOf_tcp_turn_loop
import FictionetStack.Groups.sockets_ListenEndpoint
import FictionetStack.Groups.tx_EthPlan
import StackProofs.Effect.Tx.PrepareTcpIp
import StackProofs.Effect.Tx.SendTcpIp
import StackProofs.Effect.Tx.PrepareTcpEth
import StackProofs.Effect.Tx.SendTcpEth
import FictionetStack.Groups.iface_egress_InterfaceOf_send_tcp_eth

/-! # The steps of a TCP turn

`TcpTurnRun` lists the `tcp_step`s of a `tcp_turn`. The loop returns just where there is such a run. -/

open Aeneas Aeneas.Std Result
open _root_.Ip.Calls (IpMemory)
open fictionet_core fictionet_stack fictionet_layer_link
open fictionet_interface_datagrams (IpSend)
open fictionet_interface_packets (Frame)

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

open StackDriven.Prepare (ifaceEmit networkTakes ipLayer)
open StackGlue (tcpLayer udpLayer udp_after_preference emit_tcp_ip_eq emit_tcp_eth_eq)

section Steps

variable {D : Type} {im : IpMemory}
variable {TM UM TE UE B Runs Rows Owed Meta Payload UdpRows Addresses : Type}
variable (driver : device.Device D)
variable (tcpMem : sockets.TcpMemory TM TE B Runs Rows Owed)
variable (udpMem : sockets.UdpMemory UM UE Meta Payload UdpRows Addresses)

/-- When `prepare_tcp_{ip,eth}` answers `None`, `tcp_step` returns `Nothing`
with only the idle TCP writeback. -/
theorem tcp_step_nothing_eq (IS_IP : Bool)
    (s : ifaceOn! lm im)
    (set : sockets.SocketSet TM UM TE B Runs Rows Owed UE Meta Payload UdpRows Addresses)
    (ts : time.Instant) (dev : D)
    (nextTcp : fictionet_layer_tcp.Tcp TM B Runs Rows Owed)
    (tcpIdle : (tcpLayer tcpMem.fictionet_layer_tcpmemoryMemoryInst).prepare
      set.tcp.host s.stack.last_now = ok (none, nextTcp)) :
    iface.egress.InterfaceOf.tcp_step IS_IP lm.mem im.mem driver tcpMem udpMem s ts dev set =
      ok (.Nothing, s, dev, { set with tcp := { set.tcp with host := nextTcp } }) := by
  change fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare
    tcpMem.fictionet_layer_tcpmemoryMemoryInst set.tcp.host s.stack.last_now = _ at tcpIdle
  have ip := (StackEffect.Tx.PrepareTcpIp.idle tcpIdle).run
  have eth := (StackEffect.Tx.PrepareTcpEth.idle tcpIdle).run
  cases IS_IP <;>
    simp only [iface.egress.InterfaceOf.tcp_step, ip, eth, bind_ok, uncurry_apply_pair, ↓reduceIte, Bool.false_eq_true]

end Steps

section TurnLoop

variable {D : Type} {im : IpMemory}
variable {TM UM TE UE B Runs Rows Owed Meta Payload UdpRows Addresses : Type}

/-- Finite run of `InterfaceOf.tcp_turn_loop`, recording each `tcp_step`,
`single_row_idle_wake` fast exit, `udp_may` peer yield, and `sent` flag. -/
inductive TcpTurnRun (IS_IP : Bool) (driver : device.Device D)
    (tcpMem : sockets.TcpMemory TM TE B Runs Rows Owed)
    (udpMem : sockets.UdpMemory UM UE Meta Payload UdpRows Addresses)
    (ts : time.Instant) (udpMay : Bool) :
    ifaceOn! lm im → D →
    sockets.SocketSet TM UM TE B Runs Rows Owed UE Meta Payload UdpRows Addresses → Bool →
    ifaceOn! lm im → D →
    sockets.SocketSet TM UM TE B Runs Rows Owed UE Meta Payload UdpRows Addresses → Bool →
    iface.Went → Prop
  | stop {s s' : ifaceOn! lm im} {dev dev' : D}
      {set set' : sockets.SocketSet TM UM TE B Runs Rows Owed UE Meta Payload UdpRows Addresses}
      {sent : Bool} {went : iface.Went}
      (notSent : went ≠ .Sent)
      (step : iface.egress.InterfaceOf.tcp_step IS_IP lm.mem im.mem driver tcpMem udpMem s ts dev set =
        ok (went, s', dev', set')) :
      TcpTurnRun IS_IP driver tcpMem udpMem ts udpMay s dev set sent s' dev' set' sent went
  | sentIdle {s s' : ifaceOn! lm im} {dev dev' : D}
      {set set' : sockets.SocketSet TM UM TE B Runs Rows Owed UE Meta Payload UdpRows Addresses}
      {sent : Bool} {wake : U64}
      (step : iface.egress.InterfaceOf.tcp_step IS_IP lm.mem im.mem driver tcpMem udpMem s ts dev set =
        ok (.Sent, s', dev', set'))
      (idle : fictionet_layer_tcp.Tcp.single_row_idle_wake
        tcpMem.fictionet_layer_tcpmemoryMemoryInst set'.tcp.host = ok wake)
      (nz : wake ≠ 0#u64) (future : wake > set'.tcp.now) :
      TcpTurnRun IS_IP driver tcpMem udpMem ts udpMay s dev set sent s' dev'
        { set' with tcp := { set'.tcp with due_at := wake } } true .Nothing
  | sentYieldWake {s s' : ifaceOn! lm im} {dev dev' : D}
      {set set' : sockets.SocketSet TM UM TE B Runs Rows Owed UE Meta Payload UdpRows Addresses}
      {sent : Bool} {wake : U64}
      (step : iface.egress.InterfaceOf.tcp_step IS_IP lm.mem im.mem driver tcpMem udpMem s ts dev set =
        ok (.Sent, s', dev', set'))
      (idle : fictionet_layer_tcp.Tcp.single_row_idle_wake
        tcpMem.fictionet_layer_tcpmemoryMemoryInst set'.tcp.host = ok wake)
      (nz : wake ≠ 0#u64) (due : ¬ wake > set'.tcp.now) (yield : udpMay = true) :
      TcpTurnRun IS_IP driver tcpMem udpMem ts udpMay s dev set sent s' dev'
        { set' with tcp := { set'.tcp with due_at := wake } } true .Sent
  | sentMoreWake {s mid s' : ifaceOn! lm im} {dev midDev dev' : D}
      {set midSet set' : sockets.SocketSet TM UM TE B Runs Rows Owed UE Meta Payload UdpRows Addresses}
      {sent finalSent : Bool} {wake : U64} {went : iface.Went}
      (step : iface.egress.InterfaceOf.tcp_step IS_IP lm.mem im.mem driver tcpMem udpMem s ts dev set =
        ok (.Sent, mid, midDev, midSet))
      (idle : fictionet_layer_tcp.Tcp.single_row_idle_wake
        tcpMem.fictionet_layer_tcpmemoryMemoryInst midSet.tcp.host = ok wake)
      (nz : wake ≠ 0#u64) (due : ¬ wake > midSet.tcp.now) (noYield : udpMay = false)
      (rest : TcpTurnRun IS_IP driver tcpMem udpMem ts udpMay mid midDev
        { midSet with tcp := { midSet.tcp with due_at := wake } } true
        s' dev' set' finalSent went) :
      TcpTurnRun IS_IP driver tcpMem udpMem ts udpMay s dev set sent s' dev' set' finalSent went
  | sentYield {s s' : ifaceOn! lm im} {dev dev' : D}
      {set set' : sockets.SocketSet TM UM TE B Runs Rows Owed UE Meta Payload UdpRows Addresses}
      {sent : Bool}
      (step : iface.egress.InterfaceOf.tcp_step IS_IP lm.mem im.mem driver tcpMem udpMem s ts dev set =
        ok (.Sent, s', dev', set'))
      (idle : fictionet_layer_tcp.Tcp.single_row_idle_wake
        tcpMem.fictionet_layer_tcpmemoryMemoryInst set'.tcp.host = ok 0#u64)
      (yield : udpMay = true) :
      TcpTurnRun IS_IP driver tcpMem udpMem ts udpMay s dev set sent s' dev' set' true .Sent
  | sentMore {s mid s' : ifaceOn! lm im} {dev midDev dev' : D}
      {set midSet set' : sockets.SocketSet TM UM TE B Runs Rows Owed UE Meta Payload UdpRows Addresses}
      {sent finalSent : Bool} {went : iface.Went}
      (step : iface.egress.InterfaceOf.tcp_step IS_IP lm.mem im.mem driver tcpMem udpMem s ts dev set =
        ok (.Sent, mid, midDev, midSet))
      (idle : fictionet_layer_tcp.Tcp.single_row_idle_wake
        tcpMem.fictionet_layer_tcpmemoryMemoryInst midSet.tcp.host = ok 0#u64)
      (noYield : udpMay = false)
      (rest : TcpTurnRun IS_IP driver tcpMem udpMem ts udpMay mid midDev midSet true
        s' dev' set' finalSent went) :
      TcpTurnRun IS_IP driver tcpMem udpMem ts udpMay s dev set sent s' dev' set' finalSent went

/-- Every finite `TcpTurnRun` executes `tcp_turn_loop` to the exact same result. -/
theorem tcp_turn_loop_of_run {IS_IP : Bool} {driver : device.Device D}
    {tcpMem : sockets.TcpMemory TM TE B Runs Rows Owed}
    {udpMem : sockets.UdpMemory UM UE Meta Payload UdpRows Addresses}
    {ts : time.Instant} {udpMay : Bool}
    {s s' : ifaceOn! lm im} {dev dev' : D}
    {set set' : sockets.SocketSet TM UM TE B Runs Rows Owed UE Meta Payload UdpRows Addresses}
    {sent finalSent : Bool} {went : iface.Went}
    (run : TcpTurnRun IS_IP driver tcpMem udpMem ts udpMay s dev set sent s' dev' set' finalSent went) :
    iface.egress.InterfaceOf.tcp_turn_loop IS_IP lm.mem im.mem driver tcpMem udpMem set s ts dev udpMay sent =
      ok (s', dev', set', finalSent, went) := by
  induction run with
  | stop notSent step =>
    rw [iface.egress.InterfaceOf.tcp_turn_loop.eq_def]
    cases ‹iface.Went› with
    | Sent => exact (notSent rfl).elim
    | Retry | Nothing | Full => simp only [step, bind_ok, uncurry_apply_pair]
  | sentIdle step idle nz future =>
    rw [iface.egress.InterfaceOf.tcp_turn_loop.eq_def]
    have hNe : (‹U64› != 0#u64) = true := bne_iff_ne.mpr nz
    simp only [step, idle, hNe, future, bind_ok, uncurry_apply_pair, ↓reduceIte]
  | sentYieldWake step idle nz due yield =>
    rw [iface.egress.InterfaceOf.tcp_turn_loop.eq_def]
    have hNe : (‹U64› != 0#u64) = true := bne_iff_ne.mpr nz
    simp only [step, idle, hNe, due, yield, bind_ok, uncurry_apply_pair, ↓reduceIte]
  | sentMoreWake step idle nz due noYield _ ih =>
    subst noYield
    rw [iface.egress.InterfaceOf.tcp_turn_loop.eq_def]
    have hNe : (‹U64› != 0#u64) = true := bne_iff_ne.mpr nz
    simp only [step, idle, hNe, due, bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte]
    exact ih
  | sentYield step idle yield =>
    rw [iface.egress.InterfaceOf.tcp_turn_loop.eq_def]
    simp only [step, idle, bne_self_eq_false, yield, bind_ok, uncurry_apply_pair,
      Bool.false_eq_true, ↓reduceIte]
  | sentMore step idle noYield _ ih =>
    subst noYield
    rw [iface.egress.InterfaceOf.tcp_turn_loop.eq_def]
    simp only [step, idle, bne_self_eq_false, bind_ok, uncurry_apply_pair,
      Bool.false_eq_true, ↓reduceIte]
    exact ih

/-- Every returned `tcp_turn_loop` follows a finite `TcpTurnRun`. -/
theorem tcp_turn_loop_to_run (IS_IP : Bool) (driver : device.Device D)
    (tcpMem : sockets.TcpMemory TM TE B Runs Rows Owed)
    (udpMem : sockets.UdpMemory UM UE Meta Payload UdpRows Addresses)
    (ts : time.Instant) (udpMay : Bool) :
    ∀ (set : sockets.SocketSet TM UM TE B Runs Rows Owed UE Meta Payload UdpRows Addresses)
      (s : ifaceOn! lm im) (dev : D) (sent : Bool) out,
      iface.egress.InterfaceOf.tcp_turn_loop IS_IP lm.mem im.mem driver tcpMem udpMem set s ts dev udpMay sent = ok out →
      TcpTurnRun IS_IP driver tcpMem udpMem ts udpMay s dev set sent
        out.1 out.2.1 out.2.2.1 out.2.2.2.1 out.2.2.2.2 := by
  apply iface.egress.InterfaceOf.tcp_turn_loop.fixpoint_induct IS_IP lm.mem im.mem driver tcpMem udpMem ts udpMay
    (motive := fun loop => ∀ set s dev sent out, loop set s dev sent = ok out →
      TcpTurnRun IS_IP driver tcpMem udpMem ts udpMay s dev set sent
        out.1 out.2.1 out.2.2.1 out.2.2.2.1 out.2.2.2.2)
  · exact Loop.answers_admissible4 _
  · intro loop ih set s dev sent out returned
    obtain ⟨⟨w, s1, dev1, set1⟩, step, rest⟩ := Library.bind_ok_inv returned
    simp only [uncurry_apply_pair] at rest
    cases w with
    | Retry =>
      obtain rfl := Library.ok_inj rest
      exact .stop (by intro h; cases h) step
    | Nothing =>
      obtain rfl := Library.ok_inj rest
      exact .stop (by intro h; cases h) step
    | Full =>
      obtain rfl := Library.ok_inj rest
      exact .stop (by intro h; cases h) step
    | Sent =>
      obtain ⟨wake, idle, rest⟩ := Library.bind_ok_inv rest
      by_cases nz : wake ≠ 0#u64
      · have hNe : (wake != 0#u64) = true := bne_iff_ne.mpr nz
        simp only [hNe, ↓reduceIte] at rest
        by_cases future : wake > set1.tcp.now
        · simp only [future, ↓reduceIte] at rest
          obtain rfl := Library.ok_inj rest
          exact .sentIdle step idle nz future
        · simp only [future, ↓reduceIte] at rest
          cases udpMay with
          | true =>
            simp only [↓reduceIte] at rest
            obtain rfl := Library.ok_inj rest
            exact .sentYieldWake step idle nz future rfl
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at rest
            exact .sentMoreWake step idle nz future rfl (ih _ s1 dev1 true out rest)
      · have hZero : wake = 0#u64 := Classical.not_not.mp nz
        subst hZero
        simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at rest
        cases udpMay with
        | true =>
          simp only [↓reduceIte] at rest
          obtain rfl := Library.ok_inj rest
          exact .sentYield step idle rfl
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at rest
          exact .sentMore step idle rfl (ih set1 s1 dev1 true out rest)

/-- Whether a `Went` outcome reports activity (anything other than `Nothing`). -/
def wentActive : iface.Went → Bool
  | .Nothing => false
  | .Sent | .Retry | .Full => true

/-- Running `tcp_turn` from a finite `TcpTurnRun` and `egress_done` produces
the exact updated `changed || finalSent` bit and `TcpSockets` writeback. -/
theorem tcp_turn_of_run {IS_IP : Bool} {driver : device.Device D}
    {tcpMem : sockets.TcpMemory TM TE B Runs Rows Owed}
    {udpMem : sockets.UdpMemory UM UE Meta Payload UdpRows Addresses}
    {ts : time.Instant} {udpMay changed finalSent : Bool}
    {s s' : ifaceOn! lm im} {dev dev' : D}
    {set set' : sockets.SocketSet TM UM TE B Runs Rows Owed UE Meta Payload UdpRows Addresses}
    {went : iface.Went} {tcpDone : sockets.tcp.TcpSockets TM TE B Runs Rows Owed}
    (run : TcpTurnRun IS_IP driver tcpMem udpMem ts udpMay s dev set false s' dev' set' finalSent went)
    (done : sockets.tcp.TcpSockets.egress_done tcpMem set'.tcp
      (finalSent || wentActive went) = ok tcpDone) :
    iface.egress.InterfaceOf.tcp_turn IS_IP lm.mem im.mem driver tcpMem udpMem s ts dev set udpMay changed =
      ok (went, s', dev', { set' with tcp := tcpDone }, changed || finalSent) := by
  unfold iface.egress.InterfaceOf.tcp_turn
  rw [tcp_turn_loop_of_run run, bind_ok]
  simp only [uncurry_apply_pair]
  cases went <;> dsimp only [wentActive] at done <;>
    simp only [Bool.false_eq_true, not_false_eq_true, not_true_eq_false, decide_true, decide_false,
      done, bind_ok]

/-- Every returned `tcp_turn` decomposes into a finite `TcpTurnRun`, an
`egress_done` writeback preserving `tcp.host`, and `changed' = changed || finalSent`. -/
theorem tcp_turn_to_run {IS_IP : Bool} {driver : device.Device D}
    {tcpMem : sockets.TcpMemory TM TE B Runs Rows Owed}
    {udpMem : sockets.UdpMemory UM UE Meta Payload UdpRows Addresses}
    {ts : time.Instant} {udpMay changed changed' : Bool}
    {s s' : ifaceOn! lm im} {dev dev' : D}
    {set setOut : sockets.SocketSet TM UM TE B Runs Rows Owed UE Meta Payload UdpRows Addresses}
    {went : iface.Went}
    (returned : iface.egress.InterfaceOf.tcp_turn IS_IP lm.mem im.mem driver tcpMem udpMem s ts dev set udpMay changed =
      ok (went, s', dev', setOut, changed')) :
    ∃ setMid finalSent tcpDone,
      TcpTurnRun IS_IP driver tcpMem udpMem ts udpMay s dev set false s' dev' setMid finalSent went ∧
      sockets.tcp.TcpSockets.egress_done tcpMem setMid.tcp
        (finalSent || wentActive went) = ok tcpDone ∧
      setOut = { setMid with tcp := tcpDone } ∧
      changed' = (changed || finalSent) := by
  unfold iface.egress.InterfaceOf.tcp_turn at returned
  obtain ⟨⟨s1, dev1, set1, finalSent, went1⟩, loop, rest⟩ := Library.bind_ok_inv returned
  simp only [uncurry_apply_pair] at rest
  have run := tcp_turn_loop_to_run IS_IP driver tcpMem udpMem ts udpMay set s dev false _ loop
  cases went1 <;>
    (obtain ⟨tcpDone, done, eq⟩ := Library.bind_ok_inv rest;
     simp only [ok.injEq, Prod.mk.injEq] at eq;
     obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := eq;
     exact ⟨set1, finalSent, tcpDone, run, done, rfl, rfl⟩)

end TurnLoop

#print axioms tcp_step_nothing_eq
#print axioms tcp_turn_loop_of_run
#print axioms tcp_turn_loop_to_run
#print axioms tcp_turn_of_run
#print axioms tcp_turn_to_run

end StackGlue.Poll
