import StackProofs.Acceptance.OnMemory
import StackProofs.Top.Glue.PollRelation
import StackProofs.Top.Glue.PollUdpFallback
import StackProofs.Top.Glue.UdpEmit
import StackProofs.Top.Glue.UdpEthernetEmit
import StackProofs.Top.Driven.IfaceChain
import FictionetStack.Groups.tx_Stack_defer_tcp_eth
import FictionetStack.Groups.tx_Stack_prepare_udp_unresolved_eth
import FictionetStack.Groups.tx_UdpEthStep
import FictionetStack.Groups.tx_UdpIpStep_Insts_CoreCloneClone_clone
import FictionetStack.Groups.tx_transport_refusal
import FictionetStack.Groups.tx_UdpEthStep_Insts_CoreCloneClone_clone
import StackProofs.Effect.Tx.PrepareUdpIp
import StackProofs.Effect.Tx.PrepareTcpIp
import StackProofs.Effect.Tx.PrepareTcpEth
import StackProofs.Effect.Tx.PrepareUdpEth
import FictionetStack.Groups.tx_Stack_prepare_udp_eth
import FictionetStack.Groups.tx_Stack_prepare_tcp_eth
import CoreProofs.Lemmas.Loop.Admissible
import FictionetStack.Groups.tx_UdpIpStep
import FictionetStack.Groups.tx_Stack_emit_udp_ip
import FictionetStack.Groups.tx_Stack_emit_udp_eth
import FictionetStack.Groups.iface_egress_InterfaceOf_udp_step
import FictionetStack.Groups.iface_egress_InterfaceOf_udp_turn_loop
import FictionetStack.Groups.iface_egress_InterfaceOf_send_udp_ip
import FictionetStack.Groups.iface_egress_InterfaceOf_send_udp_eth

/-! # The steps of a UDP turn

`UdpTurnRun` lists the `udp_step`s of a `udp_turn`. The loop returns just where there is such a run. -/

open Aeneas Aeneas.Std Result
open _root_.Ip.Calls (IpMemory)
open fictionet_core fictionet_stack fictionet_layer_link
open fictionet_interface_datagrams (IpSend)
open fictionet_interface_packets (Frame)

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

open StackDriven.Prepare (ifaceEmit networkTakes ipLayer)
open StackGlue (tcpLayer udpLayer tcp_after_preference emit_udp_ip_eq emit_udp_eth_eq)

section Steps

variable {D : Type} {im : IpMemory}
variable {TM UM TE UE B Runs Rows Owed Meta Payload UdpRows Addresses : Type}
variable (driver : device.Device D)
variable (tcpMem : sockets.TcpMemory TM TE B Runs Rows Owed)
variable (udpMem : sockets.UdpMemory UM UE Meta Payload UdpRows Addresses)

/-- When `prepare_udp_{ip,eth}` answers `None`, `udp_step` returns `Nothing`
with only the idle UDP writeback. -/
theorem udp_step_nothing_eq (IS_IP : Bool)
    (s : ifaceOn! lm im)
    (set : sockets.SocketSet TM UM TE B Runs Rows Owed UE Meta Payload UdpRows Addresses)
    (ts : fictionet_core.Time) (dev : D)
    (nextUdp : fictionet_layer_udp.Udp UM Meta Payload UdpRows Addresses)
    (udpIdle : (udpLayer udpMem.fictionet_layer_udpmemoryMemoryInst).prepare
      set.udp.udp s.stack.last_now = ok (none, nextUdp)) :
    iface.egress.InterfaceOf.udp_step IS_IP lm.mem im.mem driver tcpMem udpMem s ts dev set =
      ok (.Nothing, s, dev, { set with udp := { set.udp with udp := nextUdp } }) := by
  change fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.prepare
    udpMem.fictionet_layer_udpmemoryMemoryInst set.udp.udp s.stack.last_now = _ at udpIdle
  cases IS_IP <;>
    simp only [iface.egress.InterfaceOf.udp_step, tx.Stack.prepare_udp_ip, tx.Stack.prepare_udp_eth,
      udpIdle, bind_ok, uncurry_apply_pair, ↓reduceIte, Bool.false_eq_true]

end Steps

section TurnLoop

variable {D : Type} {im : IpMemory}
variable {TM UM TE UE B Runs Rows Owed Meta Payload UdpRows Addresses : Type}

/-- Finite run of `InterfaceOf.udp_turn_loop`, recording each `udp_step`,
`tcp_due` peer yield, and `sent` flag. -/
inductive UdpTurnRun (IS_IP : Bool) (driver : device.Device D)
    (tcpMem : sockets.TcpMemory TM TE B Runs Rows Owed)
    (udpMem : sockets.UdpMemory UM UE Meta Payload UdpRows Addresses)
    (ts : fictionet_core.Time) (tcpDue : Bool) :
    ifaceOn! lm im → D →
    sockets.SocketSet TM UM TE B Runs Rows Owed UE Meta Payload UdpRows Addresses → Bool →
    ifaceOn! lm im → D →
    sockets.SocketSet TM UM TE B Runs Rows Owed UE Meta Payload UdpRows Addresses → Bool →
    iface.Went → Prop
  | stop {s s' : ifaceOn! lm im} {dev dev' : D}
      {set set' : sockets.SocketSet TM UM TE B Runs Rows Owed UE Meta Payload UdpRows Addresses}
      {sent : Bool} {went : iface.Went}
      (notSent : went ≠ .Sent)
      (step : iface.egress.InterfaceOf.udp_step IS_IP lm.mem im.mem driver tcpMem udpMem s ts dev set =
        ok (went, s', dev', set')) :
      UdpTurnRun IS_IP driver tcpMem udpMem ts tcpDue s dev set sent s' dev' set' sent went
  | sentYield {s s' : ifaceOn! lm im} {dev dev' : D}
      {set set' : sockets.SocketSet TM UM TE B Runs Rows Owed UE Meta Payload UdpRows Addresses}
      {sent : Bool}
      (step : iface.egress.InterfaceOf.udp_step IS_IP lm.mem im.mem driver tcpMem udpMem s ts dev set =
        ok (.Sent, s', dev', set'))
      (yield : tcpDue = true) :
      UdpTurnRun IS_IP driver tcpMem udpMem ts tcpDue s dev set sent s' dev' set' true .Sent
  | sentMore {s mid s' : ifaceOn! lm im} {dev midDev dev' : D}
      {set midSet set' : sockets.SocketSet TM UM TE B Runs Rows Owed UE Meta Payload UdpRows Addresses}
      {sent finalSent : Bool} {went : iface.Went}
      (step : iface.egress.InterfaceOf.udp_step IS_IP lm.mem im.mem driver tcpMem udpMem s ts dev set =
        ok (.Sent, mid, midDev, midSet))
      (noYield : tcpDue = false)
      (rest : UdpTurnRun IS_IP driver tcpMem udpMem ts tcpDue mid midDev midSet true
        s' dev' set' finalSent went) :
      UdpTurnRun IS_IP driver tcpMem udpMem ts tcpDue s dev set sent s' dev' set' finalSent went

/-- Every finite `UdpTurnRun` executes `udp_turn_loop` to the exact same result. -/
theorem udp_turn_loop_of_run {IS_IP : Bool} {driver : device.Device D}
    {tcpMem : sockets.TcpMemory TM TE B Runs Rows Owed}
    {udpMem : sockets.UdpMemory UM UE Meta Payload UdpRows Addresses}
    {ts : fictionet_core.Time} {tcpDue : Bool}
    {s s' : ifaceOn! lm im} {dev dev' : D}
    {set set' : sockets.SocketSet TM UM TE B Runs Rows Owed UE Meta Payload UdpRows Addresses}
    {sent finalSent : Bool} {went : iface.Went}
    (run : UdpTurnRun IS_IP driver tcpMem udpMem ts tcpDue s dev set sent s' dev' set' finalSent went) :
    iface.egress.InterfaceOf.udp_turn_loop IS_IP lm.mem im.mem driver tcpMem udpMem set s ts dev tcpDue sent =
      ok (s', dev', set', finalSent, went) := by
  induction run with
  | stop notSent step =>
    rw [iface.egress.InterfaceOf.udp_turn_loop.eq_def]
    cases ‹iface.Went› with
    | Sent => exact (notSent rfl).elim
    | Retry | Nothing | Full => simp only [step, bind_ok, uncurry_apply_pair]
  | sentYield step yield =>
    rw [iface.egress.InterfaceOf.udp_turn_loop.eq_def]
    simp only [step, yield, bind_ok, uncurry_apply_pair, ↓reduceIte]
  | sentMore step noYield _ ih =>
    subst noYield
    rw [iface.egress.InterfaceOf.udp_turn_loop.eq_def]
    simp only [step, bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte]
    exact ih

/-- Every returned `udp_turn_loop` follows a finite `UdpTurnRun`. -/
theorem udp_turn_loop_to_run (IS_IP : Bool) (driver : device.Device D)
    (tcpMem : sockets.TcpMemory TM TE B Runs Rows Owed)
    (udpMem : sockets.UdpMemory UM UE Meta Payload UdpRows Addresses)
    (ts : fictionet_core.Time) (tcpDue : Bool) :
    ∀ (set : sockets.SocketSet TM UM TE B Runs Rows Owed UE Meta Payload UdpRows Addresses)
      (s : ifaceOn! lm im) (dev : D) (sent : Bool) out,
      iface.egress.InterfaceOf.udp_turn_loop IS_IP lm.mem im.mem driver tcpMem udpMem set s ts dev tcpDue sent = ok out →
      UdpTurnRun IS_IP driver tcpMem udpMem ts tcpDue s dev set sent
        out.1 out.2.1 out.2.2.1 out.2.2.2.1 out.2.2.2.2 := by
  apply iface.egress.InterfaceOf.udp_turn_loop.fixpoint_induct IS_IP lm.mem im.mem driver tcpMem udpMem ts tcpDue
    (motive := fun loop => ∀ set s dev sent out, loop set s dev sent = ok out →
      UdpTurnRun IS_IP driver tcpMem udpMem ts tcpDue s dev set sent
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
      cases tcpDue with
      | true =>
        simp only [↓reduceIte] at rest
        obtain rfl := Library.ok_inj rest
        exact .sentYield step rfl
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at rest
        exact .sentMore step rfl (ih set1 s1 dev1 true out rest)

/-- Running `udp_turn` from a finite `UdpTurnRun` returns `changed || finalSent`. -/
theorem udp_turn_of_run {IS_IP : Bool} {driver : device.Device D}
    {tcpMem : sockets.TcpMemory TM TE B Runs Rows Owed}
    {udpMem : sockets.UdpMemory UM UE Meta Payload UdpRows Addresses}
    {ts : fictionet_core.Time} {tcpDue changed finalSent : Bool}
    {s s' : ifaceOn! lm im} {dev dev' : D}
    {set set' : sockets.SocketSet TM UM TE B Runs Rows Owed UE Meta Payload UdpRows Addresses}
    {went : iface.Went}
    (run : UdpTurnRun IS_IP driver tcpMem udpMem ts tcpDue s dev set false s' dev' set' finalSent went) :
    iface.egress.InterfaceOf.udp_turn IS_IP lm.mem im.mem driver tcpMem udpMem s ts dev set tcpDue changed =
      ok (went, s', dev', set', changed || finalSent) := by
  unfold iface.egress.InterfaceOf.udp_turn
  simp only [udp_turn_loop_of_run run, bind_ok, uncurry_apply_pair]

/-- Every returned `udp_turn` decomposes into a finite `UdpTurnRun` and `changed' = changed || finalSent`. -/
theorem udp_turn_to_run {IS_IP : Bool} {driver : device.Device D}
    {tcpMem : sockets.TcpMemory TM TE B Runs Rows Owed}
    {udpMem : sockets.UdpMemory UM UE Meta Payload UdpRows Addresses}
    {ts : fictionet_core.Time} {tcpDue changed changed' : Bool}
    {s s' : ifaceOn! lm im} {dev dev' : D}
    {set set' : sockets.SocketSet TM UM TE B Runs Rows Owed UE Meta Payload UdpRows Addresses}
    {went : iface.Went}
    (returned : iface.egress.InterfaceOf.udp_turn IS_IP lm.mem im.mem driver tcpMem udpMem s ts dev set tcpDue changed =
      ok (went, s', dev', set', changed')) :
    ∃ finalSent,
      UdpTurnRun IS_IP driver tcpMem udpMem ts tcpDue s dev set false s' dev' set' finalSent went ∧
      changed' = (changed || finalSent) := by
  unfold iface.egress.InterfaceOf.udp_turn at returned
  obtain ⟨⟨s1, dev1, set1, finalSent, went1⟩, loop, eq⟩ := Library.bind_ok_inv returned
  simp only [uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at eq
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := eq
  exact ⟨finalSent, udp_turn_loop_to_run IS_IP driver tcpMem udpMem ts tcpDue set s dev false _ loop, rfl⟩

end TurnLoop

#print axioms udp_step_nothing_eq
#print axioms udp_turn_loop_of_run
#print axioms udp_turn_loop_to_run
#print axioms udp_turn_of_run
#print axioms udp_turn_to_run

end StackGlue.Poll
