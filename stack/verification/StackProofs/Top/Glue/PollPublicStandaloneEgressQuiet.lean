import StackProofs.Top.Glue.PollPublicStandaloneEgressAnswer
import StackProofs.Top.Glue.PollDeviceTxTrace

/-! # A `poll_egress` loop that left the bit clear gave the device no frame

The device may have been asked for a buffer and refused it. -/

open Aeneas Aeneas.Std Result fictionet_core
open fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}
variable {D TM UM TE UE B G C O U P Rows Addr : Type}

local notation "State" => EgressState R MB D TM UM TE UE B G C O U P Rows Addr
local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr

variable {driver : device.Device D} {now : time.Instant}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr} {isIp : Bool}

/-- A step that sent nothing asked the device for no buffer, or was refused one. -/
private theorem lower_unsent {s s' : Stack R MB} {dev dev' : D} {went : iface.Went}
    (run : iface.egress.InterfaceOf.lower_step driver s now dev = ok (went, s', dev')) (unsent : went ≠ .Sent) :
    TxGrantTrace driver now dev [] dev' := by
  unfold iface.egress.InterfaceOf.lower_step at run
  obtain ⟨⟨plan, stack⟩, _, run⟩ := Library.bind_ok_inv run
  cases plan with
  | none => cases Library.ok_inj run; exact .nil _
  | some plan =>
    change iface.egress.InterfaceOf.lower_send driver stack now dev plan = _ at run
    unfold iface.egress.InterfaceOf.lower_send at run
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨⟨_, _⟩, lent, run⟩ := Library.bind_ok_inv run
    cases transmit_receipt_of_lent lent with
    | denied transmit unavailable => cases Library.ok_inj run; exact .denied transmit unavailable (.nil _)
    | granted _ _ =>
      obtain ⟨⟨_, _⟩, _, run⟩ := Library.bind_ok_inv run
      obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      cases Library.ok_inj run; exact (unsent rfl).elim

private theorem send_unsent {A : Type} {dev dev' : D} {len : Usize} {s s' : Stack R MB} {ss ss' : Socks}
    {emit : Slice U8 → Result (Stack R MB × A × Slice U8)} {write : A → Socks}
    (run : (do
      let (loan, back) ← iface.egress.lent driver dev now len
      match loan with
      | none => ok (false, s, ss, back none)
      | some buf =>
        let (next, host, bytes) ← emit buf
        let transmitted ← driver.send (back (some bytes))
        ok (true, next, write host, transmitted)) = ok (false, s', ss', dev')) :
    TxGrantTrace driver now dev [] dev' := by
  obtain ⟨⟨_, _⟩, lent, run⟩ := Library.bind_ok_inv run
  cases transmit_receipt_of_lent lent with
  | denied transmit unavailable => cases Library.ok_inj run; exact .denied transmit unavailable (.nil _)
  | granted _ _ =>
    obtain ⟨⟨_, _, _⟩, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    cases Library.ok_inj run

private theorem tcp_step_unsent {s s' : iface.InterfaceOf R MB} {dev dev' : D} {ss ss' : Socks} {went : iface.Went}
    (run : iface.egress.InterfaceOf.tcp_step isIp driver tcp udp s now dev ss = ok (went, s', dev', ss'))
    (unsent : went ≠ .Sent) : TxGrantTrace driver now dev [] dev' := by
  unfold iface.egress.InterfaceOf.tcp_step at run
  cases isIp with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at run
    obtain ⟨⟨plan, next, host⟩, _, run⟩ := Library.bind_ok_inv run
    cases plan with
    | None | Retry => cases Library.ok_inj run; exact .nil _
    | Emit plan =>
      obtain ⟨⟨sent, _, _, _⟩, send, run⟩ := Library.bind_ok_inv run
      cases sent with
      | true => cases Library.ok_inj run; exact (unsent rfl).elim
      | false =>
        cases Library.ok_inj run
        exact send_unsent (emit := tx.Stack.emit_tcp_eth tcp.fictionet_layer_tcpmemoryMemoryInst next host plan)
          (write := fun host' => { ss with tcp := { ss.tcp with host := host' } }) send
  | true =>
    simp only [↓reduceIte] at run
    obtain ⟨⟨plan, next, host⟩, _, run⟩ := Library.bind_ok_inv run
    cases plan with
    | None | Retry => cases Library.ok_inj run; exact .nil _
    | Emit plan =>
      obtain ⟨⟨sent, _, _, _⟩, send, run⟩ := Library.bind_ok_inv run
      cases sent with
      | true => cases Library.ok_inj run; exact (unsent rfl).elim
      | false =>
        cases Library.ok_inj run
        exact send_unsent (emit := tx.Stack.emit_tcp_ip tcp.fictionet_layer_tcpmemoryMemoryInst next host plan)
          (write := fun host' => { ss with tcp := { ss.tcp with host := host' } }) send

private theorem udp_step_unsent {s s' : iface.InterfaceOf R MB} {dev dev' : D} {ss ss' : Socks} {went : iface.Went}
    (run : iface.egress.InterfaceOf.udp_step isIp driver tcp udp s now dev ss = ok (went, s', dev', ss'))
    (unsent : went ≠ .Sent) : TxGrantTrace driver now dev [] dev' := by
  unfold iface.egress.InterfaceOf.udp_step at run
  cases isIp with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at run
    obtain ⟨⟨plan, next, host⟩, _, run⟩ := Library.bind_ok_inv run
    cases plan with
    | None | Retry => cases Library.ok_inj run; exact .nil _
    | Emit plan =>
      obtain ⟨⟨sent, _, _, _⟩, send, run⟩ := Library.bind_ok_inv run
      cases sent with
      | true => cases Library.ok_inj run; exact (unsent rfl).elim
      | false =>
        cases Library.ok_inj run
        exact send_unsent (emit := tx.Stack.emit_udp_eth udp.fictionet_layer_udpmemoryMemoryInst next host plan)
          (write := fun host' => { ss with udp := { ss.udp with udp := host' } }) send
  | true =>
    simp only [↓reduceIte] at run
    obtain ⟨⟨plan, next, host⟩, _, run⟩ := Library.bind_ok_inv run
    cases plan with
    | None | Retry => cases Library.ok_inj run; exact .nil _
    | Emit plan =>
      obtain ⟨⟨sent, _, _, _⟩, send, run⟩ := Library.bind_ok_inv run
      cases sent with
      | true => cases Library.ok_inj run; exact (unsent rfl).elim
      | false =>
        cases Library.ok_inj run
        exact send_unsent (emit := tx.Stack.emit_udp_ip udp.fictionet_layer_udpmemoryMemoryInst next host plan)
          (write := fun host' => { ss with udp := { ss.udp with udp := host' } }) send

private theorem tcp_run_unsent {udpMay before after : Bool} {s s' : iface.InterfaceOf R MB} {dev dev' : D}
    {set set' : Socks} {went : iface.Went}
    (run : TcpTurnRun isIp driver tcp udp now udpMay s dev set before s' dev' set' after went) (clear : after = false) :
    TxGrantTrace driver now dev [] dev' := by
  cases run with
  | stop notSent step => exact tcp_step_unsent step notSent
  | sentIdle | sentYieldWake | sentYield => cases clear
  | sentMoreWake _ _ _ _ _ rest | sentMore _ _ _ rest => rw [(tcp_run_sent rest).2 rfl] at clear; cases clear

private theorem udp_run_unsent {tcpDue before after : Bool} {s s' : iface.InterfaceOf R MB} {dev dev' : D}
    {set set' : Socks} {went : iface.Went}
    (run : UdpTurnRun isIp driver tcp udp now tcpDue s dev set before s' dev' set' after went) (clear : after = false) :
    TxGrantTrace driver now dev [] dev' := by
  cases run with
  | stop notSent step => exact udp_step_unsent step notSent
  | sentYield => cases clear
  | sentMore _ _ rest => rw [(udp_run_sent rest).2 rfl] at clear; cases clear

private theorem tcp_leg_unsent {due udpMay before : Bool} {s s' : iface.InterfaceOf R MB} {dev dev' : D}
    {set set' : Socks} {went : iface.Went}
    (run : (if due then iface.egress.InterfaceOf.tcp_turn isIp driver tcp udp s now dev set udpMay before
      else ok (.Nothing, s, dev, set, before)) = ok (went, s', dev', set', false)) :
    before = false ∧ TxGrantTrace driver now dev [] dev' := by
  cases due with
  | false => cases Library.ok_inj run; exact ⟨rfl, .nil _⟩
  | true =>
    obtain ⟨_, _, _, steps, _, _, bit⟩ := tcp_turn_to_run run
    obtain ⟨rfl, clear⟩ : before = false ∧ _ = false := by simpa using bit.symm
    exact ⟨rfl, tcp_run_unsent steps clear⟩

private theorem udp_leg_unsent {may tcpDue before : Bool} {s s' : iface.InterfaceOf R MB} {dev dev' : D}
    {set set' : Socks} {went : iface.Went}
    (run : (if may then iface.egress.InterfaceOf.udp_turn isIp driver tcp udp s now dev set tcpDue before
      else ok (.Nothing, s, dev, set, before)) = ok (went, s', dev', set', false)) :
    before = false ∧ TxGrantTrace driver now dev [] dev' := by
  cases may with
  | false => cases Library.ok_inj run; exact ⟨rfl, .nil _⟩
  | true =>
    obtain ⟨_, steps, bit⟩ := udp_turn_to_run run
    obtain ⟨rfl, clear⟩ : before = false ∧ _ = false := by simpa using bit.symm
    exact ⟨rfl, udp_run_unsent steps clear⟩

private theorem turn_unsent {due waits before : Bool} {s s' : iface.InterfaceOf R MB} {dev dev' : D}
    {set set' : Socks} {went : iface.Went}
    (run : iface.egress.InterfaceOf.turn isIp driver tcp udp s now dev set (due, waits) before =
      ok (went, s', dev', set', false)) : TxGrantTrace driver now dev [] dev' := by
  cases first : s.stack.turn with
  | First =>
    rw [turn_tcp_first_eq _ _ _ _ _ _ _ _ _ _ _ first] at run
    obtain ⟨⟨a, _, _, _, _⟩, leg, rest⟩ := Library.bind_ok_inv run
    cases a with
    | Sent | Retry | Full => cases Library.ok_inj rest; exact (tcp_leg_unsent leg).2
    | Nothing =>
      obtain ⟨rfl, more⟩ := udp_leg_unsent (tcpDue := false) rest
      exact (tcp_leg_unsent leg).2.append more
  | Second =>
    rw [turn_udp_first_eq _ _ _ _ _ _ _ _ _ _ _ first] at run
    obtain ⟨⟨a, _, _, _, _⟩, leg, rest⟩ := Library.bind_ok_inv run
    cases a with
    | Sent | Retry | Full => cases Library.ok_inj rest; exact (udp_leg_unsent leg).2
    | Nothing =>
      obtain ⟨rfl, more⟩ := tcp_leg_unsent (udpMay := false) rest
      exact (udp_leg_unsent leg).2.append more

theorem StandaloneEgressLoop.no_frame {start mid : State}
    (loop : StandaloneEgressLoop driver now tcp udp isIp start mid false) :
    TxGrantTrace driver now start.dev [] mid.dev := by
  have silent : ∀ {went : iface.Went}, went = .Nothing ∨ went = .Retry → went ≠ .Sent := by
    rintro _ (rfl | rfl) <;> exact nofun
  cases loop with
  | lowerBlocked step _ settled =>
    rw [EgressEnd.settle_dev settled]
    exact lower_unsent step nofun
  | noWork step unsent => exact lower_unsent step (silent unsent)
  | turnUnsent step unsent _ _ turn _ settled =>
    rw [EgressEnd.settle_dev settled]
    exact (lower_unsent step (silent unsent)).append (turn_unsent turn)

#print axioms StandaloneEgressLoop.no_frame

end StackGlue.Poll
