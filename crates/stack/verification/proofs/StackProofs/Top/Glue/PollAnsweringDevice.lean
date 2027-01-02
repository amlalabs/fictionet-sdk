import StackProofs.Top.Glue.PollEgressTx
import StackProofs.Top.Glue.PollBetween
import StackProofs.Top.Glue.PollTurnDispatch

/-! # A device that always answers

The steps of the egress loop return for a device whose `transmit` and `send` return
(`DeviceSends`). The device of a caller need not. `answering driver` is the same device wherever
`driver` returns; where a call of it fails, it has no room, and a send leaves it as it was. So a
native run that returned on `driver` is the same run on `answering driver`, and what is proved of
the runs of a device that answers holds of it. Here: the steps, the drain and the turns. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open _root_.Ip.Calls (IpMemory)

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

variable {im : IpMemory}
variable {D TM UM TE UE B G C O U P Rows Addr : Type}

open Classical in
/-- What the call returned, and `other` when it did not return. -/
noncomputable def answered {A : Type} (call : Result A) (other : A) : A :=
  if returned : ∃ a, call = ok a then returned.choose else other

theorem answered_ok {A : Type} {call : Result A} {a : A} (returned : call = ok a) (other : A) : answered call other = a := by
  unfold answered
  rw [dite_eq_left ⟨a, returned⟩]
  exact Library.ok_inj ((Exists.choose_spec (⟨a, returned⟩ : ∃ a, call = ok a)).symm.trans returned)

theorem answered_none {A : Type} {call : Result A} (never : ¬ ∃ a, call = ok a) (other : A) : answered call other = other :=
  dite_eq_right never

noncomputable def answering (driver : device.Device D) : device.Device D where
  capabilities := driver.capabilities
  receive := driver.receive
  release := driver.release
  transmit dev now len := ok (answered (driver.transmit dev now len) (none, fun _ => dev))
  send dev := ok (answered (driver.send dev) dev)

variable {driver : device.Device D} {now : fictionet_core.Time}

private theorem lent_answering {dev : D} {len : Usize} {r} (ran : iface.egress.lent driver dev now len = ok r) :
    iface.egress.lent (answering driver) dev now len = ok r := by
  unfold iface.egress.lent at ran ⊢
  obtain ⟨answer, asked, ran⟩ := Library.bind_ok_inv ran
  have same : (answering driver).transmit dev now len = ok answer := congrArg ok (answered_ok asked _)
  rw [same, Std.bind_ok]
  exact ran

private theorem send_answering {dev next : D} (ran : driver.send dev = ok next) : (answering driver).send dev = ok next :=
  congrArg ok (answered_ok ran _)

/-- A write of the egress: an ask for room and, in the room given, a frame (`given` takes its answer
apart) and its send. -/
local macro "written_the_same" returned:ident given:rcasesPat : tactic => `(tactic| (
  obtain ⟨⟨loan, _⟩, lent, $returned⟩ := Library.bind_ok_inv $returned
  simp only [lent_answering lent, Std.bind_ok, uncurry_apply_pair] at $returned ⊢
  cases loan with
  | none => dsimp only at $returned ⊢; exact $returned
  | some _ =>
    obtain ⟨$given, emitted, $returned⟩ := Library.bind_ok_inv $returned
    simp only [emitted, Std.bind_ok, uncurry_apply_pair] at $returned ⊢
    obtain ⟨_, sent, $returned⟩ := Library.bind_ok_inv $returned
    rw [send_answering sent, Std.bind_ok]
    exact $returned))

theorem lower_step_answering {s : stackOn! lm im} {dev : D} {r}
    (returned : iface.egress.InterfaceOf.lower_step lm.mem im.mem driver s now dev = ok r) :
    iface.egress.InterfaceOf.lower_step lm.mem im.mem (answering driver) s now dev = ok r := by
  unfold iface.egress.InterfaceOf.lower_step at returned ⊢
  obtain ⟨⟨plan, _⟩, prepared, returned⟩ := Library.bind_ok_inv returned
  simp only [prepared, Std.bind_ok, uncurry_apply_pair] at returned ⊢
  cases plan with
  | none => dsimp only at returned ⊢; exact returned
  | some plan =>
    simp only [iface.egress.InterfaceOf.lower_send] at returned ⊢
    obtain ⟨_, length, returned⟩ := Library.bind_ok_inv returned
    rw [length, Std.bind_ok]
    written_the_same returned ⟨_, _⟩

section Transport

variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr} {isIp : Bool}

local notation "Sockets" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr

private theorem send_tcp_eth_answering {s : stackOn! lm im} {set : Sockets} {plan : tx.EthPlan} {dev : D} {r}
    (returned : iface.egress.InterfaceOf.send_tcp_eth lm.mem im.mem driver tcp udp s set plan now dev = ok r) :
    iface.egress.InterfaceOf.send_tcp_eth lm.mem im.mem (answering driver) tcp udp s set plan now dev = ok r := by
  unfold iface.egress.InterfaceOf.send_tcp_eth at returned ⊢
  written_the_same returned ⟨_, _, _⟩

private theorem send_tcp_ip_answering {s : stackOn! lm im} {set : Sockets} {plan : tx.IpPlan} {dev : D} {r}
    (returned : iface.egress.InterfaceOf.send_tcp_ip lm.mem im.mem driver tcp udp s set plan now dev = ok r) :
    iface.egress.InterfaceOf.send_tcp_ip lm.mem im.mem (answering driver) tcp udp s set plan now dev = ok r := by
  unfold iface.egress.InterfaceOf.send_tcp_ip at returned ⊢
  written_the_same returned ⟨_, _, _⟩

private theorem send_udp_eth_answering {s : stackOn! lm im} {set : Sockets} {plan : tx.EthPlan} {dev : D} {r}
    (returned : iface.egress.InterfaceOf.send_udp_eth lm.mem im.mem driver tcp udp s set plan now dev = ok r) :
    iface.egress.InterfaceOf.send_udp_eth lm.mem im.mem (answering driver) tcp udp s set plan now dev = ok r := by
  unfold iface.egress.InterfaceOf.send_udp_eth at returned ⊢
  written_the_same returned ⟨_, _, _⟩

private theorem send_udp_ip_answering {s : stackOn! lm im} {set : Sockets} {plan : tx.IpPlan} {dev : D} {r}
    (returned : iface.egress.InterfaceOf.send_udp_ip lm.mem im.mem driver tcp udp s set plan now dev = ok r) :
    iface.egress.InterfaceOf.send_udp_ip lm.mem im.mem (answering driver) tcp udp s set plan now dev = ok r := by
  unfold iface.egress.InterfaceOf.send_udp_ip at returned ⊢
  written_the_same returned ⟨_, _, _⟩

theorem tcp_step_answering {state : ifaceOn! lm im} {dev : D} {set : Sockets} {r}
    (returned : iface.egress.InterfaceOf.tcp_step isIp lm.mem im.mem driver tcp udp state now dev set = ok r) :
    iface.egress.InterfaceOf.tcp_step isIp lm.mem im.mem (answering driver) tcp udp state now dev set = ok r := by
  unfold iface.egress.InterfaceOf.tcp_step at returned ⊢
  cases isIp <;> simp only [Bool.false_eq_true, ↓reduceIte] at returned ⊢ <;>
    (obtain ⟨⟨plan, _, _⟩, prepared, returned⟩ := Library.bind_ok_inv returned
     simp only [prepared, Std.bind_ok, uncurry_apply_pair] at returned ⊢
     cases plan with
     | None | Retry | Local _ => dsimp only at returned ⊢; exact returned
     | Emit plan =>
       obtain ⟨_, sent, returned⟩ := Library.bind_ok_inv returned
       dsimp only
       first
         | rw [send_tcp_eth_answering sent, Std.bind_ok]
         | rw [send_tcp_ip_answering sent, Std.bind_ok]
       exact returned)

theorem udp_step_answering {state : ifaceOn! lm im} {dev : D} {set : Sockets} {r}
    (returned : iface.egress.InterfaceOf.udp_step isIp lm.mem im.mem driver tcp udp state now dev set = ok r) :
    iface.egress.InterfaceOf.udp_step isIp lm.mem im.mem (answering driver) tcp udp state now dev set = ok r := by
  unfold iface.egress.InterfaceOf.udp_step at returned ⊢
  cases isIp <;> simp only [Bool.false_eq_true, ↓reduceIte] at returned ⊢ <;>
    (obtain ⟨⟨plan, _, _⟩, prepared, returned⟩ := Library.bind_ok_inv returned
     simp only [prepared, Std.bind_ok, uncurry_apply_pair] at returned ⊢
     cases plan with
     | None | Retry | Local _ => dsimp only at returned ⊢; exact returned
     | Emit plan =>
       obtain ⟨_, sent, returned⟩ := Library.bind_ok_inv returned
       dsimp only
       first
         | rw [send_udp_eth_answering sent, Std.bind_ok]
         | rw [send_udp_ip_answering sent, Std.bind_ok]
       exact returned)

theorem tcp_turn_run_answering {state state' : ifaceOn! lm im} {dev dev' : D} {set set' : Sockets}
    {udpMay before after : Bool} {went : iface.Went}
    (run : TcpTurnRun isIp driver tcp udp now udpMay state dev set before state' dev' set' after went) :
    TcpTurnRun isIp (answering driver) tcp udp now udpMay state dev set before state' dev' set' after went := by
  induction run with
  | stop notSent step => exact .stop notSent (tcp_step_answering step)
  | sentIdle step idle future => exact .sentIdle (tcp_step_answering step) idle future
  | sentYield step idle due yield => exact .sentYield (tcp_step_answering step) idle due yield
  | sentMore step idle due noYield _ ih => exact .sentMore (tcp_step_answering step) idle due noYield ih

theorem udp_turn_run_answering {state state' : ifaceOn! lm im} {dev dev' : D} {set set' : Sockets}
    {tcpDue before after : Bool} {went : iface.Went}
    (run : UdpTurnRun isIp driver tcp udp now tcpDue state dev set before state' dev' set' after went) :
    UdpTurnRun isIp (answering driver) tcp udp now tcpDue state dev set before state' dev' set' after went := by
  induction run with
  | stop notSent step => exact .stop notSent (udp_step_answering step)
  | sentYield step yield => exact .sentYield (udp_step_answering step) yield
  | sentMore step noYield _ ih => exact .sentMore (udp_step_answering step) noYield ih

private theorem tcp_leg_answering {state : ifaceOn! lm im} {dev : D} {set : Sockets} {eligible udpMay before : Bool}
    {r} (returned : (if eligible then iface.egress.InterfaceOf.tcp_turn isIp lm.mem im.mem driver tcp udp state now dev set udpMay before
      else ok (.Nothing, state, dev, set, before)) = ok r) :
    (if eligible then iface.egress.InterfaceOf.tcp_turn isIp lm.mem im.mem (answering driver) tcp udp state now dev set udpMay before
      else ok (.Nothing, state, dev, set, before)) = ok r := by
  cases eligible with
  | false => rw [ite_eq_right Bool.false_ne_true] at returned ⊢; exact returned
  | true =>
    rw [ite_eq_left rfl] at returned ⊢
    obtain ⟨_, _, _, _, _⟩ := r
    obtain ⟨_, _, _, run, done, rfl, rfl⟩ := tcp_turn_to_run returned
    exact tcp_turn_of_run (tcp_turn_run_answering run) done

private theorem udp_leg_answering {state : ifaceOn! lm im} {dev : D} {set : Sockets} {eligible tcpDue before : Bool}
    {r} (returned : (if eligible then iface.egress.InterfaceOf.udp_turn isIp lm.mem im.mem driver tcp udp state now dev set tcpDue before
      else ok (.Nothing, state, dev, set, before)) = ok r) :
    (if eligible then iface.egress.InterfaceOf.udp_turn isIp lm.mem im.mem (answering driver) tcp udp state now dev set tcpDue before
      else ok (.Nothing, state, dev, set, before)) = ok r := by
  cases eligible with
  | false => rw [ite_eq_right Bool.false_ne_true] at returned ⊢; exact returned
  | true =>
    rw [ite_eq_left rfl] at returned ⊢
    obtain ⟨_, _, _, _, _⟩ := r
    obtain ⟨_, run, rfl⟩ := udp_turn_to_run returned
    exact udp_turn_of_run (udp_turn_run_answering run)

/-- One native transport turn, with any number of steps of both transports. -/
theorem turn_answering {state : ifaceOn! lm im} {dev : D} {set : Sockets} {one tcpDue udpMay before : Bool} {r}
    (returned : iface.egress.InterfaceOf.turn isIp one lm.mem im.mem driver tcp udp state now dev set (tcpDue, udpMay) before = ok r) :
    iface.egress.InterfaceOf.turn isIp one lm.mem im.mem (answering driver) tcp udp state now dev set (tcpDue, udpMay) before = ok r := by
  cases turn : state.stack.turn with
  | First =>
    rw [turn_tcp_first _ _ _ _ _ _ _ _ _ _ _ _ turn] at returned ⊢
    obtain ⟨⟨first, _, _, _, _⟩, ran, rest⟩ := Library.bind_ok_inv returned
    rw [tcp_leg_answering ran, Std.bind_ok]
    simp only [uncurry_apply_pair] at rest ⊢
    cases first with
    | Sent | Retry | Full => exact rest
    | Nothing => exact udp_leg_answering rest
  | Second =>
    rw [turn_udp_first _ _ _ _ _ _ _ _ _ _ _ _ turn] at returned ⊢
    obtain ⟨⟨first, _, _, _, _⟩, ran, rest⟩ := Library.bind_ok_inv returned
    rw [udp_leg_answering ran, Std.bind_ok]
    simp only [uncurry_apply_pair] at rest ⊢
    cases first with
    | Sent | Retry | Full => exact rest
    | Nothing => exact tcp_leg_answering rest

/-- One step of the drain, with the transports' turn before the frame of the layers below. -/
private theorem drain_step_answering {s out : EgressState lm im D TM UM TE UE B G C O U P Rows Addr} {went : iface.Went}
    (returned : drainStep isIp driver now tcp udp s = ok (went, out)) :
    drainStep isIp (answering driver) now tcp udp s = ok (went, out) := by
  obtain ⟨⟨gave, mid⟩, first, returned⟩ := Library.bind_ok_inv returned
  have first : transportsFirst isIp (answering driver) now tcp udp s = ok (gave, mid) := by
    unfold transportsFirst at first ⊢
    split at first
    · refine (ite_eq_left ‹_›).trans (between_ran.mpr ?_)
      cases between_ran.mp first with
      | still asks none_ => exact .still asks none_
      | turn asks some_ left clocked turned => exact .turn asks some_ left clocked (turn_answering turned)
    · exact (ite_eq_right ‹_›).trans first
  simp only [drainStep, first, Std.bind_ok, uncurry_apply_pair]
  cases gave with
  | Nothing =>
    obtain ⟨⟨_, _, _⟩, step, same⟩ := Library.bind_ok_inv returned
    simp only [lowerFrame, lower_step_answering step, Std.bind_ok]
    exact same
  | _ => exact returned

theorem lower_drain_answering {s out : EgressState lm im D TM UM TE UE B G C O U P Rows Addr} {before changed : Bool}
    {went : iface.Went} (run : LowerDrain isIp driver now tcp udp s before went out changed) :
    LowerDrain isIp (answering driver) now tcp udp s before went out changed := by
  induction run with
  | idle step eased => exact .idle (drain_step_answering step) eased
  | stop step none_ some_ => exact .stop (drain_step_answering step) none_ some_
  | dropped step pressed _ ih => exact .dropped (drain_step_answering step) pressed ih
  | sent step _ ih => exact .sent (drain_step_answering step) ih

end Transport

#print axioms lower_drain_answering
#print axioms turn_answering

end StackGlue.Poll
