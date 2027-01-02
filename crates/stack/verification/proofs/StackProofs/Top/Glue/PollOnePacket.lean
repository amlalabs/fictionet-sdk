import StackProofs.Top.Glue.PollInterfaceApart
import StackProofs.Top.Glue.PollTurnDispatch

/-! # A turn of one packet

Between two frames of the layers below the transports may give one packet. A turn that gave none kept none inside the host,
and a turn that gave one does not answer that there was no room. -/

open Aeneas Aeneas.Std Result fictionet_stack
open _root_.Ip.Calls (IpMemory)

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

variable {im : IpMemory} {D TM UM TE UE B G C O U P Rows Addr : Type}
variable {driver : device.Device D} {now : fictionet_core.Time} {isIp : Bool}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
  {s s' : ifaceOn! lm im} {dev dev' : D} {set set' : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr} {went : iface.Went}

/-- What a turn of one packet leaves, by whether it gave the packet. -/
def OnePacket (s s' : ifaceOn! lm im) (went : iface.Went) : Bool → Prop
  | true => went ≠ .Full
  | false => s'.local_turns = s.local_turns

private theorem tcp_turn_one {sent : Bool}
    (ran : iface.egress.InterfaceOf.tcp_turn isIp lm.mem im.mem driver tcp udp s now dev set true false =
      ok (went, s', dev', set', sent)) : OnePacket s s' went sent := by
  obtain ⟨_, _, _, run, -, -, rfl⟩ := tcp_turn_to_run ran
  cases run with
  | stop none_ step =>
    obtain ⟨_, _, rfl, same | ⟨sent, -⟩⟩ := tcp_step_beside step
    · exact same
    · exact absurd sent none_
  | sentIdle | sentYield => exact nofun
  | sentMore _ _ _ more => cases more

/-- A turn of UDP that gave a packet says so, and TCP then has none in the same turn. -/
private theorem udp_turn_one {sent : Bool}
    (ran : iface.egress.InterfaceOf.udp_turn isIp lm.mem im.mem driver tcp udp s now dev set true false =
      ok (went, s', dev', set', sent)) : OnePacket s s' went sent ∧ (went = .Nothing → sent = false) := by
  obtain ⟨_, run, rfl⟩ := udp_turn_to_run ran
  cases run with
  | stop none_ step =>
    obtain ⟨_, _, rfl, same | ⟨sent, -⟩⟩ := udp_step_beside step
    · exact ⟨same, fun _ => rfl⟩
    · exact absurd sent none_
  | sentYield => exact ⟨nofun, nofun⟩
  | sentMore _ more => cases more

theorem turn_one {due sent : Bool} {waits : Bool}
    (ran : iface.egress.InterfaceOf.turn isIp true lm.mem im.mem driver tcp udp s now dev set (due, waits) false =
      ok (went, s', dev', set', sent)) : OnePacket s s' went sent := by
  cases order : s.stack.turn with
  | First =>
    rw [turn_tcp_first _ _ _ _ _ _ _ _ _ _ _ _ order, Bool.true_or] at ran
    obtain ⟨⟨first, mid, _, _, gave⟩, leg, rest⟩ := Library.bind_ok_inv ran
    simp only [uncurry_apply_pair] at rest
    have one : OnePacket s mid first gave := by
      split at leg
      · exact tcp_turn_one leg
      · cases Library.ok_inj leg; exact rfl
    cases first with
    | Nothing =>
      dsimp only at rest
      split at rest
      · cases gave with
        | true => simp at *
        | false =>
          have last := (udp_turn_one rest).1
          cases sent with
          | true => exact last
          | false => exact Eq.trans last one
      · cases Library.ok_inj rest; exact one
    | _ => cases Library.ok_inj rest; exact one
  | Second =>
    rw [turn_udp_first _ _ _ _ _ _ _ _ _ _ _ _ order, Bool.true_or] at ran
    obtain ⟨⟨first, mid, _, _, gave⟩, leg, rest⟩ := Library.bind_ok_inv ran
    simp only [uncurry_apply_pair] at rest
    have one : OnePacket s mid first gave ∧ (first = .Nothing → gave = false) := by
      split at leg
      · exact udp_turn_one leg
      · cases Library.ok_inj leg; exact ⟨rfl, fun _ => rfl⟩
    cases first with
    | Nothing =>
      cases one.2 rfl
      dsimp only at rest
      split at rest
      · have last := tcp_turn_one rest
        cases sent with
        | true => exact last
        | false => exact Eq.trans last one.1
      · cases Library.ok_inj rest; exact one.1
    | _ => cases Library.ok_inj rest; exact one.1

end StackGlue.Poll
