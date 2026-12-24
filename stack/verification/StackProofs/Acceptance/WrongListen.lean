import StackProofs.Acceptance.WrongQuestions
import TcpLayer.Top.Calls.AbortedOver

/-! # A stack that refuses to listen for no reason

`refusesListen` is the stack that runs, but it answers every LISTEN "invalid state". A program adds a socket and
listens on it. The socket never had a connection and TCP owes no reset, so the text has no reason for that answer.

With a place left for a reset, a full ring is no reason on any socket (`room_no_reason`). A connection that the record
says was aborted, with no OPEN after it, is none either (`aborted_no_reason`). So with both, a LISTEN on such a socket has no
reason to be answered "invalid state" (`aborted_refused_wrongly`). No run stands here for a socket whose connection was
aborted: that the record of such a run says so is not proved. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll StackGlue.Poll.TcpLoopback

noncomputable section

def refusesListen : ProgramCall → ProgramCall
  | .tcpListen h at_ _ => .tcpListen h at_ (.Err .InvalidState)
  | call => call

theorem room_no_reason {s : Settings} {r : Records} {g : Program} {st : OwedState}
    (owes : owedState (TcpLayerTopJoin.project r.tcpLog) = some st) (room : st.replies.length < s.tcp.resets.val)
    (h : sockets.TcpHandle) : ¬ NoRoomForReset s r g h := by
  rintro ⟨_, _, _, now, _, full⟩
  obtain rfl := Option.some.inj (now.symm.trans owes)
  omega

/-- After an ABORT on record and no OPEN of the connection after it, the socket has no connection, in any reading. -/
theorem aborted_no_reason {o : Offsets} {s : Settings} {r : Records} {g : Program} {h : sockets.TcpHandle}
    {nm : fictionet_interface_streams.tcp.TcpName} (named : g.nm h = some nm)
    {before after : List (Tagged fictionet_interface_datagrams.IcmpMessage)} {x : Tagged fictionet_interface_datagrams.IcmpMessage}
    (split : subLog (tcpNameId nm) (toHostLog (TcpLayerTopJoin.project r.tcpLog)) = before ++ x :: after) {t : Nat}
    (abort : x.ev = .entry (.user t .abort)) (none_ : (entries (after.map Tagged.ev)).any Entry.openCall = false) :
    ¬ HasConnection o s r g h := by
  rintro ⟨_, same, cs, c, log, inside, reads, now, _, live, noAbort, _⟩
  obtain rfl := Option.some.inj (named.symm.trans same)
  rcases TcpTop.over_of_abort reads inside split abort none_ now with aborted | over
  · rw [noAbort] at aborted; cases aborted
  · rw [live] at over; cases over

/-- With a place left for a reset, a socket whose connection was aborted listens: "invalid state" has no reason. -/
theorem aborted_refused_wrongly {o : Offsets} {s : Settings} {r : Records} {g : Program} {h : sockets.TcpHandle}
    {at_ : sockets.ListenEndpoint} {st : OwedState} (owes : owedState (TcpLayerTopJoin.project r.tcpLog) = some st)
    (room : st.replies.length < s.tcp.resets.val)
    {nm : fictionet_interface_streams.tcp.TcpName} (named : g.nm h = some nm)
    {before after : List (Tagged fictionet_interface_datagrams.IcmpMessage)} {x : Tagged fictionet_interface_datagrams.IcmpMessage}
    (split : subLog (tcpNameId nm) (toHostLog (TcpLayerTopJoin.project r.tcpLog)) = before ++ x :: after) {t : Nat}
    (abort : x.ev = .entry (.user t .abort)) (none_ : (entries (after.map Tagged.ev)).any Entry.openCall = false) :
    ¬ ListenRefused o s r g h at_ .InvalidState := by
  intro why
  cases why with
  | busy has => exact aborted_no_reason named split abort none_ has
  | reset full => exact room_no_reason owes room h full

theorem refusesListen_refuted (sources : fictionet_layer_link.Sources) (ports : entropy.PortSource) :
    ¬ MeetsRfc (saying refusesListen) := by
  intro meets
  obtain ⟨_, _, start, h, minted, add, is⟩ := add_run sources ports
  obtain ⟨answer, next, ran⟩ := public_net_calls_return start (.cons add (.nil _)) (.listen h minted ⟨none, 80#u16⟩) trivial
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, callX, callY, _, tells, _, tellsY⟩ :=
    two_calls meets start add (.listen h minted ⟨none, 80#u16⟩ answer next ran)
  rw [is] at callX
  obtain ⟨has, none_, _⟩ := added_knows tells callX
  have tcp := tellsY.1
  rw [show _ = ProgramCall.tcpListen h ⟨none, 80#u16⟩ (.Err .InvalidState) from callY] at tcp
  cases tcp.2.1 with
  | busy has => obtain ⟨_, named, _⟩ := has; cases named.symm.trans none_
  | reset full => obtain ⟨_, _, named, _⟩ := full; cases named.symm.trans none_

end

end StackAccept

#print axioms StackAccept.room_no_reason
#print axioms StackAccept.aborted_refused_wrongly
#print axioms StackAccept.refusesListen_refuted
