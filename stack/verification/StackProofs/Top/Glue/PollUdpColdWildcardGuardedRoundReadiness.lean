import StackProofs.Effect.Iface.Quiet
import StackProofs.Top.Glue.PollUdpColdWildcardManyEgressResolvingGuardedRoundReceipt
import StackProofs.Top.Glue.PollLinkDeviceFramesEgress

/-! # One native egress round with two conditions, while cold wildcards wait

`live` holds at every state a round returns. `turnReady` is what a transport
turn needs besides: it holds where the round starts and where the scheduler goes
on. `ColdWildcardGuardedRoundReadiness` has one case for each way the native
round ends, with one Link history and one list of device writes running through
its native calls in order. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open UdpLayerSim

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}
variable {D TM UM TE UE B G C O U P Rows Addr : Type}

local notation "State" => EgressState R MB D TM UM TE UE B G C O U P Rows Addr
local notation "Sockets" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr

/-- `EgressLinkDeviceReached` with its Link events and device writes named. -/
structure EgressLinkDeviceLeg (driver : device.Device D) (now : time.Instant)
    (live : State → List PollLinkEv → Prop) (start out : State)
    (links added : List PollLinkEv) (frames : List (DeviceTransmitFrame D)) : Prop where
  atOut : live out (links ++ added)
  device : LinkDeviceTransmitTrace driver now start.dev out.dev added frames

/-- One native egress round, from `start` with the Link history `links` and the
resolving history `history`, to its result with `final`. `reports` is what the
pull at its end handed up. `added` and `frames` are the Link events and device
writes of the whole round. -/
inductive ColdWildcardGuardedRoundReadiness
    (driver : device.Device D) (now : time.Instant)
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (isIp udpEmpty tcpIdle : Bool) (c₀ : Cfg) (facts₀ : Udp.Host.Facts) (n : Usize)
    (live : State → List PollLinkEv → Prop) (turnReady : Stack R MB → List PollLinkEv → Prop)
    (start : State) (before : Bool) (history : ColdWildcardResolvingHistory) (links : List PollLinkEv) :
    EgressAdvance State → ColdWildcardResolvingHistory → List Ab →
      List PollLinkEv → List (DeviceTransmitFrame D) → Prop where
  /-- Neither transport asked for a turn. The loop resumes when IP has a message to send now. -/
  | idle (asked : EgressRoundAsked tcp udp udpEmpty tcpIdle start false false)
      (clocked : live start.clocked links) (at_ : history.At udp c₀ facts₀ n start.clocked.sockets) :
      ColdWildcardGuardedRoundReadiness driver now tcp udp isIp udpEmpty tcpIdle c₀ facts₀ n live turnReady
        start before history links (.stop start.clocked (before || StackEffect.owesNow start.ifaceState.stack)
          (.quiet (StackEffect.owesNow start.ifaceState.stack))) history [] [] []
  /-- The turn sent: the loop goes on, ready for the next turn. -/
  | sent {out : State} {marked : Bool} {middle : ColdWildcardResolvingHistory}
      {added : List PollLinkEv} {frames : List (DeviceTransmitFrame D)}
      (turn : ColdWildcardResolvingGuardedTurn driver now tcp udp isIp udpEmpty tcpIdle c₀ facts₀ n (fun _ => True)
        start before history .Sent out marked middle)
      (turned : EgressLinkDeviceLeg driver now (fun s h => live s h ∧ turnReady s.ifaceState.stack h)
        start.clocked out links added frames) :
      ColdWildcardGuardedRoundReadiness driver now tcp udp isIp udpEmpty tcpIdle c₀ facts₀ n live turnReady
        start before history links (.next out true) middle [] added frames
  /-- The turn found nothing to send. The loop resumes when IP has a message to send now, or when UDP was
  asked for a datagram and still wants a poll now. -/
  | ended {out : State} {due waits marked resume : Bool} {middle : ColdWildcardResolvingHistory}
      {added : List PollLinkEv} {frames : List (DeviceTransmitFrame D)}
      (turn : ColdWildcardResolvingGuardedTurn driver now tcp udp isIp udpEmpty tcpIdle c₀ facts₀ n (fun _ => True)
        start before history .Nothing out marked middle)
      (asked : EgressRoundAsked tcp udp udpEmpty tcpIdle start due waits)
      (goes : StackEffect.goesOn udp out.ifaceState.stack out.sockets.udp.udp waits = ok resume)
      (turned : EgressLinkDeviceLeg driver now live start.clocked out links added frames) :
      ColdWildcardGuardedRoundReadiness driver now tcp udp isIp udpEmpty tcpIdle c₀ facts₀ n live turnReady
        start before history links (.stop out (marked || resume) (.quiet resume)) middle [] added frames
  /-- The device had no room, and the loop ends. -/
  | full {out : State} {marked : Bool} {middle : ColdWildcardResolvingHistory}
      {added : List PollLinkEv} {frames : List (DeviceTransmitFrame D)}
      (turn : ColdWildcardResolvingGuardedTurn driver now tcp udp isIp udpEmpty tcpIdle c₀ facts₀ n (fun _ => True)
        start before history .Full out marked middle)
      (turned : EgressLinkDeviceLeg driver now live start.clocked out links added frames) :
      ColdWildcardGuardedRoundReadiness driver now tcp udp isIp udpEmpty tcpIdle c₀ facts₀ n live turnReady
        start before history links (.stop out marked .full) middle [] added frames
  /-- The turn answered `Retry` and the lower step had no frame. -/
  | lowerEnded {went : iface.Went} {out : State} {marked : Bool} {middle : ColdWildcardResolvingHistory}
      {stack : Stack R MB} {dev : D}
      {added lowerAdded : List PollLinkEv} {frames lowerFrames : List (DeviceTransmitFrame D)}
      (turn : ColdWildcardResolvingGuardedTurn driver now tcp udp isIp udpEmpty tcpIdle c₀ facts₀ n (fun _ => True)
        start before history .Retry out marked middle)
      (turned : EgressLinkDeviceLeg driver now live start.clocked out links added frames)
      (notSent : went ≠ .Sent) (room : went ≠ .Full)
      (lower : iface.egress.InterfaceOf.lower_step driver out.ifaceState.stack now out.dev = ok (went, stack, dev))
      (lowered : EgressLinkDeviceLeg driver now live out
        { out with ifaceState := { out.ifaceState with stack }, dev } (links ++ added) lowerAdded lowerFrames) :
      ColdWildcardGuardedRoundReadiness driver now tcp udp isIp udpEmpty tcpIdle c₀ facts₀ n live turnReady
        start before history links (.stop { out with ifaceState := { out.ifaceState with stack }, dev } true (.quiet true))
        middle [] (added ++ lowerAdded) (frames ++ lowerFrames)
  /-- The turn answered `Retry` and the device had no room for a lower frame. The pull is made or left out
  there, with the same Link history and device, and the loop ends. -/
  | lowerFull {out : State} {marked : Bool} {middle final : ColdWildcardResolvingHistory}
      {stack : Stack R MB} {dev : D} {set : Sockets} {reports : List Ab}
      {added lowerAdded : List PollLinkEv} {frames lowerFrames : List (DeviceTransmitFrame D)}
      (turn : ColdWildcardResolvingGuardedTurn driver now tcp udp isIp udpEmpty tcpIdle c₀ facts₀ n (fun _ => True)
        start before history .Retry out marked middle)
      (turned : EgressLinkDeviceLeg driver now live start.clocked out links added frames)
      (lower : iface.egress.InterfaceOf.lower_step driver out.ifaceState.stack now out.dev = ok (.Full, stack, dev))
      (lowered : EgressLinkDeviceLeg driver now live out
        { out with ifaceState := { out.ifaceState with stack }, dev } (links ++ added) lowerAdded lowerFrames)
      (pull : ColdWildcardResolvingGuardedPull udp c₀ facts₀ n (fun s => live s (links ++ (added ++ lowerAdded)))
        { out with ifaceState := { out.ifaceState with stack }, dev } middle set final reports) :
      ColdWildcardGuardedRoundReadiness driver now tcp udp isIp udpEmpty tcpIdle c₀ facts₀ n live turnReady
        start before history links (.stop { ifaceState := { out.ifaceState with stack }, dev, sockets := set } true .full)
        final reports (added ++ lowerAdded) (frames ++ lowerFrames)
  /-- The turn answered `Retry`, a lower frame went out, and the device had no
  room for a later one. The pull is made or left out there, with the same Link history and device, and the
  loop ends. -/
  | drainFull {out : State} {marked drainMarked : Bool} {middle final : ColdWildcardResolvingHistory}
      {stack stack' : Stack R MB} {dev dev' : D} {set : Sockets} {reports : List Ab}
      {added lowerAdded drainAdded : List PollLinkEv}
      {frames lowerFrames drainFrames : List (DeviceTransmitFrame D)}
      (turn : ColdWildcardResolvingGuardedTurn driver now tcp udp isIp udpEmpty tcpIdle c₀ facts₀ n (fun _ => True)
        start before history .Retry out marked middle)
      (turned : EgressLinkDeviceLeg driver now live start.clocked out links added frames)
      (lower : iface.egress.InterfaceOf.lower_step driver out.ifaceState.stack now out.dev = ok (.Sent, stack, dev))
      (lowered : EgressLinkDeviceLeg driver now live out
        { out with ifaceState := { out.ifaceState with stack }, dev } (links ++ added) lowerAdded lowerFrames)
      (drain : LowerDrain driver now stack dev true stack' dev' false drainMarked)
      (drained : EgressLinkDeviceLeg driver now live { out with ifaceState := { out.ifaceState with stack }, dev }
        { out with ifaceState := { out.ifaceState with stack := stack' }, dev := dev' }
        (links ++ (added ++ lowerAdded)) drainAdded drainFrames)
      (pull : ColdWildcardResolvingGuardedPull udp c₀ facts₀ n
        (fun s => live s (links ++ (added ++ lowerAdded ++ drainAdded)))
        { out with ifaceState := { out.ifaceState with stack := stack' }, dev := dev' } middle set final reports) :
      ColdWildcardGuardedRoundReadiness driver now tcp udp isIp udpEmpty tcpIdle c₀ facts₀ n live turnReady
        start before history links
        (.stop { ifaceState := { out.ifaceState with stack := stack' }, dev := dev', sockets := set } drainMarked .full)
        final reports (added ++ lowerAdded ++ drainAdded) (frames ++ lowerFrames ++ drainFrames)
  /-- The turn answered `Retry` and the lower frames went out. The drain gives
  `turnReady` at the state it returned. The pull is made or left out there, and
  the loop goes on with the same Link history and device. -/
  | drained {out : State} {marked drainMarked : Bool} {middle final : ColdWildcardResolvingHistory}
      {stack stack' : Stack R MB} {dev dev' : D} {set : Sockets} {reports : List Ab}
      {added lowerAdded drainAdded : List PollLinkEv}
      {frames lowerFrames drainFrames : List (DeviceTransmitFrame D)}
      (turn : ColdWildcardResolvingGuardedTurn driver now tcp udp isIp udpEmpty tcpIdle c₀ facts₀ n (fun _ => True)
        start before history .Retry out marked middle)
      (turned : EgressLinkDeviceLeg driver now live start.clocked out links added frames)
      (lower : iface.egress.InterfaceOf.lower_step driver out.ifaceState.stack now out.dev = ok (.Sent, stack, dev))
      (lowered : EgressLinkDeviceLeg driver now live out
        { out with ifaceState := { out.ifaceState with stack }, dev } (links ++ added) lowerAdded lowerFrames)
      (drain : LowerDrain driver now stack dev true stack' dev' true drainMarked)
      (drained : EgressLinkDeviceLeg driver now (fun s h => live s h ∧ turnReady s.ifaceState.stack h)
        { out with ifaceState := { out.ifaceState with stack }, dev }
        { out with ifaceState := { out.ifaceState with stack := stack' }, dev := dev' }
        (links ++ (added ++ lowerAdded)) drainAdded drainFrames)
      (pull : ColdWildcardResolvingGuardedPull udp c₀ facts₀ n
        (fun s => live s (links ++ (added ++ lowerAdded ++ drainAdded)) ∧
          turnReady s.ifaceState.stack (links ++ (added ++ lowerAdded ++ drainAdded)))
        { out with ifaceState := { out.ifaceState with stack := stack' }, dev := dev' } middle set final reports) :
      ColdWildcardGuardedRoundReadiness driver now tcp udp isIp udpEmpty tcpIdle c₀ facts₀ n live turnReady
        start before history links
        (.next { ifaceState := { out.ifaceState with stack := stack' }, dev := dev', sockets := set } drainMarked)
        final reports (added ++ lowerAdded ++ drainAdded) (frames ++ lowerFrames ++ drainFrames)

variable {driver : device.Device D} {now : time.Instant}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
variable {isIp udpEmpty tcpIdle : Bool} {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
variable {live : EgressState R MB D TM UM TE UE B G C O U P Rows Addr → List PollLinkEv → Prop}
variable {turnReady : Stack R MB → List PollLinkEv → Prop}

theorem EgressLinkDeviceReached.leg {start out : State} {links : List PollLinkEv}
    (reached : EgressLinkDeviceReached driver now live start out links) :
    ∃ added frames, EgressLinkDeviceLeg driver now live start out links added frames := by
  obtain ⟨added, frames, atOut, device⟩ := reached
  exact ⟨added, frames, atOut, device⟩

/-- Two stretches of native calls, one after the other. -/
theorem EgressLinkDeviceLeg.append {first next : State → List PollLinkEv → Prop} {start middle out : State}
    {links added more : List PollLinkEv} {frames moreFrames : List (DeviceTransmitFrame D)}
    (before : EgressLinkDeviceLeg driver now first start middle links added frames)
    (after : EgressLinkDeviceLeg driver now next middle out (links ++ added) more moreFrames) :
    EgressLinkDeviceLeg driver now next start out links (added ++ more) (frames ++ moreFrames) :=
  ⟨by simpa only [List.append_assoc] using after.atOut, before.device.append after.device⟩

/-- What holds at the state a round returned: `live` always, `turnReady` when
the loop goes on, and one run of device writes from the round's start. -/
theorem ColdWildcardGuardedRoundReadiness.reached {start : State} {before : Bool}
    {history final : ColdWildcardResolvingHistory} {links added : List PollLinkEv}
    {frames : List (DeviceTransmitFrame D)} {result : EgressAdvance State} {reports : List Ab}
    (round : ColdWildcardGuardedRoundReadiness driver now tcp udp isIp udpEmpty tcpIdle c₀ facts₀ n live turnReady
      start before history links result final reports added frames) :
    EgressLinkDeviceLeg driver now
      (fun s h => live s h ∧ (∀ mid changed, result = .next mid changed → turnReady s.ifaceState.stack h))
      start result.state links added frames ∧
    final.At udp c₀ facts₀ n result.state.sockets ∧ history.Extends final := by
  have stops : ∀ {out : State} {marked : Bool} {ended : EgressEnd} {P : Prop} (mid : State) (changed : Bool),
      EgressAdvance.stop out marked ended = .next mid changed → P := by
    intro _ _ _ _ _ _ h; cases h
  cases round with
  | idle _ clocked at_ =>
    exact ⟨⟨⟨(List.append_nil links).symm ▸ clocked, stops⟩, ⟨.nil _, rfl⟩⟩, at_, history.extends_self⟩
  | sent turn turned => exact ⟨⟨⟨turned.atOut.1, fun _ _ _ => turned.atOut.2⟩, turned.device⟩, turn.path.reached.2⟩
  | ended turn _ _ turned | full turn turned => exact ⟨⟨⟨turned.atOut, stops⟩, turned.device⟩, turn.path.reached.2⟩
  | lowerEnded turn turned _ _ _ lowered =>
    have whole := turned.append lowered
    exact ⟨⟨⟨whole.atOut, stops⟩, whole.device⟩, turn.path.reached.2⟩
  | lowerFull turn turned _ lowered pull =>
    obtain ⟨atLive, at_, extend⟩ := pull.reached
    exact ⟨⟨⟨atLive, stops⟩, (turned.append lowered).device⟩, at_, turn.path.reached.2.2.trans extend⟩
  | drainFull turn turned _ lowered _ drained pull =>
    obtain ⟨atLive, at_, extend⟩ := pull.reached
    exact ⟨⟨⟨atLive, stops⟩, ((turned.append lowered).append drained).device⟩, at_,
      turn.path.reached.2.2.trans extend⟩
  | drained turn turned _ lowered _ drained pull =>
    obtain ⟨⟨atLive, atTurn⟩, at_, extend⟩ := pull.reached
    have whole := (turned.append lowered).append drained
    exact ⟨⟨⟨atLive, fun _ _ _ => atTurn⟩, whole.device⟩, at_, turn.path.reached.2.2.trans extend⟩

/-- The same round without the two conditions: its native calls, histories and
reports. -/
theorem ColdWildcardGuardedRoundReadiness.native {start : State} {before : Bool}
    {history final : ColdWildcardResolvingHistory} {links added : List PollLinkEv}
    {frames : List (DeviceTransmitFrame D)} {result : EgressAdvance State} {reports : List Ab}
    (round : ColdWildcardGuardedRoundReadiness driver now tcp udp isIp udpEmpty tcpIdle c₀ facts₀ n live turnReady
      start before history links result final reports added frames) :
    ColdWildcardResolvingGuardedRound driver now tcp udp isIp udpEmpty tcpIdle c₀ facts₀ n (fun _ => True)
      start before history result final reports := by
  have steps : ∀ {base : iface.InterfaceOf R MB} {set : Sockets} {s s' : Stack R MB} {dev dev' : D}
      {changed continues marked : Bool}, LowerDrain driver now s dev changed s' dev' continues marked →
      GuardedLowerDrain driver now (fun _ => True) base set s dev changed s' dev' continues marked := by
    intro base set s s' dev dev' changed continues marked run
    induction run with
    | idle step => exact .idle step trivial
    | retry step => exact .retry step trivial
    | blocked step => exact .blocked step trivial
    | sent step _ ih => exact .sent step trivial ih
  cases round with
  | idle asked _ at_ => exact .idle asked trivial at_
  | sent turn => exact .sent turn
  | ended turn asked goes => exact .ended turn asked goes
  | full turn => exact .full turn
  | lowerEnded turn _ notSent room lower => exact .lowerEnded turn notSent room lower trivial
  | lowerFull turn _ lower _ pull => exact .lowerFull turn lower trivial (pull.with_ready trivial fun _ _ => trivial)
  | drainFull turn _ lower _ drain _ pull => exact .drainFull turn lower trivial (steps drain) trivial (pull.with_ready trivial fun _ _ => trivial)
  | drained turn _ lower _ drain _ pull => exact .drained turn lower trivial (steps drain) (pull.with_ready trivial fun _ _ => trivial)

#print axioms EgressLinkDeviceReached.leg
#print axioms EgressLinkDeviceLeg.append
#print axioms ColdWildcardGuardedRoundReadiness.reached
#print axioms ColdWildcardGuardedRoundReadiness.native

end StackGlue.Poll
