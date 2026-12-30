import LinkLayer.Top.PlacesKept
import StackProofs.Top.Glue.DatagramsWaitKept
import StackProofs.Top.Glue.LoopQuiet
import StackProofs.Top.Glue.PathsWait
import StackProofs.Top.Glue.PlacesHeld
import StackProofs.Top.Glue.PollEndWakeIp
import StackProofs.Top.Glue.PollEndWakeTcp
import StackProofs.Top.Glue.PollEndWakeUdp
import StackProofs.Top.Glue.PollNetTraceStepsMade
import StackProofs.Top.Glue.PollPublicPollJoinLinkPlaced
import StackProofs.Top.Glue.PutOffWaits

/-! # The state of a poll where its rounds first stop

The poll received its frames up to `begun`. From there to `mid` it sent what could go, and no lookup took the place of a neighbor
with a link address (`StoppedAt`). When fewer packets stayed inside the host than one poll sends, nothing more could go at `mid`,
and only after it do the lookups put off have their turn (`QuietAt`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

/-- What holds at `mid`, with the models the parts of the poll lead to and what each part showed. -/
structure StoppedAt {p : PublicProfile} (m next : PublicModel p) (seen : List (PublicObservation p)) (begun mid : p.State)
    (mb mm : PublicModel p) (received quiet rest : List (PublicObservation p)) : Prop where
  parts : seen = received ++ (quiet ++ rest)
  /-- Link read no frame once the loop began. -/
  unread : PublicObservation.Unread (quiet ++ rest)
  received : m.Follows received mb
  /-- Until `begun` Link gave a place away only for a neighbor heard of. -/
  placed : LinkPlaced m mb.linkLog
  quiet : mb.Follows quiet mm
  rest : mm.Follows rest next
  reachedBegun : PublicReached p begun mb
  reached : PublicReached p mid mm
  /-- The clock of the stack is that of the poll. -/
  clock : mid.ifaceState.stack.last_now = begun.ifaceState.stack.last_now
  /-- A neighbor with a link address at `begun` has it at `mid`, or the host has no address left to ask from. -/
  places : LinkLayerTop.PlacesKept begun.ifaceState.stack.last_now begun.ifaceState.stack.link mid.ifaceState.stack.link
  /-- IP waits for no IPv6 hop that had a link address at `begun`. -/
  nonePutOff : NonePutOff begun.ifaceState.stack.link mid.ifaceState.stack.ip
  turn : mid.ifaceState.stack.lookups ≠ .Now
  /-- IP has no message to send now, and Link has no notice for it. -/
  owes : StackEffect.owesNow mid.ifaceState.stack = ok false
  lower : LowerRest mid.ifaceState.stack
  /-- IP's message put off waits for a hop with no link address. -/
  message : PutOffHeld m.base.medium mid.ifaceState.stack

/-- What holds there too when the rounds had nothing more to send. -/
structure QuietAt {p : PublicProfile} (m next : PublicModel p) (seen : List (PublicObservation p)) (begun mid after : p.State)
    (mb mm : PublicModel p) (received quiet rest : List (PublicObservation p)) : Prop
    extends StoppedAt m next seen begun mid mb mm received quiet rest where
  clockAfter : after.ifaceState.stack.last_now = begun.ifaceState.stack.last_now
  /-- After `mid` Link learns no link address. -/
  learns : LinkLayerTop.NoneLearned mid.ifaceState.stack.link after.ifaceState.stack.link
  /-- From `mid` to `after` the loop went on to its end, and the sockets were swept. -/
  after_ran : ∃ isIp now out swept set, PublicLoopState p isIp mid ∧ LoopAfter p isIp now mid out ∧
    sockets.upper.SocketSet.end_egress_poll p.tcp p.udp out.sockets out.ifaceState.stack.last_now = ok (swept, set) ∧
      after.ifaceState = out.ifaceState ∧ after.sockets = set
  tcp : TcpAtRest p mid.sockets.tcp mid.ifaceState.stack.last_now
  udp : mid.sockets.udp.udp.send_error = none → ∀ {wake}, udpLayerWake p.udp mid.sockets = ok wake →
    mid.ifaceState.stack.last_now.val < wake.val
  /-- UDP owes no refusal to a socket. -/
  unowed : mid.sockets.udp.udp.send_error = none
  /-- Each datagram put off waits for its source, or for a hop with no link address. -/
  datagrams : WaitsInStep (DatagramsWait p) mid.ifaceState.stack mid.sockets
  /-- Each segment put off waits for a hop with no link address. -/
  paths : WaitsInStep (PathsWait p) mid.ifaceState.stack mid.sockets

end StackGlue.Poll
