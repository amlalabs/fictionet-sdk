import StackProofs.Top.Glue.PollNetTraceWriteProducer
import StackProofs.Top.Glue.PollNetTraceIpParts

/-! # The steps of a poll beside the raw calls of the device

One walk over the listed steps: each step with the raw entries it left on the device, in order,
from the very device the step before it left. A step that writes shows which of its calls of IP
wrote the frame; every other step has no such call. The one entry that no listed step made is a
read of the device that gave no frame. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open _root_.Ip.Calls (IpMemory)
open StackHeadlineJoin (tcpTakes udpTakes)

set_option autoImplicit false

namespace StackGlue.Poll

variable (p : PublicProfile)

local notation "Entries" => List (PublicDeviceEntry p.D)
local notation "DeviceCalls" => List (PublicDeviceCall p.D)

/-- A step of a transport on the interface `state`, with the sockets `set`: its run, the raw calls it
made, and the one call with its packet, beside the frame if there is one. -/
inductive TransportProduced (now : fictionet_core.Time) (calls : List (IpCallAt p.ip)) (dev : p.D) :
    IpStepKind p.TransportTurn → iface.Went → Entries → DeviceCalls → p.D → Prop
  | tcp {isIp : Bool} {state state' : p.Iface} {set set' : p.Sockets} {went : iface.Went} {entries : Entries}
      {device : DeviceCalls} {dev' : p.D} {host : fictionet_layer_tcp.Tcp p.TM p.B p.G p.C p.O}
      (medium : went = .Sent → isIp = isIpMediumBool state.stack.link.medium)
      (ran : iface.egress.InterfaceOf.tcp_step isIp p.link.mem p.ip.mem p.driver p.tcp p.udp state now dev set =
        ok (went, state', dev', set'))
      (order : PublicStepOrder p.driver now isIp dev went entries device dev')
      (made : TurnProduced isIp state.stack state'.stack now calls
        (fun unit => (tcpTakes p.tcp.fictionet_layer_tcpmemoryMemoryInst).LayerInst.prepare set.tcp.host
          state.stack.last_now = ok (some unit, host))
        ((tcpTakes p.tcp.fictionet_layer_tcpmemoryMemoryInst).LayerInst.emit host state.stack.last_now) set'.tcp.host
        went device) :
      TransportProduced now calls dev (.tcp ⟨state, set, state', set'⟩) went entries device dev'
  | udp {isIp : Bool} {state state' : p.Iface} {set set' : p.Sockets} {went : iface.Went} {entries : Entries}
      {device : DeviceCalls} {dev' : p.D} {host : fictionet_layer_udp.Udp p.UM p.U p.P p.Rows p.Addr}
      (medium : went = .Sent → isIp = isIpMediumBool state.stack.link.medium)
      (ran : iface.egress.InterfaceOf.udp_step isIp p.link.mem p.ip.mem p.driver p.tcp p.udp state now dev set =
        ok (went, state', dev', set'))
      (order : PublicStepOrder p.driver now isIp dev went entries device dev')
      (made : TurnProduced isIp state.stack state'.stack now calls
        (fun unit => (udpTakes p.udp.fictionet_layer_udpmemoryMemoryInst).LayerInst.prepare set.udp.udp
          state.stack.last_now = ok (some unit, host))
        ((udpTakes p.udp.fictionet_layer_udpmemoryMemoryInst).LayerInst.emit host state.stack.last_now) set'.udp.udp
        went device) :
      TransportProduced now calls dev (.udp ⟨state, set, state', set'⟩) went entries device dev'

/-- What one step left on the device, from the device before it to the one after. -/
inductive StepProduced (now : fictionet_core.Time) : IpStepMade p.ip p.TransportTurn → p.D → Entries → DeviceCalls → p.D → Prop
  /-- A configure, an acquisition, a pull, a setter, the settling of what the host owes itself, the turn of the lookups and
  the setting of the clocks do not touch the device. -/
  | still {kind : IpStepKind p.TransportTurn} {calls : List (IpCallAt p.ip)} (dev : p.D)
      (kind_ : kind = .own ∨ kind = .routes ∨ (∃ on, kind = .acquiring on) ∨ kind = .pull ∨ (∃ turn, kind = .settle turn) ∨
        (∃ turn, kind = .lookups turn) ∨ kind = .clocks)
      (none_ : ipCallsWriting calls = []) : StepProduced now ⟨kind, calls⟩ dev [] [] dev
  | frame {frame : Slice U8} {turn : p.TransportTurn} {calls : List (IpCallAt p.ip)} {dev lent next : p.D} {limit : Usize}
      (receive : p.driver.receive dev now = ok (some frame, lent)) (release : p.driver.release lent = ok next)
      (none_ : ipCallsWriting calls = []) :
      StepProduced now ⟨.frame frame turn, calls⟩ dev [.received now dev (some frame) lent, .released lent next]
        [.received now limit frame] next
  | lower {calls : List (IpCallAt p.ip)} {turn : p.TransportTurn} {dev dev' : p.D} {went : iface.Went}
      {entries : Entries} {device : DeviceCalls}
      (ran : iface.egress.InterfaceOf.lower_step p.link.mem p.ip.mem p.driver turn.iface.stack now dev = ok (went, turn.nextIface.stack, dev'))
      (order : PublicStepOrder p.driver now false dev went entries device dev')
      (made : LowerProduced turn.iface.stack turn.nextIface.stack now calls went device) :
      StepProduced now ⟨.lower turn, calls⟩ dev entries device dev'
  | transport {kind : IpStepKind p.TransportTurn} {calls : List (IpCallAt p.ip)} {dev dev' : p.D} {went : iface.Went}
      {entries : Entries} {device : DeviceCalls}
      (made : TransportProduced p now calls dev kind went entries device dev') :
      StepProduced now ⟨kind, calls⟩ dev entries device dev'

/-- The walk. -/
inductive StepsProduced (now : fictionet_core.Time) : List (IpStepMade p.ip p.TransportTurn) → p.D → Entries → DeviceCalls → p.D → Prop
  | done (dev : p.D) : StepsProduced now [] dev [] [] dev
  /-- The device had no frame. -/
  | nothing {steps : List (IpStepMade p.ip p.TransportTurn)} {dev next out : p.D} {entries : Entries} {device : DeviceCalls}
      (receive : p.driver.receive dev now = ok (none, next)) (rest : StepsProduced now steps next entries device out) :
      StepsProduced now steps dev (.received now dev none next :: entries) (.nothing now :: device) out
  | step {step : IpStepMade p.ip p.TransportTurn} {steps : List (IpStepMade p.ip p.TransportTurn)} {dev mid out : p.D}
      {entries more : Entries} {device calls : DeviceCalls} (one : StepProduced p now step dev entries device mid)
      (rest : StepsProduced now steps mid more calls out) :
      StepsProduced now (step :: steps) dev (entries ++ more) (device ++ calls) out

/-! ## Read by position -/

/-- The calls that wrote a frame, each under the kind of the step that made it. -/
def stepsWriting {im : IpMemory} {T : Type} (steps : List (IpStepMade im T)) : List (IpStepKind T × IpCallAt im) :=
  steps.flatMap fun step => (ipCallsFraming step.calls).map (step.kind, ·)

/-- The frames that went out, with their time. -/
def deviceWrites {D : Type} (device : List (PublicDeviceCall D)) : List (fictionet_core.Time × DeviceTransmitFrame D) :=
  device.filterMap fun | .wrote now write => some (now, write) | _ => none

/-- What a writing call wrote, and under which step: Link's own frame after `lowerProgress` and IP's own
message under a lower step, a transport's unit under its own step. -/
def WroteBy (now : fictionet_core.Time) (by_ : IpStepKind p.TransportTurn × IpCallAt p.ip) (write : DeviceTransmitFrame p.D) : Prop :=
  by_.2.op.frames = true ∧
    ∃ entries dev dev', StepProduced p now ⟨by_.1, [by_.2]⟩ dev entries [.wrote now write] dev'

end StackGlue.Poll
