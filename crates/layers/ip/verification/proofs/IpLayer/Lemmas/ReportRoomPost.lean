import IpLayer.Inv.Owes
import IpLayer.Lemmas.FrontFitting
import IpLayer.Top.HostReading
import FictionetLayerIp.Groups.Host_room_for_answer
import CallTime

/-! # The ICMP queue left by a room check -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerHost IpLayerQueue Machines
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole

set_option autoImplicit false

namespace IpLayerFrontFitting

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

/-- The room check's result, including every head that went, in order, each with the rest of its datagram. -/
structure ReportRoomPost (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (cfg : HostConfig) (host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (q : Whole.State)
    (now : U64) (t : Nat) (room : Bool) (settled : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (left : Whole.State) (drops : List StackBoundary.Frame) : Prop where
  run : Host.room_for_answer mem host now = ok (room, settled)
  host_eq : settled = { host with icmp := settled.icmp, now := settled.now }
  clock : settled.now.val = if drops = [] then host.now.val else max (callNow now).val host.now.val
  state_eq : left = { q with owed := left.owed }
  went : WholeDrops (outgrown (q.cfg6 cfg) q.paths ·) q.owed drops left.owed
  room_eq : room = decide (left.messages < left.ring)
  count : settled.icmp.count = host.icmp.count
  most : settled.icmp.most = host.icmp.most
  size : settled.icmp.size = host.icmp.size
  owes : Owes mem settled.icmp left.owed
  events : Rfc.Runs (· = q) (Whole.Step cfg ipChoices) (drops.map (Whole.Ev.outTooBig t)) left
  same : drops = [] → settled.icmp = host.icmp

/-- The room check at the host's clock supplies the settled queue and its invariant. -/
def ReportRoomAtClock (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (cfg : HostConfig) (host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (q : Whole.State) (now : U64) (t : Nat) : Prop :=
  ∃ ring left drops room,
    ReportRoomPost mem cfg host q now t room { host with icmp := ring } left drops

/-- The queue seen by the report. A guard may return before the room check runs. -/
inductive ReportPrefix (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (cfg : HostConfig) (host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (q : Whole.State) (now : U64) (t : Nat) :
    icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 → Whole.State → List StackBoundary.Frame → Prop
  | unneeded : ReportPrefix mem cfg host q now t host.icmp q []
  | checked {ring left drops room}
      (post : ReportRoomPost mem cfg host q now t room { host with icmp := ring } left drops) :
      ReportPrefix mem cfg host q now t ring left drops

end IpLayerFrontFitting
