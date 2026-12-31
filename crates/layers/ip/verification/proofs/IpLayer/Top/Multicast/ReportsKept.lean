import IpLayer.Effect.Settled.Send
import IpLayer.Top.LocalCall
import IpLayer.Top.Multicast.ReportsAt

/-! # What each call of IP does to the reports due

A call that takes a packet or a notice, or waits, leaves the groups and the reports (`groupsRead`). `emit` and `unsent`
take the first report away. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_layer_ip FictionetSpec.Ip IpLayerWire

set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type} {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {ip next : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {now : U64}

local notation "Layer" => Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal
local notation "Takes" =>
  Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused

theorem path_mtu_clock_groups {host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    (run : Host.path_mtu_clock mem ip.host now = ok host) : groupsRead host = groupsRead ip.host :=
  (IpEffect.path_mtu_clock_fit run).settled.groupsRead

theorem wrap_groups {send : fictionet_interface_datagrams.IpSend U32 Unit} {out out' : Slice U8}
    (run : (Layer mem).wrap ip now send out = ok (next, out')) : groupsRead next.host = groupsRead ip.host :=
  (IpEffect.wrap_fit run).settled.groupsRead

/-- So does each call for a packet that stays inside. -/
theorem local_groups {host after : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} (call : LocalCall mem now host after) :
    groupsRead after = groupsRead host :=
  call.kept.settled.groupsRead

theorem link_parameters_groups {host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {parameters : fictionet_interface_packets.LinkParameters}
    (run : Host.link_parameters mem ip.host parameters = ok host) : groupsRead host = groupsRead ip.host :=
  (IpEffect.link_parameters_fit run).settled.groupsRead

theorem arrive_groups (laws : MemLaws mem) {below : fictionet_interface_packets.ToIp (Slice U8)} {taken}
    (run : (Takes mem).arrive ip now below = ok (taken, next)) : groupsRead next.host = groupsRead ip.host :=
  (IpEffect.arrive_fit laws run).settled.groupsRead

theorem refused_groups {why} (run : (Takes mem).refused ip now why = ok next) :
    groupsRead next.host = groupsRead ip.host :=
  (IpEffect.refused_settled (mem := mem) run).groupsRead

theorem release_groups {refused : Option (Option Refused)}
    (run : (Ip.Insts.Fictionet_coreLayerHoldsOptionRefused mem).release ip now refused = ok next) :
    groupsRead next.host = groupsRead ip.host :=
  (IpEffect.release_settled (mem := mem) run).groupsRead

theorem expire_groups (run : Ip.expire mem ip now = ok next) : groupsRead next.host = groupsRead ip.host :=
  (IpEffect.expire_fit run).settled.groupsRead

theorem prepare_groups {header : Option (layer.Header (fictionet_interface_packets.Frame U32))}
    (run : (Layer mem).prepare ip now = ok (header, next)) : groupsRead next.host = groupsRead ip.host :=
  (IpEffect.prepare_fit (mem := mem) run).settled.groupsRead

theorem ReportsAt.emitted {due : List MulticastCall} (at_ : ReportsAt ip.host due) {out out' : Slice U8}
    (run : (Layer mem).emit ip now out = ok (next, out')) : ReportsAt next.host due.tail :=
  at_.gone (IpEffect.emit_gone run) (IpEffect.emit_fit (mem := mem) run).settled

theorem ReportsAt.given_up {due : List MulticastCall} (at_ : ReportsAt ip.host due)
    {why : fictionet_interface_datagrams.SendRefusal} (run : (Layer mem).unsent ip now why = ok next) :
    ReportsAt next.host due.tail :=
  at_.gone (IpEffect.unsent_gone (now := now) (why := why) run)
    (IpEffect.unsent_fit (mem := mem) (now := now) (why := why) run).settled

private theorem _root_.IpEffect.FrontGone.none_due {host after : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    (gone : IpEffect.FrontGone host after) (none_ : host.reports.len = 0#usize) : after.reports.len = 0#usize := by
  obtain ⟨some_, -⟩ | ⟨-, same⟩ := gone
  · exact absurd none_ some_
  · rw [same]; exact none_

/-- With no report due, a packet that goes leaves none due. -/
theorem emit_none_due {out out' : Slice U8} (run : (Layer mem).emit ip now out = ok (next, out')) :
    ip.host.reports.len = 0#usize → next.host.reports.len = 0#usize := (IpEffect.emit_gone run).none_due

/-- So does a packet that is given up. -/
theorem unsent_none_due {why : fictionet_interface_datagrams.SendRefusal} (run : (Layer mem).unsent ip now why = ok next) :
    ip.host.reports.len = 0#usize → next.host.reports.len = 0#usize :=
  (IpEffect.unsent_gone (now := now) (why := why) run).none_due

end IpLayerTop
