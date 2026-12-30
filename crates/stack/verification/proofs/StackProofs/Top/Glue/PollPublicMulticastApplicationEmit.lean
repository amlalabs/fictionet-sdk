import IpLayer.Top.Multicast.OneMessage
import IpLayer.Top.Multicast.WriteMldPacket
import StackProofs.Top.Glue.PollPublicMulticastApplicationRing
import StackProofs.Top.Glue.PollPublicMulticastApplicationSource

/-! The three native calls that queue a message: they change the ring only, and only when it has a
place. -/

open Aeneas Aeneas.Std Result
open _root_.Ip.Calls (IpMemory)
open fictionet_stack fictionet_layer_ip
open FictionetSpec.Ip IpLayerWire IpLayerQueue
open StackEffect.Tx (ipMem)
open IpLayerTop

set_option autoImplicit false

namespace StackGlue.Poll

variable {im : IpMemory}

/-- A queueing call returned `host`. Either the ring was full and the host is the same, or the
ring gained the message of `call`. -/
inductive ControlQueued (call : MulticastCall) (ip : StackDriven.IpState im)
    (owed : List StackBoundary.Frame) (run : Result (Bool × _)) : Prop where
  | full (isFull : ip.host.icmp.len = ip.host.icmp.count) (run_eq : run = ok (false, ip.host)) :
      ControlQueued call ip owed run
  | queued (ring : _) (run_eq : run = ok (true, { ip.host with icmp := ring }))
      (owes : Owes (ipMem im) ring (owed ++ [call.frame ip]))
      (room : ip.host.icmp.len.val < ip.host.icmp.count.val)
      (count_eq : ring.count = ip.host.icmp.count) (size_eq : ring.size = ip.host.icmp.size) :
      ControlQueued call ip owed run

/-- `write_igmp_packet` into a place that holds the message. -/
private theorem igmp_written (src : U32) (kind : igmp.Kind) (notQuery : kind ≠ .Query) {group : U32}
    (reportable : igmpReportableGroup group.bv) {place : Slice U8} (room : 32 ≤ place.length) :
    ∃ n written, multicast.write_igmp_packet src kind group place = ok (some n, written) ∧
      n.val = 32 ∧ IpLayerMulticast.PacketWritten (igmpPacket (IpLayerMulticast.igmpKindOf kind) src
        (IpLayerMulticast.igmpTo kind group) group) place written := by
  obtain ⟨⟨answer, written⟩, run, post⟩ :=
    IpLayerMulticast.write_igmp_packet_spec src kind notQuery group place
  cases answer with
  | none => exact post.2.elim (absurd reportable) (fun short => by omega)
  | some n => exact ⟨n, written, run, post.2.2⟩

/-- `write_mld_report_packet` into a place that holds the message. -/
private theorem mld_written {src : U128} (kind : mld.RecordType) {group : U128}
    (reportable : mldReportableGroup group.bv) (valid : mldValidReportSource src.bv)
    {place : Slice U8} (room : 76 ≤ place.length) :
    ∃ n written, multicast.write_mld_report_packet src group kind place = ok (some n, written) ∧
      n.val = 76 ∧ IpLayerMulticast.PacketWritten
        (mldPacket (IpLayerMulticast.mldRecordTypeOf kind) src group) place written := by
  obtain ⟨⟨answer, written⟩, run, post⟩ :=
    IpLayerMulticast.write_mld_report_packet_spec src group kind place
  cases answer with
  | none => exact post.2.elim (absurd reportable) (·.elim (absurd valid) fun short => by omega)
  | some n => exact ⟨n, written, run, post.2.2.2⟩

theorem emit_join4 {ip : StackDriven.IpState im} {owed : List StackBoundary.Frame}
    (ready : MulticastReady ip owed) (group : U32) (reportable : igmpReportableGroup group.bv) :
    ControlQueued (.join4 group) ip owed (Host.emit_igmp_report (ipMem im) ip.host group) := by
  unfold Host.emit_igmp_report
  rw [multicastSource4_run ip ready.addresses4, bind_ok]
  by_cases isFull : ip.host.icmp.len.val = ip.host.icmp.count.val
  · obtain ⟨back, run, same⟩ := slot_full (ipMem im) ip.host.icmp owed ready.owes ready.countHalf
      isFull
    refine .full (UScalar.eq_of_val_eq isFull) ?_
    rw [run, bind_ok]
    simp only [uncurry_apply_pair, same]
  · have room : ip.host.icmp.len.val < ip.host.icmp.count.val := lt_of_le_of_ne ready.owes.len_le isFull
    obtain ⟨place, back, run, placeLen, put⟩ := control_append ready.owes ready.countHalf room
    obtain ⟨n, written, wrote, nv, packet⟩ := igmp_written (multicastSource4 ip) .V2Report (by simp)
      reportable (place := place) (by have := ready.slot; omega)
    have len := IpLayerMulticast.igmpPacket_length .v2Report (multicastSource4 ip) group group
    change IpLayerMulticast.PacketWritten (igmpPacket .v2Report (multicastSource4 ip) group group) _ _
      at packet
    obtain ⟨ring, push, owes, count_eq, size_eq⟩ := put _ written n
      (.V4 (core.num.U32.to_be_bytes group)) (by omega) (by have := ready.slot; omega) packet
      (IpLayerMulticast.igmpPacket_ends _ _ _ _ _) (IpLayerMulticast.igmpPacket_own .V2Report nofun _ _ reportable.1)
    refine .queued ring ?_ owes room count_eq size_eq
    rw [run, bind_ok]
    simp only [uncurry_apply_pair, wrote, bind_ok, (addrOf_v4 group).1, push]

theorem emit_leave4 {ip : StackDriven.IpState im} {owed : List StackBoundary.Frame}
    (ready : MulticastReady ip owed) (group : U32) (reportable : igmpReportableGroup group.bv) :
    ControlQueued (.leave4 group) ip owed (Host.emit_igmp_leave (ipMem im) ip.host group) := by
  unfold Host.emit_igmp_leave
  rw [multicastSource4_run ip ready.addresses4, bind_ok]
  by_cases isFull : ip.host.icmp.len.val = ip.host.icmp.count.val
  · obtain ⟨back, run, same⟩ := slot_full (ipMem im) ip.host.icmp owed ready.owes ready.countHalf
      isFull
    refine .full (UScalar.eq_of_val_eq isFull) ?_
    rw [run, bind_ok]
    simp only [uncurry_apply_pair, same]
  · have room : ip.host.icmp.len.val < ip.host.icmp.count.val := lt_of_le_of_ne ready.owes.len_le isFull
    obtain ⟨place, back, run, placeLen, put⟩ := control_append ready.owes ready.countHalf room
    obtain ⟨n, written, wrote, nv, packet⟩ := igmp_written (multicastSource4 ip) .Leave (by simp)
      reportable (place := place) (by have := ready.slot; omega)
    have len := IpLayerMulticast.igmpPacket_length .leave (multicastSource4 ip) igmp.ALL_ROUTERS group
    change IpLayerMulticast.PacketWritten
      (igmpPacket .leave (multicastSource4 ip) igmp.ALL_ROUTERS group) _ _ at packet
    obtain ⟨ring, push, owes, count_eq, size_eq⟩ := put _ written n
      (.V4 (core.num.U32.to_be_bytes igmp.ALL_ROUTERS)) (by omega)
      (by have := ready.slot; omega) packet (IpLayerMulticast.igmpPacket_ends _ _ _ _ _)
      (IpLayerMulticast.igmpPacket_own .Leave nofun _ _ (by unfold igmp.ALL_ROUTERS; rfl))
    refine .queued ring ?_ owes room count_eq size_eq
    rw [run, bind_ok]
    simp only [uncurry_apply_pair, wrote, bind_ok, (addrOf_v4 igmp.ALL_ROUTERS).1, push]

/-- The call an MLDv2 report is for. -/
def mldCall (group : U128) : Bool → MulticastCall
  | true => .join6 group
  | false => .leave6 group

theorem emit_mld {ip : StackDriven.IpState im} {owed : List StackBoundary.Frame}
    (ready : MulticastReady ip owed) (runs : 1280 ≤ ip.host.config.mtu.val) (group : U128)
    (reportable : mldReportableGroup group.bv) (join : Bool) :
    ControlQueued (mldCall group join) ip owed
      (Host.emit_mld_report (ipMem im) ip.host group join) := by
  unfold Host.emit_mld_report
  have slot := ready.slot6 runs
  have kind : (if join then ok mld.RecordType.ChangeToExclude
      else ok mld.RecordType.ChangeToInclude : Result mld.RecordType) =
      ok (if join then .ChangeToExclude else .ChangeToInclude) := by cases join <;> rfl
  rw [multicastSource6_run ip ready.addresses6, bind_ok, kind, bind_ok]
  by_cases isFull : ip.host.icmp.len.val = ip.host.icmp.count.val
  · obtain ⟨back, run, same⟩ := slot_full (ipMem im) ip.host.icmp owed ready.owes ready.countHalf
      isFull
    refine .full (UScalar.eq_of_val_eq isFull) ?_
    rw [run, bind_ok]
    simp only [uncurry_apply_pair, same]
  · have room : ip.host.icmp.len.val < ip.host.icmp.count.val := lt_of_le_of_ne ready.owes.len_le isFull
    obtain ⟨place, back, run, placeLen, put⟩ := control_append ready.owes ready.countHalf room
    obtain ⟨n, written, wrote, nv, packet⟩ := mld_written
      (if join then .ChangeToExclude else .ChangeToInclude) reportable (multicastSource6_valid ip)
      (place := place) (by omega)
    have octets : mldPacket (IpLayerMulticast.mldRecordTypeOf
        (if join then .ChangeToExclude else .ChangeToInclude)) (multicastSource6 ip) group =
        (mldCall group join).octets ip := by cases join <;> rfl
    have hop : (mldCall group join).hop = .V6 (core.num.U128.to_be_bytes mld.ALL_MLDV2_ROUTERS) := by
      cases join <;> rfl
    have len := IpLayerMulticast.mldPacket_length (IpLayerMulticast.mldRecordTypeOf
      (if join then .ChangeToExclude else .ChangeToInclude)) (multicastSource6 ip) group
    rw [octets] at packet len
    obtain ⟨ring, push, owes, count_eq, size_eq⟩ := put _ written n (mldCall group join).hop (by omega)
      (by omega) packet (octets ▸ IpLayerMulticast.mldPacket_ends _ _ _ _) (octets ▸ IpLayerMulticast.mldPacket_own _ _ _)
    refine .queued ring ?_ owes room count_eq size_eq
    rw [hop] at push
    rw [run, bind_ok]
    simp only [uncurry_apply_pair, wrote, bind_ok, (addrOf_v6 mld.ALL_MLDV2_ROUTERS).1, push]

end StackGlue.Poll
