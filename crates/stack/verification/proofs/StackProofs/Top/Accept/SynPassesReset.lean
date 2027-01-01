import IpLayer.Top.PutOff
import IpLayer.Top.Runs.OneRoute4
import IpLayer.Top.Runs.OwedFamily
import IpLayer.Top.SameHop
import IpLayer.Top.Settings.NextHop4
import StackProofs.Acceptance.ResetsFirst
import StackProofs.Top.Accept.PacketOf
import StackProofs.Top.Accept.ReadsStored
import StackProofs.Top.Accept.SettingsKept
import StackProofs.Top.Control.PublicRecord
import StackProofs.Top.Glue.PollNetTraceStepsMade
import StackProofs.Top.Glue.StillPutOff

/-! # A segment that leaves while a reset of its pair waits goes by another next hop

The layers below took the segment (`PublicIpSends`), and put the reset off (`StillPutOff`): it waits for the link address of its
next hop. So the two have two next hops. Over IPv6 the type of service does not count for the next hop, so there no reset waits.
Over IPv4 every run of IP's record gives the two hops that IP had. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open fictionet_interface_datagrams (IpSend)
open FictionetSpec.Ip FictionetSpec.Ip.Host IpLayerTop IpLayerHost IpLayerSend IpLayerWire
open RfcFormIpReading (ipWire)
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipTakes)

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll StackAcceptJoin

variable {p : PublicProfile} {s : Settings} {m : PublicModel p} {start : stackOn! p.link p.ip} {unit : PublicTransportUnit}
  {es : List IpNativeRoutedEv} {reset : fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading}

/-- The two addresses of a packet that IP takes are of one family. -/
theorem one_family {host} {rq : fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading} {head}
    (goes : fictionet_layer_ip.Host.header_for (ipMem p.ip) host rq = ok (.Now head)) :
    (∃ a b, rq.source = .V4 a ∧ rq.destination = .V4 b) ∨ ∃ a b, rq.source = .V6 a ∧ rq.destination = .V6 b := by
  cases (IpEffect.header_for_effect _ _ _ _).mp goes with
  | unspecified to_ from_ | held to_ from_ | anyIp to_ from_ => exact .inl ⟨_, _, from_, to_⟩
  | v6 to_ found =>
    cases (IpEffect.hop6_for_effect _ _ _ _ _).mp found with
    | noHop route | fits route =>
      cases (IpEffect.route6_for_effect _ _ _ _ _).mp route with
      | checked from_ => exact .inr ⟨_, _, from_, to_⟩
  | v6Refused to_ found =>
    cases (IpEffect.hop6_for_effect _ _ _ _ _).mp found with
    | refused route =>
      cases (IpEffect.route6_for_effect _ _ _ _ _).mp route with
      | checked from_ => exact .inr ⟨_, _, from_, to_⟩

/-- **The segment and the reset of its pair go by two next hops**, in every run of IP's record. -/
theorem hops_apart (sends : PublicIpSends m start unit es)
    (waits : (ipTakes p.ip).LayerInst.header start.ip reset = ok (.Later, start.ip) ∨
      ∃ header, (ipTakes p.ip).LayerInst.header start.ip reset = ok (.Now header, start.ip) ∧
        LinkLayerTop.LacksHop start.link header.requested.next_hop)
    (holds : HoldsSettings s m) (covered : ∀ e ∈ m.ipLog, CoveredEvent m.base.ipCfg e)
    (quiet : ∀ e ∈ m.ipLog, e.leavesRoute = false)
    (told : ∀ e ∈ m.ipLog, ∀ f, .input (.failure f) ∉ ipNativeRoutedBelow s.ip e)
    (source : reset.source = unit.1.source) (destination : reset.destination = unit.1.destination)
    (protocol : reset.protocol = unit.1.protocol) (bare : reset.options.len = 0#u8)
    (specified : ∀ a, unit.1.source = .V6 a → core.num.U128.from_be_bytes a ≠ 0#u128) :
    ∃ e age frame, es = [e, age] ∧ (ipRules s).down e = [.frame frame] ∧
      (ipRules s).above e = [.send (sendOf unit.1 (wire unit.2))] ∧ (ipRules s).above age = [] ∧ (ipRules s).down age = [] ∧
      (∃ st, ControlRun s.ip (ipStart s) m.ipLog st) ∧
      ∀ st, ControlRun s.ip (ipStart s) m.ipLog st → HopsPart s st e frame { pathIn frame with tos := reset.tos.val } := by
  obtain ⟨⟨packet, _, _, _, _, _, st, after, head, clock, e, now, k4, k6, at_, goes, then_, event, step, rfl⟩,
    _, _, _, goes', took⟩ := sends
  cases Library.ok_inj (goes.symm.trans goes')
  have host {rq answer} (run : (ipTakes p.ip).LayerInst.header start.ip rq = ok (answer, start.ip)) :
      fictionet_layer_ip.Host.header_for (ipMem p.ip) start.ip.host rq = ok answer := by
    obtain ⟨_, run, same⟩ := Library.bind_ok_inv run
    cases Library.ok_inj same
    exact run
  replace waits : fictionet_layer_ip.Host.header_for (ipMem p.ip) start.ip.host reset = ok .Later ∨
      ∃ header, fictionet_layer_ip.Host.header_for (ipMem p.ip) start.ip.host reset = ok (.Now header) ∧
        LinkLayerTop.LacksHop start.link header.requested.next_hop :=
    waits.imp host fun ⟨header, run, lacks⟩ => ⟨header, host run, lacks⟩
  have own_ : ControlRun s.ip (ipStart s) m.ipLog st := holds.control (at_.control.reasons covered).control
  rw [← holds.ip] at at_ event step
  have apart {header} (lacks : LinkLayerTop.LacksHop start.link header) : head.requested.next_hop ≠ header :=
    (lacks.kept (.set_receive_limit (LinkLayerTop.set_receive_limit_eq _ _ core.num.Usize.MAX))).not_now took
  have v4 : ∃ a b, unit.1.source = .V4 a ∧ unit.1.destination = .V4 b := by
    obtain ⟨_, _, from_, to_⟩ | ⟨a, b, from_, to_⟩ := one_family goes
    · exact ⟨_, _, from_, to_⟩
    · have ⟨now_, same⟩ := same_hop6 to_ (destination.trans to_) from_ (source.trans from_) (specified a from_) protocol bare goes
      obtain later | ⟨_, goes', lacks⟩ := waits
      · exact absurd later now_
      · exact absurd (same _ goes').symm (apart lacks)
  obtain ⟨a, b, from_, to_⟩ := v4
  obtain later | ⟨header, goes', lacks⟩ := waits
  · exact absurd later (not_later4 (destination.trans to_))
  refine ⟨e, _, _, rfl, by cases event <;> rfl, by cases event <;> rfl, rfl, rfl, ⟨st, own_⟩, fun other run => ?_⟩
  have key {rq : fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading} {octets} (from_ : rq.source = .V4 a) (to_ : rq.destination = .V4 b) :
      sendKey (sendOf rq octets) = ⟨false, ipWire a.val, ipWire b.val, rq.tos.val⟩ := by
    simp [sendKey, RfcFormIpReading.ipSendOf, from_, to_, RfcFormIpReading.ipAddrOf]
  have to4 : (sendOf unit.1 (wire unit.2)).ipv6 = false := by simp [RfcFormIpReading.ipSendOf, to_]
  obtain ⟨_, encodes, -⟩ := event.datagram4 to4 step
  have path : pathIn ⟨addrOf head.requested.next_hop, wire packet, head.requested.tos.val⟩ =
      sendKey (sendOf unit.1 (wire unit.2)) :=
    (ite_eq_right fun six => absurd (six.symm.trans (encodes4_packet encodes).2) (by decide)).trans (event.path4 to4 step)
  have sender : sentFrom e = st.takenFrom s.ip clock unit.1 := by cases event <;> rfl
  replace own_ := runs_any_start own_.runs
  replace run := runs_any_start run.runs
  have aged := (ipNativeRoutedRuns_places_det run own_).aged
  have goes_iff {address k hop} :
      OrderedFirstHopWithStatic (hostConfigTaking (other.hostConfig s.ip) address) other.tried4 other.routes6 other.q.paths
        clock.val k hop ↔
      OrderedFirstHopWithStatic (hostConfigTaking (st.hostConfig s.ip) address) st.tried4 st.tried6 st.q.paths clock.val k hop :=
    ⟨fun first => same_hops run own_ quiet told (orderedFirstHop_tried6.mpr first),
      fun first => orderedFirstHop_tried6.mp (same_hops own_ run quiet told first)⟩
  obtain ⟨_, _, here, -⟩ := at_.calls
  obtain ⟨_, now1, own⟩ := here.next_hop4 to_ (header_ready.mpr ⟨goes, rfl⟩)
  obtain ⟨_, now2, its⟩ := here.next_hop4 (destination.trans to_) (header_ready.mpr ⟨goes', rfl⟩)
  obtain rfl := UScalar.eq_of_val_eq (now1.trans then_.symm)
  obtain rfl := UScalar.eq_of_val_eq (now2.trans now1.symm)
  have taken at_ : st.takenFrom s.ip at_ reset = st.takenFrom s.ip at_ unit.1 := by
    simp only [IpEvolvedState.takenFrom, source, destination]
  rw [taken] at its
  have same : { pathIn ⟨addrOf head.requested.next_hop, wire packet, head.requested.tos.val⟩ with tos := reset.tos.val }
      = sendKey (sendOf reset []) := by
    rw [path, key (source.trans from_) (destination.trans to_)]
    exact congrArg (fun k : PathKey => { k with tos := reset.tos.val }) (key from_ to_)
  refine ⟨_, .inl (then_.trans aged.symm), ?_⟩
  rw [same, path, sender]
  exact ⟨goes_iff.mpr ((own ..).mpr rfl), ⟨_, goes_iff.mpr ((its [] _).mpr rfl)⟩,
    fun first => apart lacks (addrOf_inj ((its [] _).mp (goes_iff.mp first)))⟩

end StackAccept
