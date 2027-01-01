import IpLayer.Top.Wrap
import StackProofs.Top.Glue.LowerStepNothing
import StackProofs.Top.Glue.PollIpWantReadback
import StackProofs.Top.Glue.PollPublicReachedSettingsIpSend
import StackProofs.Top.Glue.PollRankLower
import StackProofs.Top.Glue.PollUdpColdWildcardManyEgressLowerPrepare

/-! # Egress gives IP no more to do

`ipLeft` counts the reassemblies that can end and the messages owed. No call that egress makes for the link raises it. A
packet that stays inside the host may, and those are counted (`InsideTurn`). -/

open Aeneas Aeneas.Std Result fictionet_stack
open _root_.Ip.Calls (IpMemory)
open StackEffect.Tx (ipMem)

set_option autoImplicit false

namespace StackGlue.Poll

variable {lm : _root_.Link.Calls.LinkMemory}

variable {im : IpMemory} {D TM UM TE UE B G C O U P Rows Addr : Type}

private theorem ipBurstKeeper (n : Nat) : IpAskKeeper (im := im) fun ip => IpLayerExpire.ipBurst (ipMem im) ip ≤ n where
  want ran held := by obtain ⟨_, rfl⟩ := ip_want_wake_fields ran; exact held
  wrap ran held := by
    obtain ⟨_, rfl, wrote⟩ := IpLayerTop.wrap_iff.mp ran
    obtain ⟨-, owes, reports, -⟩ := IpLayerTop.host_wrap_keeps wrote
    rw [IpLayerExpire.ipBurst, owes, reports]; exact held

/-- What a lower step prepares leaves IP no more to do. -/
private theorem ColdWildcardLowerPrepared.ip_left {s mid : stackOn! lm im} {plan linkCrossed ipCrossed}
    (prepared : ColdWildcardLowerPrepared s mid plan linkCrossed ipCrossed) (reached : IpReached s.ip s.last_now) :
    ipLeft mid ≤ ipLeft s := by
  obtain ⟨⟨_, _, _, at_⟩, clock⟩ := reached
  cases prepared with
  | idle _ ran | ip _ ran => exact at_.prepare_burst clock ran
  | link _ same => unfold ipLeft; rw [same]
  | @refused _ _ _ _ why _ _ ran _ dropped => exact (at_.unsent_burst (why := why) clock ran dropped).le
  | deferred _ ran _ _ _ kept => unfold ipLeft; rw [ip_deferred_for_burst_eq kept]; exact at_.prepare_burst clock ran

variable {live : stackOn! lm im → D → Prop} {driver : device.Device D} {now : fictionet_core.Time} {s next : stackOn! lm im} {dev dev' : D}

theorem EveryLowerStep.ip_left (steps : EveryLowerStep driver now live) (start : live s dev) {went : iface.Went}
    (step : iface.egress.InterfaceOf.lower_step lm.mem im.mem driver s now dev = ok (went, next, dev')) : ipLeft next ≤ ipLeft
        s := by
  by_cases sent : went = .Sent
  · subst sent
    exact (lower_step_sent_rank_lt driver now (steps.called start) (steps.reached start) step).2
  · obtain ⟨_, prepares, -⟩ := lower_step_unsent_prepared step sent
    obtain ⟨⟨_, _, prepared⟩, -⟩ := coldWildcardLowerPrepared_of_run (steps.ready start) prepares
    exact prepared.ip_left (steps.reached start)

theorem EveryLowerStep.drain_ip_left (steps : EveryLowerStep driver now live) (start : live s dev) {before continues changed : Bool}
    (drain : LowerDrain driver now s dev before next dev' continues changed) : ipLeft next ≤ ipLeft s := by
  induction drain with
  | idle step | retry step | blocked step => exact steps.ip_left start step
  | sent step _ ih | dropped step _ _ ih => exact (ih (steps.keeps step start)).trans (steps.ip_left start step)

variable {isIp : Bool} {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
  {i i' : ifaceOn! lm im} {set set' : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr} {went : iface.Went}

/-- A step of TCP took a segment of the host in, or left IP no more to do. -/
theorem tcp_step_ip_left (step : iface.egress.InterfaceOf.tcp_step isIp lm.mem im.mem driver tcp udp i now dev set = ok
    (went, i', dev', set')) :
    StackEffect.Iface.InsideTurn went i i' ∨ ipLeft i'.stack ≤ ipLeft i.stack := by
  obtain ⟨kept, -⟩ | ⟨rfl, _, _, _, _, back⟩ := tcp_step_ip_property (ipBurstKeeper _) isIp driver tcp udp step
  · exact .inr (kept (Nat.le_refl _))
  · obtain ⟨⟨⟩, -⟩ | ⟨inside, -⟩ := back.counts
    exact .inl ⟨rfl, inside.room, inside.counted⟩

/-- A step of UDP took a datagram of the host in, or left IP no more to do. -/
theorem udp_step_ip_left (step : iface.egress.InterfaceOf.udp_step isIp lm.mem im.mem driver tcp udp i now dev set = ok
    (went, i', dev', set')) :
    StackEffect.Iface.InsideTurn went i i' ∨ ipLeft i'.stack ≤ ipLeft i.stack := by
  obtain ⟨kept, -⟩ | ⟨rfl, _, _, _, _, back⟩ := udp_step_ip_property (ipBurstKeeper _) isIp driver tcp udp step
  · exact .inr (kept (Nat.le_refl _))
  · obtain ⟨⟨⟩, -⟩ | ⟨inside, -⟩ := back.counts
    exact .inl ⟨rfl, inside.room, inside.counted⟩

#print axioms EveryLowerStep.drain_ip_left
#print axioms tcp_step_ip_left
#print axioms udp_step_ip_left

end StackGlue.Poll
