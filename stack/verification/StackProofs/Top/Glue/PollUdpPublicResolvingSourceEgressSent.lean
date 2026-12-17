import StackProofs.Top.Glue.PollUdpPublicResolvingSourceEgressHistory
import StackProofs.Top.Glue.PollUdpPublicResolvingSourceEgressEmit

/-! # A native `udp_step` that sent, on the history of every public SEND -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr : Type}
local notation "Sockets" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "UdpState" => Udp UM U P Rows Addr
variable {udp : sockets.UdpMemory UM UE U P Rows Addr} {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}

/-- Native `prepare` then `emit`. -/
theorem publicSource_sent_of_calls (storage : UdpStorageLaws (udpMemOf udp))
    (sendFacts : facts₀.sendFacts = sendFactsOf c₀) {history : PublicSourceHistory} {set set' : Sockets}
    {ready : UdpState} {now later : U64} {out wire : Slice U8}
    {unit : layer.Header (fictionet_interface_datagrams.IpSend U32 Unit)}
    (initial : history.OnRows udp c₀ facts₀ n set)
    (prepare : udpPrepare (udpMemOf udp) set.udp.udp now = ok (some unit, ready))
    (size : out.length = unit.len.val) (emit : udpEmit (udpMemOf udp) ready later out = ok (set'.udp.udp, wire)) :
    PublicSourceSent udp c₀ facts₀ n now history set set' ready unit wire := by
  obtain ⟨logged, retained, inside, free, q, tagged, st, ⟨e, taken, asked, source⟩ |
    ⟨earlier, packet, later, src, addrs, sent, selected, _, taken⟩⟩ := initial.prepared storage prepare
  · obtain ⟨⟨addrs, sameIp, emitted⟩, next⟩ :=
      st.emit_entry storage taken.queued taken.head taken.chosen retained asked size emit
    refine .entry taken sameIp emitted (PublicSourceHistory.extended_quiet ?_ ?_ ((logged.settled.left _).more []) next) <;>
      cases e <;> rfl
  · obtain ⟨emitted, down, next⟩ := st.emit_ordinary storage sendFacts taken.ordinary retained selected size emit
    have left := logged.settled.left ready.chosen
    rw [ColdWildcardLookups.set_idle taken.idle] at left
    exact .ordinary taken emitted down (PublicSourceHistory.extended
      (items := [.down (.unit unit.requested wire.val)]) (publicLayerLog_model _).1 (publicLayerLog_model _).2
      (left.more []) next)

/-- The native reads of a step that sent, on either medium. -/
theorem udp_step_sent_calls {driver : device.Device D} {tcp : sockets.TcpMemory TM TE B G C O} {isIp : Bool}
    {s s' : iface.InterfaceOf R MB} {ts : time.Instant} {dev dev' : D} {set set' : Sockets}
    (step : iface.egress.InterfaceOf.udp_step isIp driver tcp udp s ts dev set = ok (.Sent, s', dev', set')) :
    ∃ unit ready wire, ∃ out : Slice U8,
      ColdWildcardResolvingOrdinaryMedia driver udp s s' ts dev dev' set set' isIp unit ready wire ∧
      udpPrepare (udpMemOf udp) set.udp.udp s.stack.last_now = ok (some unit, ready) ∧
      out.length = unit.len.val ∧
      udpEmit (udpMemOf udp) ready s.stack.last_now out = ok (set'.udp.udp, wire) := by
  cases isIp with
  | true =>
    obtain ⟨v, sent⟩ := udp_step_ip_sent_of_run driver tcp udp step
    exact ⟨_, _, _, _, .bareIp sent, sent.prepare, sent.bodyLength, sent.emit⟩
  | false =>
    obtain ⟨v, sent⟩ := udp_step_ethernet_sent_of_run driver tcp udp step
    exact ⟨_, _, _, _, .ethernet sent, sent.prepare, by rw [sent.written.bodyLength, sent.payloadRange]; omega,
      sent.written.udp⟩

/-- Every native `udp_step` that sent. -/
theorem publicSource_sent_of_run (storage : UdpStorageLaws (udpMemOf udp))
    (sendFacts : facts₀.sendFacts = sendFactsOf c₀) {driver : device.Device D}
    {tcp : sockets.TcpMemory TM TE B G C O} {isIp : Bool}
    {s s' : iface.InterfaceOf R MB} {ts : time.Instant} {dev dev' : D} {set set' : Sockets}
    {history : PublicSourceHistory}
    (step : iface.egress.InterfaceOf.udp_step isIp driver tcp udp s ts dev set = ok (.Sent, s', dev', set'))
    (initial : history.OnRows udp c₀ facts₀ n set) :
    ∃ unit ready wire,
      ColdWildcardResolvingOrdinaryMedia driver udp s s' ts dev dev' set set' isIp unit ready wire ∧
      PublicSourceSent udp c₀ facts₀ n s.stack.last_now history set set' ready unit wire := by
  obtain ⟨unit, ready, wire, _, media, prepare, size, emit⟩ := udp_step_sent_calls step
  exact ⟨unit, ready, wire, media, publicSource_sent_of_calls storage sendFacts initial prepare size emit⟩

#print axioms publicSource_sent_of_calls
#print axioms publicSource_sent_of_run

end StackGlue.Poll
