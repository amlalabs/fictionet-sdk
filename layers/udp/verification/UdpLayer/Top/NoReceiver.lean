import Udp.Facts.WireProofs
import UdpLayer.Effect.Arrive
import UdpLayer.Lemmas.Sim.Take

/-! # A datagram that no receive port takes

RFC 1122 4.1.3.1: "If a datagram arrives addressed to a UDP port for which there is no pending LISTEN call, UDP SHOULD
send an ICMP Port Unreachable message." UDP hands such a datagram back to IP (`arrive_refuses`). -/

open Aeneas Aeneas.Std Result fictionet_layer_udp UdpLayerSim UdpLayerRfc
open Machines Machines.Calls

set_option autoImplicit false

namespace UdpLayerTop

variable {X M P R AD : Type} {mem : memory.Memory X M P R AD}

/-- UDP refuses a datagram that its rules accept, that may draw an ICMP error and for whose port there is no receive
port. -/
theorem arrive_refuses
    (metas : Lawful mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst)
    (payload : Lawful mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst)
    (rows : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst)
    {c : Cfg} (cap : Udp.Host.minReceiveBuffer false ≤ c.cap) {s next : Udp X M P R AD} {q : Udp.Host.Run}
    {ups : List Up'} {n : Usize} (sim : Sim mem c s q ups n) {now : U64} {proto : U8}
    {dg : fictionet_interface_datagrams.Datagram (Slice U8)} (own : dg.specific ≠ .Acquiring)
    (evidence : Udp.Host.udpArrivalEvidence (.Upward (.Transport proto dg)))
    {ctx : Udp.RecvCtx} (at_ : (arrivalOf dg).ctx {} = some ctx) {d : Udp.Delivered}
    (accepted : Udp.Receive ctx (arrivalOf dg).bytes (.accept d)) (free : ∀ p ∈ q.host.ports, p.port ≠ d.dstPort)
    (single : ¬ Udp.Host.IcmpErrorForbidden (arrivalOf dg) ctx.addrs) {a}
    (ran : Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32TupleSendRefusalTuple.arrive
      mem s now (.Upward (.Transport proto dg)) = ok (a, next)) :
    a = .Refused { datagram := dg } := by
  cases UdpEffect.arrive_to_run ran with
  | transport takes =>
    obtain ⟨_, _, out⟩ := take_sim mem metas payload rows cap sim dg own (evidence own).1 (evidence own).2
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj ((UdpEffect.take_of_run takes).symm.trans out.take)
    obtain ⟨r, _, step⟩ := out.run
    obtain ⟨⟨_, here, allowed⟩, -⟩ := step.step
    obtain rfl := Option.some.inj (at_.symm.trans here)
    have port_eq {d'} (also : Udp.Receive ctx (arrivalOf dg).bytes (.accept d')) : d'.dstPort = d.dstPort := by
      obtain ⟨h, read, -, -, -, -, port, -⟩ := accepted
      obtain ⟨h', read', -, -, -, -, port', -⟩ := also
      rw [port, port', Option.some.inj (read.symm.trans read')]
    have outcome := step.outcome
    cases r with
    | deliver p d' _ _ =>
      obtain ⟨also, member, by_, -⟩ := allowed
      exact absurd (by_.1.trans (port_eq also)) (free p member)
    | lost p d' =>
      obtain ⟨also, member, by_, -⟩ := allowed
      exact absurd (by_.1.trans (port_eq also)) (free p member)
    | reject e _ _ => exact absurd allowed.1 (Udp.accept_not_reject accepted e)
    | unclaimed pu =>
      obtain rfl := step.unclaimed pu ctx rfl here single
      cases a with
      | Done => exact absurd rfl outcome
      | Refused back => rw [← out.refused back rfl]
      | Up _ | Held => exact outcome.elim

#print axioms arrive_refuses

end UdpLayerTop
