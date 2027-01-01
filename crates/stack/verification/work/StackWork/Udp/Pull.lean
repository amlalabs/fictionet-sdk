import UdpWork.Pull
import UdpLayer.Step.Pull
import StackWork.Udp.Bounds
import StackWork.Udp.SendQueues

/-! # The work of `pull`

Under the layer's invariant, with at most `E` datagrams in each send queue and
`T` octets for them, `pull` returns, and its counted run takes at most `pullBound` steps. -/

open Aeneas Aeneas.Std Result Counted fictionet_layer_udp UdpLayerSim UdpLayerRfc UdpQueue

set_option autoImplicit false

namespace StackWork.Udp

variable {X M P R AD : Type} (mem : memory.Memory X M P R AD)

theorem udp_pull_work
    (hM : Lawful mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst)
    (hP : Lawful mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst)
    (hRows : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst)
    {c : Cfg} {s : Udp X M P R AD} {q : Udp.Host.Run} {ups : List Up'} {n : Usize}
    (hs : Sim mem c s q ups n) (now : U64) (facts : Udp.Host.Facts)
    (hsendFacts : facts.sendFacts = sendFactsOf c) {E T : Nat}
    (hE : ∀ j sk, mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows j = ok (some sk) →
      sk.tx.len.val ≤ E)
    (hT : ∀ j sk p, mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows j = ok (some sk) →
      mem.coreconvertAsRefSelf_PayloadSliceU8Inst.as_ref sk.tx.payload = ok p → p.length ≤ T) :
    ∃ out w, (fictionet_layer_udp.Counted.Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32LeadingSendRefusalTuple.pull mem s now).run = ok (out, w) ∧
      w ≤ pullBound n.val (addrLen c) E T := by
  have within := queues_within mem hRows hs hT
  obtain ⟨p, s', hret⟩ := pull_sim mem hM hP hRows hs now facts hsendFacts
  obtain ⟨w, hw⟩ := (fictionet_layer_udp.Counted.Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32LeadingSendRefusalTuple.pull.erase mem s now (p, s')).mp
    hret.returns
  refine ⟨(p, s'), w, hw, ?_⟩
  exact (fictionet_layer_udp.Counted.Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32LeadingSendRefusalTuple.pull.work mem s now hRows hs.count
    (send_queues mem hP hRows within hE) (retried_facts mem hP hRows hs within hE now)).run_le hw

end StackWork.Udp
