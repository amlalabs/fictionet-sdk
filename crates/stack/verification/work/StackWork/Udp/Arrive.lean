import UdpWork.Arrive
import UdpLayer.Step.ArriveReturns
import StackWork.Udp.Bounds
import StackWork.Udp.Addresses

/-! # The work of `arrive`

Under the layer's invariant, with the receive queues of the rows at most `E`
long and their tails at most `T`, `arrive` returns, and its counted run takes
at most `arriveBound` steps: `n` rows, the longest address list, the length of
the packet the datagram arrives in. -/

open Aeneas Aeneas.Std Result Counted fictionet_layer_udp UdpLayerSim UdpLayerRfc UdpQueue

set_option autoImplicit false

namespace StackWork.Udp

variable {X M P R AD : Type} (mem : memory.Memory X M P R AD)

-- Keep the host-facts arguments for callers of the original work theorem.
set_option linter.unusedVariables false in
theorem udp_arrive_work
    (hM : Lawful mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst)
    (hP : Lawful mem.coreconvertAsRefSelf_PayloadSliceU8Inst
      mem.coreconvertAsMutSelf_PayloadSliceU8Inst)
    (hRows : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst)
    {c : Cfg} (hcfg : CfgOk c) {s : Udp X M P R AD} {q : Udp.Host.Run} {ups : List Up'}
    {n : Usize} (hs : Sim mem c s q ups n) (now : U64) (b : Bl)
    (facts : Udp.Host.Facts) (hset : facts.settings = { receiveBuffer := some c.cap })
    (hhosts : facts.hostAddresses = hostAddressesOf c)
    (htp : facts.sendTunnelPorts = Udp.noTunnelPorts)
    {T E : Nat}
    (hE : ∀ j sk, mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows j = ok (some sk) →
      sk.rx.len.val ≤ E)
    (hT : ∀ j sk, mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows j = ok (some sk) →
      sk.rx.tail.val ≤ T) :
    ∃ out w, (fictionet_layer_udp.Counted.Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32TupleSendRefusalTuple.arrive mem s now b).run = ok (out, w) ∧
      w ≤ arriveBound n.val (addrLen c) T E (fictionet_layer_udp.Counted.belowLen b) := by
  obtain ⟨out, returned⟩ := arrive_returns mem hM hP hRows hcfg hs now b
  obtain ⟨w, hw⟩ := (fictionet_layer_udp.Counted.Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32TupleSendRefusalTuple.arrive.erase mem s now b out).mp returned
  exact ⟨out, w, hw, (fictionet_layer_udp.Counted.Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32TupleSendRefusalTuple.arrive.work mem s now b hRows hs.count
    (addr4_le mem hs) (addr6_le mem hs) hE hT).run_le hw⟩

end StackWork.Udp
