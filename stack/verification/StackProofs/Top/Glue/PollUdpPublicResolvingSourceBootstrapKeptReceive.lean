import StackProofs.Top.Glue.PollUdpPublicResolvingSourceBootstrapEgressFrame
import StackProofs.Top.Glue.PollUdpPublicResolvingSourceIngressArrivalNative

/-! # Arrivals

An arrival writes a receive queue only, so every record and every send queue stays. This
holds for a datagram to a socket that has the permission as for any other. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec UdpEffect

set_option autoImplicit false

namespace StackGlue.Poll

variable {UM U P Rows Addr : Type}
local notation "UdpTakes" mem =>
  Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32TupleSendRefusalTuple mem
local notation "UdpState" => Udp UM U P Rows Addr
variable {mem : memory.Memory UM U P Rows Addr} {n : Usize} {u u' : Udp UM U P Rows Addr} {entries : List BootstrapUdpTracked}

theorem bootstrapUdp_arrive (storage : UdpStorageLaws mem) (table : BootstrapUdpTable mem n u entries)
    (plain : UdpTxPlain mem u) {now : U64} {record : Bl} {answer : UdpEffect.TakeArrival}
    (reads : ∀ slot sock, mem.fictionet_corelayerRowsSelf_RowsSocketInst.row u.rows slot = ok (some sock) →
      ∃ es met pay, UdpTxView mem sock.rx es met pay)
    (run : (UdpTakes mem).arrive u now record = ok (answer, u')) :
    BootstrapUdpTable mem n u' entries ∧ UdpTxPlain mem u' := by
  have laws := storage.rows
  obtain ⟨gain, fate⟩ := udp_arrival_fate_of_run storage reads run
  cases fate with
  | queued _ _ access => exact bootstrapUdp_rx_written laws table plain access _
  | full _ _ access => exact bootstrapUdp_rx_written laws table plain access _
  | bad _ | noRow _ | control _ => exact bootstrapUdp_same laws table plain rfl rfl

#print axioms bootstrapUdp_arrive

end StackGlue.Poll
