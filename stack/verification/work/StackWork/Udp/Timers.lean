import UdpWork.Calls
import FictionetLayerUdpCounted.Udp_Insts_Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal_deferred
import FictionetLayerUdpCounted.Udp_Insts_Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal_unsent
import UdpLayer.Step.Wake
import UdpLayer.Step.Deferred
import StackWork.Udp.Bounds

/-! # The work of UDP's timer calls: `wake`, `unblocked`, `deferred`, `set_sizes`

Under the layer's invariant (`Sim`, its `n` rows), each call returns, and its
counted run takes at most the bound of `Bounds`. -/

open Aeneas Aeneas.Std Result Counted fictionet_layer_udp UdpLayerSim

set_option autoImplicit false

namespace StackWork.Udp

variable {X M P R AD : Type} (mem : memory.Memory X M P R AD)

theorem udp_wake_work (hRows : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst)
    {c : Cfg} {s : Udp X M P R AD} {q : Udp.Host.Run} {ups : List Up'} {n : Usize}
    (hs : Sim mem c s q ups n) :
    ∃ out w, (fictionet_layer_udp.Counted.Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.wake mem s).run = ok (out, w) ∧ w ≤ wakeBound n.val := by
  obtain ⟨w0, hw0⟩ := wake_sim mem hRows hs
  obtain ⟨w, hw⟩ := (fictionet_layer_udp.Counted.Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.wake.erase mem s w0).mp hw0.call
  refine ⟨w0, w, hw, Nat.le_trans ((fictionet_layer_udp.Counted.Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.wake.work mem s hs.count).run_le hw) ?_⟩
  unfold wakeBound
  bound_le

theorem udp_unblocked_work (hRows : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst)
    {c : Cfg} {s : Udp X M P R AD} {q : Udp.Host.Run} {ups : List Up'} {n : Usize}
    (hs : Sim mem c s q ups n) :
    ∃ out w, (fictionet_layer_udp.Counted.Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.unblocked mem s).run = ok (out, w) ∧ w ≤ unblockedBound n.val := by
  obtain ⟨s', hok, -⟩ := unblocked_sim mem hRows hs
  obtain ⟨w, hw⟩ := (fictionet_layer_udp.Counted.Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.unblocked.erase mem s s').mp hok
  refine ⟨s', w, hw, Nat.le_trans ((fictionet_layer_udp.Counted.Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.unblocked.work mem s hs.count).run_le hw) ?_⟩
  unfold unblockedBound
  bound_le

theorem udp_deferred_work (hRows : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst)
    {c : Cfg} {s : Udp X M P R AD} {q : Udp.Host.Run} {ups : List Up'} {n : Usize}
    (hs : Sim mem c s q ups n) (now : U64) :
    ∃ out w, (fictionet_layer_udp.Counted.Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.deferred mem s now).run = ok (out, w) ∧ w ≤ deferredBound := by
  obtain ⟨s', hok, -⟩ := deferred_sim mem hRows hs now
  obtain ⟨w, hw⟩ := (fictionet_layer_udp.Counted.Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.deferred.erase mem s now s').mp hok
  refine ⟨s', w, hw, Nat.le_trans ((fictionet_layer_udp.Counted.Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.deferred.bounded mem s now).run_le hw) ?_⟩
  unfold deferredBound
  bound_le

theorem udp_set_sizes_work {s : Udp X M P R AD} {n : Usize}
    (hc : mem.fictionet_corelayerRowsSelf_RowsSocketInst.count s.rows = ok n)
    (size4 size6 : Usize) :
    Bounded (fictionet_layer_udp.Counted.Udp.set_sizes mem s size4 size6) (setSizesBound n.val) := by
  refine (fictionet_layer_udp.Counted.Udp.set_sizes.work mem s size4 size6 hc).mono ?_
  unfold setSizesBound
  bound_le

theorem udp_unsent_work (s : Udp X M P R AD) (now : U64) (why : fictionet_interface_datagrams.SendRefusal) :
    Bounded (fictionet_layer_udp.Counted.Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.unsent mem s now why) unsentBound :=
  (fictionet_layer_udp.Counted.Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.unsent.bounded mem s now why).mono (by unfold unsentBound; bound_le)

end StackWork.Udp
