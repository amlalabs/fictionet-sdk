import UdpWork.Prepare
import UdpWork.Emit
import UdpLayer.Step.Prepare
import UdpLayer.Lemmas.Sim.Deferred
import StackWork.Udp.Bounds

/-! # The work of UDP's sending calls: `prepare` and `emit`

Under the layer's invariant, `prepare` returns, and each call's counted run
takes at most its bound: `n` rows, `emit`'s buffer of `L` octets. -/

open Aeneas Aeneas.Std Result Counted fictionet_layer_udp UdpLayerSim UdpLayerRfc UdpQueue

set_option autoImplicit false

namespace StackWork.Udp

variable {X M P R AD : Type} (mem : memory.Memory X M P R AD)

/-- Under `Sim`, `clear_deferred`'s counted run keeps the row count. -/
theorem clear_deferred_count (hRows : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst)
    {c : Cfg} {s : Udp X M P R AD} {q : Udp.Host.Run} {ups : List Up'} {n : Usize}
    (hs : Sim mem c s q ups n) :
    ∀ s1 w, (fictionet_layer_udp.Counted.Udp.clear_deferred mem s).run = ok (s1, w) →
      mem.fictionet_corelayerRowsSelf_RowsSocketInst.count s1.rows = ok n := by
  intro s1 w h
  have hd := fictionet_layer_udp.Counted.Udp.clear_deferred.down mem s
  unfold Counted.Down at hd
  obtain ⟨s', hout⟩ := clear_deferred_spec mem hRows hs
  have := (hd s1 w h).symm.trans hout.clear
  rw [ok.injEq] at this
  subst this
  exact hout.sim.count

theorem udp_prepare_work
    (hM : Lawful mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst)
    (hRows : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst)
    {c : Cfg} {s : Udp X M P R AD} {q : Udp.Host.Run} {ups : List Up'} {n : Usize}
    (hs : Sim mem c s q ups n) (now : U64) :
    ∃ out w, (fictionet_layer_udp.Counted.Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare mem s now).run = ok (out, w) ∧ w ≤ prepareBound n.val := by
  obtain ⟨o, s1, hout⟩ := prepare_sim mem hM hRows hs now
  obtain ⟨w, hw⟩ := (fictionet_layer_udp.Counted.Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare.erase mem s now (o, s1)).mp hout.prepare
  refine ⟨(o, s1), w, hw, ?_⟩
  exact (fictionet_layer_udp.Counted.Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare.work mem s now hs.count (clear_deferred_count mem hRows hs)).run_le hw

theorem udp_emit_work {c : Cfg} {s : Udp X M P R AD} {q : Udp.Host.Run} {ups : List Up'}
    {n : Usize} (hs : Sim mem c s q ups n) (now : U64) (out : Slice U8) :
    Bounded (fictionet_layer_udp.Counted.Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.emit mem s now out) (emitBound n.val out.length) := by
  refine (fictionet_layer_udp.Counted.Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.emit.work mem s now out hs.count).mono ?_
  unfold emitBound
  bound_le

end StackWork.Udp
