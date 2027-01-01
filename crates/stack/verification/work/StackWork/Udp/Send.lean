import UdpWork.Emit
import UdpLayer.Step.Prepare
import UdpLayer.Top.OptionsFew
import StackWork.Udp.Bounds
import StackWork.Udp.SendQueues

/-! # The work of UDP's sending calls: `prepare` and `emit`

Under the layer's invariant, `prepare` returns, and each call's counted run
takes at most its bound: `n` rows, `emit`'s buffer of `L` octets, and each send
queue at most `E` datagrams in `T` octets. -/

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
  obtain ⟨_, ran, each⟩ := clear_deferred_spec hRows hs.count
  obtain rfl := Library.ok_inj (ran.symm.trans ((fictionet_layer_udp.Counted.Udp.clear_deferred.erase mem s s1).2 ⟨w, h⟩))
  exact each.count.trans hs.count

theorem udp_prepare_work
    (hM : Lawful mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst)
    (hP : Lawful mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst)
    (hRows : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst)
    {c : Cfg} {s : Udp X M P R AD} {q : Udp.Host.Run} {ups : List Up'} {n : Usize}
    (hs : Sim mem c s q ups n) (now : U64) :
    ∃ out w, (fictionet_layer_udp.Counted.Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.prepare mem s now).run = ok (out, w) ∧ w ≤ prepareBound n.val := by
  obtain ⟨o, s1, hout⟩ := prepare_sim mem hM hP hRows hs now
  obtain ⟨w, hw⟩ := (fictionet_layer_udp.Counted.Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.prepare.erase mem s now (o, s1)).mp hout.prepare
  refine ⟨(o, s1), w, hw, ?_⟩
  exact (fictionet_layer_udp.Counted.Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.prepare.work mem s now hs.count (clear_deferred_count mem hRows hs)).run_le hw

theorem udp_emit_work
    (hP : Lawful mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst)
    (hRows : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst)
    {c : Cfg} {s : Udp X M P R AD} {q : Udp.Host.Run} {ups : List Up'}
    {n : Usize} (hs : Sim mem c s q ups n) (now : U64) (out : Slice U8) {E T : Nat}
    (hE : ∀ j sk, mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows j = ok (some sk) →
      sk.tx.len.val ≤ E)
    (hT : ∀ j sk p, mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows j = ok (some sk) →
      mem.coreconvertAsRefSelf_PayloadSliceU8Inst.as_ref sk.tx.payload = ok p → p.length ≤ T) :
    Bounded (fictionet_layer_udp.Counted.Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.emit mem s now out) (emitBound n.val out.length E T) := by
  exact fictionet_layer_udp.Counted.Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.emit.work mem s now out
    (send_queues mem hP hRows (queues_within mem hRows hs hT) hE) hs.count fun sock _ _ row waits => by
      obtain ⟨_, _, access⟩ := hRows.law.agree s.rows s.chosen
      obtain ⟨rfl, -⟩ := Library.ok_pair_inj (access.row_mut.symm.trans row)
      exact UdpLayerTop.options_few hRows hs access.row waits

end StackWork.Udp
