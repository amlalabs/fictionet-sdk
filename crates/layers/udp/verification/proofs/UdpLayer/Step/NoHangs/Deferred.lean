import UdpLayer.Lemmas.NoHangs.Measure
import UdpLayer.Step.Prepare
import UdpLayer.Step.Deferred

/-! # A deferral lowers `free`

`deferred_lowers`: `prepare` offers a datagram at `now` and the layer below
defers it (`Layer.deferred`): it waits at `now` and no other datagram is ready
again, so `free` falls; the sends taken and the error waiting
are as they were. -/

open Aeneas Aeneas.Std Result fictionet_layer_udp UdpLayerRfc UdpQueue UdpLayerSim
open Machines Machines.Calls

set_option autoImplicit false

namespace UdpLayerNoHangs

variable {X M P R AD : Type} (mem : memory.Memory X M P R AD)

/-- A datagram `prepare` offers at `now` that the layer below defers lowers
`free` and keeps `burst` and `errs`. -/
theorem deferred_lowers
    (hM : Lawful mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst)
    (hP : Lawful mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst)
    (hRows : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst)
    {c : Cfg} {s s1 s' : Udp X M P R AD} {q : Udp.Host.Run} {ups : List Up'} {n : Usize}
    (hs : Sim mem c s q ups n) {now : U64} (hnow : now.val < U64.max)
    {hd : fictionet_core.layer.Header Rd}
    (hprep : Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.prepare mem s now =
      ok (some hd, s1))
    (hdef : Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.deferred mem s1 now =
      ok s') :
    free mem n now s' < free mem n now s ∧ burst mem n s' = burst mem n s ∧ errs s' = errs s := by
  obtain ⟨o, s1', hres⟩ := prepare_sim mem hM hP hRows hs now
  have hp := hprep.symm.trans hres.prepare
  rw [Result.ok.injEq, Prod.mk.injEq] at hp
  obtain ⟨rfl, rfl⟩ := hp
  obtain ⟨mid, retried, is⟩ := hres.kept
  obtain ⟨-, at_, sock, _, _, _, _, _, _, chosen, inside, read, queue, place, -⟩ := (hres.ready hd rfl).2
  have one : sock.waiting < sock.tx.len := (List.getElem?_eq_some_iff.1 place).1.trans_eq queue.len.symm
  obtain ⟨s'', run, sim, marks, -⟩ := deferred_sim mem hRows hres.sim now
  obtain rfl := Library.ok_inj (hdef.symm.trans run)
  have early : now < core.num.U64.MAX := by
    show now.val < core.num.U64.MAX.val
    simpa [core.num.U64.MAX, U64.max_eq, U64.rMax] using hnow
  obtain ⟨at_now, others, more⟩ := marks (chosen ▸ inside) early
  obtain ⟨new, wrote, more⟩ := more sock (chosen ▸ read)
  refine ⟨(free_lt hRows inside at_now read (chosen ▸ wrote) more one (chosen ▸ others)).trans_le ?_, ?_, ?_⟩
  · exact (congrArg (free mem n now) is).trans_le
      (show free mem n now mid ≤ _ from free_le_of_retried retried)
  · rw [burst_eq mem hRows sim, burst_eq mem hRows hs]
  · rw [errs_eq mem sim, errs_eq mem hs]

end UdpLayerNoHangs
