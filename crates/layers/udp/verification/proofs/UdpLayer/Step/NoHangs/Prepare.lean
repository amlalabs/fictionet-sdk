import UdpLayer.Lemmas.NoHangs.Measure
import UdpLayer.Step.Prepare

/-! # `prepare` offers nothing while an error waits

`errs_of_prepare_some`: `prepare` offers a datagram only while no IP SEND
error waits for `pull` (`errs` is 0). `free_of_prepare_some`: and the datagram
does not wait (`free` is not 0). -/

open Aeneas Aeneas.Std Result fictionet_layer_udp UdpLayerRfc UdpQueue UdpLayerSim
open Machines Machines.Calls

set_option autoImplicit false

namespace UdpLayerNoHangs

variable {X M P R AD : Type} (mem : memory.Memory X M P R AD)

/-- A datagram `prepare` offers comes from a state with no error waiting. -/
theorem errs_of_prepare_some
    (hM : Lawful mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst)
    (hP : Lawful mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst)
    (hRows : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst)
    {c : Cfg} {s s1 : Udp X M P R AD} {q : Udp.Host.Run} {ups : List Up'} {n : Usize}
    (hs : Sim mem c s q ups n) {now : U64} {hd : fictionet_core.layer.Header Rd}
    (hprep : Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.prepare mem s now =
      ok (some hd, s1)) :
    errs s = 0 := by
  obtain ⟨o, s1', hres⟩ := prepare_sim mem hM hP hRows hs now
  have hp := hprep.symm.trans hres.prepare
  rw [Result.ok.injEq, Prod.mk.injEq] at hp
  obtain ⟨rfl, rfl⟩ := hp
  have none_ := hres.send_error.symm.trans (hres.ready hd rfl).2.1
  rw [errs, none_]

/-- A datagram `prepare` offers comes from one that holds a datagram ready to go. -/
theorem free_of_prepare_some
    (hM : Lawful mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst)
    (hP : Lawful mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst)
    (hRows : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst)
    {c : Cfg} {s s1 : Udp X M P R AD} {q : Udp.Host.Run} {ups : List Up'} {n : Usize}
    (hs : Sim mem c s q ups n) {now : U64} {hd : fictionet_core.layer.Header Rd}
    (hprep : Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.prepare mem s now =
      ok (some hd, s1)) :
    0 < free mem n now s := by
  obtain ⟨o, s1', hres⟩ := prepare_sim mem hM hP hRows hs now
  have hp := hprep.symm.trans hres.prepare
  rw [Result.ok.injEq, Prod.mk.injEq] at hp
  obtain ⟨rfl, rfl⟩ := hp
  obtain ⟨mid, retried, is⟩ := hres.kept
  obtain ⟨-, at_, sock, _, _, _, _, _, _, -, inside, read, queue, place, -⟩ := (hres.ready hd rfl).2
  have one : sock.waiting.val < sock.tx.len.val := (List.getElem?_eq_some_iff.1 place).1.trans_eq queue.len.symm
  refine Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le ?_ (size_le_total (size := ready now s1.deferred_at) inside read))
    (?_ : free mem n now s1 ≤ _)
  · unfold ready
    split <;> omega
  · exact (congrArg (free mem n now) is).trans_le
      (show free mem n now mid ≤ _ from free_le_of_retried retried)

end UdpLayerNoHangs
