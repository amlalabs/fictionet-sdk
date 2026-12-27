import UdpLayer.Lemmas.NoHangs.Measure
import UdpLayer.Step.Prepare

/-! # `prepare` offers nothing while an error waits

`errs_of_prepare_some`: `prepare` offers a datagram only while no IP SEND
error waits for `pull` (`errs` is 0). -/

open Aeneas Aeneas.Std Result fictionet_layer_udp UdpLayerRfc UdpQueue UdpLayerSim
open Machines Machines.Calls

set_option autoImplicit false

namespace UdpLayerNoHangs

variable {X M P R AD : Type} (mem : memory.Memory X M P R AD)

/-- A datagram `prepare` offers comes from a state with no error waiting. -/
theorem errs_of_prepare_some
    (hM : Lawful mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst)
    (hRows : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst)
    {c : Cfg} {s s1 : Udp X M P R AD} {q : Udp.Host.Run} {ups : List Up'} {n : Usize}
    (hs : Sim mem c s q ups n) {now : U64} {hd : fictionet_core.layer.Header Rd}
    (hprep : Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare mem s now =
      ok (some hd, s1)) :
    errs s = 0 := by
  obtain ⟨o, s1', hres⟩ := prepare_sim mem hM hRows hs now
  have hp := hprep.symm.trans hres.prepare
  rw [Result.ok.injEq, Prod.mk.injEq] at hp
  obtain ⟨rfl, rfl⟩ := hp
  have hse := (hres.ready hd rfl).2.1
  rw [hres.send_error] at hse
  unfold errs
  rw [hse]

end UdpLayerNoHangs
