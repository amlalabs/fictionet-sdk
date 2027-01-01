import UdpLayer.Lemmas.NoHangs.Measure
import UdpLayer.Step.Prepare
import UdpLayer.Step.Emit

/-! # An emit lowers the datagrams queued

`emit_lowers`: `prepare` offers a datagram at `now` and `emit` writes it: one
send fewer is queued (`burst`), so `2 * burst + errs` falls. -/

open Aeneas Aeneas.Std Result fictionet_layer_udp UdpLayerRfc UdpQueue UdpLayerSim
open Machines Machines.Calls

set_option autoImplicit false

namespace UdpLayerNoHangs

variable {X M P R AD : Type} (mem : memory.Memory X M P R AD)

/-- A datagram `prepare` offers at `now` that `emit` writes lowers
`2 * burst + errs`. -/
theorem emit_lowers
    (hM : Lawful mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst)
    (hP : Lawful mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst)
    (hRows : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst)
    {c : Cfg} {s s1 s2 : Udp X M P R AD} {q : Udp.Host.Run} {ups : List Up'} {n : Usize}
    (facts : Udp.Host.Facts) (hsendFacts : facts.sendFacts = sendFactsOf c)
    (hs : Sim mem c s q ups n) {now : U64}
    {hd : fictionet_core.layer.Header Rd} {out out' : Slice U8}
    (hprep : Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.prepare mem s now =
      ok (some hd, s1))
    (hout : out.length = hd.len.val)
    (hemit : Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.emit mem s1 now out =
      ok (s2, out')) :
    2 * burst mem n s2 + errs s2 < 2 * burst mem n s + errs s := by
  obtain ⟨o, s1', hres⟩ := prepare_sim mem hM hP hRows hs now
  have hp := hprep.symm.trans hres.prepare
  rw [Result.ok.injEq, Prod.mk.injEq] at hp
  obtain ⟨rfl, rfl⟩ := hp
  obtain ⟨s2', out2, hres2⟩ :=
    emit_sim mem hM hP hRows hres.sim (hres.ready hd rfl).2 now out hout facts hsendFacts
  have he := hemit.symm.trans hres2.returns
  rw [Result.ok.injEq, Prod.mk.injEq] at he
  obtain ⟨rfl, -⟩ := he
  obtain ⟨_, q2, hev⟩ := hres2.after
  have h2 := errs_le s2
  rw [burst_eq mem hRows hev.sim, burst_eq mem hRows hs]
  have := hev.shrinks
  omega

end UdpLayerNoHangs
