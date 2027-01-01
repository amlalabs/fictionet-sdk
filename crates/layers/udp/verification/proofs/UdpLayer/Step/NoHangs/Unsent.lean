import UdpLayer.Lemmas.NoHangs.Measure
import UdpLayer.Step.Prepare
import UdpLayer.Step.Unsent

/-! # An unsent datagram lowers the datagrams queued

`unsent_lowers`: `prepare` offers a datagram at `now` that the layer below can
never send (`Layer.unsent`): it is dropped (`burst` falls by one) and IP's
error waits for `pull` (`errs` is 1), so `2 * burst + errs` falls, and the
error waits after it. -/

open Aeneas Aeneas.Std Result fictionet_layer_udp UdpLayerRfc UdpQueue UdpLayerSim
open Machines Machines.Calls

set_option autoImplicit false

namespace UdpLayerNoHangs

variable {X M P R AD : Type} (mem : memory.Memory X M P R AD)

/-- A datagram `prepare` offers at `now` that `unsent` drops lowers
`2 * burst + errs`, and leaves an error waiting. -/
theorem unsent_lowers
    (hM : Lawful mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst)
    (hP : Lawful mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst)
    (hRows : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst)
    {c : Cfg} {s s1 s2 : Udp X M P R AD} {q : Udp.Host.Run} {ups : List Up'} {n : Usize}
    (facts : Udp.Host.Facts) (hsendFacts : facts.sendFacts = sendFactsOf c)
    (hs : Sim mem c s q ups n) {now : U64}
    {hd : fictionet_core.layer.Header Rd} {f : Nr}
    (hprep : Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.prepare mem s now =
      ok (some hd, s1))
    (hunsent : Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.unsent mem s1 now f =
      ok s2) :
    2 * burst mem n s2 + errs s2 < 2 * burst mem n s + errs s ∧ errs s2 = 1 := by
  obtain ⟨o, s1', hres⟩ := prepare_sim mem hM hP hRows hs now
  have hp := hprep.symm.trans hres.prepare
  rw [Result.ok.injEq, Prod.mk.injEq] at hp
  obtain ⟨rfl, rfl⟩ := hp
  obtain ⟨s2', hres2⟩ :=
    unsent_sim mem hM hP hRows hres.sim (hres.ready hd rfl).2 now f facts hsendFacts
  have he := hunsent.symm.trans hres2.returns
  rw [Result.ok.injEq] at he
  subst he
  obtain ⟨_, q2, hev⟩ := hres2.after
  have h1 : errs s2 = 1 := by unfold errs; obtain ⟨_, error⟩ := hev.error; rw [error]
  refine ⟨?_, h1⟩
  rw [burst_eq mem hRows hev.sim, burst_eq mem hRows hs, h1]
  have := hev.shrinks
  omega

end UdpLayerNoHangs
