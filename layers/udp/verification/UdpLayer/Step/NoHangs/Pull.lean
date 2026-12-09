import UdpLayer.Lemmas.NoHangs.Measure
import UdpLayer.Step.Pull

/-! # A record handed up lowers the work queued

`up_lowers`: `pull` hands a record up at `now`: a waiting IP error (`errs`
falls) or a refused send (`burst` falls), so `2 * burst + errs` falls.
`pull_not_taken`: UDP's `pull` never answers `Taken`. -/

open Aeneas Aeneas.Std Result fictionet_layer_udp UdpLayerRfc UdpQueue UdpLayerSim
open Machines Machines.Calls

set_option autoImplicit false

namespace UdpLayerNoHangs

variable {X M P R AD : Type} (mem : memory.Memory X M P R AD)

/-- UDP's pull. -/
abbrev udpPull (s : Udp X M P R AD) (now : U64) :=
  (Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32TupleSendRefusalTuple
    mem).pull s now

/-- A record `pull` hands up lowers `2 * burst + errs`. -/
theorem up_lowers
    (hM : Lawful mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst)
    (hRows : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst)
    {c : Cfg} {s s' : Udp X M P R AD} {q : Udp.Host.Run} {ups : List Up'} {n : Usize}
    (facts : Udp.Host.Facts) (hsendFacts : facts.sendFacts = sendFactsOf c)
    (hs : Sim mem c s q ups n) {now : U64} {x : Ab}
    (hpull : udpPull mem s now = ok (.Up x, s')) :
    2 * burst mem n s' + errs s' < 2 * burst mem n s + errs s := by
  obtain ⟨p, s'', hres⟩ := pull_sim mem hM hRows hs now facts hsendFacts
  have he := hpull.symm.trans hres.returns
  rw [Result.ok.injEq, Prod.mk.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  obtain ⟨_, q', hev⟩ := hres.after
  rw [burst_eq mem hRows hev.sim, burst_eq mem hRows hs, errs_eq mem hev.sim, errs_eq mem hs]
  exact hev.shrinks x rfl

/-- UDP's `pull` never answers `Taken`. -/
theorem pull_not_taken
    (hM : Lawful mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst)
    (hRows : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst)
    {c : Cfg} {s s' : Udp X M P R AD} {q : Udp.Host.Run} {ups : List Up'} {n : Usize}
    (facts : Udp.Host.Facts) (hsendFacts : facts.sendFacts = sendFactsOf c)
    (hs : Sim mem c s q ups n) {now : U64} :
    udpPull mem s now ≠ ok (.Taken, s') := by
  intro hpull
  obtain ⟨p, s'', hres⟩ := pull_sim mem hM hRows hs now facts hsendFacts
  have he := hpull.symm.trans hres.returns
  rw [Result.ok.injEq, Prod.mk.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  obtain ⟨_, _, hev⟩ := hres.after
  exact hev.not_taken rfl

end UdpLayerNoHangs
