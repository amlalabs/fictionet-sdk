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
  (Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32LeadingSendRefusalTuple
    mem).pull s now

/-- The rank of the UDP report drain, in terms of the native send queues and
the pending error slot. -/
noncomputable def pullRank (n : Usize) (s : Udp X M P R AD) : Nat :=
  2 * burst mem n s + errs s

/-- A report keeps the UDP invariant and lowers the drain's rank. -/
theorem up_preserves_and_lowers
    (hM : Lawful mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst)
    (hP : Lawful mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst)
    (hRows : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst)
    {c : Cfg} {s s' : Udp X M P R AD} {q : Udp.Host.Run} {ups : List Up'} {n : Usize}
    (facts : Udp.Host.Facts) (hsendFacts : facts.sendFacts = sendFactsOf c)
    (hs : Sim mem c s q ups n) {now : U64} {x : Ab}
    (hpull : udpPull mem s now = ok (.Up x, s')) :
    (∃ q', Sim mem c s' q' (ups ++ [.record x]) n) ∧
      pullRank mem n s' < pullRank mem n s := by
  obtain ⟨p, s'', hres⟩ := pull_sim mem hM hP hRows hs now facts hsendFacts
  have he := hpull.symm.trans hres.returns
  rw [Result.ok.injEq, Prod.mk.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  obtain ⟨_, q', hev⟩ := hres.after
  change (∃ q', Sim mem c s' q' (ups ++ [.record x]) n) ∧
    2 * burst mem n s' + errs s' < 2 * burst mem n s + errs s
  refine ⟨⟨q', hev.sim⟩, ?_⟩
  rw [burst_eq mem hRows hev.sim, burst_eq mem hRows hs, errs_eq mem hev.sim, errs_eq mem hs]
  exact hev.shrinks x rfl

/-- A record `pull` hands up lowers `2 * burst + errs`. -/
theorem up_lowers
    (hM : Lawful mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst)
    (hP : Lawful mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst)
    (hRows : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst)
    {c : Cfg} {s s' : Udp X M P R AD} {q : Udp.Host.Run} {ups : List Up'} {n : Usize}
    (facts : Udp.Host.Facts) (hsendFacts : facts.sendFacts = sendFactsOf c)
    (hs : Sim mem c s q ups n) {now : U64} {x : Ab}
    (hpull : udpPull mem s now = ok (.Up x, s')) :
    2 * burst mem n s' + errs s' < 2 * burst mem n s + errs s :=
  (up_preserves_and_lowers mem hM hP hRows facts hsendFacts hs hpull).2

/-- UDP's `pull` never answers `Taken`. -/
theorem pull_not_taken
    (hM : Lawful mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst)
    (hP : Lawful mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst)
    (hRows : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst)
    {c : Cfg} {s s' : Udp X M P R AD} {q : Udp.Host.Run} {ups : List Up'} {n : Usize}
    (facts : Udp.Host.Facts) (hsendFacts : facts.sendFacts = sendFactsOf c)
    (hs : Sim mem c s q ups n) {now : U64} :
    udpPull mem s now ≠ ok (.Taken, s') := by
  intro hpull
  obtain ⟨p, s'', hres⟩ := pull_sim mem hM hP hRows hs now facts hsendFacts
  have he := hpull.symm.trans hres.returns
  rw [Result.ok.injEq, Prod.mk.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  obtain ⟨_, _, hev⟩ := hres.after
  exact hev.not_taken rfl

end UdpLayerNoHangs
