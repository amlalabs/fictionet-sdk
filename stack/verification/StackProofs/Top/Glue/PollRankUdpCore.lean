import Library
import StackProofs.Top.Glue.PollUdpEgressRank
import UdpLayer.Step.NoHangs.Emit
import UdpLayer.Step.NoHangs.Unsent
import UdpLayer.Step.NoHangs.Deferred
import UdpLayer.Step.NoHangs.Pull

/-! # UDP same-clock egress work and core layer step bounds

Lifts the UDP no-hang measure `(n + 1) * (2 * burst + errs) + free` across
every UDP layer operation executed during egress (`prepare`, `emit`, `unsent`,
`deferred`, `waiting_for_v6` followed by `deferred`, and `pull`), preserving
the reachable UDP simulation invariant `UdpLive`. -/

open Aeneas Aeneas.Std Result fictionet_layer_udp
open UdpLayerRfc UdpQueue UdpLayerSim UdpLayerNoHangs

set_option autoImplicit false

namespace StackGlue.Poll

variable {UM Meta Payload UdpRows Addresses : Type}

/-- Same-clock UDP egress work from `UdpLayerTop.udp_no_hangs` at fixed clock
`tick = stack.last_now` and row count `n`. -/
noncomputable def udpEgressWork
    (mem : memory.Memory UM Meta Payload UdpRows Addresses)
    (n : Usize) (tick : U64)
    (u : Udp UM Meta Payload UdpRows Addresses) : Nat :=
  (n.val + 1) * (2 * burst mem n u + errs u) + free mem n tick u

/-- Reachable UDP layer simulation invariant for a fixed configuration `c` and
row count `n`. -/
def UdpLive
    (mem : memory.Memory UM Meta Payload UdpRows Addresses)
    (c : Cfg) (n : Usize)
    (u : Udp UM Meta Payload UdpRows Addresses) : Prop :=
  ∃ q ups, Sim mem c u q ups n

section CoreSteps

variable (mem : memory.Memory UM Meta Payload UdpRows Addresses)

/-- `Udp.prepare` preserves `UdpLive` and never raises `udpEgressWork` at the
same clock `tick`. -/
theorem udp_prepare_egressWork_le
    (hM : Lawful mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst)
    (hRows : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst)
    {c : Cfg} {n : Usize} {tick : U64}
    {u u₁ : Udp UM Meta Payload UdpRows Addresses}
    {o : Option (fictionet_core.layer.Header Rd)}
    (live : UdpLive mem c n u)
    (hprep : Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare mem u tick =
      ok (o, u₁)) :
    UdpLive mem c n u₁ ∧ udpEgressWork mem n tick u₁ ≤ udpEgressWork mem n tick u := by
  obtain ⟨q, ups, hs⟩ := live
  obtain ⟨o', u₁', hres⟩ := prepare_sim mem hM hRows hs tick
  have eq := hprep.symm.trans hres.prepare
  rw [Result.ok.injEq, Prod.mk.injEq] at eq
  obtain ⟨rfl, rfl⟩ := eq
  refine ⟨⟨q, ups, hres.sim⟩, ?_⟩
  unfold udpEgressWork
  have hb : burst mem n u₁ = burst mem n u :=
    (burst_eq mem hRows hres.sim).trans (burst_eq mem hRows hs).symm
  have he : errs u₁ = errs u := (errs_eq mem hres.sim).trans (errs_eq mem hs).symm
  have hf : free mem n tick u₁ ≤ free mem n tick u := free_le_of_kept mem hRows hres.kept
  rw [hb, he]
  omega

/-- `Udp.prepare` followed by `Udp.emit` preserves `UdpLive` and strictly
lowers `udpEgressWork`. -/
theorem udp_emit_egressWork_lt
    (hM : Lawful mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst)
    (hRows : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst)
    {c : Cfg} {n : Usize} {tick : U64}
    {u u₁ u₂ : Udp UM Meta Payload UdpRows Addresses}
    {hd : fictionet_core.layer.Header Rd} {out out' : Slice U8}
    (facts : Udp.Host.Facts) (hsendFacts : facts.sendFacts = sendFactsOf c)
    (live : UdpLive mem c n u)
    (hprep : Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare mem u tick =
      ok (some hd, u₁))
    (hout : out.length = hd.len.val)
    (hemit : Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.emit mem u₁ tick out =
      ok (u₂, out')) :
    UdpLive mem c n u₂ ∧ udpEgressWork mem n tick u₂ < udpEgressWork mem n tick u := by
  obtain ⟨q, ups, hs⟩ := live
  have hlt := emit_lowers mem hM hRows facts hsendFacts hs hprep hout hemit
  obtain ⟨o', u₁', hres⟩ := prepare_sim mem hM hRows hs tick
  have hp := hprep.symm.trans hres.prepare
  rw [Result.ok.injEq, Prod.mk.injEq] at hp
  obtain ⟨rfl, rfl⟩ := hp
  obtain ⟨u₂', out₂, hres2⟩ :=
    emit_sim mem hRows hres.sim (hres.ready hd rfl).2 tick out hout facts hsendFacts
  have he := hemit.symm.trans hres2.returns
  rw [Result.ok.injEq, Prod.mk.injEq] at he
  obtain ⟨rfl, -⟩ := he
  obtain ⟨_, q₂, hev⟩ := hres2.after
  exact ⟨⟨q₂, ups, hev.sim⟩, lex_lt hlt (free_le mem n tick u₂)⟩

/-- `Udp.prepare` followed by `Udp.unsent` preserves `UdpLive` and strictly
lowers `udpEgressWork`. -/
theorem udp_unsent_egressWork_lt
    (hM : Lawful mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst)
    (hRows : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst)
    {c : Cfg} {n : Usize} {tick : U64}
    {u u₁ u₂ : Udp UM Meta Payload UdpRows Addresses}
    {hd : fictionet_core.layer.Header Rd} {why : Nr}
    (facts : Udp.Host.Facts) (hsendFacts : facts.sendFacts = sendFactsOf c)
    (live : UdpLive mem c n u)
    (hprep : Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare mem u tick =
      ok (some hd, u₁))
    (hunsent : Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.unsent mem u₁ tick why =
      ok u₂) :
    UdpLive mem c n u₂ ∧ udpEgressWork mem n tick u₂ < udpEgressWork mem n tick u := by
  obtain ⟨q, ups, hs⟩ := live
  have hlt := (unsent_lowers mem hM hRows facts hsendFacts hs hprep hunsent).1
  obtain ⟨o', u₁', hres⟩ := prepare_sim mem hM hRows hs tick
  have hp := hprep.symm.trans hres.prepare
  rw [Result.ok.injEq, Prod.mk.injEq] at hp
  obtain ⟨rfl, rfl⟩ := hp
  obtain ⟨u₂', hres2⟩ :=
    unsent_sim mem hRows hres.sim (hres.ready hd rfl).2 tick why facts hsendFacts
  have he := Library.ok_inj (hunsent.symm.trans hres2.returns)
  subst he
  obtain ⟨_, q₂, hev⟩ := hres2.after
  exact ⟨⟨q₂, ups, hev.sim⟩, lex_lt hlt (free_le mem n tick u₂)⟩

/-- `Udp.prepare` followed by `Udp.deferred` at `tick < U64.max` preserves
`UdpLive` and strictly lowers `udpEgressWork`. -/
theorem udp_deferred_egressWork_lt
    (hM : Lawful mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst)
    (hRows : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst)
    {c : Cfg} {n : Usize} {tick : U64}
    {u u₁ u₂ : Udp UM Meta Payload UdpRows Addresses}
    {hd : fictionet_core.layer.Header Rd}
    (live : UdpLive mem c n u)
    (hnow : tick.val < U64.max)
    (hprep : Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare mem u tick =
      ok (some hd, u₁))
    (hdef : Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.deferred mem u₁ tick =
      ok u₂) :
    UdpLive mem c n u₂ ∧ udpEgressWork mem n tick u₂ < udpEgressWork mem n tick u := by
  obtain ⟨q, ups, hs⟩ := live
  obtain ⟨hf, hb, he⟩ := deferred_lowers mem hM hRows hs hnow hprep hdef
  obtain ⟨o', u₁', hres⟩ := prepare_sim mem hM hRows hs tick
  have hp := hprep.symm.trans hres.prepare
  rw [Result.ok.injEq, Prod.mk.injEq] at hp
  obtain ⟨rfl, rfl⟩ := hp
  obtain ⟨u₂', hdef', hsim₂, -⟩ := deferred_sim mem hRows hres.sim tick
  have eq := Library.ok_inj (hdef.symm.trans hdef')
  subst eq
  refine ⟨⟨q, ups, hsim₂⟩, ?_⟩
  unfold udpEgressWork
  rw [hb, he]
  omega

/-- Ethernet IPv6 resolution path: `Udp.prepare`, then `Udp.waiting_for_v6`,
then `Udp.deferred` preserves `UdpLive` and strictly lowers `udpEgressWork`.
Reuses `udp_waiting_for_v6_preserves_egress_work`. -/
theorem udp_waiting_v6_deferred_egressWork_lt
    (hM : Lawful mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst)
    (hRows : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst)
    {c : Cfg} {n : Usize} {tick token : U64}
    {u u₁ u₁' u₂ : Udp UM Meta Payload UdpRows Addresses}
    {hd : fictionet_core.layer.Header Rd}
    (live : UdpLive mem c n u)
    (hnow : tick.val < U64.max)
    (hprep : Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare mem u tick =
      ok (some hd, u₁))
    (hwait : Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.waiting_for_v6 mem u₁ token =
      ok u₁')
    (hdef : Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.deferred mem u₁' tick =
      ok u₂) :
    UdpLive mem c n u₂ ∧ udpEgressWork mem n tick u₂ < udpEgressWork mem n tick u := by
  obtain ⟨q, ups, hs⟩ := live
  obtain ⟨o', u₁0, hres⟩ := prepare_sim mem hM hRows hs tick
  have hp := hprep.symm.trans hres.prepare
  rw [Result.ok.injEq, Prod.mk.injEq] at hp
  obtain ⟨rfl, rfl⟩ := hp
  have hsim₁ := hres.sim
  have hkept := hres.kept
  have hfresh := hres.fresh hd rfl
  obtain ⟨-, at', sock, met, pay, m, rest, -, -, hch, hatn, hsock, hv, -⟩ := (hres.ready hd rfl).2
  obtain ⟨u₁w, hwrote, hsim₁'⟩ := waiting_for_v6_sim mem hRows hsim₁ token
  have eqW := Library.ok_inj (hwait.symm.trans hwrote)
  subst eqW
  obtain ⟨hbW, heW, hfW⟩ := udp_waiting_for_v6_preserves_egress_work hRows hsim₁ hwait
  obtain ⟨u₁e, hwroteE, effect⟩ := waiting_for_v6_effect mem hRows u₁ token
  have eqE := Library.ok_inj (hwait.symm.trans hwroteE)
  subst eqE
  obtain ⟨u₂', hdef', hsim₂, hmarks⟩ := deferred_sim mem hRows hsim₁' tick
  have eqD := Library.ok_inj (hdef.symm.trans hdef')
  subst eqD
  have hne : sock.tx.len ≠ 0#usize := fun e => by
    have := hv.len; rw [e] at this; simp at this
  have hnowmax : tick ≠ core.num.U64.MAX := fun e => by
    have : tick.val = U64.max := by rw [e]; simp [core.num.U64.MAX, U64.max_eq, U64.rMax]
    omega
  have hchosenEq : u₁'.chosen = at' ∧ u₁'.deferred_at = u₁.deferred_at ∧
      ∃ sock1, mem.fictionet_corelayerRowsSelf_RowsSocketInst.row u₁'.rows at' = ok (some sock1) ∧
        sock1.tx.len ≠ 0#usize ∧ (sock1.deferred = true → u₁'.deferred_at = core.num.U64.MAX) := by
    rcases effect with ⟨rfl, -⟩ | ⟨sock0, selected0, fields, -, read⟩
    · refine ⟨hch, rfl, sock, by rw [← hch]; exact hsock, hne, ?_⟩
      intro hd1; rw [← hch] at hsock; exact hfresh sock hsock hd1
    · have hch' : u₁'.chosen = at' := by rw [fields]; exact hch
      have hda' : u₁'.deferred_at = u₁.deferred_at := by rw [fields]
      have sameSock : sock = sock0 := by
        rw [hch] at selected0
        have eqS := hsock.symm.trans selected0
        simpa only [Result.ok.injEq, Option.some.injEq] using eqS
      subst sameSock
      let waiting := if sock.tx.len = 0#usize then sock else { sock with wait_v6 := .Resolving token }
      have hrow' : mem.fictionet_corelayerRowsSelf_RowsSocketInst.row u₁'.rows at' = ok (some waiting) := by
        rw [read, ite_eq_left hch.symm]
      have htx : waiting.tx.len ≠ 0#usize := by unfold waiting; split <;> exact hne
      have hdef' : waiting.deferred = true → u₁'.deferred_at = core.num.U64.MAX := by
        intro hd1
        have : sock.deferred = true := by unfold waiting at hd1; split at hd1 <;> exact hd1
        rw [hda']
        exact hfresh sock (by rw [hch]; exact hsock) this
      exact ⟨hch', hda', waiting, hrow', htx, hdef'⟩
  obtain ⟨hch', -, sock1, hsock1, hne1, hfresh1⟩ := hchosenEq
  obtain ⟨hda, hother, hchosen⟩ := hmarks (by rw [hch']; exact hatn) hnow
  rw [hch'] at hother hchosen
  have hfree2 : free mem n tick u₂ < free mem n tick u₁' := by
    have hsock2 := hchosen sock1 hsock1
    refine free_lt mem (j := at'.val) ?_ ⟨hatn, sock1, by rw [idx_of_val]; exact hsock1, hne1, ?_⟩ ?_
    · rintro j ⟨hjn, sock2, hrow2, hne2, hnd2⟩
      by_cases e : idx n j hjn = at'
      · rw [e, hsock2] at hrow2
        simp only [Result.ok.injEq, Option.some.injEq] at hrow2
        subst hrow2
        exact absurd ⟨rfl, hda⟩ hnd2
      · rw [hother _ e] at hrow2
        refine ⟨hjn, sock2, hrow2, hne2, fun h => hnd2 ⟨h.1, hda⟩⟩
    · rintro ⟨hd1, hd2⟩
      exact hnowmax (hd2.symm.trans (hfresh1 hd1))
    · rintro ⟨hjn, sock2, hrow2, -, hnd2⟩
      rw [idx_of_val, hsock2] at hrow2
      simp only [Result.ok.injEq, Option.some.injEq] at hrow2
      subst hrow2
      exact hnd2 ⟨rfl, hda⟩
  have hfreeLt : free mem n tick u₂ < free mem n tick u :=
    Nat.lt_of_lt_of_le (hfW ▸ hfree2) (free_le_of_kept mem hRows hkept)
  have hb : burst mem n u₂ = burst mem n u :=
    (burst_eq mem hRows hsim₂).trans (burst_eq mem hRows hs).symm
  have he : errs u₂ = errs u := (errs_eq mem hsim₂).trans (errs_eq mem hs).symm
  refine ⟨⟨q, ups, hsim₂⟩, ?_⟩
  unfold udpEgressWork
  rw [hb, he]
  omega

/-- A single `Udp.pull` preserves `UdpLive`, never raises `udpEgressWork`, and
strictly lowers it whenever a report is handed up. -/
theorem udp_pull_once_egressWork
    (hM : Lawful mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst)
    (hRows : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst)
    {c : Cfg} {n : Usize} {tick : U64}
    {u u' : Udp UM Meta Payload UdpRows Addresses}
    {p : fictionet_core.layer.Pulled Ab}
    (facts : Udp.Host.Facts) (hsendFacts : facts.sendFacts = sendFactsOf c)
    (live : UdpLive mem c n u)
    (hpull : udpPull mem u tick = ok (p, u')) :
    UdpLive mem c n u' ∧
    udpEgressWork mem n tick u' ≤ udpEgressWork mem n tick u ∧
    (∀ x, p = .Up x → udpEgressWork mem n tick u' < udpEgressWork mem n tick u) := by
  obtain ⟨q, ups, hs⟩ := live
  obtain ⟨p', u'', hres⟩ := pull_sim mem hM hRows hs tick facts hsendFacts
  have eq := hpull.symm.trans hres.returns
  rw [Result.ok.injEq, Prod.mk.injEq] at eq
  obtain ⟨rfl, rfl⟩ := eq
  obtain ⟨es, q', hsteps⟩ := hres.after
  cases p with
  | Taken => exact (hsteps.not_taken rfl).elim
  | Up x =>
    have hlt : 2 * burst mem n u' + errs u' < 2 * burst mem n u + errs u := by
      rw [burst_eq mem hRows hsteps.sim, burst_eq mem hRows hs,
        errs_eq mem hsteps.sim, errs_eq mem hs]
      exact hsteps.shrinks x rfl
    have hwork : udpEgressWork mem n tick u' < udpEgressWork mem n tick u :=
      lex_lt hlt (free_le mem n tick u')
    exact ⟨⟨q', _, hsteps.sim⟩, Nat.le_of_lt hwork, fun _ _ => hwork⟩
  | Nothing =>
    obtain ⟨-, hqq⟩ := hsteps.nothingRun rfl
    subst q'
    have hkept := hsteps.nothing rfl
    have hb : burst mem n u' = burst mem n u :=
      (burst_eq mem hRows hsteps.sim).trans (burst_eq mem hRows hs).symm
    have he : errs u' = errs u := (errs_eq mem hsteps.sim).trans (errs_eq mem hs).symm
    have hf : free mem n tick u' ≤ free mem n tick u := free_le_of_kept mem hRows hkept
    refine ⟨⟨q, _, hsteps.sim⟩, ?_, fun _ h => by cases h⟩
    unfold udpEgressWork
    rw [hb, he]
    omega

end CoreSteps

#print axioms udp_prepare_egressWork_le
#print axioms udp_emit_egressWork_lt
#print axioms udp_unsent_egressWork_lt
#print axioms udp_deferred_egressWork_lt
#print axioms udp_waiting_v6_deferred_egressWork_lt
#print axioms udp_pull_once_egressWork

end StackGlue.Poll
