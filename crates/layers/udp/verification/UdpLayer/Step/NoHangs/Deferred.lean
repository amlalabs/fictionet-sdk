import UdpLayer.Lemmas.NoHangs.Measure
import UdpLayer.Step.Prepare
import UdpLayer.Step.Deferred

/-! # A deferral lowers `free`

`deferred_lowers`: `prepare` offers a datagram at `now` and the layer below
defers it (`Layer.deferred`): the row it came from is deferred at `now` and no
other row is freed, so `free` falls; the sends taken and the error waiting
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
    (hRows : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst)
    {c : Cfg} {s s1 s' : Udp X M P R AD} {q : Udp.Host.Run} {ups : List Up'} {n : Usize}
    (hs : Sim mem c s q ups n) {now : U64} (hnow : now.val < U64.max)
    {hd : fictionet_core.layer.Header Rd}
    (hprep : Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare mem s now =
      ok (some hd, s1))
    (hdef : Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.deferred mem s1 now =
      ok s') :
    free mem n now s' < free mem n now s ∧ burst mem n s' = burst mem n s ∧ errs s' = errs s := by
  obtain ⟨o, s1', hres⟩ := prepare_sim mem hM hRows hs now
  have hp := hprep.symm.trans hres.prepare
  rw [Result.ok.injEq, Prod.mk.injEq] at hp
  obtain ⟨rfl, rfl⟩ := hp
  have hsim1 := hres.sim
  have hkept := hres.kept
  have hfresh := hres.fresh hd rfl
  obtain ⟨-, at', sock, met, pay, m, rest, -, -, hch, hatn, hsock, hv, -⟩ := (hres.ready hd rfl).2
  obtain ⟨s'', hdef', hsim', hmarks⟩ := deferred_sim mem hRows hsim1 now
  have hdef'' := hdef.symm.trans hdef'
  rw [Result.ok.injEq] at hdef''
  subst hdef''
  obtain ⟨hda, hother, hchosen⟩ := hmarks (by rw [hch]; exact hatn) hnow
  rw [hch] at hother hchosen hfresh
  have hne : sock.tx.len ≠ 0#usize := fun e => by
    have := hv.len; rw [e] at this; simp at this
  have hnowmax : now ≠ core.num.U64.MAX := fun e => by
    have : now.val = U64.max := by rw [e]; simp [core.num.U64.MAX, U64.max_eq, U64.rMax]
    omega
  have hfree1 : free mem n now s' < free mem n now s1 := by
    have hsock' := hchosen sock hsock
    refine free_lt mem (j := at'.val) ?_ ⟨hatn, sock, by rw [idx_of_val]; exact hsock, hne, ?_⟩ ?_
    · rintro j ⟨hjn, sock2, hrow2, hne2, hnd2⟩
      by_cases e : idx n j hjn = at'
      · rw [e, hsock'] at hrow2
        simp only [Result.ok.injEq, Option.some.injEq] at hrow2
        subst hrow2
        exact absurd ⟨rfl, hda⟩ hnd2
      · rw [hother _ e] at hrow2
        refine ⟨hjn, sock2, hrow2, hne2, fun h => hnd2 ⟨h.1, hda⟩⟩
    · rintro ⟨hd1, hd2⟩
      exact hnowmax (hd2.symm.trans (hfresh sock hsock hd1))
    · rintro ⟨hjn, sock2, hrow2, -, hnd2⟩
      rw [idx_of_val, hsock'] at hrow2
      simp only [Result.ok.injEq, Option.some.injEq] at hrow2
      subst hrow2
      exact hnd2 ⟨rfl, hda⟩
  refine ⟨Nat.lt_of_lt_of_le hfree1 (free_le_of_kept mem hRows hkept), ?_, ?_⟩
  · rw [burst_eq mem hRows hsim', burst_eq mem hRows hs]
  · rw [errs_eq mem hsim', errs_eq mem hs]

end UdpLayerNoHangs
