import UdpLayer.Step.NoHangs.Pull
import UdpLayer.Step.Prepare
import UdpLayer.Step.Wake

/-! # A rest asks for no poll at once

`rest_wake`: when `prepare` offers nothing at `now` and `pull` hands nothing
up, every send queue is empty or deferred at `now`, so the wake is
`U64.MAX` (nothing queued) or `U64.MAX - 1` (the layer below decides): never a
time that has come. -/

open Aeneas Aeneas.Std Result fictionet_layer_udp UdpLayerRfc UdpQueue UdpLayerSim
open Machines Machines.Calls

set_option autoImplicit false

namespace UdpLayerNoHangs

variable {X M P R AD : Type} (mem : memory.Memory X M P R AD)

/-- After a poll that found nothing, the wake is `U64.MAX` or `U64.MAX - 1`. -/
theorem rest_wake
    (hM : Lawful mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst)
    (hRows : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst)
    {c : Cfg} {s s1 s2 : Udp X M P R AD} {q : Udp.Host.Run} {ups : List Up'} {n : Usize}
    (facts : Udp.Host.Facts) (hsendFacts : facts.sendFacts = sendFactsOf c)
    (hs : Sim mem c s q ups n) {now : U64}
    (hprep : Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare mem s now =
      ok (none, s1))
    (hpull : udpPull mem s1 now = ok (.Nothing, s2)) {w : U64}
    (hw : Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.wake mem s2 = ok w) :
    w = core.num.U64.MAX ∨ w.val = U64.max - 1 := by
  obtain ⟨o, s1', hres⟩ := prepare_sim mem hM hRows hs now
  have hp := hprep.symm.trans hres.prepare
  rw [Result.ok.injEq, Prod.mk.injEq] at hp
  obtain ⟨rfl, rfl⟩ := hp
  obtain ⟨-, -, hall⟩ := hres.idle rfl s2 hpull
  obtain ⟨p, s2', hres2⟩ := pull_sim mem hM hRows hres.sim now facts hsendFacts
  have he := hpull.symm.trans hres2.returns
  rw [Result.ok.injEq, Prod.mk.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  obtain ⟨_, q', hev⟩ := hres2.after
  have hall2 : ∀ i sock, i.val < n.val →
      mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s2.rows i = ok (some sock) →
      sock.tx.len = 0#usize ∨ (s2.deferred_at ≠ core.num.U64.MAX ∧ sock.deferred = true) := by
    rcases hev.nothing rfl with ⟨hrows, hda⟩ | ⟨-, hnow1, -, hrel⟩
    · intro i sock hi h
      rw [hrows] at h
      rw [hda]
      rcases hall i sock hi h with h0 | ⟨-, hne, hd⟩
      · exact Or.inl h0
      · exact Or.inr ⟨hne, hd⟩
    · intro i sock hi h
      obtain ⟨o, _, hrowAt⟩ := hRows.law.agree s1.rows i
      have hro := hrowAt.row
      cases o with
      | none =>
        rw [(hrel i hi).1 hro] at h
        simp at h
      | some sock0 =>
        rw [(hrel i hi).2 sock0 hro, Result.ok.injEq, Option.some.injEq] at h
        subst h
        rcases hall i sock0 hi hro with h0 | ⟨hda, -, -⟩
        · exact Or.inl h0
        · exact absurd hda.symm hnow1
  obtain ⟨w', hwo⟩ := wake_sim mem hRows hev.sim
  have hww := hw.symm.trans hwo.call
  rw [Result.ok.injEq] at hww
  subst hww
  by_cases hmax : w = core.num.U64.MAX
  · exact Or.inl hmax
  · exact Or.inr (hwo.deferred hall2 hmax).at_deferral

end UdpLayerNoHangs
