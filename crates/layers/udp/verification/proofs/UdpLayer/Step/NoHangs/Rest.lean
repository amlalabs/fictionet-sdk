import UdpLayer.Step.NoHangs.Pull
import UdpLayer.Step.Prepare
import UdpLayer.Step.Wake

/-! # A rest asks for no poll at once

`rest_wake`: when `prepare` offers nothing at `now` and `pull` hands nothing
up, every queued datagram waits, so the wake is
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
    (hP : Lawful mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst)
    (hRows : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst)
    {c : Cfg} {s s1 s2 : Udp X M P R AD} {q : Udp.Host.Run} {ups : List Up'} {n : Usize}
    (facts : Udp.Host.Facts) (hsendFacts : facts.sendFacts = sendFactsOf c)
    (hs : Sim mem c s q ups n) {now : U64}
    (hprep : Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.prepare mem s now =
      ok (none, s1))
    (hpull : udpPull mem s1 now = ok (.Nothing, s2)) {w : U64}
    (hw : Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.wake mem s2 = ok w) :
    w = core.num.U64.MAX ∨ w.val = U64.max - 1 := by
  obtain ⟨o, s1', hres⟩ := prepare_sim mem hM hP hRows hs now
  have hp := hprep.symm.trans hres.prepare
  rw [Result.ok.injEq, Prod.mk.injEq] at hp
  obtain ⟨rfl, rfl⟩ := hp
  obtain ⟨free, -, all⟩ := hres.idle rfl s2 hpull
  obtain ⟨p, s2', hres2⟩ := pull_sim mem hM hP hRows hres.sim now facts hsendFacts
  have he := hpull.symm.trans hres2.returns
  rw [Result.ok.injEq, Prod.mk.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  obtain ⟨_, q', hev⟩ := hres2.after
  obtain ⟨w', out⟩ := wake_sim mem hRows hev.sim
  obtain rfl := Library.ok_inj (hw.symm.trans out.call)
  have all : AllWait mem s2.rows n := by
    cases hev.nothing rfl with
    | kept => exact all
    | cleared deferred past _ =>
      exact ((hres.deferred_at (hres.send_error ▸ free)).elim deferred fun at_now => past at_now.symm).elim
  exact or_iff_not_imp_left.2 fun more => (out.deferred all more).at_deferral

end UdpLayerNoHangs
