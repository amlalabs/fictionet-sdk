import UdpLayer.Top.ResolutionFailed
import UdpLayer.Top.ResolutionPrepare
import UdpLayer.Top.ResolutionProgress
import LayerOnTime

/-! UDP's failure and waiting callbacks at the transport pair. -/

open Aeneas Aeneas.Std Result fictionet_layer_udp UdpLayerSim UdpLayerRfc
open Machines Machines.Calls Udp.Host

set_option autoImplicit false

namespace UdpLayerTop

variable {X M P R AD : Type} {mem : memory.Memory X M P R AD}

private theorem stable_resolution_failed {c : Cfg} {facts : Facts} {n : Usize}
    (metaLaw : Lawful mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst)
    (payload : Lawful mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst)
    (rows : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst)
    {s : Udp X M P R AD} {l h q tagged}
    (now : U64) (token : U128)
    (related : StableCallRel mem c facts n s l h q tagged) :
    ∃ next after tagged' es,
      Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.failed_v6 mem s now token = ok next ∧
      StableCallRel mem c facts n next (l ++ .notice (.failed token.val) :: es)
        (h ++ [.failed token.val]) after tagged' := by
  obtain ⟨next, after, tagged', es, run, advanced, _, noDebt⟩ := related.1.failed metaLaw payload rows now token
  refine ⟨next, after, tagged', es, run, advanced, ?_⟩
  intro empty
  apply noDebt
  cases slot : next.send_error with
  | none => rfl
  | some reason => rw [advanced.sim.errs, slot] at empty; cases empty

theorem udp_resolution_failed {c : Cfg} {facts : Facts} {n : Usize}
    (metaLaw : Lawful mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst)
    (payload : Lawful mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst)
    (rows : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst)
    {s : Udp X M P R AD} {h}
    (now : U64) (token : U128)
    (related : ∃ l q tagged, StableCallRel mem c facts n s l h q tagged) :
    ∃ next,
      Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.failed_v6 mem s now token = ok next ∧
      ∃ l q tagged, StableCallRel mem c facts n next l (h ++ [.failed token.val]) q tagged := by
  obtain ⟨_, _, _, related⟩ := related
  obtain ⟨next, after, tagged', _, run, kept⟩ := stable_resolution_failed metaLaw payload rows now token related
  exact ⟨next, run, _, after, tagged', kept⟩

/-- The notice and any refill are untimed, and the resulting UDP run is
recoverable at the same call. -/
theorem udp_resolution_failed_within {c : Cfg} {facts : Facts} {n : Usize}
    (metaLaw : Lawful mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst)
    (payload : Lawful mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst)
    (rows : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst)
    (sendFacts : facts.sendFacts = sendFactsOf c)
    {g : List (ResolutionEvent Msg)} {T : U64} {s : Udp X M P R AD} {h}
    (token : U128)
    (related : Within (fun s l h => ∃ q tagged, StableCallRel mem c facts n s l h q tagged)
      (formWithResolution Msg facts) g T s h) :
    ∃ next,
      Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.failed_v6 mem s T token = ok next ∧
      Within (fun s l h => ∃ q tagged, StableCallRel mem c facts n s l h q tagged)
        (formWithResolution Msg facts) g T next (h ++ [.failed token.val]) := by
  obtain ⟨_, ⟨_, _, related⟩, stamped⟩ := related
  obtain ⟨next, after, tagged', _, run, kept⟩ := stable_resolution_failed metaLaw payload rows T token related
  exact ⟨next, run, Within.grow stamped ⟨after, tagged', kept⟩
    (fun _ _ _ timed => nomatch timed) (fun _ => kept.1.recoverable rows sendFacts _)⟩

theorem udp_resolution_waiting {c : Cfg} {facts : Facts} {n : Usize}
    (metaLaw : Lawful mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst)
    (payload : Lawful mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst)
    (rows : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst)
    {s₀ s : Udp X M P R AD} {h₀ h} {now : U64} {hd : fictionet_core.layer.Header Rd}
    (token : U128)
    (before : ∃ l q tagged, StableCallRel mem c facts n s₀ l h₀ q tagged)
    (prepare : Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.prepare
      mem s₀ now = ok (some hd, s))
    (ipv6 : ∃ address, hd.requested.destination = .V6 address)
    (related : ∃ l q tagged, StableCallRel mem c facts n s l h q tagged) :
    ∃ marked deferred,
      Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.waiting_for_v6 mem s token =
        ok marked ∧
      Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.deferred mem marked now =
        ok deferred ∧
      ∃ l q tagged, StableCallRel mem c facts n deferred l
        (h ++ [.waiting token.val, .deferred (callTime now)]) q tagged := by
  obtain ⟨_, _, _, before, _⟩ := before
  obtain ⟨_, _, _, related, stable⟩ := related
  obtain ⟨_, family⟩ := ipv6
  obtain ⟨marked, deferred, q, tagged, wait, defer, after, preserved⟩ :=
    related.waiting_after_prepare before.sim metaLaw payload rows prepare family token
  exact ⟨marked, deferred, wait, defer, _, q, tagged, after, preserved stable⟩

#print axioms udp_resolution_failed
#print axioms udp_resolution_failed_within
#print axioms udp_resolution_waiting

end UdpLayerTop
