import UdpLayer.Top.ResolutionFailed
import UdpLayer.Top.ResolutionPrepare

/-! UDP's failure and waiting callbacks at the transport pair. -/

open Aeneas Aeneas.Std Result fictionet_layer_udp UdpLayerSim UdpLayerRfc
open Machines Machines.Calls Udp.Host

set_option autoImplicit false

namespace UdpLayerTop

variable {X M P R AD : Type} {mem : memory.Memory X M P R AD}

theorem udp_resolution_failed {c : Cfg} {facts : Facts} {n : Usize}
    (rows : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst)
    {s : Udp X M P R AD} {h}
    (now token : U64)
    (related : ∃ l q tagged, ResolutionCallRel mem c facts n s l h q tagged) :
    ∃ next,
      Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.failed_v6 mem s now token = ok next ∧
      ∃ l q tagged, ResolutionCallRel mem c facts n next l (h ++ [.failed token.val]) q tagged := by
  obtain ⟨_, _, _, related⟩ := related
  obtain ⟨next, q, tagged, _, run, after, _, _⟩ := related.failed rows now token
  exact ⟨next, run, _, q, tagged, after⟩

theorem udp_resolution_waiting {c : Cfg} {facts : Facts} {n : Usize}
    (metaLaw : Lawful mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst)
    (rows : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst)
    {s₀ s : Udp X M P R AD} {h₀ h} {now : U64} {hd : fictionet_core.layer.Header Rd}
    (token : U64)
    (before : ∃ l q tagged, ResolutionCallRel mem c facts n s₀ l h₀ q tagged)
    (prepare : Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare
      mem s₀ now = ok (some hd, s))
    (related : ∃ l q tagged, ResolutionCallRel mem c facts n s l h q tagged) :
    ∃ marked deferred,
      Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.waiting_for_v6 mem s token =
        ok marked ∧
      Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.deferred mem marked now =
        ok deferred ∧
      ∃ l q tagged, ResolutionCallRel mem c facts n deferred l
        (h ++ [.waiting token.val, .deferred (callTime now)]) q tagged := by
  obtain ⟨_, _, _, before⟩ := before
  obtain ⟨_, _, _, related⟩ := related
  obtain ⟨marked, deferred, q, tagged, wait, defer, after⟩ :=
    related.waiting_after_prepare before.sim metaLaw rows prepare token
  exact ⟨marked, deferred, wait, defer, _, q, tagged, after⟩

#print axioms udp_resolution_failed
#print axioms udp_resolution_waiting

end UdpLayerTop
