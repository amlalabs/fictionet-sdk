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
    (related : ∃ l q tagged, StableCallRel mem c facts n s l h q tagged) :
    ∃ next,
      Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.failed_v6 mem s now token = ok next ∧
      ∃ l q tagged, StableCallRel mem c facts n next l (h ++ [.failed token.val]) q tagged := by
  obtain ⟨_, _, _, related, _⟩ := related
  obtain ⟨next, q, tagged, _, run, after, _, noDebt⟩ := related.failed rows now token
  refine ⟨next, run, _, q, tagged, after, ?_⟩
  intro empty
  apply noDebt
  cases slot : next.send_error with
  | none => rfl
  | some reason => rw [after.sim.errs, slot] at empty; cases empty

theorem udp_resolution_waiting {c : Cfg} {facts : Facts} {n : Usize}
    (metaLaw : Lawful mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst)
    (rows : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst)
    {s₀ s : Udp X M P R AD} {h₀ h} {now : U64} {hd : fictionet_core.layer.Header Rd}
    (token : U64)
    (before : ∃ l q tagged, StableCallRel mem c facts n s₀ l h₀ q tagged)
    (prepare : Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare
      mem s₀ now = ok (some hd, s))
    (ipv6 : ∃ address, hd.requested.destination = .V6 address)
    (related : ∃ l q tagged, StableCallRel mem c facts n s l h q tagged) :
    ∃ marked deferred,
      Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.waiting_for_v6 mem s token =
        ok marked ∧
      Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.deferred mem marked now =
        ok deferred ∧
      ∃ l q tagged, StableCallRel mem c facts n deferred l
        (h ++ [.waiting token.val, .deferred (callTime now)]) q tagged := by
  obtain ⟨_, _, _, before, _⟩ := before
  obtain ⟨_, _, _, related, stable⟩ := related
  obtain ⟨_, family⟩ := ipv6
  obtain ⟨marked, deferred, q, tagged, wait, defer, after, preserved⟩ :=
    related.waiting_after_prepare before.sim metaLaw rows prepare family token
  exact ⟨marked, deferred, wait, defer, _, q, tagged, after, preserved stable⟩

#print axioms udp_resolution_failed
#print axioms udp_resolution_waiting

end UdpLayerTop
