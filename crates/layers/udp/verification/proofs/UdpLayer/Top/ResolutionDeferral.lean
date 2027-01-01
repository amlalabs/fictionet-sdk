import LayerDeferred
import UdpLayer.Step.Deferred
import UdpLayer.Top.ResolutionSameSends

/-! UDP deferral changes scheduling without changing the pending sends. -/

open Aeneas Aeneas.Std Result fictionet_layer_udp UdpLayerSim
open Machines Machines.Calls Udp.Host

set_option autoImplicit false

namespace UdpLayerTop

theorem ResolutionCallRel.unblocked {X M P R AD : Type}
    {mem : memory.Memory X M P R AD} {c : Cfg} {facts : Facts} {ledger : Ledger facts} {n : Usize}
    {s : Udp X M P R AD} {l h q tagged}
    (related : ResolutionCallRel mem c ledger n s l h q tagged)
    (rows : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst) :
    ∃ next,
      Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.unblocked mem s = ok next ∧
      ResolutionCallRel mem c ledger n next l h q tagged := by
  obtain ⟨next, run, sim, each⟩ := unblocked_sim mem rows related.sim
  exact ⟨next, run, related.rewaits rows each sim⟩

theorem ResolutionCallRel.deferred {X M P R AD : Type}
    {mem : memory.Memory X M P R AD} {c : Cfg} {facts : Facts} {ledger : Ledger facts} {n : Usize}
    {s : Udp X M P R AD} {l h q tagged}
    (related : ResolutionCallRel mem c ledger n s l h q tagged)
    (rows : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst) (now : U64) :
    ∃ next,
      Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.deferred mem s now = ok next ∧
      ResolutionCallRel mem c ledger n next l (h ++ [.deferred (callTime now)]) q tagged := by
  obtain ⟨next, run, sim, _, each⟩ := deferred_sim mem rows related.sim now
  have waits := related.rewaits rows each sim
  exact ⟨next, run, waits.same_send_queues (SameSendQueues.refl rows next.rows) 
    (List.append_nil l ▸ ledger.extend [.deferred (callTime now)] waits.held (.nil rfl) rfl rfl .nil .nil) (by rw [ups_deferred]; exact waits.sim) waits.agrees rfl⟩

#print axioms ResolutionCallRel.unblocked
#print axioms ResolutionCallRel.deferred

end UdpLayerTop
