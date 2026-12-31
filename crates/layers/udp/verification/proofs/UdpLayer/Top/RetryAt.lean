import UdpLayer.Lemmas.Sim.Deferred
import UdpLayer.Top.RowsOk

/-! # `retry_at` keeps the layer's relation and every send queue -/

open Aeneas Aeneas.Std Result fictionet_layer_udp UdpLayerSim UdpLayerRfc

set_option autoImplicit false

namespace UdpLayerTop

variable {X M P R AD : Type} {mem : memory.Memory X M P R AD}

theorem udp_retry_at (rows : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst) {c : Cfg} {s : Udp X M P R AD}
    {q : Udp.Host.Run} {ups : List Up'} {n : Usize} (sim : Sim mem c s q ups n) (now : U64) :
    ∃ s', Udp.retry_at mem s now = ok s' ∧ Sim mem c s' q ups n ∧
      ∀ i new, mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s'.rows i = ok (some new) →
        ∃ old, mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows i = ok (some old) ∧ new.tx = old.tx := by
  obtain ⟨s', run, retried, -⟩ := retry_at_spec rows sim.count now
  have sim' := retried.sim rows sim
  refine ⟨s', run, sim', fun i new read => ?_⟩
  obtain ⟨old, before, rewaits⟩ := (retried.rewaits rows).back (rows.inside sim'.count read) read
  exact ⟨old, before, rewaits.tx⟩

end UdpLayerTop
