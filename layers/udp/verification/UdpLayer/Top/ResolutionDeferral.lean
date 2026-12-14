import UdpLayer.Inv.CallRel
import UdpLayer.Step.Deferred
import LayerDeferred

/-! UDP deferral changes scheduling without changing the pending sends. -/

open Aeneas Aeneas.Std Result fictionet_layer_udp UdpLayerSim
open Machines Machines.Calls Udp.Host

set_option autoImplicit false

namespace UdpLayerTop

private theorem ResolutionCallRel.with_deferral_flags {X M P R AD : Type}
    {mem : memory.Memory X M P R AD} {c : Cfg} {facts : Facts} {n : Usize}
    {s next : Udp X M P R AD} {l h q tagged}
    (related : ResolutionCallRel mem c facts n s l h q tagged)
    (rows : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst)
    (sim : Sim mem c next q.udp (ups h) n)
    (deferred : Usize → Socket M P → Bool)
    (sees : ∀ i, i.val < n.val →
      mem.fictionet_corelayerRowsSelf_RowsSocketInst.row next.rows i = (do
        let row ← mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows i
        ok (row.map fun sock => { sock with deferred := deferred i sock }))) :
    ResolutionCallRel mem c facts n next l h q tagged := by
  have original {i nextSock} (inside : i.val < n.val)
      (slot : mem.fictionet_corelayerRowsSelf_RowsSocketInst.row next.rows i = ok (some nextSock)) :
      ∃ sock, mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows i = ok (some sock) ∧
        nextSock = { sock with deferred := deferred i sock } := by
    obtain ⟨old, _, access⟩ := rows.law.agree s.rows i
    rw [sees i inside, access.row, bind_ok] at slot
    cases old with
    | none => cases Library.ok_inj slot
    | some sock => exact ⟨sock, access.row, (Option.some.inj (Library.ok_inj slot)).symm⟩
  refine { related with sim, heads := ?_, fifo := ?_, tagPresent := ?_, emptyReady := ?_ }
  · intro i sock inside slot waiting
    obtain ⟨before, read, rfl⟩ := original inside slot
    exact related.heads i before inside read waiting
  · intro i sock inside slot
    obtain ⟨before, read, rfl⟩ := original inside slot
    exact row_deferred_congr (related.fifo i before inside read) (deferred i before)
  · intro entry present
    obtain ⟨inside, sock, read⟩ := related.tagPresent entry present
    refine ⟨inside, { sock with deferred := deferred entry.1 sock }, ?_⟩
    rw [sees entry.1 inside, read, bind_ok, Option.map_some]
  · intro i sock inside slot empty
    obtain ⟨before, read, rfl⟩ := original inside slot
    exact related.emptyReady i before inside read empty

theorem ResolutionCallRel.unblocked {X M P R AD : Type}
    {mem : memory.Memory X M P R AD} {c : Cfg} {facts : Facts} {n : Usize}
    {s : Udp X M P R AD} {l h q tagged}
    (related : ResolutionCallRel mem c facts n s l h q tagged)
    (rows : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst) :
    ∃ next,
      Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.unblocked mem s = ok next ∧
      ResolutionCallRel mem c facts n next l h q tagged := by
  unfold Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.unblocked
  by_cases quiet : s.deferred_at = core.num.U64.MAX
  · exact ⟨s, by simp [quiet], related⟩
  · obtain ⟨next, cleared⟩ := clear_deferred_spec mem rows related.sim
    refine ⟨next, by simp [quiet, cleared.clear],
      related.with_deferral_flags rows cleared.sim (fun _ _ => false) ?_⟩
    intro i inside
    obtain ⟨slot, _, access⟩ := rows.law.agree s.rows i
    rw [access.row, bind_ok]
    cases slot with
    | none => exact (cleared.rows i inside).1 access.row
    | some sock => exact (cleared.rows i inside).2 sock access.row

theorem ResolutionCallRel.deferred {X M P R AD : Type}
    {mem : memory.Memory X M P R AD} {c : Cfg} {facts : Facts} {n : Usize}
    {s : Udp X M P R AD} {l h q tagged}
    (related : ResolutionCallRel mem c facts n s l h q tagged)
    (rows : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst) (now : U64) :
    ∃ next,
      Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.deferred mem s now = ok next ∧
      ResolutionCallRel mem c facts n next l (h ++ [.deferred (callTime now)]) q tagged := by
  obtain ⟨next, run, sim, marks⟩ := deferred_sim mem rows related.sim now
  have kept := related.kept.deferred (fun _ => rfl) (now := callTime now)
  have sameUp := ups_deferred h (callTime now)
  have lifted : ResolutionCallRel mem c facts n s l (h ++ [.deferred (callTime now)]) q tagged := by
    refine { related with kept, sim := ?_, fifo := ?_ }
    · rw [sameUp]
      exact related.sim
    · intro i sock inside read
      rw [sameUp]
      exact related.fifo i sock inside read
  have after : Sim mem c next q.udp (ups (h ++ [.deferred (callTime now)])) n := by
    rw [sameUp]
    exact sim
  by_cases active : ((s.chosen < n) && (now < core.num.U64.MAX)) = true
  · have activeFacts := active
    simp only [Bool.and_eq_true, decide_eq_true_eq] at activeFacts
    have earlier : now.val < U64.max := by
      have value : now.val < core.num.U64.MAX.val := activeFacts.2
      simpa [core.num.U64.MAX, U64.max_eq, U64.rMax] using value
    obtain ⟨_, others, selected⟩ := marks activeFacts.1 earlier
    refine ⟨next, run, lifted.with_deferral_flags rows after
      (fun i sock => if i = s.chosen then true else sock.deferred) ?_⟩
    intro i inside
    by_cases chosen : i = s.chosen
    · subst i
      obtain ⟨slot, write, access⟩ := rows.law.agree s.rows s.chosen
      rw [access.row, bind_ok]
      cases slot with
      | some sock =>
        simpa only [Option.map_some, ↓reduceIte] using selected sock access.row
      | none =>
        have unchanged := rows.none_back s.rows s.chosen write access.row_mut
        unfold Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.deferred Udp.deferred_chosen at run
        rw [related.sim.count, bind_ok, ite_eq_left active, access.row_mut, bind_ok,
          uncurry_apply_pair, unchanged] at run
        obtain ⟨actualRows, readRows, result⟩ := Library.bind_eq_ok.mp run
        obtain rfl := Library.ok_inj readRows
        obtain ⟨turn, _, result⟩ := Library.bind_eq_ok.mp result
        split at result <;> obtain rfl := Library.ok_inj result <;> exact access.row
    · rw [others i chosen]
      obtain ⟨slot, _, access⟩ := rows.law.agree s.rows i
      rw [access.row, bind_ok]
      cases slot <;> simp [chosen]
  · refine ⟨next, run, lifted.with_deferral_flags rows after (fun _ sock => sock.deferred) ?_⟩
    unfold Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.deferred Udp.deferred_chosen at run
    rw [related.sim.count, bind_ok, ite_eq_right active] at run
    obtain rfl := (Library.ok_inj run).symm
    intro i _
    obtain ⟨slot, _, access⟩ := rows.law.agree s.rows i
    rw [show ({ s with chosen := core.num.Usize.MAX } : Udp X M P R AD).rows = s.rows from rfl,
      access.row, bind_ok]
    cases slot <;> rfl

#print axioms ResolutionCallRel.unblocked
#print axioms ResolutionCallRel.deferred

end UdpLayerTop
