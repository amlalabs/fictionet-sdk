import UdpLayer.Top.ResolutionClose
import UdpLayer.Top.ResolutionDeferral
import UdpLayer.Top.ResolutionWaiting
import UdpLayer.Step.Prepare

/-! Sender selection and the prepared socket's resolution callback. -/

open Aeneas Aeneas.Std Result fictionet_layer_udp UdpLayerSim UdpLayerRfc
open Machines Machines.Calls Udp.Host

set_option autoImplicit false

namespace UdpLayerTop

variable {X M P R AD : Type} {mem : memory.Memory X M P R AD}

theorem ResolutionCallRel.selected {c : Cfg} {facts : Facts} {n : Usize}
    {s next : Udp X M P R AD} {l h q tagged} {now : U64}
    (related : ResolutionCallRel mem c facts n s l h q tagged)
    (rows : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst)
    (sim : Sim mem c next q.udp (ups h) n)
    (kept : SelectKept mem s next n now) :
    ResolutionCallRel mem c facts n next l h q tagged := by
  refine related.same_send_queues ?_ related.run related.kept sim related.agrees rfl
  rcases kept with ⟨sameRows, _⟩ | ⟨_, _, _, readback⟩
  · rw [sameRows]
    exact SameSendQueues.refl rows s.rows
  · intro i
    by_cases inside : i.val < n.val
    · obtain ⟨old, _, access⟩ := rows.law.agree s.rows i
      obtain ⟨absent, present⟩ := readback i inside
      cases old with
      | none => exact .inl ⟨access.row, absent access.row⟩
      | some old => exact .inr ⟨old, { old with deferred := false },
          access.row, present old access.row, rfl, rfl⟩
    · have past := Nat.le_of_not_gt inside
      exact .inl ⟨rows.past s.rows n i related.sim.count past, rows.past next.rows n i sim.count past⟩

theorem ResolutionCallRel.prepare {c : Cfg} {facts : Facts} {n : Usize}
    {s : Udp X M P R AD} {l h q tagged}
    (related : ResolutionCallRel mem c facts n s l h q tagged)
    (metaLaw : Lawful mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst)
    (rows : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst) (now : U64) :
    ∃ header next, PrepareOut mem s now c q.udp (ups h) n header next ∧
      ResolutionCallRel mem c facts n next l h q tagged := by
  obtain ⟨header, next, prepared⟩ := prepare_sim mem metaLaw rows related.sim now
  exact ⟨header, next, prepared, related.selected rows prepared.sim prepared.kept⟩

theorem ResolutionCallRel.waiting_after_prepare {c : Cfg} {facts : Facts} {n : Usize}
    {s next : Udp X M P R AD} {l h q tagged} {now : U64} {header : fictionet_core.layer.Header Rd}
    (related : ResolutionCallRel mem c facts n next l h q tagged)
    {q₀ : Run} {up₀ : List Up'} (before : Sim mem c s q₀ up₀ n)
    (metaLaw : Lawful mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst)
    (rows : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst)
    (run : Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare mem s now =
      ok (some header, next)) (token : U64) :
    ∃ marked deferred after tagged',
      Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.waiting_for_v6 mem next token =
        ok marked ∧
      Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.deferred mem marked now =
        ok deferred ∧
      ResolutionCallRel mem c facts n deferred (l ++ [.notice (.waiting token.val)])
        (h ++ [.waiting token.val, .deferred (callTime now)]) after tagged' := by
  obtain ⟨chosen, selected, prepared⟩ := prepare_sim mem metaLaw rows before now
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj (prepared.prepare.symm.trans run))
  obtain ⟨_, at_, sock, _, _, packet, rest, _, _, chosenRow, _, read, view, _⟩ := (prepared.ready header rfl).2
  have nonempty : sock.tx.len ≠ 0#usize := by
    intro empty
    have length := view.len
    rw [empty] at length
    simp at length
  rw [← chosenRow] at read
  obtain ⟨marked, after, tagged', waitRun, waiting⟩ := related.waiting rows read nonempty token
  obtain ⟨deferred, deferRun, finished⟩ := waiting.deferred rows now
  exact ⟨marked, deferred, after, tagged', waitRun, deferRun,
    by simpa only [List.append_assoc, List.singleton_append] using finished⟩

#print axioms ResolutionCallRel.prepare
#print axioms ResolutionCallRel.waiting_after_prepare

end UdpLayerTop
