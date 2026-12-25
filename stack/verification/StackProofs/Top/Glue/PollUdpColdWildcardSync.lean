import StackProofs.Top.Glue.PollUdpColdWildcardPendingSync

/-! # Native `InterfaceOf.sync_sockets_slow` with a cold UDP wildcard queued

The sync writes the settings and checks every queued source again. The wildcard
stays at its row and index, also when it no longer fits: its pull refuses it. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec
open scoped UdpLayerRfc

set_option autoImplicit false

namespace StackGlue.Poll

section ColdWildcardSync

variable {UM U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr
private abbrev uRowsWcSy (mem : memory.Memory UM U P Rows Addr) :=
  mem.fictionet_corelayerRowsSelf_RowsSocketInst

/-- Native `Layer.unblocked` preserves `ColdWildcardTableState` (in `.unchecked`
or `.syncedHeld`) directly via `clear_deferred_loop_spec`. -/
theorem ColdWildcardTableState.unblocked_step
    {mem : memory.Memory UM U P Rows Addr} {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    {s : UdpState} {l : List RetainedUdpEvent} {h : List UdpPullHistoryItem}
    {q : RunWithConfig} {tagged : List (Usize × Udp.Host.PendingSend)}
    {occ : ColdWildcardOccurrence} {pos : Nat} {phase : ColdWildcardPhase}
    {wcLog : List ColdWildcardEvent}
    (hRows : RowsLawful (uRowsWcSy mem))
    (hPhase : phase = .unchecked ∨ phase = .syncedHeld)
    (st : ColdWildcardTableState mem c₀ facts₀ n s l h q tagged occ pos phase wcLog) :
    ∃ s', Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.unblocked mem s = ok s' ∧
      ColdWildcardTableState mem c₀ facts₀ n s' l h q tagged occ pos phase wcLog ∧
      s'.send_error = s.send_error := by
  have rows := udpRowsOkOfLawful hRows
  unfold Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.unblocked
  by_cases quiet : s.deferred_at = core.num.U64.MAX
  · exact ⟨s, by simp [quiet], st, rfl⟩
  · obtain ⟨rows', cl⟩ := clear_deferred_loop_spec mem rows n n.val 0#usize s.rows (by simp) (by scalar_tac) st.body.count
    let next : UdpState := { s with rows := rows', deferred_at := core.num.U64.MAX }
    have hClear : Udp.clear_deferred mem s = ok next := by unfold Udp.clear_deferred; simp [st.body.count, cl.loop, next]
    have hRowSome : ∀ {i sk}, i.val < n.val → (uRowsWcSy mem).row rows' i = ok (some sk) →
        ∃ sock, (uRowsWcSy mem).row s.rows i = ok (some sock) ∧ sk = { sock with deferred := false } := by
      intro i sk hi hR
      obtain ⟨old, _, acc⟩ := rows.law.agree s.rows i
      cases old with
      | none => rw [(cl.after i (by scalar_tac) hi).1 acc.row] at hR; cases Library.ok_inj hR
      | some sock =>
        rw [(cl.after i (by scalar_tac) hi).2 sock acc.row] at hR
        exact ⟨sock, acc.row, (Option.some.inj (Library.ok_inj hR)).symm⟩
    have hRowNone : ∀ {i}, i.val < n.val → (uRowsWcSy mem).row rows' i = ok none →
        (uRowsWcSy mem).row s.rows i = ok none := by
      intro i hi hR
      obtain ⟨old, _, acc⟩ := rows.law.agree s.rows i
      cases old with
      | none => exact acc.row
      | some sock => rw [(cl.after i (by scalar_tac) hi).2 sock acc.row] at hR; cases Library.ok_inj hR
    have body' : ColdWildcardBody mem (cfgWithLive c₀ q.live) next q.res (ups (projectUdpHistory h)) n tagged occ pos phase :=
      { slotLt := st.body.slotLt, config := st.body.config, bootstrapMode := st.body.bootstrapMode,
        ephemeral := st.body.ephemeral, count := cl.row_count, slots := cl.slots.trans st.body.slots,
        ports := fun p => by
          rw [st.body.ports p]; constructor
          · rintro ⟨i, sk, hb, rfl⟩
            exact ⟨i, { sk with deferred := false }, ⟨hb.lt, (cl.after i (by scalar_tac) hb.lt).2 sk hb.row, hb.bound⟩, rfl⟩
          · rintro ⟨i, sk, hb, rfl⟩
            obtain ⟨orig, hOrig, rfl⟩ := hRowSome hb.lt hb.row
            exact ⟨i, orig, ⟨hb.lt, hOrig, hb.bound⟩, rfl⟩,
        nodup := st.body.nodup,
        apart := fun i j si sj hi hj hRi hRj hPi hPj hNe => by
          obtain ⟨oi, hOi, rfl⟩ := hRowSome hi hRi; obtain ⟨oj, hOj, rfl⟩ := hRowSome hj hRj
          exact st.body.apart i j oi oj hi hj hOi hOj hPi hPj hNe,
        heldPorts := st.body.heldPorts,
        errs := by rcases hPhase with rfl | rfl <;> exact st.body.errs,
        sentBound := st.body.sentBound, perm := st.body.perm, far := st.body.far,
        boot := ⟨st.body.boot.mode, fun p => by
            rw [st.body.boot.ports p]; constructor
            · rintro ⟨i, sk, hb, rfl⟩
              exact ⟨i, { sk with deferred := false },
                ⟨hb.lt, (cl.after i (by scalar_tac) hb.lt).2 sk hb.row, hb.bound, hb.acquiring, hb.boot⟩, rfl⟩
            · rintro ⟨i, sk, hb, rfl⟩
              obtain ⟨orig, hOrig, rfl⟩ := hRowSome hb.lt hb.row
              exact ⟨i, orig, ⟨hb.lt, hOrig, hb.bound, hb.acquiring, hb.boot⟩, rfl⟩,
          fun i sk hi hR hAcq => by
            obtain ⟨orig, hOrig, rfl⟩ := hRowSome hi hR
            have hb := st.body.boot.acquiring i orig hi hOrig hAcq
            exact ⟨hb.port_ne, hb.address, hb.remote⟩⟩,
        agrees := st.body.agrees, queueMap := st.body.queueMap,
        headsOther := fun i sk hi hne hR hTxNe => by
          obtain ⟨orig, hOrig, rfl⟩ := hRowSome hi hR; exact st.body.headsOther i orig hi hne hOrig hTxNe,
        headAtSlot := fun sk hR => by
          obtain ⟨orig, hOrig, rfl⟩ := hRowSome st.body.slotLt hR
          rcases hPhase with rfl | rfl <;> exact st.body.headAtSlot orig hOrig,
        emptyRow := fun i hi hN => st.body.emptyRow i hi (hRowNone hi hN),
        fifoOther := fun i sk hi hne hR => by
          obtain ⟨orig, hOrig, rfl⟩ := hRowSome hi hR
          have r0 := st.body.fifoOther i orig hi hne hOrig
          obtain ⟨esR, metR, payR, hrq⟩ := r0.rx
          exact ⟨r0.handle, ⟨esR, metR, payR, ⟨hrq.view, hrq.cap, hrq.datagrams, hrq.unbound, hrq.held⟩⟩, r0.tx⟩,
        fifoAtSlot := by
          obtain ⟨orig, hOrig, hAt⟩ := st.body.fifoAtSlot
          refine ⟨{ orig with deferred := false }, (cl.after occ.slot (by scalar_tac) st.body.slotLt).2 orig hOrig, ?_⟩
          have liftRx : ∀ {sc}, ColdWildcardRow mem (cfgWithLive c₀ q.live) q.res.udp (ups (projectUdpHistory h))
              occ pos sc orig (pendingAtRow occ.slot tagged) →
              ColdWildcardRow mem (cfgWithLive c₀ q.live) q.res.udp (ups (projectUdpHistory h))
              occ pos sc { orig with deferred := false } (pendingAtRow occ.slot tagged) := fun r0 => by
            obtain ⟨esR, metR, payR, hrq⟩ := r0.rx
            exact ⟨r0.handle, ⟨esR, metR, payR, ⟨hrq.view, hrq.cap, hrq.datagrams, hrq.unbound, hrq.held⟩⟩, r0.tx⟩
          rcases hPhase with rfl | rfl
          · exact liftRx hAt
          · exact ⟨hAt.1, liftRx hAt.2⟩,
        tailsReady := st.body.tailsReady,
        tagPresent := fun e he => by
          obtain ⟨hi, orig, hOrig⟩ := st.body.tagPresent e he
          exact ⟨hi, { orig with deferred := false }, (cl.after e.1 (by scalar_tac) hi).2 orig hOrig⟩,
        emptyReady := fun i sk hi hR h0 => by
          obtain ⟨orig, hOrig, rfl⟩ := hRowSome hi hR; exact st.body.emptyReady i orig hi hOrig h0 }
    exact ⟨next, by simp [quiet, hClear], ⟨st.run, st.kept, body', st.slotSound⟩, rfl⟩

end ColdWildcardSync

#print axioms ColdWildcardTableState.unblocked_step
end StackGlue.Poll
