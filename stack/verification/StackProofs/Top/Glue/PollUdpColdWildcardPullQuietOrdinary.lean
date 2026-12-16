import StackProofs.Top.Glue.PollUdpColdWildcardPullQuietFrame
import StackProofs.Top.Glue.PollUdpColdWildcardPullQuietHead
import StackProofs.Top.Glue.PollUdpColdWildcardPop

/-! # `Udp.pull` on an ordinary head while a cold wildcard is queued

The head is on another row, or on the wildcard's row ahead of it. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open scoped UdpLayerRfc

set_option autoImplicit false

namespace StackGlue.Poll

section ColdWildcardPullOrdinary

variable {UM U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr
private abbrev uRowsPo (mem : memory.Memory UM U P Rows Addr) :=
  mem.fictionet_corelayerRowsSelf_RowsSocketInst

/-- The queue of any populated row, read as a list. -/
theorem ColdWildcardBody.row_view {mem : memory.Memory UM U P Rows Addr} {c : Cfg} {s : UdpState}
    {q : Udp.Host.RunWithResolution} {ups : List Up'} {n i : Usize} {sock : Socket U P}
    {tagged : List (Usize × Udp.Host.PendingSend)} {occ : ColdWildcardOccurrence} {pos : Nat}
    {phase : ColdWildcardPhase} (b : ColdWildcardBody mem c s q ups n tagged occ pos phase)
    (hPhase : phase = .unchecked ∨ phase = .syncedHeld) (inside : i.val < n.val)
    (row : (uRowsPo mem).row s.rows i = ok (some sock)) :
    ∃ es met pay, View mem.coreconvertAsRefSelf_MetaSliceMetaInst
      mem.coreconvertAsRefSelf_PayloadSliceU8Inst sock.tx es met pay := by
  by_cases e : i = occ.slot
  · subst e
    rcases b.queuedRow hPhase row with ⟨_, r⟩ | ⟨_, _, r⟩ <;>
    · obtain ⟨_, _, _, met, pay, tx⟩ := r.tx
      exact ⟨_, met, pay, tx.view⟩
  · obtain ⟨es, met, pay, tx⟩ := (b.fifoOther i sock inside e row).tx
    exact ⟨es, met, pay, tx.view⟩

/-- The chosen head is ordinary: native code leaves it, or refuses it and the
wildcard stays queued. -/
theorem ColdWildcardTableState.pull_ordinary_head {mem : memory.Memory UM U P Rows Addr}
    (hM : Lawful mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst)
    (laws : RowsOk (uRowsPo mem)) {c₀ : Cfg} {facts₀ : Udp.Host.Facts}
    (hSendFacts : facts₀.sendFacts = sendFactsOf c₀) {n i : Usize} {u : UdpState}
    {l : List RetainedUdpEvent} {h : List UdpPullHistoryItem} {q : RunWithConfig}
    {tagged : List (Usize × Udp.Host.PendingSend)} {occ : ColdWildcardOccurrence} {pos : Nat}
    {phase : ColdWildcardPhase} {wcLog : List ColdWildcardEvent} {sock : Socket U P}
    (st : ColdWildcardTableState mem c₀ facts₀ n u l h q tagged occ pos phase wcLog)
    (hPhase : phase = .unchecked ∨ phase = .syncedHeld) (noError : u.send_error = none)
    (inside : i.val < n.val) (row : (uRowsPo mem).row u.rows i = ok (some sock))
    (queued : sock.tx.len ≠ 0#usize) (ordinary : i ≠ occ.slot ∨ 0 < pos) (now : U64) :
    ∃ m b, Udp.first mem u i = ok (some m) ∧ udpHeadSendable mem u m = ok b ∧
      (b = false → ∃ p u', Udp.unsendable mem u i now = ok (p, u') ∧
        ColdWildcardPullQuietOutcome mem c₀ facts₀ n u u' l h q tagged occ pos phase wcLog now p) := by
  let c := cfgWithLive c₀ q.live
  have noErrors : q.res.udp.errors = [] := by
    have errs := st.body.errs
    rcases hPhase with rfl | rfl <;> (rw [noError] at errs; exact errs)
  obtain ⟨es, met, pay, view⟩ := st.body.row_view hPhase inside row
  cases es with
  | nil => exact (queued (UScalar.eq_of_val_eq (by simpa using view.len))).elim
  | cons m rest =>
    have front := front_view mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst
      mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst view
    have first : Udp.first mem u i = ok (some m) := (first_effect mem _ _ _).mpr (.socket row front)
    obtain ⟨_, back, acc⟩ := laws.law.agree u.rows i
    obtain rfl := Library.ok_inj (acc.row.symm.trans row)
    obtain ⟨tx', pop, _⟩ := pop_view mem.coreconvertAsRefSelf_MetaSliceMetaInst
      mem.coreconvertAsMutSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
      mem.coreconvertAsMutSelf_PayloadSliceU8Inst view
    have refuse := refuse_spec mem u i sock back acc.row_mut tx' pop
    let popped : Socket U P := { sock with tx := tx', wait_v6 := .None }
    let uRef : UdpState := { u with rows := back (some popped) }
    obtain ⟨earlier, packet, later, m2, pay2, split, noEarlier, _, front2, send, bound, bodyRef⟩ :=
      st.body.pop_ordinary_at_row laws hPhase inside ordinary row queued refuse none u.send_error_at
        q.res.udp.host.sent [] rfl (Nat.zero_le _) (Or.inl rfl)
    obtain rfl := Option.some.inj (Library.ok_inj (front.symm.trans front2))
    have refEq : ({ uRef with send_error := none, send_error_at := u.send_error_at } : UdpState) = uRef := by
      cases u; simp only [uRef] at *; cases noError; rfl
    rw [refEq] at bodyRef
    obtain ⟨b, check, refused⟩ := send.head_verdict laws st.body.config st.body.bootstrapMode st.body.boot
      st.body.count first bound
    refine ⟨m, b, first, check, fun hb => ?_⟩
    obtain ⟨notLocal, why, verdict, reason, allowed⟩ := refused hb
    have write := laws.law.write u.rows i sock back acc.row_mut popped
    have rowRef : (uRowsPo mem).row uRef.rows i = ok (some popped) := by simpa using write.rows i
    obtain ⟨_, back2, acc2⟩ := laws.law.agree uRef.rows i
    obtain rfl := Library.ok_inj (acc2.row.symm.trans rowRef)
    obtain ⟨sock', recheck, others, bodyEnd⟩ :=
      bodyRef.socket_check_source_row hM laws hPhase inside rowRef acc2.row_mut
    let u' : UdpState := { uRef with rows := back2 (some sock') }
    let tagged' := earlier ++ later
    let q' : RunWithConfig :=
      { res := { udp := { q.res.udp with sending := (tagged'.map Prod.snd).map Udp.Host.PendingSend.taken, errors := [] }
                 pending := tagged'.map Prod.snd }
        live := q.live }
    have pendingEq : q.res.pending = earlier.map Prod.snd ++ packet :: later.map Prod.snd := by
      rw [← st.body.queueMap, split, List.map_append, List.map_cons]
    have notFailed : packet.resolution.isFailed = false :=
      st.slotSound noErrors packet (by rw [pendingEq]; simp)
    have step : RetainedUdpEvent.step facts₀ c₀ q (coldWildcardOrdinaryRefusal c₀ q packet why) q' := by
      refine ⟨rfl, st.body.agrees, rfl, (by rw [effectiveConfigFacts_sendFacts q.live hSendFacts]),
        earlier.map Prod.snd, packet, later.map Prod.snd, pendingEq, rfl, rfl, notFailed, allowed,
        (by simp [q', tagged']), ?_⟩
      dsimp only [q', tagged']
      rw [← noErrors, List.map_append]
    have answer : ∃ ab, answerOf false notLocal = .Up ab ∧
        udpPullReading.up (.record ab) (.inl (.result (.send (.refused why)))) ∧
        ((.Up ab = (.Up (.Sent (.Refused .DoesNotFit)) : layer.Pulled Ab) ∧ why = .doesNotFit) ∨
         (.Up ab = (.Up (.Sent (.Refused .SourceNotLocal)) : layer.Pulled Ab) ∧ why = .sourceNotLocal)) := by
      rcases reason with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨_, rfl, rfl, Or.inl ⟨rfl, rfl⟩⟩
      · exact ⟨_, rfl, rfl, Or.inr ⟨rfl, rfl⟩⟩
    obtain ⟨ab, answerEq, reading, answer⟩ := answer
    have run' := Rfc.Runs.snoc st.run step
    have kept' : Kept (retainedUdpForm facts₀ c₀) udpPullReading
        (l ++ [coldWildcardOrdinaryRefusal c₀ q packet why]) (h ++ pulled (.Up ab)) :=
      kept_append_retained_events st.kept ⟨q', run'⟩ rfl rfl (.cons reading .nil) .nil
    refine ⟨.Up ab, u', ?_, .ordinaryRefused i earlier later packet why q' answer rfl inside split
      noEarlier (fun e => ordinary.resolve_left (fun hne => hne e)) rfl rfl (fun j _ hne => ?_)
      ⟨run', kept', Or.inl noError, ?_, fun _ p hp => ?_⟩⟩
    · rw [← answerEq]
      exact unsendable_of_run mem (.checked verdict (.dropped refuse) (.some acc2.row_mut recheck))
    · have keep : (uRowsPo mem).row u'.rows j = (uRowsPo mem).row u.rows j :=
        (others j hne).trans ((write.rows j).trans (ite_eq_right hne))
      exact ⟨fun h0 => keep.trans h0, fun sk h0 => ⟨sk.deferred, keep.trans h0⟩⟩
    · exact bodyEnd.with_ups fun hd => by
        rw [projectUdpHistory_append, ups_append]; exact handlePort_append _ _ _
    · refine st.slotSound noErrors p ?_
      rw [pendingEq]
      rw [show q'.res.pending = earlier.map Prod.snd ++ later.map Prod.snd by simp [q', tagged']] at hp
      rcases List.mem_append.mp hp with hl | hr
      · exact List.mem_append_left _ hl
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ hr)

end ColdWildcardPullOrdinary

#print axioms ColdWildcardTableState.pull_ordinary_head

end StackGlue.Poll
