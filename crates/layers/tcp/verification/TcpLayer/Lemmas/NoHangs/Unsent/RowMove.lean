import TcpLayer.Lemmas.NoHangs.Unsent.ResetMove
import TcpLayer.Lemmas.NoHangs.Mss.SizeLowered
import TcpLayer.Lemmas.NoHangs.Unsent.RowUnsent
import TcpLayer.Lemmas.NoHangs.Unsent.PrepareRowQuiet
import TcpLayer.Lemmas.Timers.Tick.Residual.DeferredHostInputsOfRowsInvPlus
import TcpLayer.Lemmas.Timers.Row.Deferred.PrepareRowDeferredFacts
import TcpLayer.Lemmas.Timers.Row.Emit.EmitRowWireSpec
import TcpLayer.Top.Assembly.Discharges.TimerRowUnsentPlusOfMinimal
import TcpLayer.Effect.Tcp.LayerUnsentNotRow
import TcpLayer.Effect.Tcp.PutsOff
import TcpLayer.Lemmas.Timers.Burst.Host.WaitingBackoffPreservesWf
import TcpLayer.Lemmas.Row.Path.SizeRefusal.Kept.NotLowered
import TcpLayer.Lemmas.Row.Path.SizeRefusal.Unsent.SentFrame.Sent

/-! # A row's segment that is refused and lost lowers `nhSilent`

`unsent_row_silent_lt`: `unsent` on a chosen row (`Tcp::unsent_chosen`,
`crates/layers/tcp/src/lib.rs`) writes back only that row, as `sent` and
`refused_after_sent` leave it, and keeps the owed ring, the deferral marks
and the time the moves run at; the row's `rowSilent` falls
(`row_unsent_lt`). A size refusal that keeps the send MSS runs
`limit_segment` first, which writes the path MSS alone
(`limit_segment_not_lowered`); `Conn::sent` and `rowSilent` do not read it. The row's premises come from the relations before and
after: its send positions (`send_room`, before and after the move:
`timer_row_unsent_plus_of_minimal`), its timers (`prepare_row_quiet`, and
`prepare_row_deferred_facts` with `deferred_rows_sync` for a row marked
deferred), its recovery (`FastGate`, `LostFast`) and scoreboard, and the
repair work a path repair uses up (`SentFlightPost`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopTimersBurst TcpLayerTopTimersBurstSent TcpLayerTopTimersBurstHost
open TcpLayerTopRowsInvPlus (TcpTopInvPlus)
open TcpLayerStepClock (effNow effNow_val)
open TcpLayerScoreboard (ok_inj)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerNoHangs

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}
variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

theorem unsent_row_silent_lt {s s₁ s' : Tcp M Bf Rn Rw Ow} {l es : List (CallsEv Msg)}
    {h : List LayerEv} (now : U64)
    {hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 Unit)}
    {f : fictionet_interface_datagrams.SendRefusal} {at_ : Usize}
    (rel : TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h)
    (hprep : (tcpTakes mem).LayerInst.prepare s now = ok (some hd, s₁))
    (nextRel : TcpTopInvPlus mem laws config key cookieKey deviceMtu s₁ (l ++ es) h)
    (selected : s₁.prepared = .Row at_) (lost : ¬ TcpEffect.PutsOff s₁ f)
    (hmove : (tcpTakes mem).LayerInst.unsent s₁ now f = ok s') :
    nhSilent mem now s' < nhSilent mem now s₁ ∨
      ∃ limit, f = .TooLarge limit ∧ SizeLowered mem s₁ now limit at_ s' := by
  classical
  obtain ⟨c, slot, ready, _, _, _, heff, hcnow, _⟩ :=
    TcpLayerTopTimersRowEmit.prepare_row_origin_spec now hd at_ rel.toRel hprep selected nextRel.toRel
  obtain ⟨n, hcnt, hlt, hrow⟩ := slot
  have slotC : SlotSome mem s₁ at_ c := ⟨n, hcnt, hlt, hrow⟩
  -- The relation before the move.
  obtain ⟨cs, reads, rowsPlus, _, _⟩ := nextRel.witness
  have rows := rowsPlus.1
  have conn0 := (rows.slot_wf at_ c slotC).connected ready.live
  obtain ⟨inc, hgl, _, _⟩ := conn0.matched
  have armed : ArmedFirstHandoff c :=
    (TcpLayerTopTimersTickResidual.deferredOriginFacts_of_rowsInvPlus reads rowsPlus slotC hgl).unheld_deferred ready.live
  have atClock0 : rowAtClock (effNow s₁ now) c = c := rowAtClock_same (hcnow.trans heff.symm)
  -- A refusal can change fields of the selected row before the lost send.
  -- Neither those fields nor the upward report flag affect the silent rank.
  have shared : ∀ (fields : TcpLayerSentFrame.SendFields) (reportsOwed : Bool) (table : Rw),
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count table =
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s₁.rows →
      (∀ j, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row table j =
        if j = at_ then ok (some (fields.row c))
        else mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s₁.rows j) →
      Tcp.unsent_chosen mem { s₁ with rows := table, reports_owed := reportsOwed } now = ok s' →
      nhSilent mem now s' < nhSilent mem now s₁ := by
    intro fields reportsOwed table tableCount tableRows refused
    let prepared : Tcp M Bf Rn Rw Ow := { s₁ with rows := table, reports_owed := reportsOwed }
    have rowAt : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row prepared.rows at_ =
        ok (some (fields.row c)) := (tableRows at_).trans (ite_eq_left rfl)
    obtain ⟨back, committed, edit, send, hclk₀, hrows', howed₀, hmask₀, hat₀⟩ :=
      unsent_chosen_row_spec mem laws.rows prepared s' now at_ (fields.row c) selected rowAt refused
    have hclk' : s'.clock = effNow s₁ now := hclk₀
    have howed' : s'.owed_len = s₁.owed_len := howed₀
    have hmask' : s'.deferred_mask = s₁.deferred_mask := hmask₀
    have hat' : s'.deferred_at = s₁.deferred_at := hat₀
    let consumed := fields.sent
    have atClock : rowAtClock (effNow s₁ now) (fields.row c) =
        fields.row c := rowAtClock_same (hcnow.trans heff.symm)
    change output.Conn.sent mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst (rowAtClock (effNow s₁ now) (fields.row c))
      s₁.built (effNow s₁ now) = ok committed at send
    rw [atClock, TcpLayerSentFrame.sent_fields] at send
    rw [map_eq_pure_bind] at send
    obtain ⟨c0, hsent0, equal⟩ := Library.bind_ok_inv send
    obtain rfl := ok_inj equal
    let r := unsentAfterSent (planOccupies s₁.built.plan) (consumed.row c0)
    let raw := unsentAfterSent (planOccupies s₁.built.plan) c0
    -- The relation after the move.
    obtain ⟨s'', _, hu'', rel'', _⟩ :=
      TcpLayerTopAssemblyDischarges.timer_row_unsent_plus_of_minimal now hd at_ rel hprep selected
        nextRel f
    have hs'' : s'' = s' := ok_inj (hu''.symm.trans hmove)
    subst hs''
    obtain ⟨_, _, rowsPlus'', _, _⟩ := rel''.witness
    obtain ⟨hcntBack, hread⟩ := laws.rows.2.1 table at_ (fields.row c) back edit r
    have hcnt' : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s''.rows = ok n := by
      rw [hrows']; exact hcntBack.trans (tableCount.trans hcnt)
    have hrow' : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s''.rows at_ = ok (some r) := by
      rw [hrows', hread at_]; simp
    have hother : ∀ j, j ≠ at_ → mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s''.rows j =
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s₁.rows j := by
      intro j hj; rw [hrows', hread j, ite_eq_right hj, tableRows j, ite_eq_right hj]
    -- What `sent` keeps of the row.
    have flightWf : RowFlightWf (runsLaw laws) c := (rows.slot_wf at_ c slotC).planning.bounds
    obtain ⟨core, flightPost⟩ := TcpLayerTopTimersRowEmit.prepared_sent_post_of_run now hd rel.toRel
      hprep nextRel.toRel selected slotC flightWf (by rw [atClock0]; exact hsent0)
    rw [atClock0] at core flightPost
    have liveR : HasFourTuple r.incarnation.state := by
      change HasFourTuple c0.incarnation.state
      rcases core.state_step with h | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩
      · rw [h]; exact ready.live
      all_goals rw [h]; trivial
    have conn1 := (rowsPlus''.1.slot_wf at_ r ⟨n, hcnt', hlt, hrow'⟩).connected liveR
    have post : r.incarnation.send.next.val ≤ c.incarnation.send.una.val + rowFlight c := by
      have unaR : r.incarnation.send.una.val = c.incarnation.send.una.val :=
        congrArg UScalar.val core.send_una_eq
      have fl : rowFlight r = rowFlight c := by
        change rowFlight c0 = rowFlight c
        unfold rowFlight; rw [core.send_buffer_eq]
      have a1 : r.incarnation.send.next.val ≤ r.incarnation.send.max.val := conn1.next_le_max
      have a2 := max_le_una_flight
        ((rowsPlus''.1.rows at_ r ⟨n, hcnt', hlt, hrow'⟩).send_max_le_buf liveR) conn1.iss_le_una
      omega
    -- The row's timers.
    have e_eq : effAt now s₁ = (effNow s₁ now).val := effAt_eq now s₁
    have quiet : coldAt (marksAt (effAt now s₁) s₁) c = true ∨
        timerReached c.incarnation.timers.retransmit (effNow s₁ now) = 0 := by
      obtain ⟨c', hc', hq⟩ := prepare_row_quiet now rel.toRel hprep selected
      have same : c' = c := Option.some.inj (ok_inj (hc'.symm.trans hrow))
      subst same
      rcases hq with bit | later
      · left
        have notClosed : c'.incarnation.state ≠ .Closed := by
          intro hc; have := ready.live; rw [hc] at this; exact this
        have sync := nextRel.host_queue.deferred_rows_sync ⟨at_, c', slotC, notClosed, bit⟩
        have maskNe : s₁.deferred_mask ≠ 0#u8 := fun h0 => by
          apply sync; rw [h0]; rewrite [DEFERRED_ROWS_eq]; decide
        have hda := (TcpLayerTopTimersRowDeferred.prepare_row_deferred_facts rel.toRel hprep selected).1 maskNe
        unfold coldAt marksAt
        rw [e_eq, hda]
        simp [bit]
      · right
        unfold timerReached
        rw [heff]
        simp only [show ¬ c'.incarnation.timers.retransmit.val ≤ s₁.clock.val by omega, and_false,
          ↓reduceIte]
    -- Recovery and scoreboard.
    have recov := rowsPlus.recovery slotC hgl
    have lostAtMax : c.incarnation.resend = .Lost → c.incarnation.send.next = c.incarnation.send.max := by
      intro hl
      have un : c.incarnation.send.una.val ≤ c.incarnation.send.next.val := conn0.una_le_next
      have nm : c.incarnation.send.next.val ≤ c.incarnation.send.max.val := conn0.next_le_max
      by_cases out : c.incarnation.send.una.val < c.incarnation.send.max.val
      · have fast := recov.lost_owed ready.live out hl
        exact ((recov.fast_gate ready.live).2.2.2 fast).1
      · exact UScalar.eq_of_val_eq (by omega)
    have lostSack := hlost_of_rowsInv rows slotC
    have shrinks := flightPost.repairShrinks
    -- The row falls.
    have span : c.incarnation.send.max.val ≤ c.incarnation.send.una.val + rowFlight c :=
      max_le_una_flight ((rows.rows at_ c slotC).send_max_le_buf ready.live) conn0.iss_le_una
    have rowLt : rowSilent (effAt now s₁) (marksAt (effAt now s₁) s₁) r <
        rowSilent (effAt now s₁) (marksAt (effAt now s₁) s₁) c := by
      have := row_unsent_lt (marks := marksAt (effAt now s₁) s₁) ready armed hsent0 conn0.una_le_next
        span post quiet lostAtMax lostSack shrinks
      rw [← e_eq] at this
      have sameRank : rowSilent (effAt now s₁) (marksAt (effAt now s₁) s₁) r =
          rowSilent (effAt now s₁) (marksAt (effAt now s₁) s₁) raw := rfl
      rw [sameRank]
      exact this
    -- The host's sum.
    have upd := sumRows_update mem s₁.rows s''.rows
      (rowSilent (effAt now s₁) (marksAt (effAt now s₁) s₁)) n at_ c r hcnt hcnt' hlt hrow hrow' hother
    have he : effAt now s'' = effAt now s₁ := by
      rw [effAt_eq, effAt_eq, effNow_val, effNow_val, hclk', effNow_val]
      omega
    have hm : marksAt (effAt now s₁) s'' = marksAt (effAt now s₁) s₁ := by
      unfold marksAt; rw [hat']
    have hd' : owedDeferredAt (effAt now s₁) s'' ↔ owedDeferredAt (effAt now s₁) s₁ := by
      unfold owedDeferredAt; rw [hat', hmask']
    unfold nhSilent
    rw [he, hm, howed']
    simp only [hd']
    omega
  by_cases large : ∃ limit, f = .TooLarge limit
  · -- A size refusal on the chosen row runs `Tcp::too_large_chosen` (lib.rs):
    -- `limit_segment` on the row, then the segment dropped if the send MSS fell.
    obtain ⟨limit, rfl⟩ := large
    have refused : Tcp.too_large_chosen mem s₁ now (.Segment limit) = ok s' := by
      change Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.unsent mem s₁ now
        (.TooLarge limit) = ok s' at hmove
      rw [TcpEffect.Tcp.layer_unsent_eq] at hmove
      exact hmove
    obtain ⟨found, back, rowRead, mutRead⟩ := laws.rows.1 s₁.rows at_
    obtain rfl : found = some c := ok_inj (rowRead.symm.trans hrow)
    obtain ⟨checked, limited, _, taken⟩ := too_large_chosen_row_readback selected mutRead refused
    by_cases lower : checked.incarnation.agreed.send_mss < c.incarnation.agreed.send_mss
    · -- The send MSS fell: the prepared segment is dropped and the clock stepped. Native run
      -- (`no_hangs_below_too_large`): `nhSilent` is kept there, and `nhWork` falls.
      simp only [lower, ↓reduceIte] at taken
      have run : TcpLayerStepClock.stepped
          { s₁ with rows := back (some checked), prepared := .Nothing } now = s' :=
        ok_inj (by simpa only [TcpLayerStepClock.step_clock_eq, bind_ok,
          Aeneas.Std.uncurry_apply_pair] using taken)
      exact Or.inr ⟨limit, rfl, c, checked, back, mutRead, limited, lower, run.symm⟩
    · -- The send MSS is kept: `limit_segment` wrote the path MSS alone, then `unsent_chosen`.
      simp only [lower, ↓reduceIte] at taken
      refine Or.inl ?_
      have congEq : c.incarnation.congestion.mss = c.incarnation.agreed.send_mss :=
        (rowsPlus.path slotC hgl).cong_eq ready.live
      obtain ⟨pm, rfl⟩ := TcpLayerSizeRefusal.limit_segment_not_lowered
        mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
        c limit checked limited lower congEq
      obtain ⟨tCount, tRow⟩ := laws.rows.2.1 s₁.rows at_ c back mutRead
        (TcpLayerSentFrame.setPath pm c)
      exact shared { pathMss := some pm } s₁.reports_owed _ tCount tRow taken
  by_cases resolution : f = .AddressUnreachable6
  · subst f
    obtain ⟨found, back, read, edit⟩ := laws.rows.1 s₁.rows at_
    obtain rfl : found = some c := ok_inj (read.symm.trans hrow)
    let marked := TcpEffect.failedResolutionRow c
    let fields : TcpLayerSentFrame.SendFields := {
      waitToken := some 0#u128
      softError := some fictionet_interface_datagrams.IcmpMessage.ADDRESS_UNREACHABLE6
      reports := some marked.reports
      markChanged := true }
    have write := laws.rows.2.1 s₁.rows at_ c back edit marked
    have run := (TcpEffect.Tcp.layer_unsent_unreachable_row mem s₁ now selected edit).symm.trans hmove
    exact Or.inl (shared fields _ _ write.1 write.2 run)
  have hunsent : Tcp.unsent_chosen mem s₁ now = ok s' := by
    change Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.unsent mem s₁ now f =
      ok s' at hmove
    rw [TcpEffect.Tcp.layer_unsent_eq] at hmove
    cases f with
    | TooLarge limit => exact absurd ⟨limit, rfl⟩ large
    | AddressUnreachable6 => exact absurd rfl resolution
    | Arguments | NoRoute => exact (lost ⟨⟨at_, selected⟩, by simp⟩).elim
    | LocalNetwork => exact hmove
  refine Or.inl (shared {} s₁.reports_owed s₁.rows rfl (fun j => ?_) hunsent)
  by_cases hj : j = at_
  · subst hj; rw [ite_eq_left rfl]; exact hrow
  · rw [ite_eq_right hj]

end TcpLayerNoHangs
