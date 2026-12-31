import TcpLayer.Lemmas.ClockFrame
import TcpLayer.Lemmas.Handshake.Cookie.Inv.Clock
import TcpLayer.Lemmas.RowsInvPlus.Prepare.Deferred.Row.DeferRowColdMaskSoundLocal
import TcpLayer.Lemmas.RowsInvPlus.Prepare.Deferred.Steps
import TcpLayer.Lemmas.Timers.DeferRow
import TcpLayer.Lemmas.Timers.Reset.OweWithResetExact
import TcpLayer.Lemmas.Timers.Tick.Shared.EvTimeLeOfRecReads

/-! # The host that `Layer::deferred` leaves when a row's segment was put off

The selected row is put off and marked, and every other slot stays. The clause on the clock and the clause on the host's
queues hold over the log with the steps of `deferred` (`deferredRowSteps`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopTimersChosen (deferRow)
open TcpLayerStepClock (effNow effNow_val stepped stepped_clock)
open TcpLayerScoreboard (ok_inj)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopRowsInvPlusPrepare

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}
variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : TcpHostConfig} {key : Std.Array U8 32#usize}

/-- What `deferred` changes on the host: its clock, and the row put off. -/
structure RowPutOff (mem : memory.Memory M Bf Rn Rw Ow) (s s'' : Tcp M Bf Rn Rw Ow) (at_ : Usize)
    (row armed : conn.Conn Bf Rn) (now : U64) : Prop where
  run : (tcpTakes mem).LayerInst.deferred s now = ok s''
  arm : output.Conn.arm_deferred_first mem.coreconvertAsRefSelf_BufferSliceU8Inst
    mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
    mem.coreconvertAsMutSelf_RunsSliceRunInst row s.built.plan (effNow s now) = ok armed
  at_row : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s''.rows at_ = ok (some (deferRow armed))
  count : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s''.rows =
    mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows
  other : ∀ j, j ≠ at_ → mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s''.rows j =
    mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j
  clock : s''.clock = effNow s now
  generation : s''.generation = s.generation
  reports_owed : s''.reports_owed = s.reports_owed

theorem deferred_row_run {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    (now : U64) (at_ : Usize) (row : conn.Conn Bf Rn)
    (hci : ClockInv mem laws config key cookieKey deviceMtu s l) (hq : HostQueueInv mem laws s l)
    (hRows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (hp : s.prepared = Prepared.Row at_)
    (slot : SlotSome mem s at_ row)
    (hlive : row.state ≠ .Closed)
    (preparedClock : (effNow s now).val ≤ row.now.val)
    (hdef_at : s.deferred_mask ≠ 0#u8 → s.deferred_at = effNow s now)
    (hdtw : TcpLayerTopInv.TimersPast (effNow s now) row) :
    let after := l ++ deferredRowSteps at_ row s.built.plan (effNow s now)
    ∃ s'' armed, RowPutOff mem s s'' at_ row armed now ∧
      ClockInv mem laws config key cookieKey deviceMtu s'' after ∧ HostQueueInv mem laws s'' after := by
  intro after
  obtain ⟨n, hn, hat_lt, hrow_at⟩ := slot
  obtain ⟨armed, arm, armFields⟩ := TcpEffect.arm_deferred_first_cases
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    row s.built.plan (effNow s now)
  obtain ⟨t', turn', hdef_eq, hcnt', hturn_lt, hread'⟩ :=
    TcpLayerTopTimersChosen.deferred_chosen_row mem laws.rows s now at_ row armed n hp hn hat_lt hrow_at arm
  let marked := deferRow armed
  obtain ⟨timers, timersEq⟩ : ∃ timers, timers = marked.timers := ⟨_, rfl⟩
  obtain ⟨parts, partsEq⟩ : ∃ parts, parts = TcpEffect.putOffParts true armed := ⟨_, rfl⟩
  have frame : marked = { row with
      owes := false
      incarnation := { row.incarnation with
        retrans := armed.incarnation.retrans
        timers := { armed.incarnation.timers with
          persist := timers.persist, idle := timers.idle, wake := timers.wake }
        keep_alive_at := parts.keepAlive
        user_timeout_at := parts.userTimeout
        cold_mask := row.incarnation.cold_mask ||| conn.COLD_DEFERRED } } := by
    rw [partsEq, timersEq]
    rcases armFields with rfl | ⟨_, rfl⟩ <;> rfl
  have slot : SlotSome mem s at_ row := ⟨n, hn, hat_lt, hrow_at⟩
  have advice : armed.incarnation.retrans.negative_advice_owed = row.incarnation.retrans.negative_advice_owed := by
    rcases armFields with rfl | ⟨_, rfl⟩ <;> rfl
  have synR2 : armed.incarnation.retrans.r2_syn_ms = row.incarnation.retrans.r2_syn_ms := by
    rcases armFields with rfl | ⟨_, rfl⟩ <;> rfl
  have timeWait : armed.incarnation.timers.time_wait = row.incarnation.timers.time_wait := by
    rcases armFields with rfl | ⟨_, rfl⟩ <;> rfl
  have ack : armed.incarnation.timers.ack = row.incarnation.timers.ack := by
    rcases armFields with rfl | ⟨_, rfl⟩ <;> rfl
  let s1 := stepped s now
  let s'' : Tcp M Bf Rn Rw Ow :=
    { s1 with
      rows := t', turn := turn', prepared := Prepared.Nothing,
      deferred_mask := s.deferred_mask ||| DEFERRED_ROWS,
      deferred_at := effNow s now }
  let nm := slotRecordId at_ row
  let ev : CallsEv Msg := .deferred (effNow s now).val nm
  have hs1_clk : s1.clock = effNow s now := stepped_clock s now
  have hclk_le : s.clock.val ≤ (effNow s now).val := by rw [effNow_val]; exact Nat.le_max_right _ _
  have timed : ∀ e ∈ deferredRowSteps at_ row s.built.plan (effNow s now), e.time = some (effNow s now).val := by
    intro e member
    rcases List.mem_cons.mp member with rfl | first
    · rfl
    · split at first
      · rw [List.mem_singleton.mp first]; rfl
      · cases first
  have logged : ev ∈ after := List.mem_append_right l List.mem_cons_self
  obtain ⟨ost, host, host_rest⟩ := hq.owed_match
  have host' : owedState after = some ost := by
    unfold owedState at host ⊢; rw [owedFrom_append, host]; unfold deferredRowSteps; split <;> rfl
  obtain ⟨prs, hprs, hprs_rest⟩ := hq.pending_reports_match
  have hprs' : pendingReports after = some prs := by
    unfold pendingReports at hprs ⊢; rw [pendingReportsFrom_append, hprs]; unfold deferredRowSteps; split <;> rfl
  have hslot_iff : ∀ j r', SlotSome mem s'' j r' ↔
      (j = at_ ∧ r' = marked) ∨ (j ≠ at_ ∧ SlotSome mem s j r') := by
    intro j r'
    unfold SlotSome
    constructor
    · rintro ⟨n', hn', hjlt, hr'⟩
      change mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count t' = ok n' at hn'
      rw [hcnt'] at hn'; obtain rfl := ok_inj hn'
      change mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row t' j = ok (some r') at hr'
      rw [hread' j] at hr'
      by_cases hj : j = at_
      · subst hj; simp only [↓reduceIte] at hr'
        exact Or.inl ⟨rfl, (Option.some.inj (ok_inj hr')).symm⟩
      · simp only [hj, ↓reduceIte] at hr'
        exact Or.inr ⟨hj, n, hn, hjlt, hr'⟩
    · rintro (⟨rfl, rfl⟩ | ⟨hne, n', hn', hjlt, hr'⟩)
      · refine ⟨n, hcnt', hat_lt, ?_⟩
        change mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row t' j = ok (some marked)
        rw [hread' j]; simp [marked]
      · rw [hn] at hn'; obtain rfl := ok_inj hn'
        refine ⟨n, hcnt', hjlt, ?_⟩
        change mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row t' j = ok (some r')
        rw [hread' j]; simp [hne, hr']
  have hslot_back : ∀ j r', SlotSome mem s'' j r' →
      ∃ r0, SlotSome mem s j r0 ∧ (r0 = r' ∨ (j = at_ ∧ r0 = row ∧ r' = marked)) := by
    intro j r' hs
    rcases (hslot_iff j r').1 hs with ⟨rfl, rfl⟩ | ⟨_, hs0⟩
    · exact ⟨row, ⟨n, hn, hat_lt, hrow_at⟩, Or.inr ⟨rfl, rfl, rfl⟩⟩
    · exact ⟨r', hs0, Or.inl rfl⟩
  have selectedAt (j : Usize) (r0 : conn.Conn Bf Rn)
      (slot : SlotSome mem s j r0) (selected : j = at_) : r0 = row := by
    subst j; obtain ⟨_, _, _, read⟩ := slot
    exact Option.some.inj (ok_inj (read.symm.trans hrow_at))
  have hslot_fwd : ∀ j r0, SlotSome mem s j r0 →
      SlotSome mem s'' j (if j = at_ then marked else r0) := by
    intro j r0 hs0
    by_cases hj : j = at_
    · subst hj; obtain ⟨_, _, _, hr0⟩ := hs0
      have hreq : r0 = row := Option.some.inj (ok_inj (hr0.symm.trans hrow_at))
      subst hreq; simp only [↓reduceIte]; exact (hslot_iff j marked).2 (Or.inl ⟨rfl, rfl⟩)
    · simp only [hj, ↓reduceIte]; exact (hslot_iff j r0).2 (Or.inr ⟨hj, hs0⟩)
  have hClk' : ClockInv mem laws config key cookieKey deviceMtu s'' after := by
    refine hci.frame [.key, .log, .clock, .clockLe, .owed, .owedLen, .owedStart, .turn, .count, .rows, .deferredMask, .deferredAt] ?_ ?_
    · clock_same
      case resets =>
        exact fun before => before.append (.of_none (by unfold deferredRowSteps; split <;> rfl))
      case cookies => change s1.cookies = s.cookies; unfold s1 stepped; split <;> rfl
      case cookieAckMtu => change s1.cookie_ack_mtu = s.cookie_ack_mtu; unfold s1 stepped; split <;> rfl
      case deviceMtu => change s1.device_mtu = s.device_mtu; unfold s1 stepped; split <;> rfl
      case cookieSentAt => change s1.cookieSentAt = s.cookieSentAt; unfold s1 stepped; split <;> rfl
    · clock_rest
      case clock_lt_far => change s1.clock.val < seq.FAR.val; rw [hs1_clk]; exact TcpLayerStepClock.effNow_lt_far s now hci.clock_lt_far
      case key_eq => change s1.key = key; unfold s1 stepped; split <;> exact hci.key_eq
      case non_decreasing =>
        exact TcpLayerTopTimersTickShared.nonDecreasing_append_list hci.non_decreasing
          (fun e he ta hta => (TcpLayerTopTimersReset.calls_time_le_clock hci e he ta hta).trans hclk_le) timed
      case clock_eq =>
        change s1.clock.val = (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).latest after
        rw [hs1_clk]
        exact (TcpLayerCookieInv.latest_append_at _ _ (hci.clock_eq ▸ hclk_le) timed (List.cons_ne_nil _ _)).symm
      case host_time_le =>
        intro e he ta hta
        change ta ≤ s1.clock.val
        rw [hs1_clk]
        rw [toHostLog_append, List.mem_append] at he
        rcases he with old | new
        · exact (hci.host_time_le e old ta hta).trans hclk_le
        · unfold deferredRowSteps at new
          split at new
          · obtain rfl := List.mem_singleton.mp new
            cases hta
            exact le_rfl
          · exact nomatch new
      case owed_cap_pos => change 0 < ((owedLaw laws).view s1.owed).length; unfold s1 stepped; split <;> exact hci.owed_cap_pos
      case owed_cap_ok => change ((owedLaw laws).view s1.owed).length ≤ _; unfold s1 stepped; split <;> exact hci.owed_cap_ok
      case owed_room => change config.resets.val ≤ ((owedLaw laws).view s1.owed).length; unfold s1 stepped; split <;> exact hci.owed_room
      case owed_len_le => change s1.owed_len.val ≤ ((owedLaw laws).view s1.owed).length; unfold s1 stepped; split <;> exact hci.owed_len_le
      case owed_start_lt => change s1.owed_start.val < ((owedLaw laws).view s1.owed).length; unfold s1 stepped; split <;> exact hci.owed_start_lt
      case turn_bound =>
        intro n' hn'
        change mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count t' = ok n' at hn'
        rw [hcnt'] at hn'; obtain rfl := ok_inj hn'; exact .inr hturn_lt
      case deferred_clock => intro _; change (effNow s now).val ≤ s1.clock.val; rw [hs1_clk]
      case row_now_le =>
        intro j r' hs
        obtain ⟨r0, hs0, hrel0⟩ := hslot_back j r' hs
        change r'.now.val ≤ s1.clock.val; rw [hs1_clk]
        rcases hrel0 with rfl | ⟨_, rfl, rfl⟩ <;>
          simpa only [frame, conn.Conn.retrans, conn.Conn.timers] using le_trans (hci.row_now_le j r0 hs0) hclk_le
      case row_ecn_hold_clock =>
        intro j r' hs
        obtain ⟨r0, hs0, hrel0⟩ := hslot_back j r' hs
        change EcnHoldClock r' s1.clock
        rw [hs1_clk]
        rcases hrel0 with rfl | ⟨_, rfl, rfl⟩
        · exact (hci.row_ecn_hold_clock j r0 hs0).clock_mono hclk_le
        · have prior := hci.row_ecn_hold_clock j r0 hs0
          rcases armFields with rfl | ⟨_, rfl⟩
          · exact prior.of_frame rfl id rfl hclk_le
          · intro four live held
            obtain ⟨saturated, rest⟩ := prior four live held
            exact ⟨fun far => (saturated ((TcpEffect.armDeferredDeadline_held (self := r0) _ held).symm.trans far)).trans hclk_le, rest⟩
      case row_fresh_isn =>
        intro j r' hs
        obtain ⟨r0, hs0, hrel0⟩ := hslot_back j r' hs
        change FreshIsnClock _ r' s1.clock
        rw [hs1_clk]
        rcases hrel0 with rfl | ⟨_, rfl, rfl⟩
        · exact (hci.row_fresh_isn j r0 hs0).clock_mono hclk_le
        · rw [frame]
          exact (hci.row_fresh_isn j r0 hs0).of_frame id rfl rfl rfl rfl rfl hclk_le
  have hs1_ol : s1.owed_len = s.owed_len := by unfold s1 stepped; split <;> rfl
  have hs1_os : s1.owed_start = s.owed_start := by unfold s1 stepped; split <;> rfl
  have hs1_ow : s1.owed = s.owed := by unfold s1 stepped; split <;> rfl
  have hs1_ro : s1.reports_owed = s.reports_owed := by unfold s1 stepped; split <;> rfl
  have hs1_ao : s1.advice_owed = s.advice_owed := by unfold s1 stepped; split <;> rfl
  have hQ' : HostQueueInv mem laws s'' after :=
    { owed_match := by
        obtain ⟨h1, h2, h3, h4, h5⟩ := host_rest
        refine ⟨ost, host', by change ost.replies.length = s1.owed_len.val; rw [hs1_ol]; exact h1,
          fun k hk => by
            change k < s1.owed_len.val at hk; rw [hs1_ol] at hk
            change ∃ item entry, ((owedLaw laws).view s1.owed).val[(s1.owed_start.val + k) % ((owedLaw laws).view s1.owed).length]? = _ ∧ _
            rw [hs1_ow, hs1_os]; exact h2 k hk,
          h3,
          fun nm' entry hmem => by
            obtain ⟨j, r0, ends, sq, tos, hop, ts_p, ts_v, ts_e, hs0, hid, hrs, hm⟩ := h4 nm' entry hmem
            refine ⟨j, if j = at_ then marked else r0, ends, sq, tos, hop, ts_p, ts_v, ts_e,
              hslot_fwd j r0 hs0, ?_, ?_, hm⟩
            · split
              · rename_i hit; cases selectedAt j r0 hs0 hit
                simpa only [frame, conn.Conn.retrans, conn.Conn.timers, slotRecordId] using hid
              · exact hid
            · split
              · rename_i hit; cases selectedAt j r0 hs0 hit
                simpa only [frame, conn.Conn.retrans, conn.Conn.timers] using hrs
              · exact hrs,
          fun j r' ends sq tos hop ts_p ts_v ts_e hs' hrs => by
            obtain ⟨r0, hs0, hrel0⟩ := hslot_back j r' hs'
            rcases hrel0 with rfl | ⟨_, rfl, rfl⟩
            · exact h5 j r0 ends sq tos hop ts_p ts_v ts_e hs0 hrs
            · simpa only [frame, conn.Conn.retrans, conn.Conn.timers, slotRecordId] using
                h5 j r0 ends sq tos hop ts_p ts_v ts_e hs0 (by simpa only [frame, conn.Conn.retrans, conn.Conn.timers] using hrs)⟩
      deferred_rows_sync := fun _ => or_deferred_rows_and_rows_ne_zero_local s.deferred_mask
      deferred_row_logged := fun j r' hs' hst hbit => by
        rcases (hslot_iff j r').1 hs' with ⟨rfl, rfl⟩ | ⟨_, hs0⟩
        · simpa only [frame, conn.Conn.retrans, conn.Conn.timers, slotRecordId, s'', ev, nm] using logged
        · have h1 := hq.deferred_rows_sync ⟨j, r', hs0, hst, hbit⟩
          have hdm_ne : s.deferred_mask ≠ 0#u8 := fun h0 => by
            apply h1; rw [h0]; apply UScalar.eq_of_val_eq; rw [UScalar.val_and]; simp
          have hlog := hq.deferred_row_logged j r' hs0 hst hbit
          rw [hdef_at hdm_ne] at hlog
          exact List.mem_append_left _ hlog
      deferred_timers := fun j r' hs' hst hbit => by
        rcases (hslot_iff j r').1 hs' with ⟨rfl, rfl⟩ | ⟨_, hs0⟩
        · exact TcpLayerTopTimersChosen.deferRow_timersPast hRows ⟨n, hn, hat_lt, hrow_at⟩ arm hdtw preparedClock
            (TcpLayerStepClock.effNow_lt_far s now hci.clock_lt_far)
        · have h1 := hq.deferred_rows_sync ⟨j, r', hs0, hst, hbit⟩
          have hdm_ne : s.deferred_mask ≠ 0#u8 := fun h0 => by
            apply h1; rw [h0]; apply UScalar.eq_of_val_eq; rw [UScalar.val_and]; simp
          have hlog := hq.deferred_timers j r' hs0 hst hbit
          rw [hdef_at hdm_ne] at hlog
          exact hlog
      deferred_owed_imp := fun hne => by
        change ((s.deferred_mask ||| DEFERRED_ROWS) &&& DEFERRED_OWED) ≠ 0#u8 at hne
        rw [or_deferred_rows_and_owed_eq_local] at hne
        have ⟨some_, early⟩ := hq.deferred_owed_imp hne
        rw [hdef_at fun none_ => hne (by rw [none_]; exact UScalar.eq_of_val_eq (by rw [UScalar.val_and]; simp))]
          at early
        exact ⟨hs1_ol ▸ some_, early⟩
      deferred_mask_bits := deferred_mask_bits_or_rows_local s.deferred_mask hq.deferred_mask_bits
      deferred_at_far := fun h0 => absurd h0 (or_deferred_rows_ne_zero_local s.deferred_mask)
      reports_owed_sound := fun hr j r' hs' => by
        change s1.reports_owed = false at hr; rw [hs1_ro] at hr
        obtain ⟨r0, hs0, hrel0⟩ := hslot_back j r' hs'
        rcases hrel0 with rfl | ⟨_, rfl, rfl⟩ <;>
          simpa only [frame, conn.Conn.retrans, conn.Conn.timers, slotRecordId, advice, synR2, timeWait, ack] using hq.reports_owed_sound hr j r0 hs0
      advice_owed_sound := fun ha j r' hs' => by
        change s1.advice_owed = false at ha; rw [hs1_ao] at ha
        obtain ⟨r0, hs0, hrel0⟩ := hslot_back j r' hs'
        rcases hrel0 with rfl | ⟨_, rfl, rfl⟩ <;>
          simpa only [frame, conn.Conn.retrans, conn.Conn.timers, slotRecordId, advice, synR2, timeWait, ack] using hq.advice_owed_sound ha j r0 hs0
      pending_reports_match := by
        obtain ⟨hndp, hp2, hp3⟩ := hprs_rest
        refine ⟨prs, hprs', hndp, fun j r' hs' => by
            obtain ⟨r0, hs0, hrel0⟩ := hslot_back j r' hs'
            rcases hrel0 with rfl | ⟨_, rfl, rfl⟩ <;>
              simpa only [frame, conn.Conn.retrans, conn.Conn.timers, slotRecordId, advice, synR2, timeWait, ack, rowPendingReports] using hp2 j r0 hs0,
          fun nm' r => by
            rw [hp3 nm' r]
            constructor
            · rintro ⟨j, r0, hs0, hid, hr⟩
              refine ⟨j, if j = at_ then marked else r0, hslot_fwd j r0 hs0, ?_, ?_⟩
              · split
                · rename_i hit; cases selectedAt j r0 hs0 hit
                  simpa only [frame, conn.Conn.retrans, conn.Conn.timers, slotRecordId] using hid
                · exact hid
              · split
                · rename_i hit; cases selectedAt j r0 hs0 hit
                  simpa only [frame, conn.Conn.retrans, conn.Conn.timers, rowPendingReports] using hr
                · exact hr
            · rintro ⟨j, r', hs', hid, hr⟩
              obtain ⟨r0, hs0, hrel0⟩ := hslot_back j r' hs'
              rcases hrel0 with rfl | ⟨_, rfl, rfl⟩
              · exact ⟨j, r0, hs0, hid, hr⟩
              · exact ⟨j, r0, hs0, by simpa only [frame, conn.Conn.retrans, conn.Conn.timers, slotRecordId] using hid,
                  by simpa only [frame, conn.Conn.retrans, conn.Conn.timers, rowPendingReports] using hr⟩⟩ }
  exact ⟨s'', armed,
    { run := hdef_eq
      arm := arm
      at_row := (hread' at_).trans (ite_eq_left rfl)
      count := hcnt'.trans hn.symm
      other := fun j hj => (hread' j).trans (ite_eq_right hj)
      clock := hs1_clk
      generation := TcpLayerStepClock.stepped_generation s now
      reports_owed := hs1_ro }, hClk', hQ'⟩

end TcpLayerTopRowsInvPlusPrepare
