import RfcFormTcpCalls.LastRules
import TcpLayer.Lemmas.ClockFrame
import TcpLayer.Lemmas.Frame.Host.Due
import TcpLayer.Lemmas.Timers.Reset.OweWithResetExact
import TcpLayer.Lemmas.Timers.Tick.Frame
import TcpLayer.Lemmas.Timers.Tick.Shared.EvTimeLeOfRecReads

/-! # The host relation across a step that changes one connection

`rel_after`: one connection changes and its record's log grows (`SlotStep`), the other host fields stay
(`SlotUpdate`), and the clock may move on. The step proves what it changed: the row's clauses, its reports and
deferral, and how the layer below and the user read the new events. The clock, the host's queue, the other
connections and their deadlines are carried here once.

`onTime_after`: the same step is on time when the changed record is. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopFrameHost TcpLayerTopFrameHostRows TcpLayerTopFrameHostDue
open TcpLayerTopTimersTickFrame (SlotUpdate)

set_option autoImplicit false

namespace TcpLayerTopTimersTickFrameLog

/-- How the call-layer suffix is read by the native layer trace. -/
structure SlotLogObservation (rb : Nat → Usize) (key : Std.Array U8 32#usize) (cookieKey : Option TcpCookieKey) (deviceMtu : Aeneas.Std.U32)
    (l es : List (CallsEv Msg)) (h : List LayerEv) : Prop where
  kept : (tcpHostForm rb deviceMtu key (tcpCookieTags cookieKey)).Allowed (l ++ es) →
    Kept (tcpHostForm rb deviceMtu key (tcpCookieTags cookieKey)) tcpReading (l ++ es) h
  noIcmp : ∀ e ∈ es, ∀ t feedback, e ≠ .unmatchedIcmp t feedback

end TcpLayerTopTimersTickFrameLog

namespace TcpLayerTopFrameHostRel

open TcpLayerTopTimersTickFrameLog (SlotLogObservation)

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}
  {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : TcpHostConfig} {key : Std.Array U8 32#usize}
  {s s' : Tcp M Bf Rn Rw Ow} {cs cs' : Nat → List (Inc Msg)} {l es : List (CallsEv Msg)} {h h' : List LayerEv}
  {at_ : Usize} {row row' : conn.Conn Bf Rn} {init : List (Inc Msg)} {inc inc' : Inc Msg}

theorem clock_after
    (H : SlotStep deviceMtu mem laws s s' cs cs' l es s'.clock.val at_ row row' init inc inc')
    (up : SlotUpdate mem { s with clock := s'.clock } s' at_ row')
    (before : ClockInv mem laws config key cookieKey deviceMtu s l)
    (far : s'.clock.val < seq.FAR.val) (moved : s'.clock = s.clock ∨ es ≠ [])
    (times : ∀ e ∈ es, e.time = some s'.clock.val) (resets : QueuesResets es)
    (now : row'.now.val ≤ s'.clock.val) (hold : EcnHoldClock row' s'.clock) (isn : FreshIsnClock key row' s'.clock) :
    ClockInv mem laws config key cookieKey deviceMtu s' (l ++ es) := by
  have below : ∀ e ∈ l, ∀ ta, e.time = some ta → ta ≤ s'.clock.val := fun e member ta time =>
    (TcpLayerTopTimersReset.calls_time_le_clock before e member ta time).trans H.clk_le
  refine before.frame [.log, .clock, .rows, .cookieSentAt] ?_ ?_
  · clock_same
    case key => exact up.key_eq
    case cookies => exact up.cookies
    case deviceMtu => exact up.device_mtu
    case clockLe => exact H.clk_le
    case owed => exact up.owed
    case owedLen => exact up.owed_len
    case owedStart => exact up.owed_start
    case turn => exact up.turn
    case count => exact up.count
    case deferredMask => exact up.deferred_mask
    case deferredAt => exact up.deferred_at
    case resets => exact (·.append resets)
  · clock_rest
    case clock_lt_far => exact far
    case non_decreasing =>
      exact TcpLayerTopTimersTickShared.nonDecreasing_append_list before.non_decreasing below times
    case clock_eq =>
      have old := before.clock_eq
      rcases moved with same | some_
      · exact (TcpLayerTopTimersTickShared.latest_append_const _ (old.symm.trans (congrArg UScalar.val same.symm)) times).symm
      · obtain ⟨e, rest, rfl⟩ := List.exists_cons_of_ne_nil some_
        rw [List.append_cons]
        refine (TcpLayerTopTimersTickShared.latest_append_const _ ?_ fun e' member => times e' (List.mem_cons_of_mem _ member)).symm
        rw [Machines.Calls.latest_append, ← old]
        simp only [Rfc.latest, show (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).time e =
          some s'.clock.val from times e List.mem_cons_self, Option.getD_some, Nat.max_zero]
        exact Nat.max_eq_right H.clk_le
    case host_time_le =>
      intro e member ta time
      rw [toHostLog_append, List.mem_append] at member
      rcases member with old | new
      · exact (before.host_time_le e old ta time).trans H.clk_le
      · exact (TcpLayerTopDataGeneralProcEvs.time_of_quiet H.quiet e new ta time).le
    case row_now_le =>
      intro i r found
      rcases slot_after H i r found with ⟨rfl, rfl⟩ | ⟨-, old⟩
      · exact now
      · exact (before.row_now_le i r old).trans H.clk_le
    case row_ecn_hold_clock =>
      intro i r found
      rcases slot_after H i r found with ⟨rfl, rfl⟩ | ⟨-, old⟩
      · exact hold
      · exact (before.row_ecn_hold_clock i r old).clock_mono H.clk_le
    case row_fresh_isn =>
      intro i r found
      rcases slot_after H i r found with ⟨rfl, rfl⟩ | ⟨-, old⟩
      · exact isn
      · exact (before.row_fresh_isn i r old).clock_mono H.clk_le

/-- The replies, deferrals and reports the host holds, across the step. -/
theorem queue_after
    (H : SlotStep deviceMtu mem laws s s' cs cs' l es s'.clock.val at_ row row' init inc inc')
    (up : SlotUpdate mem { s with clock := s'.clock } s' at_ row')
    (before : HostQueueInv mem laws s l) (live : row.state ≠ .Closed)
    (owed : (row'.reset = row.reset ∧ ∀ st, ∀ e ∈ es, owedStep st e = some st) ∨ HostOwedMatch mem laws s' (l ++ es))
    (deferred : row'.state ≠ .Closed → (row'.cold_mask.val &&& conn.COLD_DEFERRED.val) ≠ 0 →
      (row.cold_mask.val &&& conn.COLD_DEFERRED.val) ≠ 0 ∧
        (TimersPast s.deferred_at row → TimersPast s.deferred_at row'))
    (reports : ∀ prs, pendingReports l = some prs → prs.Nodup →
      (∀ r, (slotRecordId at_ row, r) ∈ prs ↔ r ∈ rowPendingReports row) →
      ∃ prs', pendingReports (l ++ es) = some prs' ∧ prs'.Nodup ∧
        ∀ n r, (n, r) ∈ prs' ↔
          (((n, r) ∈ prs ∧ n ≠ slotRecordId at_ row) ∨
            (n = slotRecordId at_ row ∧ r ∈ rowPendingReports row')))
    (pending : row'.reports.pending = true ↔ rowPendingReports row' ≠ [])
    (reportsOwed : s'.reports_owed = false → row'.reports.pending = false)
    (advice : s.advice_owed = true → s'.advice_owed = true)
    (adviceOwed : s'.advice_owed = false → row'.retrans.negative_advice_owed = false) :
    HostQueueInv mem laws s' (l ++ es) := by
  have falls {a b : Bool} (up : a = true → b = true) (off : b = false) : a = false :=
    Bool.eq_false_iff.mpr fun on => by rw [up on] at off; cases off
  obtain ⟨prs, read, once, flags, held⟩ := before.pending_reports_match
  obtain ⟨prs', read', once', held'⟩ := reports prs read once fun r => by
    rw [held]
    constructor
    · rintro ⟨j, r0, found, named, there⟩
      rcases slot_before H j r0 found with ⟨rfl, rfl⟩ | ⟨other, -⟩
      · exact there
      · exact (other_id_ne j r0 other named).elim
    · exact fun there => ⟨at_, row, H.slot, rfl, there⟩
  exact
    { owed_match := by
        refine owed.elim (fun ⟨reset, quiet⟩ => ?_) id
        obtain ⟨ost, host, len, queue, named, rows, back⟩ := before.owed_match
        refine ⟨ost, ?_, by rw [up.owed_len]; exact len,
          fun k hk => by rw [up.owed_len] at hk; rw [up.owed, up.owed_start]; exact queue k hk, named, ?_, ?_⟩
        · unfold owedState at host ⊢
          rw [owedFrom_append, host]
          exact TcpLayerTopTimersTickShared.owedFrom_append_unchanged (quiet ost)
        · intro n entry member
          obtain ⟨j, r0, ends, sq, tos, hop, tp, tv, te, found, id_, resets, same⟩ := rows n entry member
          rcases slot_before H j r0 found with ⟨rfl, rfl⟩ | ⟨-, found⟩
          · exact ⟨j, row', ends, sq, tos, hop, tp, tv, te, slot_at H, (recordId_eq H).trans id_,
              reset.trans resets, same⟩
          · exact ⟨j, r0, ends, sq, tos, hop, tp, tv, te, found, id_, resets, same⟩
        · intro j r ends sq tos hop tp tv te found resets
          rcases slot_after H j r found with ⟨rfl, rfl⟩ | ⟨-, found⟩
          · rw [recordId_eq H]
            exact back j row ends sq tos hop tp tv te H.slot (reset.symm.trans resets)
          · exact back j r ends sq tos hop tp tv te found resets
      deferred_rows_sync := fun ⟨j, r, found, open_, bit⟩ => by
        rw [up.deferred_mask]
        rcases slot_after H j r found with ⟨rfl, rfl⟩ | ⟨-, found⟩
        · exact before.deferred_rows_sync ⟨j, row, H.slot, live, (deferred open_ bit).1⟩
        · exact before.deferred_rows_sync ⟨j, r, found, open_, bit⟩
      deferred_row_logged := fun j r found open_ bit => by
        rw [up.deferred_at]
        refine List.mem_append_left _ ?_
        rcases slot_after H j r found with ⟨rfl, rfl⟩ | ⟨-, found⟩
        · rw [recordId_eq H]
          exact before.deferred_row_logged j row H.slot live (deferred open_ bit).1
        · exact before.deferred_row_logged j r found open_ bit
      deferred_timers := fun j r found open_ bit => by
        rw [up.deferred_at]
        rcases slot_after H j r found with ⟨rfl, rfl⟩ | ⟨-, found⟩
        · obtain ⟨put, past⟩ := deferred open_ bit
          exact past (before.deferred_timers j row H.slot live put)
        · exact before.deferred_timers j r found open_ bit
      deferred_owed_imp := fun set_ => by
        rw [up.deferred_mask] at set_; rw [up.owed_len, up.deferred_at]; exact before.deferred_owed_imp set_
      deferred_mask_bits := by rw [up.deferred_mask]; exact before.deferred_mask_bits
      deferred_at_far := fun none_ => by
        rw [up.deferred_mask] at none_; rw [up.deferred_at]; exact before.deferred_at_far none_
      reports_owed_sound := fun off j r found => by
        rcases slot_after H j r found with ⟨rfl, rfl⟩ | ⟨-, found⟩
        · exact reportsOwed off
        · exact before.reports_owed_sound (falls H.reports_owed off) j r found
      advice_owed_sound := fun off j r found => by
        rcases slot_after H j r found with ⟨rfl, rfl⟩ | ⟨-, found⟩
        · exact adviceOwed off
        · exact before.advice_owed_sound (falls advice off) j r found
      pending_reports_match := by
        refine ⟨prs', read', once', fun j r found => ?_, fun n rp => ?_⟩
        · rcases slot_after H j r found with ⟨rfl, rfl⟩ | ⟨-, found⟩
          · exact pending
          · exact flags j r found
        · rw [held' n rp]
          constructor
          · rintro (⟨member, other⟩ | ⟨rfl, there⟩)
            · obtain ⟨j, r0, found, id_, there⟩ := (held n rp).1 member
              rcases slot_before H j r0 found with ⟨rfl, rfl⟩ | ⟨-, found⟩
              · exact (other id_.symm).elim
              · exact ⟨j, r0, found, id_, there⟩
            · exact ⟨at_, row', slot_at H, recordId_eq H, there⟩
          · rintro ⟨j, r, found, id_, there⟩
            rcases slot_after H j r found with ⟨rfl, rfl⟩ | ⟨other, found⟩
            · exact .inr ⟨id_.symm.trans (recordId_eq H), there⟩
            · exact .inl ⟨(held n rp).2 ⟨j, r, found, id_, there⟩, fun same => other_id_ne j r other (id_.trans same)⟩ }

/-- The host relation across a step that changes one connection, from what the step changed. -/
theorem rel_after
    (H : SlotStep deviceMtu mem laws s s' cs cs' l es s'.clock.val at_ row row' init inc inc')
    (rel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (reads' : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog (l ++ es)) cs'
      (tcpCookieTags cookieKey))
    (rows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (floors : NotBeforeInv deviceMtu mem laws s cs l) (due : DueInv deviceMtu mem laws s cs l)
    (clock : ClockInv mem laws config key cookieKey deviceMtu s' (l ++ es))
    (queue : HostQueueInv mem laws s' (l ++ es))
    (observed : SlotLogObservation config.receive_bytes key cookieKey deviceMtu l es h')
    (logged : OnlyLogged (toHostLog es)) (opened : OpenedLog (toHostLog (l ++ es)))
    (sizes : ∀ e ∈ es, e.sizeQuiet = true) (calls : ∀ e ∈ es, e.callQuiet = true)
    (rows' : RowsInv mem laws config key cookieKey deviceMtu s' cs' (l ++ es))
    (floor : ChangedNotBefore deviceMtu mem laws s' cs' (l ++ es) at_ row' inc')
    (dues : NotBeforeInv deviceMtu mem laws s' cs' (l ++ es) →
      ChangedDue deviceMtu mem laws s' cs' (l ++ es) at_ row' inc') :
    TcpTopRel mem laws config key cookieKey deviceMtu s' (l ++ es) h' ∧
      NotBeforeInv deviceMtu mem laws s' cs' (l ++ es) ∧ DueInv deviceMtu mem laws s' cs' (l ++ es) := by
  have floors' := notBefore_after H rows floors floor
  have due' := due_after H rows due (dues floors')
  obtain ⟨_, owed, -⟩ := queue.owed_match
  obtain ⟨_, reports, -⟩ := queue.pending_reports_match
  exact ⟨
    { kept := observed.kept ⟨⟨cs', reads', rows'.timers_kept⟩, ⟨_, owed⟩, ⟨_, reports⟩, clock.non_decreasing,
        unmatchedIcmpOk_append rel.kept.allowed.2.2.2.2.1 observed.noIcmp,
        TcpLayerTopRecoverable.hostChallengeThrottleOk_without_host_limit rfl,
        lastRulesOk_append rel.kept.allowed.2.2.2.2.2.2 sizes calls⟩
      clock_inv := clock
      host_queue := queue
      witness := ⟨cs', reads', rows', floors', due'⟩
      only_logged := rel.only_logged.appendCalls logged
      opened := opened }, floors', due'⟩

/-- The step is on time when the changed record is: its ACKs went in time or can still go, and a record that ended
had its last ACK. -/
theorem onTime_after
    (H : SlotStep deviceMtu mem laws s s' cs cs' l es s'.clock.val at_ row row' init inc inc')
    (rel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (rel' : TcpTopRel mem laws config key cookieKey deviceMtu s' (l ++ es) h')
    (reads : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs
      (tcpCookieTags cookieKey))
    (reads' : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog (l ++ es)) cs'
      (tcpCookieTags cookieKey))
    (rows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (rows' : RowsInv mem laws config key cookieKey deviceMtu s' cs' (l ++ es))
    (acks : (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).Recoverable l s'.clock.val →
      AckDeadlinesOkCalls (l ++ es) (slotRecordId at_ row) inc'.agreed inc'.proto ∧
        (row'.state = .Closed → FinishedAckOkCalls (l ++ es) (slotRecordId at_ row) inc'.agreed inc'.proto) ∧
        (row'.state ≠ .Closed → ∀ idx r, inc'.proto[idx]? = some (.received r) →
          needsAck inc'.agreed (inc'.proto.take idx) r = true → r.t + ackDelayMs ≤ s'.clock.val →
          (∃ k tx, idx < k ∧ k < inc'.proto.length ∧ inc'.proto[k]? = some (.sent tx) ∧
            tx.t < r.t + ackDelayMs ∧ acksRx inc'.agreed (inc'.proto.take idx) r tx = true) ∨
          AckDeferredBelow (l ++ es) (slotRecordId at_ row) r)) :
    OnTime (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)) l es s'.clock.val s'.clock.val := by
  intro recoverable
  obtain ⟨deadlines, finished, live⟩ := acks recoverable
  have allowed := rel'.kept.allowed
  refine TcpLayerTopDataRelOnTime.recoverable_of_tcpTopInv_step recoverable rel.clock_inv reads rows rel'.clock_inv
    rel'.host_queue reads' rows' (fun _ => List.mem_append_left _) (rel.clock_inv.clock_eq.symm.trans_le H.clk_le)
    rel'.clock_inv.clock_eq.ge ?_ ?_ allowed.2.2.2.2.1 allowed.2.2.2.2.2.2
  · intro i r c active
    rcases active_after H rows i r c active with ⟨rfl, rfl, rfl⟩ | ⟨other, old⟩
    · rw [recordId_eq H]
      exact .inr ⟨deadlines, live active.2.1⟩
    · exact .inl ⟨H.cs'_other _ (other_id_ne i r other), old.2.2.2.in_names⟩
  · intro n named c member unowned
    have named := (names_after H n).mp named
    have over := (rows'.closed_inc_ended n ((names_after H n).mpr named) c member unowned).1
    have was (member : c ∈ cs n) : n ∈ names (toHostLog l) ∧ c ∈ cs n ∧ ¬ ActiveRowOwns deviceMtu mem laws s l n c :=
      ⟨named, member, fun ⟨_, _, _, _, _, matched⟩ => Bool.false_ne_true (matched.not_ended.symm.trans over)⟩
    rcases mem_cs' H member with ⟨rfl, old⟩ | ⟨rfl, rfl⟩ | ⟨-, old⟩
    · exact .inl (was (mem_init H old))
    · by_cases state : row'.state = .Closed
      · exact .inr ⟨deadlines, finished state⟩
      · have matched := match_of_last rows' (slot_at H) state (getLast_at H)
        exact (unowned ⟨at_, row', slot_at H, state, recordId_eq H, recordId_eq H ▸ matched⟩).elim
    · exact .inl (was old)

end TcpLayerTopFrameHostRel
