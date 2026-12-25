import RfcFormTcpCalls.PathAndReceive
import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import AddressOctets
import Pool
import TcpProtoSpec.SackRecovery
import CodecMeaning.Copy
import TcpProtoSpec.SendStream
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.DeferredRtoOriginSnocReceivedNp
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.ClockFrame
import TcpLayer.Lemmas.Data.General.Proc.Host.ActiveRowIncOld
import TcpLayer.Lemmas.Recoverable.Host.Lists
import TcpLayer.Lemmas.Recoverable.Recoverable
import TcpLayer.Lemmas.RowsInvPlus.Prepare.Begun
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Reset.OweWithResetExact
import TcpLayer.Lemmas.Timers.Tick.Frame
import TcpLayer.Lemmas.Timers.Tick.Frame.Log
import TcpLayer.Lemmas.Timers.Tick.LogParts
import TcpLayer.Lemmas.Timers.Tick.Shared.EvTimeLeOfRecReads
import TcpLayer.Lemmas.Timers.Tick.Slot
import TcpLayer.Inv.TopInv.RowsInvKeep
import TcpLayer.Lemmas.Frame.Rows.Parts
import TcpLayer.Lemmas.Cookie.Tag

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopTimersTickSlot
open TcpLayerTopTimersTickNow
open TcpLayerTopTimersTickFrame
open TcpLayerTopTimersTickLogParts
open TcpLayerTopTimersTickFrameLog
open TcpLayerScoreboard (ok_inj)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopTimersTickFrameRe

variable {cookies : Option TcpProtoSpec.Cookie.Tag}

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

/-! # Phase 4 (`TcpLayerTopTimersTickFrameRe`): a SYN-RECEIVED row starts its record's next log

`rel_of_slot_reincarnate` (Frame D): as Frame B, but the row was SYN-RECEIVED and its
record's log ends (R2 timeout, `toListenTimeout`) and a next log starts: the row
returns to LISTEN (`listen_again`, next log `.listen`). The record's reading gains the ended log
`ie` and the new log `cn`; the row owns `cn`.
-/

/-- History facts of a record that ends without a new TIME-WAIT handoff. -/
structure ReincarnationHistory (log suffix : List (HostEv Msg)) (cs cs' : Nat → List (Inc Msg))
    (nm : Nat) : Prop where
  ordinary : ∀ n x t, HostEv.conn n x ∈ suffix → x.ev ≠ .entry (.wire (.closed t .handOff))
  current : ∀ i n,
    (current (cs' n) (subLog n (log.take i)).length).map TcpLayerTopRecoverable.key =
    (current (cs n) (subLog n (log.take i)).length).map TcpLayerTopRecoverable.key
  past_ended : ∀ k < (subLog nm log).length, ∀ c, incAt (cs' nm) k = some c → ended c.proto = true

open TcpLayerTopRecoverable (key total subLog_length_last subLog_take_length_le) in
open TcpLayerTopHandshakeHostLog (totalOwn totalOwn_append totalOwn_cons totalOwn_nil
  current_append_left incAt_append_left) in
open TcpLayerTopTimersTickReads (extendMany extendMany_own_length current_key_extendMany) in
theorem ReincarnationHistory.of_extension {Secret : Type} {cfgOf : Secret → LocalConfig}
    {secret : Secret} {tolerance : Nat} {cfg : EndpointConfig}
    {log suffix : List (HostEv Msg)} {cs cs' : Nat → List (Inc Msg)}
    {nm : Nat} {pre rest : List (Inc Msg)} {old : Inc Msg} {events : List (Ev Msg)}
    (reads : HostReads cfgOf secret tolerance cfg log cs cookies) (named : nm ∈ names log)
    (before : cs nm = pre ++ [old])
    (after : cs' nm = (pre ++ [extendMany old events]) ++ rest)
    (other : ∀ n, n ≠ nm → cs' n = cs n) (added : events ≠ [])
    (endedNow : ended (extendMany old events).proto = true)
    (ordinary : ∀ n x t, HostEv.conn n x ∈ suffix → x.ev ≠ .entry (.wire (.closed t .handOff))) :
    ReincarnationHistory log suffix cs cs' nm := by
  have previousLength := subLog_length_last reads named before
  have extendedLength : totalOwn (pre ++ [extendMany old events]) =
      (subLog nm log).length + events.length := by
    rw [previousLength, totalOwn_append, totalOwn_cons, totalOwn_nil, extendMany_own_length]
    change totalOwn pre + (old.own.length + events.length + 0) =
      totalOwn pre + old.own.length + events.length
    omega
  have adds : 0 < events.length := by
    cases events with
    | nil => exact (added rfl).elim
    | cons => simp
  refine ⟨ordinary, ?_, ?_⟩
  · intro i n
    by_cases selected : n = nm
    · subst n
      have bound := subLog_take_length_le nm log i
      rw [after, before,
        current_append_left _ _ (by rw [extendedLength]; omega)]
      exact current_key_extendMany old events pre _ (by rw [← previousLength]; exact bound)
    · rw [other n selected]
  · intro k bound c found
    rw [after, incAt_append_left _ _ (by rw [extendedLength]; omega)] at found
    have member := incAt_mem _ _ _ found
    rcases List.mem_append.mp member with prior | last
    · have linked := (reads.1 nm named).2.1
      rw [before] at linked
      exact Uniq.ended_of_mem_init_linked pre old linked c prior
    · rw [List.mem_singleton.mp last]
      exact endedNow

section

variable {cookies : Option TcpProtoSpec.Cookie.Tag}

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-- **Frame D.** A live four-tuple leaves its current connection record. The old
record ends and the selected row may carry a new record. -/
theorem rel_of_slot_reincarnate_with_arrival_clock {s s' : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
    {h next : List LayerEv} {at_ : Usize} {row row' : conn.Conn Bf Rn}
    {es : List (CallsEv Msg)} {xs : List (Tagged Msg)}
    (hRel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    {cs : Nat → List (Inc Msg)}
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (hRows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (hnb : NotBeforeInv deviceMtu mem laws s cs l)
    (hdueBefore : DueInv deviceMtu mem laws s cs l)
    (hslot : SlotSome mem s at_ row)
    (hup : SlotUpdate mem { s with clock := s'.clock } s' at_ row')
    (hclock : s.clock.val ≤ s'.clock.val)
    (hlatest : (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).latest (l ++ es) = s'.clock.val)
    (hfar : s'.clock.val < seq.FAR.val)
    (hro : s.reports_owed = true → s'.reports_owed = true)
    (hao : s.advice_owed = true → s'.advice_owed = true)
    (hgen : row'.generation = row.generation)
    (hends : row'.ends = row.ends)
    (hbound : row'.bound = row.bound)
    (hreset : row'.reset = row.reset)
    (oldTuple : HasFourTuple row.state)
    (hst_new : row'.state = .Listen ∨ row'.state = .TimeWait ∨ row'.state = .Closed)
    (hdefer : row'.state ≠ .Closed → (row'.cold_mask.val &&& conn.COLD_DEFERRED.val) ≠ 0 →
      (row.cold_mask.val &&& conn.COLD_DEFERRED.val) ≠ 0)
    (hhost : toHostLog es = xs.map (HostEv.conn (slotRecordId at_ row)))
    (hlogged : OnlyLogged (toHostLog es))
    (hxopen : ∀ x ∈ xs, x.ev.isOpen = false)
    (hxtime : ∀ x ∈ xs, x.ev.time = some s'.clock.val)
    (htime : ∀ e ∈ es, e.time = some s'.clock.val)
    (howed : ∀ st, ∀ e ∈ es, owedStep st e = some st)
    (hprs : ∀ prs, pendingReports l = some prs → prs.Nodup →
      (∀ r, (slotRecordId at_ row, r) ∈ prs ↔ r ∈ rowPendingReports row) →
      ∃ prs', pendingReports (l ++ es) = some prs' ∧ prs'.Nodup ∧
        ∀ n r, (n, r) ∈ prs' ↔
          (((n, r) ∈ prs ∧ n ≠ slotRecordId at_ row) ∨
            (n = slotRecordId at_ row ∧ r ∈ rowPendingReports row')))
    (hpend : row'.reports.pending = true ↔ rowPendingReports row' ≠ [])
    {cs' : Nat → List (Inc Msg)} {ie cn : Inc Msg}
    (history : ReincarnationHistory (toHostLog l) (toHostLog es) cs cs'
      (slotRecordId at_ row))
    (hnew :
        HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
          (toHostLog (l ++ es)) cs' (tcpCookieTags cookieKey) ∧
        (∀ n, n ≠ slotRecordId at_ row → cs' n = cs n) ∧
        (∀ c ∈ cs' (slotRecordId at_ row),
          c ∈ (cs (slotRecordId at_ row)).dropLast ∨ c = ie ∨ c = cn) ∧
        IncFacts ie ∧ IncFacts cn ∧
        SlotInv laws config key cookieKey deviceMtu cs' (l ++ es) s'.clock s'.reports_owed s'.advice_owed at_ row' ∧
        ClosedIncOk config key cookieKey deviceMtu (l ++ es) (slotRecordId at_ row) ie ∧
        (row'.state ≠ .Closed →
          RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) (l ++ es) (slotRecordId at_ row) row' cn) ∧
        (row'.state = .Closed → ClosedIncOk config key cookieKey deviceMtu (l ++ es) (slotRecordId at_ row) cn))
    (hclosed : ∀ n c, ClosedIncOk config key cookieKey deviceMtu l n c →
      n ∈ names (toHostLog (l ++ es)) → c ∈ cs' n →
      Uniq.AllReopenClean (cs' n) → Uniq.AllListenStartClean (cs' n) →
      Uniq.SynsWsConsistent c.proto →
      (∀ e ∈ toHostLog (l ++ es), ∀ t, e.time = some t →
        t ≤ (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).latest (l ++ es)) →
      ClosedIncOk config key cookieKey deviceMtu (l ++ es) n c)
    (hmatched : UnmatchedIcmpOk (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (l ++ es) (tcpCookieTags cookieKey))
    (hpathOk : PathAndReceiveOk (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (l ++ es) (tcpCookieTags cookieKey))
    (hkept : (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).Allowed (l ++ es) →
      Kept (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)) tcpReading (l ++ es) next)
    (paws : ie.agreed.pawsEnabled = true ∧ cn.agreed.pawsEnabled = true)
    (sends : TcpProtoSpec.HostCalls.SendsCover ie.agreed ie.proto ∧
      TcpProtoSpec.HostCalls.SendsCover cn.agreed cn.proto)
    (firsts : TakesFirst ie.agreed ie.proto ∧ TakesFirst cn.agreed cn.proto)
    (hdtw : TcpLayerTopInv.TimersPast s.deferred_at row → row'.state ≠ .Closed →
      (row'.cold_mask.val &&& conn.COLD_DEFERRED.val) ≠ 0 → s.deferred_at.val ≤ s.clock.val →
      TcpLayerTopInv.TimersPast s.deferred_at row' := by dtw_step_at)
    (timer : TimerFirst (HasFourTuple row.state) xs := by exact TimerFirst.none rfl) :
    TcpTopRel mem laws config key cookieKey deviceMtu s' (l ++ es) next ∧
      HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog (l ++ es)) cs' (tcpCookieTags cookieKey) ∧
      RowsInv mem laws config key cookieKey deviceMtu (s') cs' (l ++ es) ∧
      NotBeforeInv deviceMtu mem laws (s') cs' (l ++ es) ∧
      DueInv deviceMtu mem laws (s') cs' (l ++ es) ∧
      ∀ n, n ≠ slotRecordId at_ row → cs' n = cs n := by
  have hlive : row.state ≠ .Closed := by intro h0; simp [HasFourTuple, h0] at oldTuple
  have hdefer' : row'.state ≠ .Closed → (row'.cold_mask.val &&& conn.COLD_DEFERRED.val) ≠ 0 →
      row.state ≠ .Closed ∧ (row.cold_mask.val &&& conn.COLD_DEFERRED.val) ≠ 0 :=
    fun hn hb => ⟨hlive, hdefer hn hb⟩
  have hci := hRel.clock_inv
  have hq := hRel.host_queue
  have hid0 : slotRecordId at_ row' = slotRecordId at_ row := by unfold slotRecordId; rw [hgen]
  set nm := slotRecordId at_ row with hnm_def
  have hid : slotRecordId at_ row' = nm := hid0
  have hcases := slot_cases hup hslot
  have hold := slotInv_of_invs hci hq hRows hnb hdueBefore hslot
  obtain ⟨hR', hcs_ne, hcs_nm, hfe, hfn, hnw, hcl_e, hrmi', hcl_n⟩ := hnew
  have hL : toHostLog (l ++ es) = toHostLog l ++ xs.map (HostEv.conn nm) := by
    rw [toHostLog_append, hhost]
  have hnames : ∀ n, n ∈ names (toHostLog (l ++ es)) → n ∈ names (toHostLog l) ∨ n = nm := by
    intro n hn
    rw [hL, TcpLayerTopRecoverable.names_append, List.mem_append] at hn
    rcases hn with hn | hn
    · exact Or.inl hn
    · exact Or.inr (names_conns hn)
  -- Slot correspondence.
  have hother_slot : ∀ j r, j ≠ at_ → SlotSome mem s j r → slotRecordId j r ≠ nm := by
    intro j r hj _ heq
    exact hj (slotRecordId_eq_iff heq)
  have hall : ∀ j r, SlotSome mem s' j r →
      SlotInv laws config key cookieKey deviceMtu cs' (l ++ es) s'.clock s'.reports_owed s'.advice_owed j r := by
    intro j r hs
    rcases (hcases j r).1 hs with ⟨rfl, rfl⟩ | ⟨hj, hs0⟩
    · exact hnw
    · have hne := hother_slot j r hj hs0
      exact slotInv_append_other_mono hhost hxopen hne (hcs_ne _ hne)
        (slotInv_of_invs hci hq hRows hnb hdueBefore hs0) hclock hro hao
  have hold_slot : ∀ j r, SlotSome mem s' j r → j ≠ at_ → SlotSome mem s j r := by
    intro j r hs hj
    rcases (hcases j r).1 hs with ⟨rfl, _⟩ | ⟨_, hs0⟩
    · exact absurd rfl hj
    · exact hs0
  have hnew_slot : ∀ j r, SlotSome mem s j r → j ≠ at_ → SlotSome mem s' j r :=
    fun j r hs hj => (hcases j r).2 (Or.inr ⟨hj, hs⟩)
  have hrow_at : ∀ r, SlotSome mem s at_ r → r = row := by
    intro r hs
    obtain ⟨_, _, _, h1⟩ := hs
    obtain ⟨_, _, _, h2⟩ := hslot
    exact Option.some.inj (ok_inj (h1.symm.trans h2))
  -- The record of the row is in the log, and its earlier logs have ended.
  have hnm_names : nm ∈ names (toHostLog l) := by
    have hli := hold.slot_wf.listener
    have hft := hold.slot_wf.connected
    by_cases hl : row.state = .Listen
    · obtain ⟨_, _, _, hm, _⟩ := hli hl; exact hm.in_names
    · have h4 : HasFourTuple row.state := by
        cases hs : row.state <;> first | exact absurd hs hlive | exact absurd hs hl | trivial
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
        _, _, _, hm, _⟩ := hft h4
      exact hm.in_names
  have hended_pre : ∀ c ∈ (cs nm).dropLast, ended c.proto = true :=
    ended_of_dropLast none (cs nm) (hR.1 nm hnm_names).2.1
  -- Owners of logs.
  have hnot_owned_old : ∀ n c, n ≠ nm → ¬ ActiveRowOwns deviceMtu mem laws s' (l ++ es) n c →
      ¬ ActiveRowOwns deviceMtu mem laws s l n c := by
    rintro n c hn hno ⟨j, r0, hs0, hst0, hidr, hm⟩
    have hj : j ≠ at_ := by
      rintro rfl
      rw [hrow_at r0 hs0] at hidr
      exact hn hidr.symm
    exact hno ⟨j, r0, hnew_slot j r0 hs0 hj, hst0, hidr,
      rmi_append_conns hhost hxopen (fun _ => by rw [← hidr]; exact hother_slot j r0 hj hs0) hm⟩
  have hnot_owned_ended : ∀ n c, ended c.proto = true → ¬ ActiveRowOwns deviceMtu mem laws s l n c := by
    rintro n c hend ⟨j, r0, _, _, _, hm⟩
    rw [hm.not_ended] at hend; cases hend
  -- ClockInv.
  have hnd' : NonDecreasing (l ++ es) :=
    TcpLayerTopTimersTickShared.nonDecreasing_append_list hci.non_decreasing
      (fun ev he t ht => Nat.le_trans (TcpLayerTopTimersReset.calls_time_le_clock hci ev he t ht) hclock)
      htime
  have hClk' : ClockInv mem laws config.receive_bytes key cookieKey deviceMtu s' (l ++ es) := by
    refine hci.frame [.log, .clock, .rows, .cookieSentAt] ?_ ?_
    · clock_same
      case key => exact hup.key_eq
      case cookies => exact hup.cookies
      case cookieAckMtu => exact hup.cookie_ack_mtu
      case deviceMtu => exact hup.device_mtu
      case owed => exact hup.owed
      case owedLen => exact hup.owed_len
      case owedStart => exact hup.owed_start
      case turn => exact hup.turn
      case count => exact hup.count
      case deferredMask => exact hup.deferred_mask
      case deferredAt => exact hup.deferred_at
      case resets => exact fun before => before.append (.of_times htime (hhost ▸
        List.forall_mem_map.mpr fun tag found _ time => Option.some.inj (time.symm.trans (hxtime tag found))))
    · clock_rest
      case clock_lt_far => exact hfar
      case non_decreasing => exact hnd'
      case clock_eq => exact hlatest.symm
      case host_time_le =>
        intro e he ta hta
        rw [hL, List.mem_append] at he
        rcases he with he | he
        · exact Nat.le_trans (hci.host_time_le e he ta hta) hclock
        · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 he
          change x.ev.time = some ta at hta
          rw [hxtime x hx] at hta
          exact le_of_eq (Option.some.inj hta).symm
      case row_now_le => exact fun j r hs => (hall j r hs).row_now_le
      case row_ecn_hold_clock => exact fun j r hs => (hall j r hs).row_ecn_hold_clock
      case row_fresh_isn => exact fun j r hs => (hall j r hs).row_fresh_isn
  -- HostQueueInv.
  obtain ⟨ost, host, hq1, hq2, hq3, hq4, hq5⟩ := hq.owed_match
  have host' : owedState (l ++ es) = some ost := by
    unfold owedState at host ⊢
    rw [owedFrom_append, host]
    exact TcpLayerTopTimersTickShared.owedFrom_append_unchanged (howed ost)
  obtain ⟨prs, hprs0, hprs_nd, hp2, hp3⟩ := hq.pending_reports_match
  have hat_prs : ∀ r, (nm, r) ∈ prs ↔ r ∈ rowPendingReports row := by
    intro r
    rw [hp3 nm r]
    constructor
    · rintro ⟨j, r0, hs0, hidr, hr⟩
      have hj : j = at_ := slotRecordId_eq_iff hidr
      subst hj
      rw [hrow_at r0 hs0] at hr; exact hr
    · intro hr; exact ⟨at_, row, hslot, rfl, hr⟩
  obtain ⟨prs', hprs', hprs'_nd, hprs'_mem⟩ := hprs prs hprs0 hprs_nd hat_prs
  have hQ' : HostQueueInv mem laws s' (l ++ es) :=
    { owed_match := by
        refine ⟨ost, host', by rw [hup.owed_len]; exact hq1,
          fun k hk => by rw [hup.owed_len] at hk; rw [hup.owed, hup.owed_start]; exact hq2 k hk,
          hq3, ?_, ?_⟩
        · intro n entry hmem
          obtain ⟨j, r0, ends, sq, tos, hop, tp, tv, te, hs0, hidr, hrs, hm⟩ := hq4 n entry hmem
          by_cases hj : j = at_
          · subst hj
            rw [hrow_at r0 hs0] at hidr hrs
            exact ⟨j, row', ends, sq, tos, hop, tp, tv, te, (hcases j row').2 (Or.inl ⟨rfl, rfl⟩),
              by rw [hid]; exact hidr, by rw [hreset]; exact hrs, hm⟩
          · exact ⟨j, r0, ends, sq, tos, hop, tp, tv, te, hnew_slot j r0 hs0 hj, hidr, hrs, hm⟩
        · intro j r ends sq tos hop tp tv te hs hrs
          rcases (hcases j r).1 hs with ⟨rfl, rfl⟩ | ⟨_, hs0⟩
          · rw [hreset] at hrs; rw [hid]
            exact hq5 _ row ends sq tos hop tp tv te hslot hrs
          · exact hq5 j r ends sq tos hop tp tv te hs0 hrs
      deferred_rows_sync := fun ⟨j, r, hs, hst, hbit⟩ => by
        rw [hup.deferred_mask]
        rcases (hcases j r).1 hs with ⟨rfl, rfl⟩ | ⟨_, hs0⟩
        · obtain ⟨h1, h2⟩ := hdefer' hst hbit
          exact hq.deferred_rows_sync ⟨_, row, hslot, h1, h2⟩
        · exact hq.deferred_rows_sync ⟨j, r, hs0, hst, hbit⟩
      deferred_row_logged := fun j r hs hst hbit => by
        rw [hup.deferred_at]
        rcases (hcases j r).1 hs with ⟨rfl, rfl⟩ | ⟨_, hs0⟩
        · obtain ⟨h1, h2⟩ := hdefer' hst hbit
          rw [hid]
          exact List.mem_append_left _ (hq.deferred_row_logged _ row hslot h1 h2)
        · exact List.mem_append_left _ (hq.deferred_row_logged j r hs0 hst hbit)
      deferred_timers := fun j r hs hst hbit => by
        rw [hup.deferred_at]
        rcases (hcases j r).1 hs with ⟨rfl, rfl⟩ | ⟨_, hs0⟩
        · obtain ⟨h1, h2⟩ := hdefer' hst hbit
          exact hdtw (hq.deferred_timers _ row hslot h1 h2) hst hbit (hq.put_off_le hci hslot h1 h2)
        · deferred_tw (hq.deferred_timers j r hs0 hst hbit)
      deferred_owed_imp := fun hm => by
        rw [hup.deferred_mask] at hm; rw [hup.owed_len]; exact hq.deferred_owed_imp hm
      deferred_mask_bits := by rw [hup.deferred_mask]; exact hq.deferred_mask_bits
      deferred_at_far := fun hm => by
        rw [hup.deferred_mask] at hm; rw [hup.deferred_at]; exact hq.deferred_at_far hm
      reports_owed_sound := fun h0 j r hs => (hall j r hs).reports_owed_sound h0
      advice_owed_sound := fun h0 j r hs => (hall j r hs).advice_owed_sound h0
      pending_reports_match := by
        refine ⟨prs', hprs', hprs'_nd, fun j r hs => ?_, fun n rp => ?_⟩
        · rcases (hcases j r).1 hs with ⟨rfl, rfl⟩ | ⟨_, hs0⟩
          · exact hpend
          · exact hp2 j r hs0
        · rw [hprs'_mem n rp]
          constructor
          · rintro (⟨hmem, hn⟩ | ⟨rfl, hr⟩)
            · obtain ⟨j, r0, hs0, hidr, hr⟩ := (hp3 n rp).1 hmem
              have hj : j ≠ at_ := by
                rintro rfl
                rw [hrow_at r0 hs0] at hidr
                exact hn hidr.symm
              exact ⟨j, r0, hnew_slot j r0 hs0 hj, hidr, hr⟩
            · exact ⟨at_, row', (hcases at_ row').2 (Or.inl ⟨rfl, rfl⟩), hid, hr⟩
          · rintro ⟨j, r, hs, hidr, hr⟩
            rcases (hcases j r).1 hs with ⟨rfl, rfl⟩ | ⟨hj, hs0⟩
            · rw [hid] at hidr; subst hidr
              exact Or.inr ⟨rfl, hr⟩
            · exact Or.inl ⟨(hp3 n rp).2 ⟨j, r, hs0, hidr, hr⟩,
                fun hn => hother_slot j r hj hs0 (hidr.trans hn)⟩ }
  -- RowsInv.
  have hcs_cases : ∀ n, n ∈ names (toHostLog (l ++ es)) → ∀ c ∈ cs' n,
      (n ∈ names (toHostLog l) ∧ c ∈ cs n ∧ (n = nm → ended c.proto = true)) ∨
        (n = nm ∧ c = ie) ∨ (n = nm ∧ c = cn) := by
    intro n hn c hc
    by_cases hnn : n = nm
    · rw [hnn] at hc ⊢
      rcases hcs_nm c hc with hpre | rfl | rfl
      · exact Or.inl ⟨hnm_names, List.mem_of_mem_dropLast hpre, fun _ => hended_pre c hpre⟩
      · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
      · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
    · rw [hcs_ne n hnn] at hc
      rcases hnames n hn with h1 | h1
      · exact Or.inl ⟨h1, hc, fun h => absurd h hnn⟩
      · exact absurd h1 hnn
  have reopenClean : ∀ n, n ∈ names (toHostLog (l ++ es)) → Uniq.AllReopenClean (cs' n) := by
    intro n hn c hc
    rcases hcs_cases n hn c hc with ⟨h1, h2, _⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact hRows.reopen_no_syn_data n h1 c h2
    · exact hfe.1
    · exact hfn.1
  have listenClean : ∀ n, n ∈ names (toHostLog (l ++ es)) → Uniq.AllListenStartClean (cs' n) := by
    intro n hn c hc
    rcases hcs_cases n hn c hc with ⟨h1, h2, _⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact hRows.listen_start_clean n h1 c h2
    · exact hfe.2.1
    · exact hfn.2.1
  have synClean : ∀ n, n ∈ names (toHostLog (l ++ es)) → ∀ c ∈ cs' n,
      Uniq.SynsWsConsistent c.proto := by
    intro n hn c hc
    rcases hcs_cases n hn c hc with ⟨h1, h2, _⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact hRows.all_syns_ws n h1 c h2
    · exact hfe.2.2
    · exact hfn.2.2
  have postTime : ∀ e ∈ toHostLog (l ++ es), ∀ t, e.time = some t →
      t ≤ (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).latest (l ++ es) := by
    rw [← hClk'.clock_eq]
    exact hClk'.host_time_le
  have complete : TcpLayerTopFrameToListen.HandOffsComplete (toHostLog (l ++ es)) := by
    rw [toHostLog_append]
    exact TcpLayerTopFrameToListen.handOffsComplete_append_safe hRows.handOffs_complete history.ordinary
  have oldActive (j : Usize) (r : conn.Conn Bf Rn) (c : Inc Msg)
      (active : ActiveRowInc deviceMtu mem laws s' cs' (l ++ es) j r c) (different : j ≠ at_) :
      ActiveRowInc deviceMtu mem laws s cs l j r c := by
    obtain ⟨slot, live, last, _⟩ := active
    have before := hold_slot j r slot different
    rw [hcs_ne _ (hother_slot j r different before)] at last
    exact ⟨before, live, last, TcpLayerTopDataGeneralProcHost.activeRowInc_old hRows before live last⟩
  have recipient : ∀ j r c, ActiveRowInc deviceMtu mem laws s' cs' (l ++ es) j r c →
      r.reopen.from_tw = true → hostHandedOff (toHostLog (l ++ es)) cs' (slotRecordId j r) c = true := by
    intro j r c active fromTw
    obtain ⟨slot, live, last, rowMatches⟩ := active
    rcases (hcases j r).1 slot with ⟨sameSlot, sameRow⟩ | ⟨different, before⟩
    · subst j; subst r
      obtain ⟨synReceived, _, _⟩ := hnw.reopen_saved_sync c ⟨live, last, rowMatches⟩ fromTw
      rcases hst_new with listens | waits | closed
      · rw [listens] at synReceived
        cases synReceived
      · rw [waits] at synReceived
        cases synReceived
      · exact (live closed).elim
    · have same := hcs_ne _ (hother_slot j r different before)
      rw [toHostLog_append, hostHandedOff_append_same same
        (fun i donor close t _ atTag closes _ =>
          TcpLayerTopFrameToListen.handOffRecipient_in_prefix hRows.handOffs_complete history.ordinary
            i donor close t atTag closes)
        (fun i n _ _ _ _ _ => TcpLayerTopRecoverable.handoffRead_eq_of_current_key (history.current i n))
        (fun i _ n _ => congrArg (·.listening)
          (TcpLayerTopRecoverable.stateOf_congr _ (history.current i n)))
        c (List.mem_of_getLast? last)]
      exact hRows.handoff_recipient j r c (oldActive j r c ⟨slot, live, last, rowMatches⟩ different) fromTw
  have floor : HandoffIsnFloor deviceMtu mem laws s' cs' (l ++ es) := by
    refine TcpLayerTopRecoverable.handoffIsnFloor_append hRows.handoff_isn_floor hRows.handOffs_complete
      (toHostLog_append l es) history.ordinary history.current ?_
    intro j r c active k bound chosen
    obtain ⟨slot, live, last, rowMatches⟩ := active
    rcases (hcases j r).1 slot with ⟨sameSlot, sameRow⟩ | ⟨different, before⟩
    · subst j; subst r
      rw [hid] at bound chosen
      exact (Bool.false_ne_true (rowMatches.not_ended.symm.trans (history.past_ended k bound c chosen))).elim
    · have old := oldActive j r c ⟨slot, live, last, rowMatches⟩ different
      rw [hcs_ne _ (hother_slot j r different before)] at chosen
      exact ⟨j, r, c, old, rfl, rfl, id, chosen⟩
  have hRows' : RowsInv mem laws config key cookieKey deviceMtu s' cs' (l ++ es) :=
    hRows.keep (gen := hup.generation) (complete := complete) (recipient := recipient) (floor := floor)
      (paws := hRows.paws_used.step (fun n hn c hc => by
        rcases hcs_cases n hn c hc with ⟨h1, h2, _⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
        · exact Or.inl ⟨n, h1, c, h2, rfl⟩
        · exact Or.inr paws.1
        · exact Or.inr paws.2))
      (sends := hRows.sends_covered.step (fun n hn c hc => by
        rcases hcs_cases n hn c hc with ⟨h1, h2, _⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
        · exact Or.inl ⟨n, h1, c, h2, rfl, rfl⟩
        · exact Or.inr sends.1
        · exact Or.inr sends.2))
      (firsts := hRows.first_values.step (fun n hn c hc => by
        rcases hcs_cases n hn c hc with ⟨h1, h2, _⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
        · exact Or.inl ⟨n, h1, c, h2, rfl, rfl⟩
        · exact Or.inr firsts.1
        · exact Or.inr firsts.2))
      (fun _ hg => by
        rcases hnames _ hg with hg' | hg'
        · exact hg'
        · exact hg' ▸ hnm_names)
    { count_ok := by rw [hup.count]; exact hRows.count_ok
      rows := fun j r hs => (hall j r hs).toRowClauses
      reopen_no_syn_data := reopenClean
      listen_start_clean := listenClean
      all_syns_ws := synClean
      slot_wf := fun j r hs => (hall j r hs).slot_wf
      closed_inc_ended := fun n hn c hc hno => by
        rcases hcs_cases n hn c hc with ⟨h1, h2, h3⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · have hold_no : ¬ ActiveRowOwns deviceMtu mem laws s l n c := by
            by_cases hnn : n = nm
            · exact hnot_owned_ended n c (h3 hnn)
            · exact hnot_owned_old n c hnn hno
          exact hclosed n c (hRows.closed_inc_ended n h1 c h2 hold_no) hn hc
            (reopenClean n hn) (listenClean n hn) (synClean n hn c hc) postTime
        · exact hcl_e
        · by_cases hc' : row'.state = .Closed
          · exact hcl_n hc'
          · exact absurd ⟨at_, row', (hcases at_ row').2 (Or.inl ⟨rfl, rfl⟩), hc', hid,
              hrmi' hc'⟩ hno
      unique_tcb := fun i j r1 r2 hij hs1 hs2 hf1 hf2 => by
        have hback4 : ∀ k r, SlotSome mem s' k r → HasFourTuple r.state →
            ∃ r0, SlotSome mem s k r0 ∧ r.ends = r0.ends ∧ HasFourTuple r0.state := by
          intro k r hs hf
          rcases (hcases k r).1 hs with ⟨rfl, rfl⟩ | ⟨_, hs0⟩
          · exact ⟨row, hslot, hends, oldTuple⟩
          · exact ⟨r, hs0, rfl, hf⟩
        obtain ⟨r10, hs10, he1, hf10⟩ := hback4 i r1 hs1 hf1
        obtain ⟨r20, hs20, he2, hf20⟩ := hback4 j r2 hs2 hf2
        rw [he1, he2]
        exact hRows.unique_tcb i j r10 r20 hij hs10 hs20 hf10 hf20
      reopen_saved_sync := fun j r inc ha => (hall j r ha.1).reopen_saved_sync inc ha.2 }
  have hnb' : NotBeforeInv deviceMtu mem laws s' cs' (l ++ es) :=
    { rto_floor := fun j r inc ha => (hall j r ha.1).rto_floor inc ha.2
      persist_floor := fun j r inc ha => (hall j r ha.1).persist_floor inc ha.2
      persist_at_una := fun j r inc ha => (hall j r ha.1).persist_at_una inc ha.2
      time_wait_exact := fun j r inc ha => (hall j r ha.1).time_wait_exact inc ha.2
      time_wait_only := fun j r hs => (hall j r hs).time_wait_only
      user_timeout_valid := fun j r hs => (hall j r hs).user_timeout_valid
      idle_positive_and_eligible := fun j r hs => (hall j r hs).idle_positive_and_eligible
      idle_deadlines_exact := fun j r hs => (hall j r hs).idle_deadlines_exact
      rtt_min_floor := fun j r hs => (hall j r hs).rtt_min_floor
      timers_wake_eq := fun j r hs => (hall j r hs).timers_wake_eq }
  have hdue' : DueInv deviceMtu mem laws s' cs' (l ++ es) :=
    { owed_conn_replies := fun j r inc ha => (hall j r ha.1).owed_conn_replies inc ha.2
      active_open_syn_due := fun j r inc ha => (hall j r ha.1).active_open_syn_due inc ha.2
      ack_deadline_armed := fun j r inc idx rx ha =>
        (hall j r ha.1).ack_deadline_armed inc idx rx ha.2
      unacked_rto_armed := fun j r inc t0 ha => (hall j r ha.1).unacked_rto_armed inc t0 ha.2
      unacked_retransmit_armed := fun j r inc ha => (hall j r ha.1).unacked_retransmit_armed inc ha.2
      zwp_armed := fun j r inc b ha => (hall j r ha.1).zwp_armed inc b ha.2
      fin_queued_progress := fun j r inc ha => (hall j r ha.1).fin_queued_progress inc ha.2
      fin_queued_ready := fun j r inc ha => (hall j r ha.1).fin_queued_ready inc ha.2
      text_kept := fun j r inc ha => (hall j r ha.1).text_kept inc ha.2
      resend_kept := fun j r inc ha => (hall j r ha.1).resend_kept inc ha.2
      unsent_progress := fun j r inc ha => (hall j r ha.1).unsent_progress inc ha.2
      pending_reset_tracked := fun j r hs => (hall j r hs).pending_reset_tracked
      pending_report_pullable := fun j r inc ha =>
        (hall j r ha.1).pending_report_pullable inc ha.2 }
  have hKept' : Kept (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)) tcpReading (l ++ es) next :=
    hkept ⟨⟨cs', hR'⟩, ⟨ost, host'⟩, ⟨prs', hprs'⟩, hnd', hmatched,
      TcpLayerTopRecoverable.hostChallengeThrottleOk_without_host_limit rfl,
      hpathOk⟩
  exact ⟨⟨hKept', hClk', hQ', ⟨cs', hR', hRows', hnb', hdue'⟩,
    hRel.only_logged.appendCalls hlogged,
    hRel.opened.record hhost hxopen timer (TcpLayerTopRowsInvPlusPrepare.begun_of_slot hR hRows hRel.opened hslot)⟩,
    hR', hRows', hnb', hdue', hcs_ne⟩

theorem rel_of_slot_reincarnate_with_input_records {s s' : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
    {h next : List LayerEv} {at_ : Usize} {row row' : conn.Conn Bf Rn}
    {es : List (CallsEv Msg)} {xs : List (Tagged Msg)}
    (hRel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    {cs : Nat → List (Inc Msg)}
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (hRows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (hnb : NotBeforeInv deviceMtu mem laws s cs l)
    (hdueBefore : DueInv deviceMtu mem laws s cs l)
    (hslot : SlotSome mem s at_ row)
    (hup : SlotUpdate mem s s' at_ row')
    (hro : s.reports_owed = true → s'.reports_owed = true)
    (hao : s.advice_owed = true → s'.advice_owed = true)
    (hgen : row'.generation = row.generation)
    (hends : row'.ends = row.ends)
    (hbound : row'.bound = row.bound)
    (hreset : row'.reset = row.reset)
    (oldTuple : HasFourTuple row.state)
    (hst_new : row'.state = .Listen ∨ row'.state = .TimeWait ∨ row'.state = .Closed)
    (hdefer : row'.state ≠ .Closed → (row'.cold_mask.val &&& conn.COLD_DEFERRED.val) ≠ 0 →
      (row.cold_mask.val &&& conn.COLD_DEFERRED.val) ≠ 0)
    (hhost : toHostLog es = xs.map (HostEv.conn (slotRecordId at_ row)))
    (hlogged : OnlyLogged (toHostLog es))
    (hxopen : ∀ x ∈ xs, x.ev.isOpen = false)
    (hxtime : ∀ x ∈ xs, x.ev.time = some s.clock.val)
    (htime : ∀ e ∈ es, e.time = some s.clock.val)
    (howed : ∀ st, ∀ e ∈ es, owedStep st e = some st)
    (hprs : ∀ prs, pendingReports l = some prs → prs.Nodup →
      (∀ r, (slotRecordId at_ row, r) ∈ prs ↔ r ∈ rowPendingReports row) →
      ∃ prs', pendingReports (l ++ es) = some prs' ∧ prs'.Nodup ∧
        ∀ n r, (n, r) ∈ prs' ↔
          (((n, r) ∈ prs ∧ n ≠ slotRecordId at_ row) ∨
            (n = slotRecordId at_ row ∧ r ∈ rowPendingReports row')))
    (hpend : row'.reports.pending = true ↔ rowPendingReports row' ≠ [])
    {cs' : Nat → List (Inc Msg)} {ie cn : Inc Msg}
    (history : ReincarnationHistory (toHostLog l) (toHostLog es) cs cs'
      (slotRecordId at_ row))
    (hnew :
        HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
          (toHostLog (l ++ es)) cs' (tcpCookieTags cookieKey) ∧
        (∀ n, n ≠ slotRecordId at_ row → cs' n = cs n) ∧
        (∀ c ∈ cs' (slotRecordId at_ row),
          c ∈ (cs (slotRecordId at_ row)).dropLast ∨ c = ie ∨ c = cn) ∧
        IncFacts ie ∧ IncFacts cn ∧
        SlotInv laws config key cookieKey deviceMtu cs' (l ++ es) s'.clock s'.reports_owed s'.advice_owed at_ row' ∧
        ClosedIncOk config key cookieKey deviceMtu (l ++ es) (slotRecordId at_ row) ie ∧
        (row'.state ≠ .Closed →
          RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) (l ++ es) (slotRecordId at_ row) row' cn) ∧
        (row'.state = .Closed → ClosedIncOk config key cookieKey deviceMtu (l ++ es) (slotRecordId at_ row) cn))
    (hclosed : ∀ n c, ClosedIncOk config key cookieKey deviceMtu l n c →
      n ∈ names (toHostLog (l ++ es)) → c ∈ cs' n →
      Uniq.AllReopenClean (cs' n) → Uniq.AllListenStartClean (cs' n) →
      Uniq.SynsWsConsistent c.proto →
      (∀ e ∈ toHostLog (l ++ es), ∀ t, e.time = some t →
        t ≤ (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).latest (l ++ es)) →
      ClosedIncOk config key cookieKey deviceMtu (l ++ es) n c)
    (hmatched : UnmatchedIcmpOk (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (l ++ es) (tcpCookieTags cookieKey))
    (hpathOk : PathAndReceiveOk (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (l ++ es) (tcpCookieTags cookieKey))
    (hkept : (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).Allowed (l ++ es) →
      Kept (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)) tcpReading (l ++ es) next)
    (paws : ie.agreed.pawsEnabled = true ∧ cn.agreed.pawsEnabled = true)
    (sends : TcpProtoSpec.HostCalls.SendsCover ie.agreed ie.proto ∧
      TcpProtoSpec.HostCalls.SendsCover cn.agreed cn.proto)
    (firsts : TakesFirst ie.agreed ie.proto ∧ TakesFirst cn.agreed cn.proto)
    (hdtw : TcpLayerTopInv.TimersPast s.deferred_at row → row'.state ≠ .Closed →
      (row'.cold_mask.val &&& conn.COLD_DEFERRED.val) ≠ 0 → s.deferred_at.val ≤ s.clock.val →
      TcpLayerTopInv.TimersPast s.deferred_at row' := by dtw_step_at)
    (timer : TimerFirst (HasFourTuple row.state) xs := by exact TimerFirst.none rfl) :
    TcpTopRel mem laws config key cookieKey deviceMtu s' (l ++ es) next ∧
      HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog (l ++ es)) cs' (tcpCookieTags cookieKey) ∧
      RowsInv mem laws config key cookieKey deviceMtu (s') cs' (l ++ es) ∧
      NotBeforeInv deviceMtu mem laws (s') cs' (l ++ es) ∧
      DueInv deviceMtu mem laws (s') cs' (l ++ es) ∧
      ∀ n, n ≠ slotRecordId at_ row → cs' n = cs n := by
  have sameClock : s.clock.val = s'.clock.val := congrArg UScalar.val hup.clock.symm
  have arrivalUpdate : SlotUpdate mem { s with clock := s'.clock } s' at_ row' :=
    { hup with
      clock := rfl
      owed := hup.owed
      owed_start := hup.owed_start
      owed_len := hup.owed_len
      key_eq := hup.key_eq
      generation := hup.generation
      turn := hup.turn
      deferred_mask := hup.deferred_mask
      deferred_at := hup.deferred_at
      count := hup.count
      other := hup.other
      at_row := hup.at_row }
  have latest := TcpLayerTopTimersTickShared.latest_append_const
    (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)) hRel.clock_inv.clock_eq.symm htime
  exact rel_of_slot_reincarnate_with_arrival_clock hRel hR hRows hnb hdueBefore hslot arrivalUpdate
    (Nat.le_of_eq sameClock) (latest.trans sameClock) (sameClock ▸ hRel.clock_inv.clock_lt_far) hro hao hgen hends hbound hreset oldTuple
    hst_new hdefer hhost hlogged hxopen
    (fun x hx => (hxtime x hx).trans (congrArg some sameClock))
    (fun e he => (htime e he).trans (congrArg some sameClock))
    howed hprs hpend history hnew hclosed hmatched hpathOk hkept paws sends firsts hdtw timer

theorem rel_of_slot_reincarnate_with_records {s s' : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
    {h : List LayerEv} {at_ : Usize} {row row' : conn.Conn Bf Rn}
    {es : List (CallsEv Msg)} {xs : List (Tagged Msg)}
    (hRel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    {cs : Nat → List (Inc Msg)}
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (hRows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (hnb : NotBeforeInv deviceMtu mem laws s cs l)
    (hdueBefore : DueInv deviceMtu mem laws s cs l)
    (hslot : SlotSome mem s at_ row)
    (hup : SlotUpdate mem s s' at_ row')
    (hro : s.reports_owed = true → s'.reports_owed = true)
    (hao : s.advice_owed = true → s'.advice_owed = true)
    (hgen : row'.generation = row.generation)
    (hends : row'.ends = row.ends)
    (hbound : row'.bound = row.bound)
    (hreset : row'.reset = row.reset)
    (hst_old : row.state = .SynReceived)
    (hst_new : row'.state = .Listen ∨ row'.state = .TimeWait ∨ row'.state = .Closed)
    (hdefer : row'.state ≠ .Closed → (row'.cold_mask.val &&& conn.COLD_DEFERRED.val) ≠ 0 →
      (row.cold_mask.val &&& conn.COLD_DEFERRED.val) ≠ 0)
    (hhost : toHostLog es = xs.map (HostEv.conn (slotRecordId at_ row)))
    (hlogged : OnlyLogged (toHostLog es))
    (hxopen : ∀ x ∈ xs, x.ev.isOpen = false)
    (hxtime : ∀ x ∈ xs, x.ev.time = some s.clock.val)
    (hsilent : ∀ e ∈ es, e.below = [] ∧ e.above = [] ∧ e.up = [] ∧ e.down = [])
    (htime : ∀ e ∈ es, e.time = some s.clock.val)
    (howed : ∀ st, ∀ e ∈ es, owedStep st e = some st)
    (hprs : ∀ prs, pendingReports l = some prs → prs.Nodup →
      (∀ r, (slotRecordId at_ row, r) ∈ prs ↔ r ∈ rowPendingReports row) →
      ∃ prs', pendingReports (l ++ es) = some prs' ∧ prs'.Nodup ∧
        ∀ n r, (n, r) ∈ prs' ↔
          (((n, r) ∈ prs ∧ n ≠ slotRecordId at_ row) ∨
            (n = slotRecordId at_ row ∧ r ∈ rowPendingReports row')))
    (hpend : row'.reports.pending = true ↔ rowPendingReports row' ≠ [])
    {cs' : Nat → List (Inc Msg)} {ie cn : Inc Msg}
    (history : ReincarnationHistory (toHostLog l) (toHostLog es) cs cs'
      (slotRecordId at_ row))
    (hnew :
        HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
          (toHostLog (l ++ es)) cs' (tcpCookieTags cookieKey) ∧
        (∀ n, n ≠ slotRecordId at_ row → cs' n = cs n) ∧
        (∀ c ∈ cs' (slotRecordId at_ row),
          c ∈ (cs (slotRecordId at_ row)).dropLast ∨ c = ie ∨ c = cn) ∧
        IncFacts ie ∧ IncFacts cn ∧
        SlotInv laws config key cookieKey deviceMtu cs' (l ++ es) s'.clock s'.reports_owed s'.advice_owed at_ row' ∧
        ClosedIncOk config key cookieKey deviceMtu (l ++ es) (slotRecordId at_ row) ie ∧
        (row'.state ≠ .Closed →
          RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) (l ++ es) (slotRecordId at_ row) row' cn) ∧
        (row'.state = .Closed → ClosedIncOk config key cookieKey deviceMtu (l ++ es) (slotRecordId at_ row) cn))
    (paws : ie.agreed.pawsEnabled = true ∧ cn.agreed.pawsEnabled = true)
    (sends : TcpProtoSpec.HostCalls.SendsCover ie.agreed ie.proto ∧
      TcpProtoSpec.HostCalls.SendsCover cn.agreed cn.proto)
    (firsts : TakesFirst ie.agreed ie.proto ∧ TakesFirst cn.agreed cn.proto)
    (hdtw : TcpLayerTopInv.TimersPast s.deferred_at row → row'.state ≠ .Closed →
      (row'.cold_mask.val &&& conn.COLD_DEFERRED.val) ≠ 0 → s.deferred_at.val ≤ s.clock.val →
      TcpLayerTopInv.TimersPast s.deferred_at row' := by dtw_step_at)
    (timer : TimerFirst (HasFourTuple row.state) xs := by exact TimerFirst.none rfl) :
    TcpTopRel mem laws config key cookieKey deviceMtu s' (l ++ es) h ∧
      HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog (l ++ es)) cs' (tcpCookieTags cookieKey) ∧
      RowsInv mem laws config key cookieKey deviceMtu (s') cs' (l ++ es) ∧
      NotBeforeInv deviceMtu mem laws (s') cs' (l ++ es) ∧
      DueInv deviceMtu mem laws (s') cs' (l ++ es) ∧
      ∀ n, n ≠ slotRecordId at_ row → cs' n = cs n := by
  refine rel_of_slot_reincarnate_with_input_records hRel hR hRows hnb hdueBefore hslot hup
    hro hao hgen hends hbound hreset (by rw [hst_old]; trivial) hst_new hdefer hhost hlogged hxopen
    hxtime htime howed hprs hpend history hnew ?_ ?_ ?_ ?_ paws sends firsts hdtw timer
  · intro n c closed _ _ _ _ _ _
    have hlatest : (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).latest l ≤ s.clock.val := by
      rw [hRel.clock_inv.clock_eq]
    have hown : ∀ e ∈ es, (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).Own e :=
      fun e he => ⟨(hsilent e he).1, (hsilent e he).2.1⟩
    exact closedIncOk_append (recoverable_back_list es l hown htime hlatest) closed
  · apply unmatchedIcmpOk_append hRel.kept.allowed.2.2.2.2.1
    intro event member t feedback equal
    subst event
    cases (hsilent _ member).1
  · refine pathAndReceiveOk_append hRel.kept.allowed.2.2.2.2.2.2 ?_
      fun event member => CallsEv.receiveQuiet_of_above_nil (hsilent event member).2.1
    intro event member
    have below := (hsilent _ member).1
    cases event <;> first | rfl | (simp [CallsEv.below] at below)
  · exact TcpLayerTopTimersTickShared.kept_append_silent_list hRel.kept hsilent

#print axioms rel_of_slot_reincarnate_with_records

end
end TcpLayerTopTimersTickFrameRe
