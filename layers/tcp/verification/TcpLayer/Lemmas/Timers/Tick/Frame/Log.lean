import RfcFormTcpCalls.PathAndReceive
import TcpLayer.Lemmas.Data.RelOnTime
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
import TcpLayer.Lemmas.Frame.Host
import TcpLayer.Lemmas.Recoverable.Host.Lists
import TcpLayer.Lemmas.Recoverable.Recoverable
import TcpLayer.Lemmas.RowsInvPlus.Prepare.Begun
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Reset.OweWithResetExact
import TcpLayer.Lemmas.Timers.Tick.Frame
import TcpLayer.Lemmas.Timers.Tick.LogParts
import TcpLayer.Lemmas.Timers.Tick.Shared.EvTimeLeOfRecReads
import TcpLayer.Lemmas.Timers.Tick.Slot
import TcpLayer.Inv.TopInv.RowsInvKeep
import TcpLayer.Lemmas.Frame.Rows.Parts
import TcpLayer.Lemmas.Cookie.Tag

/-! # Phase 4 (`TcpLayerTopTimersTickFrameLog`): one slot changed, one record's log grown

`rel_of_slot_update_log` (Frame B): the host `s'` differs from `s` in slot `at_`
(`row` becomes `row'`, still live in the same state or closed) and in raised
`reports_owed` / `advice_owed`; the log grows by own events `es` that the host reads
as non-OPEN events of the row's record `nm`. The caller can supply a new owed reset receipt.
`TcpTopRel` carries over once the caller gives the new reading of the record (its
last log `inc'` replacing the old last log), the queued reports after `es`, and the
new row's slot facts (and, when the row closed, the facts of its ended log).
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopTimersTickSlot
open TcpLayerTopTimersTickNow
open TcpLayerTopTimersTickFrame
open TcpLayerTopTimersTickLogParts
open TcpLayerScoreboard (ok_inj)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopTimersTickFrameLog

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

/-- Every log of a record but its last has ended. -/
theorem ended_of_dropLast :
    ∀ (b : Option (Conn Msg)) (cs : List (Inc Msg)), Linked b (cs.map Inc.toConn) →
      ∀ c ∈ cs.dropLast, ended c.proto = true
  | _, [], _, c, hc => by simp at hc
  | _, [_], _, c, hc => by simp at hc
  | b, c0 :: c1 :: rest, hl, c, hc => by
    simp only [List.map_cons] at hl
    obtain ⟨hf, hrest⟩ := hl
    rw [List.dropLast_cons_cons] at hc
    rcases List.mem_cons.1 hc with rfl | hc'
    · exact hf.1
    · exact ended_of_dropLast (some c0.toConn) (c1 :: rest) hrest c hc'

theorem names_conns {nm n : Nat} : ∀ {xs : List (Tagged Msg)},
    n ∈ names (xs.map (HostEv.conn nm)) → n = nm
  | [], h => by simp [names] at h
  | x :: xs, h => by
    simp only [List.map_cons, names, List.mem_cons] at h
    rcases h with rfl | h
    · rfl
    · exact names_conns h

section

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

theorem slotRecordId_eq_iff {i j : Usize} {r r' : conn.Conn Bf Rn}
    (h : slotRecordId i r = slotRecordId j r') : i = j := by
  unfold slotRecordId at h
  have := tcpNameId_inj h
  simp only [fictionet_interface_streams.tcp.TcpName.mk.injEq] at this
  exact this.1

/-- How the call-layer suffix is read by the native layer trace. -/
structure SlotLogObservation (rb : Usize) (key : Std.Array U8 32#usize) (cookieKey : Option TcpCookieKey) (deviceMtu : Aeneas.Std.U32)
    (l es : List (CallsEv Msg)) (h : List LayerEv) : Prop where
  kept : (tcpHostForm rb deviceMtu key (tcpCookieTags cookieKey)).Allowed (l ++ es) →
    Kept (tcpHostForm rb deviceMtu key (tcpCookieTags cookieKey)) tcpReading (l ++ es) h
  noIcmp : ∀ e ∈ es, ∀ t feedback, e ≠ .unmatchedIcmp t feedback

theorem SlotLogObservation.silent {rb : Usize} {key : Std.Array U8 32#usize}
    {l es : List (CallsEv Msg)} {h : List LayerEv}
    (before : Kept (tcpHostForm rb deviceMtu key (tcpCookieTags cookieKey)) tcpReading l h)
    (silent : ∀ e ∈ es, e.below = [] ∧ e.above = [] ∧ e.up = [] ∧ e.down = []) :
    SlotLogObservation rb key cookieKey deviceMtu l es h := by
  refine ⟨TcpLayerTopTimersTickShared.kept_append_silent_list before silent, ?_⟩
  intro e member t feedback eq
  subst e
  cases (silent _ member).1

/-- Update a live slot and extend the selected record with the observed host events. -/
theorem rel_of_slot_update_log {s s' : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
    {h h' : List LayerEv} {at_ : Usize} {row row' : conn.Conn Bf Rn}
    {es : List (CallsEv Msg)} {xs : List (Tagged Msg)}
    (hRel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (hslot : SlotSome mem s at_ row)
    (hup : SlotUpdate mem s s' at_ row')
    (hro : s.reports_owed = true → s'.reports_owed = true)
    (hao : s.advice_owed = true → s'.advice_owed = true)
    (hgen : row'.generation = row.generation)
    (hends : row'.ends = row.ends)
    (hbound : row'.bound = row.bound)
    (owed : row'.reset = row.reset ∨ HostOwedMatch mem laws s' (l ++ es))
    (hlive : row.state ≠ .Closed)
    (hstate : row'.state = row.state ∨ row'.state = .Closed)
    (hdefer : row'.state ≠ .Closed → (row'.cold_mask.val &&& conn.COLD_DEFERRED.val) ≠ 0 →
      row.state ≠ .Closed ∧ (row.cold_mask.val &&& conn.COLD_DEFERRED.val) ≠ 0)
    (hhost : toHostLog es = xs.map (HostEv.conn (slotRecordId at_ row)))
    (hlogged : OnlyLogged (toHostLog es))
    (hxopen : ∀ x ∈ xs, x.ev.isOpen = false)
    (hxtime : ∀ x ∈ xs, x.ev.time = some s.clock.val)
    (observed : SlotLogObservation config.receive_bytes key cookieKey deviceMtu l es h')
    (htime : ∀ e ∈ es, e.time = some s.clock.val)
    (howed : row'.reset = row.reset → ∀ st, ∀ e ∈ es, owedStep st e = some st)
    (hprs : ∀ prs, pendingReports l = some prs → prs.Nodup →
      (∀ r, (slotRecordId at_ row, r) ∈ prs ↔ r ∈ rowPendingReports row) →
      ∃ prs', pendingReports (l ++ es) = some prs' ∧ prs'.Nodup ∧
        ∀ n r, (n, r) ∈ prs' ↔
          (((n, r) ∈ prs ∧ n ≠ slotRecordId at_ row) ∨
            (n = slotRecordId at_ row ∧ r ∈ rowPendingReports row')))
    (hpend : row'.reports.pending = true ↔ rowPendingReports row' ≠ [])
    {cs : Nat → List (Inc Msg)} {recordsFit : (Nat → List (Inc Msg)) → Prop}
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (hRows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (hnb : NotBeforeInv deviceMtu mem laws s cs l)
    (hdue : DueInv deviceMtu mem laws s cs l)
    (hnew : SlotInv laws config key cookieKey deviceMtu cs l s.clock s.reports_owed s.advice_owed at_ row →
      ∃ cs' inc',
        HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
          (toHostLog (l ++ es)) cs' (tcpCookieTags cookieKey) ∧
        (∀ n, n ≠ slotRecordId at_ row → cs' n = cs n) ∧
        (∃ init inc, cs (slotRecordId at_ row) = init ++ [inc] ∧
          cs' (slotRecordId at_ row) = init ++ [inc'] ∧
          inc'.start = inc.start ∧ inc'.pair = inc.pair ∧
          inc'.carried = inc.carried ∧ inc'.agreed = inc.agreed) ∧
        (∀ y m, (inc'.start = .reopened ∧
          inc'.carried.getLast? = some (.entry (.received y m))) →
          y.d.queued = [] ∧ y.seg.header.flags.fin = false) ∧
        (TcpProtoSpec.nextStart inc'.toConn = .listen →
          TcpProtoSpec.proj (TcpProtoSpec.entries
            (TcpProtoSpec.startPrefix inc'.agreed inc'.log)) = []) ∧
        (TcpProtoSpec.crossingSyns inc'.proto = false →
          ∀ s1 ∈ TcpProtoSpec.ourSyns inc'.proto, ∀ s2 ∈ TcpProtoSpec.ourSyns inc'.proto,
            s1.wsValues.isEmpty = s2.wsValues.isEmpty) ∧
        SlotInv laws config key cookieKey deviceMtu cs' (l ++ es) s'.clock s'.reports_owed s'.advice_owed at_ row' ∧
        (row'.state = .Closed →
          (ended inc'.proto = true →
            (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).Recoverable (l ++ es)
              ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).latest (l ++ es)) →
            AckDeadlinesOkCalls (l ++ es) (slotRecordId at_ row) inc'.agreed inc'.proto ∧
              FinishedAckOkCalls (l ++ es) (slotRecordId at_ row) inc'.agreed inc'.proto) →
          ClosedIncOk config key cookieKey deviceMtu (l ++ es) (slotRecordId at_ row) inc') ∧
        (row'.state ≠ .Closed →
          RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) (l ++ es) (slotRecordId at_ row) row' inc') ∧
        recordsFit cs')
    (stillReopen : row'.state ≠ .Closed → row'.reopen = row.reopen)
    (ordinary : ∀ n tag t, HostEv.conn n tag ∈ toHostLog es →
      tag.ev ≠ .entry (.wire (.closed t .handOff)))
    (hdtw : ∀ da, TcpLayerTopInv.DeferredTwLive da row → row'.state ≠ .Closed →
      (row'.cold_mask.val &&& conn.COLD_DEFERRED.val) ≠ 0 →
      TcpLayerTopInv.DeferredTwLive da row' := by dtw_step)
    (quiet : ∀ e ∈ es, e.sizeQuiet = true := by size_quiet)
    (receiveQuiet : ∀ e ∈ es, e.receiveQuiet = true := by receive_quiet)
    (way : ∀ {p : List Event}, HostOneWay p (toHostLog es) := by exact Or.inl rfl)
    (timer : TimerFirst (HasFourTuple row.state) xs := by exact TimerFirst.none rfl) :
    TcpTopRel mem laws config key cookieKey deviceMtu s' (l ++ es) h' ∧
      ∃ cs',
        HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
          (toHostLog (l ++ es)) cs' (tcpCookieTags cookieKey) ∧
        RowsInv mem laws config key cookieKey deviceMtu s' cs' (l ++ es) ∧
        NotBeforeInv deviceMtu mem laws s' cs' (l ++ es) ∧
        DueInv deviceMtu mem laws s' cs' (l ++ es) ∧
        (∀ n, n ≠ slotRecordId at_ row → cs' n = cs n) ∧ recordsFit cs' := by
  have hci := hRel.clock_inv
  have hq := hRel.host_queue
  have hid0 : slotRecordId at_ row' = slotRecordId at_ row := by unfold slotRecordId; rw [hgen]
  set nm := slotRecordId at_ row with hnm_def
  have hid : slotRecordId at_ row' = nm := hid0
  have hcases := slot_cases hup hslot
  have hold := slotInv_of_invs hci hq hRows hnb hdue hslot
  obtain ⟨cs', inc', hR', hcs_ne, history, hnsd, hlsc, hasw, hnw, hclosed', hrmi', hsFit⟩ :=
    hnew hold
  obtain ⟨init, inc, oldRecord, newRecord, start, pair, carried, agreed⟩ := history
  have oldLast : (cs nm).getLast? = some inc := by rw [oldRecord, List.getLast?_concat]
  have step : TcpLayerTopFrameHost.SlotStep deviceMtu mem laws s s' cs cs' l es s.clock.val at_ row row'
      init inc inc' := {
    slot := hslot, at_row := hup.at_row, count := hup.count, other := hup.other,
    generation_eq := hgen, host_generation := hup.generation,
    cs_nm := oldRecord, cs'_nm := newRecord, cs'_other := hcs_ne,
    start_eq := start, pair_eq := pair, carried_eq := carried, agreed_eq := agreed,
    match0 := rmi_last_of_slot hold hlive oldLast,
    quiet := by
      intro e member
      rw [hhost] at member
      obtain ⟨tag, found, rfl⟩ := List.mem_map.mp member
      exact ⟨tag, rfl, hxopen tag found, hxtime tag found⟩,
    clk_le := hup.clock.symm ▸ le_rfl, reports_owed := hro }
  have hL : toHostLog (l ++ es) = toHostLog l ++ xs.map (HostEv.conn nm) := by
    rw [toHostLog_append, hhost]
  have hnames : ∀ n, n ∈ names (toHostLog (l ++ es)) → n ∈ names (toHostLog l) ∨ n = nm := by
    intro n hn
    rw [hL, TcpLayerTopRecoverable.names_append, List.mem_append] at hn
    rcases hn with hn | hn
    · exact Or.inl hn
    · exact Or.inr (names_conns hn)
  have hlatest : (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).latest l ≤ s.clock.val := by
    rw [hci.clock_eq]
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
      exact slotInv_append_other hhost hxopen hne (hcs_ne _ hne)
        (slotInv_of_invs hci hq hRows hnb hdue hs0) hup.clock hro hao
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
  -- ClockInv.
  have hnd' : NonDecreasing (l ++ es) :=
    TcpLayerTopTimersTickShared.nonDecreasing_append_list hci.non_decreasing
      (TcpLayerTopTimersReset.calls_time_le_clock hci) htime
  have hlat' : (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).latest (l ++ es) = s.clock.val :=
    TcpLayerTopTimersTickShared.latest_append_const _ hci.clock_eq.symm htime
  have hClk' : ClockInv mem laws config.receive_bytes key cookieKey deviceMtu s' (l ++ es) := by
    refine hci.frame [.log, .clock, .rows, .cookieSentAt] ?_ ?_
    · clock_same
      case key => exact hup.key_eq
      case cookies => exact hup.cookies
      case cookieAckMtu => exact hup.cookie_ack_mtu
      case deviceMtu => exact hup.device_mtu
      case clockLe => rw [hup.clock]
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
      case clock_lt_far => rw [hup.clock]; exact hci.clock_lt_far
      case non_decreasing => exact hnd'
      case clock_eq => rw [hup.clock, hlat']
      case host_time_le =>
        intro e he ta hta
        rw [hup.clock]
        rw [hL, List.mem_append] at he
        rcases he with he | he
        · exact hci.host_time_le e he ta hta
        · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 he
          change x.ev.time = some ta at hta
          rw [hxtime x hx] at hta
          exact le_of_eq (Option.some.inj hta).symm
      case row_now_le => exact fun j r hs => (hall j r hs).row_now_le
      case row_ecn_hold_clock => exact fun j r hs => (hall j r hs).row_ecn_hold_clock
      case row_fresh_isn => exact fun j r hs => (hall j r hs).row_fresh_isn
  -- HostQueueInv.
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
        rcases owed with hreset | newOwed
        · obtain ⟨ost, host, hq1, hq2, hq3, hq4, hq5⟩ := hq.owed_match
          have host' : owedState (l ++ es) = some ost := by
            unfold owedState at host ⊢
            rw [owedFrom_append, host]
            exact TcpLayerTopTimersTickShared.owedFrom_append_unchanged (howed hreset ost)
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
        · exact newOwed
      deferred_rows_sync := fun ⟨j, r, hs, hst, hbit⟩ => by
        rw [hup.deferred_mask]
        rcases (hcases j r).1 hs with ⟨rfl, rfl⟩ | ⟨_, hs0⟩
        · obtain ⟨h1, h2⟩ := hdefer hst hbit
          exact hq.deferred_rows_sync ⟨_, row, hslot, h1, h2⟩
        · exact hq.deferred_rows_sync ⟨j, r, hs0, hst, hbit⟩
      deferred_row_logged := fun j r hs hst hbit => by
        rw [hup.deferred_at]
        rcases (hcases j r).1 hs with ⟨rfl, rfl⟩ | ⟨_, hs0⟩
        · obtain ⟨h1, h2⟩ := hdefer hst hbit
          rw [hid]
          exact List.mem_append_left _ (hq.deferred_row_logged _ row hslot h1 h2)
        · exact List.mem_append_left _ (hq.deferred_row_logged j r hs0 hst hbit)
      deferred_tw_live := fun j r hs hst hbit => by
        rw [hup.deferred_at]
        rcases (hcases j r).1 hs with ⟨rfl, rfl⟩ | ⟨_, hs0⟩
        · obtain ⟨h1, h2⟩ := hdefer hst hbit
          exact hdtw _ (hq.deferred_tw_live _ row hslot h1 h2) hst hbit
        · deferred_tw (hq.deferred_tw_live j r hs0 hst hbit)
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
        (n = nm ∧ c = inc') := by
    intro n hn c hc
    by_cases hnn : n = nm
    · rw [hnn] at hc ⊢
      rw [newRecord, List.mem_append, List.mem_singleton] at hc
      rcases hc with hpre | rfl
      · have earlier : c ∈ (cs nm).dropLast := by
          rw [oldRecord, List.dropLast_concat]
          exact hpre
        exact Or.inl ⟨hnm_names, List.mem_of_mem_dropLast earlier, fun _ => hended_pre c earlier⟩
      · exact Or.inr ⟨rfl, rfl⟩
    · rw [hcs_ne n hnn] at hc
      rcases hnames n hn with h1 | h1
      · exact Or.inl ⟨h1, hc, fun h => absurd h hnn⟩
      · exact absurd h1 hnn
  have timed (n : Nat) (hn : n ∈ names (toHostLog (l ++ es))) (c : Inc Msg)
      (hc : c ∈ cs' n) (hend : ended c.proto = true) := by
    exact TcpLayerTopDataRelOnTime.closed_inc_ended_timed_of_rowsInv hClk' hR'
      (fun n hn c hc => by
        rcases hcs_cases n hn c hc with ⟨h1, h2, _⟩ | ⟨_, rfl⟩
        · exact hRows.reopen_no_syn_data n h1 c h2
        · exact hnsd)
      (fun n hn c hc => by
        rcases hcs_cases n hn c hc with ⟨h1, h2, _⟩ | ⟨_, rfl⟩
        · exact hRows.listen_start_clean n h1 c h2
        · exact hlsc) hn hc hend
  have changed : TcpLayerTopFrameHostRows.ChangedRows mem laws config key cookieKey deviceMtu s' cs' (l ++ es)
      at_ row' inc' := {
    toRowClauses := hnw.toRowClauses
    reopen_no_syn_data := hnsd
    listen_start_clean := hlsc
    all_syns_ws := hasw
    slot_wf := hnw.slot_wf
    closed_inc_ended := by
      rw [hid]
      intro notOwned
      by_cases closed : row'.state = .Closed
      · exact hclosed' closed (timed nm
          ((TcpLayerTopFrameHost.names_after step nm).mpr step.match0.in_names) inc'
          (by rw [newRecord]; simp))
      · exact (notOwned ⟨at_, row', TcpLayerTopFrameHost.slot_at step, closed, hid, hrmi' closed⟩).elim
    reopen_saved_sync := fun active => hnw.reopen_saved_sync inc' active.2 }
  have pairs : TcpLayerTopFrameHost.ChangedPairs mem s' at_ row' := by
    rcases hstate with same | closed
    · exact TcpLayerTopFrameHost.changedPairs_of_same step hRows hends same
    · exact ⟨fun _ _ _ _ four _ => by rw [closed] at four; exact four.elim⟩
  have hRows' : RowsInv mem laws config key cookieKey deviceMtu s' cs' (l ++ es) :=
    TcpLayerTopFrameHostRows.rowsInv_after step hR hRows hR' hClk' changed pairs hlive stillReopen ordinary way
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
      window_waits := fun j r inc ha => (hall j r ha.1).window_waits inc ha.2
      fin_queued_progress := fun j r inc ha => (hall j r ha.1).fin_queued_progress inc ha.2
      fin_queued_ready := fun j r inc ha => (hall j r ha.1).fin_queued_ready inc ha.2
      text_kept := fun j r inc ha => (hall j r ha.1).text_kept inc ha.2
      resend_kept := fun j r inc ha => (hall j r ha.1).resend_kept inc ha.2
      unsent_progress := fun j r inc ha => (hall j r ha.1).unsent_progress inc ha.2
      pending_reset_tracked := fun j r hs => (hall j r hs).pending_reset_tracked
      pending_report_pullable := fun j r inc ha =>
        (hall j r ha.1).pending_report_pullable inc ha.2 }
  obtain ⟨ost, host', _⟩ := hQ'.owed_match
  have hKept' : Kept (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)) tcpReading (l ++ es) h' :=
    observed.kept ⟨⟨cs', hR'⟩, ⟨ost, host'⟩, ⟨prs', hprs'⟩, hnd',
      unmatchedIcmpOk_append hRel.kept.allowed.2.2.2.2.1 observed.noIcmp,
      TcpLayerTopRecoverable.hostChallengeThrottleOk_without_host_limit rfl,
      pathAndReceiveOk_append hRel.kept.allowed.2.2.2.2.2.2 quiet receiveQuiet⟩
  exact ⟨⟨hKept', hClk', hQ', ⟨cs', hR', hRows', hnb', hdue'⟩,
    hRel.only_logged.appendCalls hlogged,
    hRel.opened.record hhost hxopen timer (TcpLayerTopRowsInvPlusPrepare.begun_of_slot hR hRows hRel.opened hslot)⟩,
    cs', hR', hRows', hnb', hdue', hcs_ne, hsFit⟩

#print axioms rel_of_slot_update_log

end

end TcpLayerTopTimersTickFrameLog
