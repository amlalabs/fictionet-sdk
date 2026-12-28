import RfcFormTcpCalls.PathAndReceive
import TcpLayer.Lemmas.Frame.DeviceMssSync
import RfcFormTcpUniq
import TcpProtoSpec.Progress
import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import AddressOctets
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Effect.Tcp.StepClock
import TcpLayer.Inv.TopInv.DeferredRtoOriginSnocReceivedNp
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowCongestionHistory
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.ClockFrame
import TcpLayer.Lemmas.Close.Call.Observers
import TcpLayer.Lemmas.Close.Call.RowRecords.RowReadsSnocClose
import TcpLayer.Lemmas.Close.Call.RowRecords.RowRecordsSnocClose
import TcpLayer.Lemmas.Close.Call.Sync.SlotWfCloseQueued
import TcpLayer.Lemmas.Close.Frame
import TcpLayer.Lemmas.Close.Helpers.OnTimeOfCloseAbortStep
import TcpLayer.Lemmas.Close.Helpers.SlotWfOtherSlot
import TcpLayer.Lemmas.Close.Helpers.StateOfSnocAbortRstTcbs
import TcpLayer.Lemmas.Close.Log
import TcpLayer.Lemmas.Close.Reopen.HostReadsEntriesEndsMatchPair
import TcpLayer.Lemmas.Close.Spec.HostAbortSpec
import TcpLayer.Lemmas.Close.Spec.HostCloseSpec
import TcpLayer.Lemmas.Close.Stale
import TcpLayer.Lemmas.Close.User.Rfc.EndpointSnocClosedAfterAbort
import TcpLayer.Lemmas.Close.User.Rfc.ValidTraceUntimedSnocAbortRst
import TcpLayer.Lemmas.Frame.Fields
import TcpLayer.Lemmas.Frame.Reads.KeptTo
import TcpLayer.Lemmas.Frame.Reads.RowMatchesIncRowFrame
import TcpLayer.Lemmas.Frame.RowBoundsOfRowsInv
import TcpLayer.Lemmas.Frame.Trans
import TcpLayer.Lemmas.Handshake.Reclaim.AgreedOkSnocClosed
import TcpLayer.Lemmas.Handshake.UserTrace.RtoAtReactionSnocUser
import TcpLayer.Lemmas.Late.Window.RowShut
import TcpLayer.Lemmas.Recoverable.Entry
import TcpLayer.Lemmas.Recoverable.Host.Lists
import TcpLayer.Lemmas.Recoverable.Recoverable
import TcpLayer.Lemmas.Recoverable.Step
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Sack.Newest
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Stream.Closed.IdleExpiry
import TcpLayer.Lemmas.Tier1.SynSentSynWouldOweResetSpec
import TcpLayer.Lemmas.Timers.Row.Emit.Residual.Deadlines
import TcpLayer.Lemmas.Timers.Tick.Slot
import TcpLayer.Lemmas.User.SetTimestampsPreservesUnsettledSynOffer
import TcpLayer.Lemmas.Close.Call.Sync.CallCloseSync.RowMatch
import TcpLayer.Lemmas.Close.Call.Sync.CallCloseSync.Invariants
import TcpLayer.Inv.TopInv.RowsInvKeep
import TcpLayer.Lemmas.Frame.Rows.Parts
import TcpLayer.Effect.Conn.Constants
import TcpLayer.Effect.Seq.Constants
import TcpLayer.Inv.TopInv.RowClauses.Frame
import TcpLayer.Lemmas.Frame.Host
import TcpLayer.Lemmas.Cookie.NoRebuilt
import TcpLayer.Lemmas.Log.ReleasedIn
import TcpLayer.Inv.PathRetry.Kept
import TcpLayer.Lemmas.Cookie.Tag
import TcpLayer.Lemmas.Frame.SmssLeSendMss
import TcpLayer.Lemmas.Frame.V6Device

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTopCloseLog TcpLayerTopCloseFrame TcpLayerTopCloseStale
open TcpLayerTopCloseUserRfc TcpLayerTopCloseReopen
open TcpLayerTopCloseHelpers
open TcpLayerTopHandshakeReclaim
set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopCloseCall

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

section main

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

theorem close_sync_transition
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (nm : fictionet_interface_streams.tcp.TcpName) (data : Slice U8)
    (hrel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    {cs : Nat → List (Inc Msg)}
    (hreads : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (hrows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (hnb : NotBeforeInv deviceMtu mem laws s cs l) (hdue : DueInv deviceMtu mem laws s cs l)
    (r r1 : conn.Conn Bf Rn) (now1 : U64) (t_rows : Rw) (reports : Bool)
    (hrow : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows nm.row = ok (some r))
    (hgen : r.generation = nm.generation)
    (hnow1 : now1.val = max s.clock.val (callTime now))
    (closed : user.Conn.close mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst
      { r with now := if r.now.val < now1.val then now1 else r.now } = ok (.Ok (), r1))
    (hset : TcpLayerTopCloseSpec.RowSet mem s.rows t_rows nm.row r1)
    (hb : reports = (r1.reports.pending || s.reports_owed))
    (releaseRecorded : ∀ inc, (cs (slotRecordId nm.row r)).getLast? = some inc →
      r.orphaned = true → OrphanReleaseRecorded r (entries inc.log))
    (hfin_none : r.send.fin = conn.Fin.None)
    (hsync_st : r.state = conn.State.SynReceived ∨ r.state = conn.State.Established ∨
      r.state = conn.State.CloseWait) :
    let after : Tcp M Bf Rn Rw Ow := { s with clock := now1, rows := t_rows, reports_owed := reports }
    let form := tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)
    let t := form.clock l now
    let ev : CallsEv Msg := .host (.conn (slotRecordId nm.row r) ⟨none, none, .entry (.user t .close)⟩)
    TcpTopRel mem laws config key cookieKey deviceMtu after (l ++ [ev])
        (h ++ [.above (.call (.Close nm, data)), .up (.answer (.Taken, []))]) ∧
      form.At t [ev] ∧ OnTime form l [ev] t t ∧
      TcpLayerTopRowsInvPlus.RecordsStep mem laws config key cookieKey deviceMtu s cs after (l ++ [ev]) := by
  have hne_cl : r.state ≠ conn.State.Closed := by
    rcases hsync_st with hst | hst | hst <;> simp [hst]
  have hc := hrel.clock_inv
  have hq := hrel.host_queue
  have hslI : SlotSome mem s nm.row r := slot_of_row hrel hrow
  have hnm_eq : tcpNameId nm = slotRecordId nm.row r := by
    unfold slotRecordId; rw [hgen]
  set nmId := slotRecordId nm.row r
  have hwfI := hrows.slot_wf nm.row r hslI
  have hft_r0 : HasFourTuple r.state := by
    rcases hsync_st with hst | hst | hst <;> simp [HasFourTuple, hst]
  have b2_iss_le := (hwfI.connected hft_r0).iss_le_una
  have nextLeMax := (hwfI.connected hft_r0).next_le_max
  have := (hwfI.connected hft_r0).una_le_next
  have := (hwfI.connected hft_r0).max_lt_limit
  have b6_span := (hwfI.connected hft_r0).send_room
  obtain ⟨inc, hlast, hm, _⟩ := (hwfI.connected hft_r0).matched
  obtain ⟨pre, hcs_eq⟩ := List.getLast?_eq_some_iff.mp hlast
  have hinc_mem : inc ∈ cs nmId := List.mem_of_getLast? hlast
  have hle : s.clock.val ≤ now1.val := by omega
  obtain ⟨X, hXdef⟩ : ∃ X : U64, X = if r.now.val < now1.val then now1 else r.now := ⟨_, rfl⟩
  rw [← hXdef] at closed
  obtain ⟨res', r1', hc_cl', -, -, -, -, -, hsr_cw_sp, hest_sp⟩ :=
    TcpLayerTopCloseSpec.close_spec mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst { r with now := X }
  rw [closed] at hc_cl'
  obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective hc_cl')
  have hX := now_bump r now1
  rw [← hXdef] at hX
  have hXle : X.val ≤ now1.val := hX.2 (Nat.le_trans (hc.row_now_le _ r hslI) hle)
  set s' : Tcp M Bf Rn Rw Ow := { s with clock := now1, rows := t_rows, reports_owed := reports }
  set t : Nat := (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now
  have ht_eq : t = now1.val := by
    show max (callTime now) ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).latest l) = now1.val
    rw [← hc.clock_eq, hnow1]; omega
  have hlt : (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).latest l ≤ t := Nat.le_max_right _ _
  have hhost_le : ∀ e ∈ toHostLog l, ∀ ta, e.time = some ta → ta ≤ t := fun e he ta hta =>
    Nat.le_trans (hc.host_time_le e he ta hta) (by omega)
  have htr_le : ∀ x ∈ entries inc.log, x.time ≤ t :=
    entries_time_le_of_host hreads hm.in_names hinc_mem hhost_le
  obtain ⟨net, hnet, hev_inc, htr_inc⟩ := (hreads.1 nmId hm.in_names).2.2.2.2.2.2.2.2 inc hinc_mem
  have hev_snoc : ∀ {c0 : Inc Msg} {e0 : Ev Msg},
      (∀ x ∈ c0.own, x.Ok net) → e0.Ok net →
      ∀ x ∈ (TcpLayerTopRecoverable.extendLast c0 e0).own, x.Ok net := by
    intro c0 e0 h0 he0 x hx
    simp only [TcpLayerTopRecoverable.extendLast, List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | rfl
    · exact h0 x hx
    · exact he0
  have hslotBack : ∀ j r', SlotSome mem s' j r' →
      (j = nm.row ∧ r' = r1) ∨ (j ≠ nm.row ∧ SlotSome mem s j r') := by
    rintro j r' ⟨n, hn, hj, hrj⟩
    rw [show s'.rows = t_rows from rfl, hset.2 j] at hrj
    by_cases hji : j = nm.row
    · simp only [hji, ↓reduceIte] at hrj
      exact Or.inl ⟨hji, Option.some.inj (Result.ok_injective hrj.symm)⟩
    · simp only [hji, ↓reduceIte] at hrj
      exact Or.inr ⟨hji, ⟨n, by rw [← hset.1]; exact hn, hj, hrj⟩⟩
  have hslotFwd_ne : ∀ j r0, j ≠ nm.row → SlotSome mem s j r0 → SlotSome mem s' j r0 := by
    rintro j r0 hne ⟨n, hn, hj, hrj⟩
    exact ⟨n, by rw [show s'.rows = t_rows from rfl, hset.1]; exact hn, hj,
      by rw [show s'.rows = t_rows from rfl, hset.2 j]; simp only [hne, ↓reduceIte]; exact hrj⟩
  have hslotI' : SlotSome mem s' nm.row r1 := by
    obtain ⟨n, hn, hi, _⟩ := hslI
    exact ⟨n, by rw [show s'.rows = t_rows from rfl, hset.1]; exact hn, hi,
      by rw [show s'.rows = t_rows from rfl, hset.2 nm.row]; simp⟩
  have hlive_nr : r.reset = conn.Reset.None := hrows.live_no_reset nm.row r hslI hne_cl
  have hne_nmId : ∀ j (r0 : conn.Conn Bf Rn), j ≠ nm.row → slotRecordId j r0 ≠ nmId := by
    intro j r0 hji hid
    exact hji (congrArg fictionet_interface_streams.tcp.TcpName.row (tcpNameId_inj hid))
  have hnoclose : (entries inc.log).any Entry.closeCall = false := by
    cases h0 : (entries inc.log).any Entry.closeCall with
    | false => rfl
    | true => exact absurd hfin_none ((hm.fin_called_iff hft_r0).mpr h0)
  have hft_r : HasFourTuple r.state := by
    rcases hsync_st with hst | hst | hst <;> simp [HasFourTuple, hst]
  have hph_ns : phase inc.agreed inc.proto ≠ .start ∧ phase inc.agreed inc.proto ≠ .synSent := by
    rw [hm.phase_eq]
    rcases hsync_st with hst | hst | hst <;> simp [rowPhase, hst]
  -- Extract `r1` characterization uniformly across `SynReceived` / `Established` (`Off`/`On`) / `CloseWait`
  have hr1_shape :
      ∃ (tm1 : conn.Timers) (ka1 ut1 : U64),
        r1 = { r with
          now := X,
          owes := true,
          changed := true,
          incarnation := { r.incarnation with
            cold_mask := TcpLayerTopCloseSpec.closeIwMask r,
            state := TcpLayerTopCloseSpec.finQueuedState r.state,
            send := { r.send with fin := conn.Fin.Queued },
            timers := tm1,
            keep_alive_at := ka1,
            user_timeout_at := ut1 } } ∧
        tm1.retransmit = r.timers.retransmit ∧
        tm1.ack = r.timers.ack ∧
        tm1.time_wait = r.timers.time_wait ∧
        tm1.persist = r.timers.persist ∧
        tm1.wake.val = min tm1.retransmit.val
          (min tm1.ack.val (min tm1.time_wait.val (min tm1.persist.val tm1.idle.val))) ∧
        (tm1.idle ≠ seq.FAR →
          IdleEligibleOrUserTimeoutActive r1 ∧
          ∃ t_arm, t_arm ≤ X.val ∧ t_arm < tm1.idle.val) := by
    rcases hsync_st with hst | hst | hst
    · obtain ⟨_, hr1_eq⟩ := hsr_cw_sp hfin_none (Or.inl hst)
      have hfq : TcpLayerTopCloseSpec.finQueuedState r.state = r.state := by rw [hst]; rfl
      cases hi : r.idle with
      | Off =>
        rw [TcpLayerTopCloseSpec.queuedIdle_of_off { r with now := X } hst hi] at hr1_eq
        refine ⟨r.timers, r.keep_alive_at, r.user_timeout_at, by rw [hfq]; exact hr1_eq,
          rfl, rfl, rfl, rfl, hnb.timers_wake_eq nm.row r hslI, fun hne0 => ?_⟩
        obtain ⟨hel, _⟩ := hnb.idle_positive_and_eligible nm.row r hslI hne0
        have := hel.1; rw [hi] at this; cases this
      | On =>
        obtain ⟨hmin, hka, hut_e, valid⟩ := TcpLayerTopCloseSpec.queued_synReceived_on
          (c := { r with now := X }) hst hi hr1_eq b2_iss_le
        rw [TcpLayerTopCloseSpec.queuedIdle_of_on { r with now := X } hst hi] at hr1_eq
        refine ⟨(TcpEffect.armed (TcpEffect.finQueued { r with now := X })).timers,
          (TcpEffect.armed (TcpEffect.finQueued { r with now := X })).keep_alive_at,
          (TcpEffect.armed (TcpEffect.finQueued { r with now := X })).user_timeout_at,
          by rw [hfq]; exact hr1_eq, rfl, rfl, rfl, rfl, TcpEffect.wakeOf_val _, fun hne0 => ?_⟩
        have hs1 : r1.state = .SynReceived := by rw [hr1_eq]; exact hst
        have hidle1 : r1.timers.idle = (TcpEffect.armed (TcpEffect.finQueued { r with now := X })).timers.idle := by
          rw [hr1_eq]
        have hka_far : r1.keep_alive_at.val = seq.FAR.val := by
          rw [hka]; unfold TcpLayerTopInv.keepAliveDeadline; simp [hs1]
        have hut_ne : r1.user_timeout_at ≠ seq.FAR := by
          intro far
          apply hne0
          rw [← hidle1]
          apply UScalar.eq_of_val_eq
          rw [hmin, hka_far, far, Nat.min_self]
        have hval := valid hut_ne
        have hnz : ¬ (r1.send.window = 0#u64 ∧ TcpEffect.resendAnswered r1 = true ∧ r1.send.una ≠ r1.send.iss) := by
          rintro ⟨hw, hpa, hne⟩
          apply hut_ne
          apply UScalar.eq_of_val_eq
          rw [hut_e]; unfold TcpLayerTopInv.userTimeoutDeadline
          have hsynF : (r1.send.una == r1.send.iss) = false := beq_false_of_ne hne
          simp [hs1, hval.1, hw, hpa, hsynF]
        have interval : 1 ≤ r.settings.user_timeout_ms.val :=
          (hwfI.user_timeout_ms_ok.resolve_left (by simpa [hr1_eq] using hval.1)).1
        have hlt_idle : (TcpEffect.armed (TcpEffect.finQueued { r with now := X })).timers.idle.val =
            r1.user_timeout_at.val := by
          have hle := TcpLayerTopTimersTickRow.u64_val_le_far r1.user_timeout_at
          rw [← hidle1, hmin, hka_far]; omega
        have hpos_ut : 1 ≤ r1.user_timeout_at.val := by
          have early := lt_of_le_of_ne (TcpLayerTopTimersTickRow.u64_val_le_far r1.user_timeout_at)
            fun far => hut_ne (UScalar.eq_of_val_eq far)
          rw [hut_e] at early ⊢
          exact Nat.one_le_of_lt (TcpLayerTopTimersRowEmitResidual.userTimeoutDeadline_lt_far r1 early hval.2.1
            (fun _ => by simpa [hr1_eq] using interval)).2.2.2.2
        refine ⟨⟨by rw [hr1_eq]; exact hi, Or.inr ⟨hut_ne, hval.1, hval.2.1, hnz, hval.2.2⟩⟩,
          min X.val (r1.user_timeout_at.val - 1), Nat.min_le_left _ _, by rw [hlt_idle]; omega⟩
    · obtain ⟨_, hoff, hon⟩ := hest_sp hfin_none hst
      cases hi : r.idle with
      | Off =>
        have hr1_eq := hoff hi
        refine ⟨r.timers, r.keep_alive_at, r.user_timeout_at,
          by rw [show TcpLayerTopCloseSpec.finQueuedState r.state = conn.State.FinWait1 by rw [hst]; rfl]; exact hr1_eq,
          rfl, rfl, rfl, rfl, hnb.timers_wake_eq nm.row r hslI, fun hne0 => ?_⟩
        obtain ⟨hel, _⟩ := hnb.idle_positive_and_eligible nm.row r hslI hne0
        have := hel.1; rw [hi] at this; cases this
      | On =>
        obtain ⟨w, hwv, hr1_eq⟩ := hon hi
        have hfut_eq : TcpLayerTopCloseSpec.finWait1UserTimeout { r with now := X } =
            TcpLayerTopCloseSpec.finWait1UserTimeout r := rfl
        rw [hfut_eq] at hwv hr1_eq
        refine ⟨{ r.timers with idle := TcpLayerTopCloseSpec.finWait1UserTimeout r, wake := w },
          seq.FAR, TcpLayerTopCloseSpec.finWait1UserTimeout r,
          by rw [show TcpLayerTopCloseSpec.finQueuedState r.state = conn.State.FinWait1 by rw [hst]; rfl]; exact hr1_eq,
          rfl, rfl, rfl, rfl, hwv, fun hne0 => ?_⟩
        have clocks := (hrows.connected hslI hft_r)
        have hka_le : r.keep_alive_from.val ≤ X.val :=
          Nat.le_trans clocks.keep_alive_from hX.1
        have hnb_fw := arm_idle_finWait1_notBefore (c := r) (now1 := X) hi
          hwfI.user_timeout_ms_ok hka_le b2_iss_le hne0
        refine ⟨?_, hnb_fw.2⟩
        rw [hr1_eq]; exact hnb_fw.1
    · obtain ⟨_, hr1_eq⟩ := hsr_cw_sp hfin_none (Or.inr hst)
      have later := (TcpLayerTopCloseSpec.queued_closeWait (c := { r with now := X }) hst hr1_eq
        (hwfI.user_timeout_ms_ok.resolve_left · |>.1) b2_iss_le
        (have ⟨first, unasked, off, on, _⟩ := hnb.idle_deadlines_exact nm.row r hslI; ⟨first, unasked, off, on⟩)).1
      rw [TcpLayerTopCloseSpec.queuedIdle_closeWait { r with now := X } hst] at hr1_eq
      subst hr1_eq
      let queued := TcpEffect.finQueued { r with now := X }
      let armed := TcpEffect.rearmedIf (TcpEffect.takesOver queued) queued
      refine ⟨armed.timers, armed.keep_alive_at, armed.user_timeout_at,
        by rw [show TcpLayerTopCloseSpec.finQueuedState r.state = r.state by rw [hst]; rfl]; rfl,
        rfl, rfl, rfl, rfl, later.wake (hnb.timers_wake_eq nm.row r hslI), fun hne0 => ?_⟩
      obtain ⟨hel, t_arm, ht_le, ht_lt⟩ := hnb.idle_positive_and_eligible nm.row r hslI (later.ran hne0)
      exact ⟨later.eligible hne0 hel, t_arm, Nat.le_trans ht_le hX.1, Nat.lt_of_lt_of_le ht_lt later.later⟩
  obtain ⟨tm1, ka1, ut1, hr1_eq', htm_rto, htm_ack, htm_tw, htm_per, htm_wake, htm_idle⟩ := hr1_shape
  have hst1_cases : r1.state = .SynReceived ∨ r1.state = .FinWait1 ∨ r1.state = .CloseWait := by
    rw [hr1_eq']; rcases hsync_st with hst | hst | hst <;> simp [TcpLayerTopCloseSpec.finQueuedState, hst]
  have hst1_ne_cl : r1.state ≠ .Closed := by rcases hst1_cases with h0 | h0 | h0 <;> simp [h0]
  have hft_r1 : HasFourTuple r1.state := by rcases hst1_cases with h0 | h0 | h0 <;> simp [HasFourTuple, h0]
  have hgen1 : r1.generation = r.generation := by rw [hr1_eq']
  have hrep_eq : r1.reports = r.reports := by rw [hr1_eq']
  have hb_eq : reports = s.reports_owed := by rw [hb, hrep_eq]; exact reports_owed_keep hrel hrow
  -- 1-step RFC extension `[.user t .close]`
  have htr_ev_le : ∀ ev ∈ inc.proto, ev.time ≤ t := by
    intro ev hev
    obtain ⟨en, hen, heq⟩ := List.mem_filterMap.mp hev
    have hteq : ev.time = en.time := by
      cases en with
      | sent tx m => simp [Entry.event?] at heq; subst heq; rfl
      | received rx m => simp [Entry.event?] at heq; subst heq; rfl
      | wire w => simp [Entry.event?] at heq; subst heq; rfl
      | user t0 uc => cases uc <;> simp [Entry.event?] at heq; subst heq; rfl
      | _ => simp [Entry.event?] at heq
    rw [hteq]; exact htr_le en hen
  have hstate_r := hm.state_sync hft_r
  have hvalid1 : ValidTraceUntimed (tcpLocalConfigOf config.receive_bytes deviceMtu) key net 0 inc.agreed
      (proj (entries inc.log) ++ [.closeRequested t]) :=
    validTraceUntimed_snoc_closeRequested (tcpLocalConfigOf config.receive_bytes deviceMtu) key net 0
      inc.agreed inc.proto t htr_inc.2.2.2.2.1 htr_ev_le hm.not_ended hm.not_awaiting_rst
      hm.not_pending_abort
      (fun ⟨hla, _⟩ => by
        have h0 := hstate_r.2.2.1
        rcases hsync_st with hst | hst | hst <;> (rw [hst] at h0; rw [hla] at h0; cases h0))
      (fun ⟨htw, _⟩ => by
        have h0 := hstate_r.1
        rcases hsync_st with hst | hst | hst <;> (rw [hst] at h0; rw [htw] at h0; cases h0))
  obtain ⟨htr1, hno1⟩ :=
    endpoint_snoc_close_sync (tcpLocalConfigOf config.receive_bytes deviceMtu) key net 0
      tcpEndpointConfig inc.agreed (entries inc.log) inc.start.isReopened t
      htr_inc hm.no_pending_obl htr_le hvalid1 (hm.live_sync hft_r).1 hnoclose hph_ns.1 hph_ns.2
  set e1 : Ev Msg := .entry (.user t .close)
  set x1 : Tagged Msg := { pair := none, opens := none, ev := e1 }
  set inc1 := TcpLayerTopRecoverable.extendLast inc e1
  set cs' := TcpLayerTopRecoverable.csSnoc cs nmId pre inc e1
  set es : List (CallsEv Msg) := [.host (.conn nmId x1)]
  have hhost_eq : toHostLog (l ++ es) = toHostLog l ++ [x1].map (HostEv.conn nmId) := by
    rw [toHostLog_append]; rfl
  have hinc1_ent : entries inc1.log = entries inc.log ++ [.user t .close] :=
    entries_extendLast_entry inc (.user t .close)
  have hinc1_proto : inc1.proto = inc.proto ++ [.closeRequested t] := by
    show proj (entries inc1.log) = proj (entries inc.log) ++ [.closeRequested t]
    rw [hinc1_ent, proj_snoc_close_user]
  have hev1 : ∀ x ∈ inc1.own, x.Ok net := hev_snoc hev_inc trivial
  have hinc1_ok : inc1.Ok (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (hostStaleOffer (toHostLog l) cs nmId inc) (hostHandedOff (toHostLog l) cs nmId inc) :=
    ⟨net, hnet, hev1, by
      rw [hinc1_ent]; exact htr1.cookie_eq (TcpLayerCookie.any_isRebuilt_snoc_entry _ _).symm⟩
  have hre1 : IncReopens (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 (pre ++ [inc1]) :=
    incReopens_extendLast_closeAbort (hrb := fun _ h => by dsimp [e1] at h; cases h)
      hreads hm.in_names hcs_eq hhost_le rfl
      (fun _ _ h => by dsimp [e1] at h; cases h)
      (fun _ h => by dsimp [e1] at h; cases h)
      (by rw [hinc1_proto, sndState_snoc_closeRequested]) hinc1_ok
  have hR1 : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog (l ++ es)) cs' (tcpCookieTags cookieKey) := by
    rw [hhost_eq]
    exact TcpLayerTopRecoverable.hostReads_snoc hreads hm.in_names hcs_eq x1 hhost_le rfl
      (tagOk_none inc.pair (.user t .close) rfl rfl rfl)
      rfl rfl (fun _ _ => trivial)
      (fun h => by rw [show inc1.toConn.proto = inc.proto ++ [.closeRequested t] from hinc1_proto,
        ended_snoc_closeRequested, hm.not_ended] at h; cases h)
      (stateOf_same_phase_tcbs (hnoR := fun _ h => by dsimp [e1] at h; cases h) pre inc e1 _
        (by rw [show (TcpLayerTopRecoverable.extendLast inc e1).proto = inc.proto ++ [.closeRequested t] from hinc1_proto,
          phase_snoc_closeRequested])
        (by rw [show (TcpLayerTopRecoverable.extendLast inc e1).proto = inc.proto ++ [.closeRequested t] from hinc1_proto,
          ended_snoc_closeRequested]; exact hm.not_ended)
        hm.not_ended
        (fun _ _ _ _ h => by dsimp [e1] at h; cases h)
        (fun _ _ h => by dsimp [e1] at h; cases h))
      hrows.handOffs_complete
      (fun u same => by
        change (Ev.entry (.user t .close) : Ev Msg) = _ at same
        cases same)
      (TcpLayerTopRecoverable.HandoffIssChange.of_eq (by
        show (sndState inc.agreed inc1.proto).iss = (sndState inc.agreed inc.proto).iss
        rw [hinc1_proto, sndState_snoc_closeRequested]))
      (TcpLayerTopRecoverable.incOk_snoc_no_receive hreads hm.in_names hcs_eq x1
        (fun r m member => by
          change Entry.received r m ∈ [Entry.user t .close] at member
          rw [List.mem_singleton] at member
          cases member)
        hrows.handOffs_complete hinc1_ok)
      hre1
  -- `owedState`, `pendingReports`, `NonDecreasing`, `Kept`
  obtain ⟨ost, host, hlen, hk1, hnd_ab, hab1, hab2⟩ := hq.owed_match
  obtain ⟨prs, hprs, hpnd, hp1, hp2⟩ := hq.pending_reports_match
  have host' : owedState (l ++ es) = some ost := by
    unfold owedState at host ⊢; rw [owedFrom_append, host]; rfl
  have hprs' : pendingReports (l ++ es) = some prs := by
    unfold pendingReports at hprs ⊢; rw [pendingReportsFrom_append, hprs]; rfl
  have hnd_es : NonDecreasing (l ++ es) := by
    have := nonDecreasing_insert (l := l) (m := []) (e := .host (.conn nmId x1)) (t := t)
      (by simpa using hc.non_decreasing) rfl
      (fun x hx tx' htx' => Nat.le_trans (time_le_latest config.receive_bytes key l x hx tx' htx') hlt)
      (fun _ h => by cases h)
    simpa [es] using this
  have hlat' : (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).latest (l ++ es) = t := by
    rw [TcpLayerTopCloseLog.latest_append, latest_single]
    exact Nat.max_eq_right hlt
  have hhost_le' : ∀ e ∈ toHostLog (l ++ es), ∀ ta, e.time = some ta → ta ≤ now1.val := by
    rw [← ht_eq, hhost_eq]
    intro e he ta hta
    rw [List.mem_append, List.map_singleton, List.mem_singleton] at he
    rcases he with h0 | rfl
    · exact hhost_le e h0 ta hta
    · simp [x1, e1, HostEv.time, Ev.time, Entry.time] at hta; omega
  have hcs'_ne : ∀ n, n ≠ nmId → cs' n = cs n := fun n hn => by
    simp [cs', TcpLayerTopRecoverable.csSnoc, hn]
  have hcs'_nm : cs' nmId = pre ++ [inc1] := by
    simp [cs', TcpLayerTopRecoverable.csSnoc, inc1]
  have hrmi_r1 : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) (l ++ es) (slotRecordId nm.row r1) r1 inc1 :=
    close_sync_rowMatch now nm hrows r r1 now1 X tm1 ka1 ut1 hslI hm hX hr1_eq' htm_rto htm_ack hfin_none hsync_st (releaseRecorded inc hlast) hno1
  have hwf_r1 : SlotWf laws config deviceMtu cs' (l ++ es) nm.row r1 :=
    slotWf_close_queued hwfI hft_r hr1_eq' hfin_none hst1_ne_cl hst1_cases hX.1 hgen1
      (by rw [show slotRecordId nm.row r1 = nmId from by show slotRecordId nm.row r1 = slotRecordId nm.row r; unfold slotRecordId; rw [hgen1], hcs'_nm]; simp)
      hrmi_r1
  have hall_syns' : ∀ n ∈ names (toHostLog (l ++ es)), ∀ c ∈ cs' n,
      TcpProtoSpec.crossingSyns c.proto = false →
      ∀ s1 ∈ TcpProtoSpec.ourSyns c.proto, ∀ s2 ∈ TcpProtoSpec.ourSyns c.proto,
        s1.wsValues.isEmpty = s2.wsValues.isEmpty := by
    intro n hn c hc' hnc
    have hn0 : n ∈ names (toHostLog l) := by
      rw [hhost_eq, TcpLayerTopRecoverable.names_append] at hn
      rcases List.mem_append.mp hn with h0 | h0
      · exact h0
      · simp [names] at h0; rw [h0]; exact hm.in_names
    by_cases hnn : n = nmId
    · subst hnn; rw [hcs'_nm, List.mem_append, List.mem_singleton] at hc'
      rcases hc' with hpre | rfl
      · exact hrows.all_syns_ws nmId hm.in_names c (by rw [hcs_eq]; exact List.mem_append_left _ hpre) hnc
      · rw [hinc1_proto, crossingSyns_snoc_closeRequested] at hnc
        rw [hinc1_proto, ourSyns_snoc_closeRequested]
        exact hrows.all_syns_ws nmId hm.in_names inc hinc_mem hnc
    · rw [hcs'_ne n hnn] at hc'; exact hrows.all_syns_ws n hn0 c hc' hnc
  have hactBack : ∀ j r' c, ActiveRowInc deviceMtu mem laws s' cs' (l ++ es) j r' c →
      (j = nm.row ∧ r' = r1 ∧ c = inc1 ∧ ActiveRowInc deviceMtu mem laws s cs l nm.row r inc) ∨
      (j ≠ nm.row ∧ ActiveRowInc deviceMtu mem laws s cs l j r' c) := by
    rintro j r' c ⟨hsl', hst', hlast', hrmi'⟩
    rcases hslotBack j r' hsl' with ⟨rfl, rfl⟩ | ⟨hji, hsl0⟩
    · have hid1 : slotRecordId nm.row r' = nmId := by
        show slotRecordId nm.row r' = slotRecordId nm.row r; unfold slotRecordId; rw [hgen1]
      rw [hid1, hcs'_nm, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)] at hlast'
      simp only [List.getLast?_singleton, Option.some.injEq] at hlast'
      exact Or.inl ⟨rfl, rfl, hlast'.symm, ⟨hslI, hne_cl, hlast, hm⟩⟩
    · have hnid := hne_nmId j r' hji
      rw [hcs'_ne _ hnid] at hlast'
      exact Or.inr ⟨hji, hsl0, hst', hlast', rmi_other_slot_back hnid hhost_eq hrmi'⟩
  have hreop' : ∀ n ∈ names (toHostLog (l ++ es)), ∀ c ∈ cs' n,
      ∀ y m, (c.start = .reopened ∧
        c.carried.getLast? = some (.entry (.received y m))) →
        y.d.queued = [] ∧ y.seg.header.flags.fin = false := by
    intro n hn c hc' y m hcar
    have hn0 : n ∈ names (toHostLog l) := by
      rw [hhost_eq, TcpLayerTopRecoverable.names_append] at hn
      rcases List.mem_append.mp hn with h0 | h0
      · exact h0
      · simp [names] at h0; rw [h0]; exact hm.in_names
    by_cases hnn : n = nmId
    · subst hnn; rw [hcs'_nm, List.mem_append, List.mem_singleton] at hc'
      rcases hc' with hpre | rfl
      · exact hrows.reopen_no_syn_data nmId hm.in_names c (by rw [hcs_eq]; exact List.mem_append_left _ hpre) y m hcar
      · exact hrows.reopen_no_syn_data nmId hm.in_names inc hinc_mem y m hcar
    · rw [hcs'_ne n hnn] at hc'; exact hrows.reopen_no_syn_data n hn0 c hc' y m hcar
  have hclk' : ClockInv mem laws config key cookieKey deviceMtu s' (l ++ es) := by
    refine hc.frame [.log, .clock, .rows] ?_ ?_
    · clock_same
      case count => rw [show s'.rows = t_rows from rfl, hset.1]
    · clock_rest
      case clock_lt_far => show now1.val < seq.FAR.val; rw [← ht_eq]; exact hc.call_lt_far now
      case non_decreasing => exact hnd_es
      case clock_eq => rw [hlat', ht_eq]
      case host_time_le => exact hhost_le'
      case row_now_le =>
        intro j r' hsl
        rcases hslotBack j r' hsl with ⟨rfl, rfl⟩ | ⟨_, hsl0⟩
        · rw [hr1_eq']; exact hXle
        · exact Nat.le_trans (hc.row_now_le j r' hsl0) hle
      case row_ecn_hold_clock =>
        intro j r' hsl
        rcases hslotBack j r' hsl with ⟨hindex, hrow⟩ | ⟨_, previous⟩
        · subst j; subst r'
          intro _ _ held
          rw [hr1_eq'] at held
          have live : r.state ≠ .TimeWait := by
            rcases hsync_st with state | state | state <;> rw [state] <;> exact nofun
          obtain ⟨saturated, span, opened⟩ := hc.row_ecn_hold_clock nm.row r hslI hft_r0 live held
          rw [hr1_eq']
          refine ⟨fun far => (saturated (htm_rto.symm.trans far)).trans hle, span.clock_mono hX.1, ?_⟩
          rcases hsync_st with state | state | state
          · exact absurd state opened
          all_goals simp [TcpLayerTopCloseSpec.finQueuedState, state]
        · exact (hc.row_ecn_hold_clock j r' previous).clock_mono hle
      case row_fresh_isn =>
        intro j r' hsl
        rcases hslotBack j r' hsl with ⟨hindex, hrow⟩ | ⟨_, previous⟩
        · subst j; subst r'
          rw [hr1_eq']
          refine (hc.row_fresh_isn nm.row r hslI).of_step (fun f seated pending => ⟨f, seated, ?_⟩)
            rfl rfl rfl hle
          obtain ⟨hs, hmax⟩ := pending
          refine ⟨?_, hmax⟩
          rcases hsync_st with st | st | st
          · exact Or.inr st
          all_goals
            change r.incarnation.state = _ at st
            simp only [TcpLayerTopCloseSpec.finQueuedState, st] at hs
            rcases hs with hs | hs <;> cases hs
        · exact (hc.row_fresh_isn j r' previous).clock_mono hle
  have hq' : HostQueueInv mem laws s' (l ++ es) := {
    owed_match := ⟨ost, host', hlen, hk1, hnd_ab,
      fun n en hm0 => by
        obtain ⟨j, rj, ends, seqNo, tos0, hop0, tsp, tsv, tse, hslj, hidj, hrstj, hmatj⟩ := hab1 n en hm0
        by_cases hji : j = nm.row
        · subst hji; obtain ⟨_, _, _, h1⟩ := hslj; obtain ⟨_, _, _, h2⟩ := hslI
          rw [h1] at h2; obtain rfl := Option.some.inj (Result.ok_injective h2)
          rw [hlive_nr] at hrstj; cases hrstj
        · exact ⟨j, rj, ends, seqNo, tos0, hop0, tsp, tsv, tse, hslotFwd_ne j rj hji hslj, hidj, hrstj, hmatj⟩,
      fun j r' ends seqNo tos0 hop0 tsp tsv tse hsl hrst' => by
        rcases hslotBack j r' hsl with ⟨rfl, rfl⟩ | ⟨_, hsl0⟩
        · rw [hr1_eq', hlive_nr] at hrst'; cases hrst'
        · exact hab2 j r' ends seqNo tos0 hop0 tsp tsv tse hsl0 hrst'⟩
    deferred_rows_sync := fun ⟨j, r', hsl, hst', hcd'⟩ => by
      rcases hslotBack j r' hsl with ⟨rfl, rfl⟩ | ⟨_, hsl0⟩
      · rw [hr1_eq'] at hcd'; dsimp only at hcd'
        rw [TcpLayerTopCloseSpec.closeIwMask_bits r _ (Or.inr (Or.inr rfl))] at hcd'
        exact hq.deferred_rows_sync ⟨nm.row, r, hslI, hne_cl, hcd'⟩
      · exact hq.deferred_rows_sync ⟨j, r', hsl0, hst', hcd'⟩
    deferred_row_logged := fun j r' hsl hst' hcd' => by
      rcases hslotBack j r' hsl with ⟨rfl, rfl⟩ | ⟨_, hsl0⟩
      · rw [hr1_eq'] at hcd'; dsimp only at hcd'
        rw [TcpLayerTopCloseSpec.closeIwMask_bits r _ (Or.inr (Or.inr rfl))] at hcd'
        show CallsEv.deferred s.deferred_at.val (slotRecordId nm.row r') ∈ l ++ es
        rw [show slotRecordId nm.row r' = slotRecordId nm.row r from by unfold slotRecordId; rw [hgen1]]
        exact List.mem_append_left _ (hq.deferred_row_logged nm.row r hslI hne_cl hcd')
      · exact List.mem_append_left _ (hq.deferred_row_logged j r' hsl0 hst' hcd')
    deferred_timers := fun j r' hsl hst' hcd' => by
      rcases hslotBack j r' hsl with ⟨rfl, rfl⟩ | ⟨_, hsl0⟩
      · rw [hr1_eq'] at hcd'
        dsimp only at hcd'
        rw [TcpLayerTopCloseSpec.closeIwMask_bits r _ (Or.inr (Or.inr rfl))] at hcd'
        have before := hq.deferred_timers nm.row r hslI hne_cl hcd'
        -- the lemma keeps the state, `probing` does not read it
        have probe := TcpLayerLate.probePast_queued (next := { r' with incarnation.state := r.incarnation.state })
          before.probe hreads hinc_mem hm hwfI.connected (hdue.window_waits nm.row r inc ⟨hslI, hne_cl, hlast, hm⟩) rfl
          (by rw [hr1_eq']) (by rw [hr1_eq']) (by rw [hr1_eq']) (by rw [hr1_eq']) (by rw [hr1_eq']) (by rw [hr1_eq']; rfl)
          (by rw [hr1_eq']; exact htm_per)
        refine ⟨fun waits => ?_, .of_ne (by rcases hst1_cases with h0 | h0 | h0 <;> (rw [h0]; intro h1; cases h1)),
          fun _ _ on => probe hft_r (by rcases hsync_st with h0 | h0 | h0 <;> (rw [h0]; intro h1; cases h1)) on⟩
        rw [hr1_eq'] at waits ⊢
        exact (before.retransmit waits).trans_eq (congrArg UScalar.val htm_rto).symm
      · deferred_tw (hq.deferred_timers j r' hsl0 hst' hcd')
    deferred_owed_imp := hq.deferred_owed_imp
    deferred_mask_bits := hq.deferred_mask_bits
    deferred_at_far := hq.deferred_at_far
    reports_owed_sound := fun hb0 j r' hsl => by
      rw [show s'.reports_owed = reports from rfl, hb_eq] at hb0
      rcases hslotBack j r' hsl with ⟨rfl, rfl⟩ | ⟨_, hsl0⟩
      · rw [hrep_eq]; exact hq.reports_owed_sound hb0 nm.row r hslI
      · exact hq.reports_owed_sound hb0 j r' hsl0
    advice_owed_sound := fun hao j r' hsl => by
      rcases hslotBack j r' hsl with ⟨rfl, rfl⟩ | ⟨_, hsl0⟩
      · rw [hr1_eq']; exact hq.advice_owed_sound hao nm.row r hslI
      · exact hq.advice_owed_sound hao j r' hsl0
    pending_reports_match := ⟨prs, hprs', hpnd,
      fun j r' hsl => by
        rcases hslotBack j r' hsl with ⟨rfl, rfl⟩ | ⟨_, hsl0⟩
        · unfold rowPendingReports; rw [hrep_eq]; exact hp1 nm.row r hslI
        · exact hp1 j r' hsl0,
      fun n rep => by
        rw [hp2]
        constructor
        · rintro ⟨j, rj, hslj, hidj, hrj⟩
          by_cases hji : j = nm.row
          · subst hji; obtain ⟨_, _, _, h1⟩ := hslj; obtain ⟨_, _, _, h2⟩ := hslI
            rw [h1] at h2; obtain rfl := Option.some.inj (Result.ok_injective h2)
            exact ⟨nm.row, r1, hslotI', by unfold slotRecordId; rw [hgen1]; exact hidj,
              by unfold rowPendingReports; rw [hrep_eq]; exact hrj⟩
          · exact ⟨j, rj, hslotFwd_ne j rj hji hslj, hidj, hrj⟩
        · rintro ⟨j, r', hsl', hid', hr'⟩
          rcases hslotBack j r' hsl' with ⟨rfl, rfl⟩ | ⟨_, hsl0⟩
          · exact ⟨nm.row, r, hslI, by unfold slotRecordId at hid'; rw [hgen1] at hid'; exact hid',
              by unfold rowPendingReports at hr'; rw [hrep_eq] at hr'; exact hr'⟩
          · exact ⟨j, r', hsl0, hid', hr'⟩⟩ }
  have hls' : ∀ n ∈ names (toHostLog (l ++ es)), ∀ c ∈ cs' n,
      nextStart c.toConn = .listen → proj (entries (startPrefix c.agreed c.log)) = [] := by
    intro n hn c hc' hns
    have hn0 : n ∈ names (toHostLog l) := by
      rw [hhost_eq, TcpLayerTopRecoverable.names_append] at hn
      rcases List.mem_append.mp hn with h0 | h0
      · exact h0
      · simp [names] at h0; rw [h0]; exact hm.in_names
    by_cases hnn : n = nmId
    · subst hnn; rw [hcs'_nm, List.mem_append, List.mem_singleton] at hc'
      rcases hc' with hpre | rfl
      · exact hrows.listen_start_clean nmId hm.in_names c
          (by rw [hcs_eq]; exact List.mem_append_left _ hpre) hns
      · exfalso
        have hfr : nextStart inc1.toConn = .fresh := by
          have hp : inc1.toConn.proto = inc.proto ++ [.closeRequested t] := hinc1_proto
          unfold nextStart
          rw [hp, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]
          rfl
        rw [hfr] at hns; cases hns
    · rw [hcs'_ne n hnn] at hc'; exact hrows.listen_start_clean n hn0 c hc' hns
  have hnm_after : nmId ∈ names (toHostLog (l ++ es)) := by
    rw [hhost_eq, TcpLayerTopRecoverable.names_append]
    exact List.mem_append_left _ hm.in_names
  have hinc1_mem : inc1 ∈ cs' nmId := by rw [hcs'_nm]; simp
  have hstep : TcpLayerTopFrameHost.SlotStep deviceMtu mem laws s s' cs cs' l es t nm.row r r1 pre inc inc1 :=
    { slot := hslI
      at_row := by rw [show s'.rows = t_rows from rfl, hset.2 nm.row]; simp
      count := by rw [show s'.rows = t_rows from rfl]; exact hset.1
      other := fun j hj => by
        rw [show s'.rows = t_rows from rfl, hset.2 j]; simp only [hj, ↓reduceIte]
      generation_eq := hgen1
      host_generation := rfl
      cs_nm := hcs_eq
      cs'_nm := hcs'_nm
      cs'_other := hcs'_ne
      start_eq := rfl
      pair_eq := rfl
      carried_eq := rfl
      agreed_eq := rfl
      match0 := hm
      quiet := fun h0 hh0 => by
        have hes : toHostLog es = [HostEv.conn nmId x1] := rfl
        rw [hes, List.mem_singleton] at hh0
        subst hh0
        exact ⟨x1, rfl, rfl, rfl⟩
      clk_le := hle
      reports_owed := fun owed => by
        show reports = true
        rw [hb_eq]; exact owed }
  obtain ⟨hrows', hnb', hdue'⟩ := close_sync_invariants now nm hreads hrows hnb hdue r r1 now1 X t_rows reports tm1 ka1 ut1
    hslI hlast hm hle closed hX hr1_eq' htm_rto htm_ack htm_tw htm_per htm_wake htm_idle hfin_none hsync_st
    hslotBack hslotI' hR1 hrmi_r1 hwf_r1 hall_syns' hactBack hreop' hls' hclk' hstep
  have hnbdue : NotBeforeInv deviceMtu mem laws s' cs' (l ++ es) ∧ DueInv deviceMtu mem laws s' cs' (l ++ es) := ⟨hnb', hdue'⟩
  have hkept' : Kept (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)) tcpReading (l ++ es)
      (h ++ [.above (.call (.Close nm, data)), .up (.answer (.Taken, []))]) := by
    obtain ⟨⟨_, _, _, _, hicmp, _, hpathOk⟩, hbe, hab_k, hu, hd⟩ := hrel.kept
    refine ⟨⟨⟨cs', hR1, hrows'.timers_kept⟩, ⟨_, host'⟩, ⟨_, hprs'⟩, hnd_es,
      unmatchedIcmpOk_append hicmp (by simp [es]),
      TcpLayerTopRecoverable.hostChallengeThrottleOk_without_host_limit rfl,
      pathAndReceiveOk_append hpathOk (by simp [es, CallsEv.sizeQuiet])⟩, ?_, ?_, ?_, ?_⟩
    · rw [List.flatMap_append, hbe, tookBelow_append]
      simp [tookBelow, es, tcpHostForm, HostCalls.form, CallsEv.below, HostEv.below, Tagged.below, x1, e1, TcpProtoSpec.Ev.below]
    · rw [List.flatMap_append, hab_k, tookAbove_append]
      simp [tookAbove, es, tcpHostForm, HostCalls.form, CallsEv.above, HostEv.above, Tagged.above, x1, e1, TcpProtoSpec.Ev.above, UserCall.toAsk, tcpReading, hnm_eq]
    · have hups : ups (h ++ [.above (.call (.Close nm, data)), .up (.answer (.Taken, []))]) =
          ups h ++ [.answer (.Taken, [])] := by simp only [ups, List.filterMap_append]; rfl
      have hmade : (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).madeUp (l ++ es) =
          (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).madeUp l ++ [.user nmId .taken] := by
        unfold Machines.Rfc.madeUp; rw [List.flatMap_append]
        simp [es, tcpHostForm, HostCalls.form, CallsEv.up, HostEv.up, Tagged.up, x1, e1, TcpProtoSpec.Ev.isOpen, TcpProtoSpec.Ev.up]
      rw [hups, hmade]; exact forall₂_append hu (.cons ⟨nmId, rfl⟩ .nil)
    · have hdowns : downs (h ++ [.above (.call (.Close nm, data)), .up (.answer (.Taken, []))]) = downs h := by
        simp only [downs, List.filterMap_append]; simp [Ev.asDown]
      have hmade : (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).madeDown (l ++ es) =
          (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).madeDown l := by
        unfold Machines.Rfc.madeDown; rw [List.flatMap_append]
        simp [es, tcpHostForm, HostCalls.form, CallsEv.down, HostEv.down, Tagged.down, x1]
      rw [hdowns, hmade]; exact hd
  have hrel' : TcpTopRel mem laws config key cookieKey deviceMtu s' (l ++ es)
      (h ++ [.above (.call (.Close nm, data)), .up (.answer (.Taken, []))]) := by
    refine
      { kept := hkept'
        clock_inv := hclk'
        host_queue := hq'
        witness := ⟨cs', hR1, hrows', hnbdue.1, hnbdue.2⟩
        only_logged := by
          rw [hhost_eq]
          apply hrel.only_logged.append
          apply OnlyLogged.taggedList
          intro tag member _
          obtain rfl := List.mem_singleton.mp member
          all_goals (intro equal; cases equal; rfl)
        opened := by
          rw [hhost_eq]
          apply hrel.opened.append
          refine NoOpenOrTimer.taggedList ?_
          intro tag member _ _ _ _
          obtain rfl := List.mem_singleton.mp member
          all_goals (intro equal; cases equal) }
  have hrecs : TcpLayerTopRowsInvPlus.RecordsInv deviceMtu laws s cs →
      TcpLayerTopRowsInvPlus.RecordsInv deviceMtu laws s' cs' := by
    intro hrec
    have hid1 : slotRecordId nm.row r1 = nmId := by
      show slotRecordId nm.row r1 = slotRecordId nm.row r; unfold slotRecordId; rw [hgen1]
    refine TcpLayerTopRowsInvPlus.recordsInv_step (row := r) (row' := r1) hrec hset.1
      (fun j hj => (hset.2 j).trans (ite_eq_right hj)) hcs'_ne hslI
      ((hset.2 nm.row).trans (ite_eq_left rfl)) (fun old => ?_) (fun _ => .of_four hft_r1)
    change TcpLayerTopRowsInvPlus.LastRecords deviceMtu (runsLaw laws) r (cs nmId) at old
    rw [hcs_eq] at old
    rw [hid1, hcs'_nm]
    refine old.of_snoc (inc' := inc1)
      (expiry := fun _ => .of_not_silent (fun silent => by
        have state := TcpLayerTopRowsInvPlus.synSent_of_silent hft_r1
          (by rw [hinc1_ent]; exact htr1.1) hrmi_r1.phase_eq silent
        rcases hst1_cases with is | is | is <;> rw [is] at state <;> cases state))
      (fun rr => by
        rw [hr1_eq']
        exact rowRecords_snoc_close (openedEq := rfl) (persistTimer := htm_per)
          (sendLen := rfl) (keepIwBit := fun una queued bit => by
            show ((TcpLayerTopCloseSpec.closeIwMask r).val &&& conn.COLD_IW.val) ≠ 0
            unfold textStart at queued
            rw [Nat.max_eq_left (by omega)] at queued
            rw [show TcpLayerTopCloseSpec.closeIwMask r = r.cold_mask from ite_eq_right
              (show ¬ r.send_buffer.len.val - (r.send.next.val - r.send.una.val) = 0 by omega)]
            exact bit)
          (limitedBit := fun hb => by
            show ((TcpLayerTopCloseSpec.closeIwMask r).val &&& conn.COLD_LIMITED.val) ≠ 0
            unfold TcpLayerTopCloseSpec.closeIwMask
            split
            · rw [UScalar.val_and, Nat.and_assoc, show (~~~conn.COLD_IW).val &&& conn.COLD_LIMITED.val =
                conn.COLD_LIMITED.val by rewrite [conn.COLD_IW_eq, conn.COLD_LIMITED_eq]; decide]
              exact hb
            · exact hb)
          (resend := rfl) rr hsync_st rfl rfl
          rfl rfl rfl rfl rfl
          rfl rfl rfl rfl rfl
          rfl hX.1 rfl rfl
          rfl rfl rfl rfl rfl hinc1_ent
          rfl rfl rfl rfl
          rfl htm_ack rfl
          rfl rfl rfl rfl
          rfl htm_rto
          (fun hest hui => by
            rcases (hrows.syn_una_iss_sync nm.row r hslI (by rw [hest]; trivial)).2 hui with
              e | e | e | e <;> rw [hest] at e <;> cases e)
          rfl htm_rto hfin_none rfl rfl
          (hrows.est_recv_fin nm.row r hslI) rfl)
      (OrphanDeadlineStep.of_state (by
        rcases hst1_cases with state | state | state <;> rw [state] <;> exact nofun))
      (fun ret => by
        rw [hr1_eq']
        exact ret.of_inert_snd_fin rfl rfl rfl
          (fun _ => ⟨nofun, fun sent => by rw [hfin_none] at sent; cases sent⟩) rfl (fun _ => hft_r)
          rfl hinc1_ent (by rw [hinc1_ent, proj_snoc_close_user, sndState_snoc_closeRequested]; rfl)
          (TcpLayerPathRetry.Inert.of_unsent fun e member z m same => by
            rw [List.mem_singleton.mp member] at same
            cases same)
          (fun e member t n same => by
            rw [List.mem_singleton.mp member] at same
            cases same))
  refine ⟨hrel', ?_, ?_, cs', hR1, hrows', hnbdue.1, hnbdue.2, hrecs⟩
  · intro e he t0 ht0
    rw [List.mem_singleton] at he; subst he; cases ht0; rfl
  · have hid1_eq : slotRecordId nm.row r1 = slotRecordId nm.row r := by
      unfold slotRecordId; rw [hgen1]
    exact onTime_of_close_abort_step hc hreads hrows hclk' hq' hR1 hrows'
      (by change s.clock.val ≤ t; rw [ht_eq]; exact hle)
      (by change s'.clock.val ≤ t; rw [ht_eq])
      ⟨hslI, hne_cl, hlast, hm⟩ hcs_eq hcs'_nm hcs'_ne
      (fun n hn => by
        rw [hhost_eq, TcpLayerTopRecoverable.names_append] at hn
        rcases List.mem_append.mp hn with h0 | h0
        · exact h0
        · simp [names] at h0; rw [h0]; exact hm.in_names)
      rfl
      (fun j r' c hact => by
        rcases hactBack j r' c hact with ⟨rfl, rfl, rfl, _⟩ | ⟨hji, ha0⟩
        · exact Or.inl ⟨rfl, rfl,
            ⟨[.closeRequested t], hinc1_proto, fun e he rx h => by rcases List.mem_singleton.mp he with rfl; cases h⟩,
            hid1_eq⟩
        · exact Or.inr ⟨hji, hne_nmId j r' hji, ha0⟩)
      (Or.inl ⟨⟨[.closeRequested t], hinc1_proto,
          (fun e he rx h => by rcases List.mem_singleton.mp he with rfl; cases h),
          (fun e he => by rcases List.mem_singleton.mp he with rfl; rfl)⟩,
        ⟨nm.row, r1, hslotI', hst1_ne_cl, hid1_eq, hid1_eq ▸ hrmi_r1⟩⟩)
      (fun e he _ _ heq => by rcases List.mem_singleton.mp he with rfl; cases heq)

theorem call_close_sync
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (nm : fictionet_interface_streams.tcp.TcpName) (data : Slice U8)
    (hrel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    {cs : Nat → List (Inc Msg)}
    (hreads : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (hrows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (hnb : NotBeforeInv deviceMtu mem laws s cs l) (hdue : DueInv deviceMtu mem laws s cs l)
    (r : conn.Conn Bf Rn)
    (hrow : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows nm.row = ok (some r))
    (howner : TcpEffect.ownsName r nm.generation)
    (hfin_none : r.send.fin = conn.Fin.None)
    (hsync_st : r.state = conn.State.SynReceived ∨ r.state = conn.State.Established ∨
      r.state = conn.State.CloseWait) :
    TcpLayerTopRowsInvPlus.CallStepsRecords mem laws config key cookieKey deviceMtu s cs l h now (.Close nm, data)
      (TcpLayerTopRowsInvPlus.closeSteps mem s nm data) := by
  obtain ⟨now1, hsc, hnow1, -, -⟩ := TcpLayerStepClock.step_clock_spec mem s now
  obtain ⟨ans, t_rows, b, hcl_host, o, hrow', -, -, hmat⟩ :=
    TcpLayerTopCloseSpec.host_close_spec mem laws.rows { s with clock := now1 } now1 nm
  have hcall := api_close s now nm data hsc hcl_host
  rw [hrow] at hrow'
  obtain rfl : o = some r := Result.ok_injective hrow'.symm
  obtain ⟨res, r1, hc_cl, hset, hb, hok_ans, -⟩ := hmat r rfl howner
  obtain ⟨res', r1', hc_cl', -, -, -, -, -, hsr_cw_sp, hest_sp⟩ :=
    TcpLayerTopCloseSpec.close_spec mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst { r with now := if r.now.val < now1.val then now1 else r.now }
  rw [hc_cl] at hc_cl'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hc_cl')
  have hres_ok : res = .Ok () := by
    rcases hsync_st with hst | hst | hst
    · exact (hsr_cw_sp hfin_none (Or.inl hst)).1
    · exact (hest_sp hfin_none hst).1
    · exact (hsr_cw_sp hfin_none (Or.inr hst)).1
  have same := hok_ans hres_ok
  subst ans
  rw [hres_ok] at hc_cl
  obtain ⟨related, atTime, onTime, records⟩ :=
    close_sync_transition now nm data hrel hreads hrows hnb hdue r r1 now1 t_rows b hrow
      howner.1 hnow1 hc_cl hset hb (fun _ _ released => by rw [howner.2] at released; cases released)
      hfin_none hsync_st
  refine ⟨(.Taken, []), _, _, ?_, hcall, related, atTime, onTime, records⟩
  rw [TcpLayerTopRowsInvPlus.closeSteps_taken hrow howner]
  rcases hsync_st with is | is | is <;>
    simp only [TcpLayerTopRowsInvPlus.closedAtOnce, is, TcpLayerTopRowsInvPlus.onRecord, ← TcpLayerTopRowsInvPlus.slotRecordId_owned howner]

end main
end TcpLayerTopCloseCall
