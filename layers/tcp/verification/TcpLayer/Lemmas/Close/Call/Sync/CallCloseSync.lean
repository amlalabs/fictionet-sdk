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
import TcpLayer.Lemmas.Timers.Tick.Slot
import TcpLayer.Lemmas.User.SetTimestampsPreservesUnsettledSynOffer
import TcpLayer.Inv.TopInv.RowsInvKeep
import TcpLayer.Lemmas.Frame.Rows.Parts
import TcpLayer.Effect.Conn.Constants
import TcpLayer.Effect.Seq.Constants
import TcpLayer.Inv.TopInv.RowClauses.Frame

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
set_option linter.unusedSimpArgs false

namespace TcpLayerTopCloseCall

section main

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

theorem close_sync_transition
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (nm : fictionet_interface_streams.tcp.TcpName) (data : Slice U8)
    (hrel : TcpTopRel mem laws config key s l h)
    {cs : Nat → List (Inc Msg)}
    (hreads : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hrows : RowsInv mem laws config key s cs l)
    (hnb : NotBeforeInv mem laws s cs l) (hdue : DueInv mem laws s cs l)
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
    let form := tcpHostForm config.receive_bytes key
    let t := form.clock l now
    let ev : CallsEv Msg := .host (.conn (slotRecordId nm.row r) ⟨none, none, .entry (.user t .close)⟩)
    TcpTopRel mem laws config key after (l ++ [ev])
        (h ++ [.above (.call (.Close nm, data)), .up (.answer (.Taken, []))]) ∧
      form.At t [ev] ∧ OnTime form l [ev] t t ∧
      TcpLayerTopRowsInvPlus.RecordsStep mem laws config key s cs after (l ++ [ev]) := by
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
  set t : Nat := (tcpHostForm config.receive_bytes key).clock l now
  have ht_eq : t = now1.val := by
    show max (callTime now) ((tcpHostForm config.receive_bytes key).latest l) = now1.val
    rw [← hc.clock_eq, hnow1]; omega
  have hlt : (tcpHostForm config.receive_bytes key).latest l ≤ t := Nat.le_max_right _ _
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
      refine ⟨r.timers, r.keep_alive_at, r.user_timeout_at,
        by rw [show TcpLayerTopCloseSpec.finQueuedState r.state = r.state by rw [hst]; rfl]; exact hr1_eq,
        rfl, rfl, rfl, rfl, hnb.timers_wake_eq nm.row r hslI, fun hne0 => ?_⟩
      obtain ⟨hel, t_arm, ht_le, ht_lt⟩ := hnb.idle_positive_and_eligible nm.row r hslI hne0
      refine ⟨?_, t_arm, Nat.le_trans ht_le hX.1, ht_lt⟩
      rw [hr1_eq]; exact hel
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
        have hout_le : r.outstanding_since.val ≤ X.val :=
          Nat.le_trans clocks.outstanding_since hX.1
        have hlh_le : r.last_heard.val ≤ X.val :=
          Nat.le_trans clocks.last_heard hX.1
        have hnb_fw := arm_idle_finWait1_notBefore (c := r) (now1 := X) hi
          hwfI.user_timeout_ms_ok hout_le hlh_le b2_iss_le hne0
        refine ⟨?_, hnb_fw.2⟩
        rw [hr1_eq]; exact hnb_fw.1
    · obtain ⟨_, hr1_eq⟩ := hsr_cw_sp hfin_none (Or.inr hst)
      refine ⟨r.timers, r.keep_alive_at, r.user_timeout_at,
        by rw [show TcpLayerTopCloseSpec.finQueuedState r.state = r.state by rw [hst]; rfl]; exact hr1_eq,
        rfl, rfl, rfl, rfl, hnb.timers_wake_eq nm.row r hslI, fun hne0 => ?_⟩
      obtain ⟨hel, t_arm, ht_le, ht_lt⟩ := hnb.idle_positive_and_eligible nm.row r hslI hne0
      refine ⟨?_, t_arm, Nat.le_trans ht_le hX.1, ht_lt⟩
      rw [hr1_eq]; exact hel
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
  have hvalid1 : ValidTraceUntimed (tcpLocalConfigOf config.receive_bytes) key net 0 inc.agreed
      (proj (entries inc.log) ++ [.closeRequested t]) :=
    validTraceUntimed_snoc_closeRequested (tcpLocalConfigOf config.receive_bytes) key net 0
      inc.agreed inc.proto t htr_inc.2.2.2.2.1 htr_ev_le hm.not_ended hm.not_awaiting_rst
      hm.not_pending_abort
      (fun ⟨hla, _⟩ => by
        have h0 := hstate_r.2.2.1
        rcases hsync_st with hst | hst | hst <;> (rw [hst] at h0; rw [hla] at h0; cases h0))
      (fun ⟨htw, _⟩ => by
        have h0 := hstate_r.1
        rcases hsync_st with hst | hst | hst <;> (rw [hst] at h0; rw [htw] at h0; cases h0))
  obtain ⟨htr1, hno1⟩ :=
    endpoint_snoc_close_sync (tcpLocalConfigOf config.receive_bytes) key net 0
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
  have hinc1_ok : inc1.Ok (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig :=
    ⟨net, hnet, hev1, by rw [hinc1_ent]; exact htr1⟩
  have hre1 : IncReopens (tcpLocalConfigOf config.receive_bytes) key 0 (pre ++ [inc1]) :=
    incReopens_extendLast_closeAbort hreads hm.in_names hcs_eq hhost_le rfl
      (fun _ _ h => by dsimp [e1] at h; cases h)
      (fun _ h => by dsimp [e1] at h; cases h)
      (by rw [hinc1_proto, sndState_snoc_closeRequested]) hinc1_ok
  have hR1 : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
      (toHostLog (l ++ es)) cs' := by
    rw [hhost_eq]
    exact TcpLayerTopRecoverable.hostReads_snoc hreads hm.in_names hcs_eq x1 hhost_le rfl
      (tagOk_none inc.pair (.user t .close) rfl rfl rfl)
      rfl rfl (fun _ _ => trivial)
      (fun h => by rw [show inc1.toConn.proto = inc.proto ++ [.closeRequested t] from hinc1_proto,
        ended_snoc_closeRequested, hm.not_ended] at h; cases h)
      (stateOf_same_phase_tcbs pre inc e1 _
        (by rw [show (TcpLayerTopRecoverable.extendLast inc e1).proto = inc.proto ++ [.closeRequested t] from hinc1_proto,
          phase_snoc_closeRequested])
        (by rw [show (TcpLayerTopRecoverable.extendLast inc e1).proto = inc.proto ++ [.closeRequested t] from hinc1_proto,
          ended_snoc_closeRequested]; exact hm.not_ended)
        hm.not_ended
        (fun _ _ _ _ h => by dsimp [e1] at h; cases h)
        (fun _ _ h => by dsimp [e1] at h; cases h))
      hinc1_ok hre1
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
  have hkept' : Kept (tcpHostForm config.receive_bytes key) tcpReading (l ++ es)
      (h ++ [.above (.call (.Close nm, data)), .up (.answer (.Taken, []))]) := by
    obtain ⟨⟨_, _, _, _, hicmp, _⟩, hbe, hab_k, hu, hd⟩ := hrel.kept
    refine ⟨⟨⟨cs', hR1⟩, ⟨_, host'⟩, ⟨_, hprs'⟩, hnd_es,
      unmatchedIcmpOk_append hicmp (by simp [es]),
      TcpLayerTopRecoverable.hostChallengeThrottleOk_without_host_limit rfl⟩, ?_, ?_, ?_, ?_⟩
    · rw [List.flatMap_append, hbe, tookBelow_append]
      simp [tookBelow, es, tcpHostForm, HostCalls.form, CallsEv.below, HostEv.below, Tagged.below, x1, e1, TcpProtoSpec.Ev.below]
    · rw [List.flatMap_append, hab_k, tookAbove_append]
      simp [tookAbove, es, tcpHostForm, HostCalls.form, CallsEv.above, HostEv.above, Tagged.above, x1, e1, TcpProtoSpec.Ev.above, UserCall.toAsk, tcpReading, hnm_eq]
    · have hups : ups (h ++ [.above (.call (.Close nm, data)), .up (.answer (.Taken, []))]) =
          ups h ++ [.answer (.Taken, [])] := by simp only [ups, List.filterMap_append]; rfl
      have hmade : (tcpHostForm config.receive_bytes key).madeUp (l ++ es) =
          (tcpHostForm config.receive_bytes key).madeUp l ++ [.user nmId .taken] := by
        unfold Machines.Rfc.madeUp; rw [List.flatMap_append]
        simp [es, tcpHostForm, HostCalls.form, CallsEv.up, HostEv.up, Tagged.up, x1, e1, TcpProtoSpec.Ev.isOpen, TcpProtoSpec.Ev.up]
      rw [hups, hmade]; exact forall₂_append hu (.cons ⟨nmId, rfl⟩ .nil)
    · have hdowns : downs (h ++ [.above (.call (.Close nm, data)), .up (.answer (.Taken, []))]) = downs h := by
        simp only [downs, List.filterMap_append]; simp [Ev.asDown]
      have hmade : (tcpHostForm config.receive_bytes key).madeDown (l ++ es) =
          (tcpHostForm config.receive_bytes key).madeDown l := by
        unfold Machines.Rfc.madeDown; rw [List.flatMap_append]
        simp [es, tcpHostForm, HostCalls.form, CallsEv.down, HostEv.down, Tagged.down, x1]
      rw [hdowns, hmade]; exact hd
  have hlat' : (tcpHostForm config.receive_bytes key).latest (l ++ es) = t := by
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
  have hrmi_r1 : RowMatchesInc (bufLaw laws) (runsLaw laws) (l ++ es) (slotRecordId nm.row r1) r1 inc1 := by
    have hid1 : slotRecordId nm.row r1 = nmId := by
      show slotRecordId nm.row r1 = slotRecordId nm.row r; unfold slotRecordId; rw [hgen1]
    rw [hid1]
    have hph1 : rowPhase r1 = rowPhase r := by
      rw [hr1_eq']; rcases hsync_st with hst | hst | hst <;> simp [rowPhase, TcpLayerTopCloseSpec.finQueuedState, hst]
    have hst1_ne_ss : r1.state ≠ .SynSent := by rcases hst1_cases with h0 | h0 | h0 <;> simp [h0]
    have hr_ne_ss : r.state ≠ .SynSent := by rcases hsync_st with h0 | h0 | h0 <;> simp [h0]
    refine TcpLayerTopFrame.rowMatchesInc_frame_extendLast hm
      (TcpLayerTopFrame.rowBounds_of_rowsInv hrows hslI) [.state, .sendFin]
      (fun p hp => by
        rw [hr1_eq']
        cases p <;> first
          | exact absurd (by decide) hp
          | exact hX.1
          | exact htm_ack
          | exact htm_rto
          | rfl
          | exact ⟨rfl, rfl⟩
          | exact ⟨rfl, rfl, rfl⟩
          | exact ⟨rfl, rfl, rfl, rfl⟩
          | exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
      [.names, .awaits, .pfx, .newest, .pathRoom, .ackSince, .cubicCa] ?_ ?_
    · intro o ho
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
      rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp only [TcpLayerTopFrame.Obs.Kept, TcpLayerTopFrame.keptOf]
        intro n hn
        rw [hhost_eq, TcpLayerTopRecoverable.names_append]
        exact List.mem_append_left _ hn
      · simp only [TcpLayerTopFrame.Obs.Kept, TcpLayerTopFrame.keptOf]
        rw [hhost_eq]
        exact TcpLayerTopRecoverable.awaitsAt_snoc nmId nmId x1 (toHostLog l) rfl
      · exact ⟨_, hinc1_ent⟩
      · intro y h
        change newestOctet inc.agreed inc1.proto y = true at h
        rw [hinc1_proto, TcpLayerTopSackNewest.newestOctet_snoc_nonrx _ _ _ rfl] at h
        exact h
      · intro old e he t0 n0 hk
        change e ∈ inc1.proto at he
        rw [hinc1_proto, List.mem_append, List.mem_singleton] at he
        rcases he with he | rfl
        · exact old e he t0 n0 hk
        · rcases hk with h0 | h0 <;> cases h0
      · exact TcpLayerTopFrame.Obs.ackSince_kept (fun e he => by
          rw [show entries [e1] = [Entry.user t .close] from rfl, List.mem_singleton] at he
          subst he; rfl)
      · simp only [TcpLayerTopFrame.Obs.Kept, TcpLayerTopFrame.keptOf]
        change _ ≤ (cubicCaBounds inc.agreed (entries inc1.log)).2
        rw [hinc1_ent, cubicCaBounds_snoc_quiet _ _ (.user t .close) (fun _ _ eq => by cases eq)
          (fun _ _ eq => by cases eq) (fun _ eq => by cases eq)]
    frame_rest
    case orphan_release =>
      intro _ _ _ released
      have prior : r.orphaned = true := by rwa [hr1_eq'] at released
      rw [TcpLayerTopFrame.appendOwn_entries]
      exact (releaseRecorded inc hlast prior).append (by rw [hr1_eq'])
    case not_ended =>
      change TcpLayerTopFrame.Fld.holds _ _ _ _ r1 inc1 .not_ended
      dsimp (config := { zeta := false }) only [TcpLayerTopFrame.Fld.holds]
      exact by rw [hinc1_proto, ended_snoc_closeRequested]; exact hm.not_ended
    case not_awaiting_rst =>
      change TcpLayerTopFrame.Fld.holds _ _ _ _ r1 inc1 .not_awaiting_rst
      dsimp (config := { zeta := false }) only [TcpLayerTopFrame.Fld.holds]
      exact by rw [hinc1_proto, awaitingRstClose_snoc_closeRequested]; exact hm.not_awaiting_rst
    case not_pending_abort =>
      change TcpLayerTopFrame.Fld.holds _ _ _ _ r1 inc1 .not_pending_abort
      dsimp (config := { zeta := false }) only [TcpLayerTopFrame.Fld.holds]
      exact by rw [hinc1_proto]; exact pendingAbort_snoc_closeRequested inc.agreed inc.proto t
    case no_abort_call =>
      change TcpLayerTopFrame.Fld.holds _ _ _ _ r1 inc1 .no_abort_call
      dsimp (config := { zeta := false }) only [TcpLayerTopFrame.Fld.holds]
      exact by rw [hinc1_ent, List.any_append]; simp [hm.no_abort_call, Entry.abortCall]
    case no_owed_rst =>
      change TcpLayerTopFrame.Fld.holds _ _ _ _ r1 inc1 .no_owed_rst
      dsimp (config := { zeta := false }) only [TcpLayerTopFrame.Fld.holds]
      exact by rw [hinc1_proto, owedReplies_snoc_closeRequested]; exact hm.no_owed_rst
    case no_pending_obl =>
      change TcpLayerTopFrame.Fld.holds _ _ _ _ r1 inc1 .no_pending_obl
      dsimp (config := { zeta := false }) only [TcpLayerTopFrame.Fld.holds]
      exact by rw [hinc1_ent]; exact hno1
    case sent_le_now =>
      change TcpLayerTopFrame.Fld.holds _ _ _ _ r1 inc1 .sent_le_now
      exact fun t0 ht0 => by
        rw [hinc1_proto, bytesSent_snoc_closeRequested, bytesSent_snoc_closeRequested]
        rw [hr1_eq'] at ht0 ⊢
        rw [hm.sent_le_now t0 (Nat.le_trans hX.1 ht0), hm.sent_le_now X.val hX.1]
    case pair_eq =>
      change TcpLayerTopFrame.Fld.holds _ _ _ _ r1 inc1 .pair_eq
      exact fun _ => by rw [hr1_eq']; exact hm.pair_eq hft_r
    case phase_eq =>
      change TcpLayerTopFrame.Fld.holds _ _ _ _ r1 inc1 .phase_eq
      dsimp (config := { zeta := false }) only [TcpLayerTopFrame.Fld.holds]
      exact by rw [hinc1_proto, phase_snoc_closeRequested, hph1]; exact hm.phase_eq
    case listening_eq =>
      change TcpLayerTopFrame.Fld.holds _ _ _ _ r1 inc1 .listening_eq
      dsimp (config := { zeta := false }) only [TcpLayerTopFrame.Fld.holds]
      rw [hinc1_ent, listening_snoc_close, hm.listening_eq]
      rcases hsync_st with hst | hst | hst <;>
        simp [hr1_eq', TcpLayerTopCloseSpec.finQueuedState, hst]
    case listen_sync =>
      change TcpLayerTopFrame.Fld.holds _ _ _ _ r1 inc1 .listen_sync
      exact fun h0 => by rcases hst1_cases with h1 | h1 | h1 <;> (rw [h1] at h0; cases h0)
    case syn_sent_syns =>
      change TcpLayerTopFrame.Fld.holds _ _ _ _ r1 inc1 .syn_sent_syns
      exact fun h0 => absurd h0 hst1_ne_ss
    case syn_recv_passive =>
      change TcpLayerTopFrame.Fld.holds _ _ _ _ r1 inc1 .syn_recv_passive
      exact fun hsr1 => by
        have hsr0 : r.state = .SynReceived := by
          rw [hr1_eq'] at hsr1
          rcases hsync_st with hst | hst | hst <;> simp [TcpLayerTopCloseSpec.finQueuedState, hst] at hsr1 ⊢
        rw [hinc1_proto, passiveOpen_snoc_closeRequested, hr1_eq']
        exact hm.syn_recv_passive hsr0
    case syn_recv_reopened =>
      change TcpLayerTopFrame.Fld.holds _ _ _ _ r1 inc1 .syn_recv_reopened
      exact fun hsr1 hre => by
        have hsr0 : r.state = .SynReceived := by
          rw [hr1_eq'] at hsr1
          rcases hsync_st with hst | hst | hst <;> simp [TcpLayerTopCloseSpec.finQueuedState, hst] at hsr1 ⊢
        rw [hr1_eq']; exact hm.syn_recv_reopened hsr0 hre
    case syn_recv_reopen_log =>
      change TcpLayerTopFrame.Fld.holds _ _ _ _ r1 inc1 .syn_recv_reopen_log
      exact fun hsr1 => by
        have hsr0 : r.state = .SynReceived := by
          rw [hr1_eq'] at hsr1
          rcases hsync_st with hst | hst | hst <;> simp [TcpLayerTopCloseSpec.finQueuedState, hst] at hsr1 ⊢
        rw [hinc1_proto, reopenedLog_snoc_closeRequested, hr1_eq']
        exact hm.syn_recv_reopen_log hsr0
    case syn_recv_not_resumed =>
      change TcpLayerTopFrame.Fld.holds _ _ _ _ r1 inc1 .syn_recv_not_resumed
      exact fun hsr1 => by
        have hsr0 : r.state = .SynReceived := by
          rw [hr1_eq'] at hsr1
          rcases hsync_st with hst | hst | hst <;> simp [TcpLayerTopCloseSpec.finQueuedState, hst] at hsr1 ⊢
        exact hm.syn_recv_not_resumed hsr0
    case syn_recv_listen_carried =>
      change TcpLayerTopFrame.Fld.holds _ _ _ _ r1 inc1 .syn_recv_listen_carried
      exact fun hsr1 hop hftw => by
        have hsr0 : r.state = .SynReceived := by
          rw [hr1_eq'] at hsr1
          rcases hsync_st with hst | hst | hst <;> simp [TcpLayerTopCloseSpec.finQueuedState, hst] at hsr1 ⊢
        rw [hr1_eq'] at hop hftw ⊢
        have hinc1_log : inc1.log = inc.log ++ [.entry (.user t .close)] := by
          show inc.carried ++ (inc.own ++ [e1]) = (inc.carried ++ inc.own) ++ [.entry (.user t .close)]
          rw [List.append_assoc]
        have hsp_eq : startPrefix inc1.agreed inc1.log = startPrefix inc.agreed inc.log := by
          have hag1 : inc1.agreed = inc.agreed := rfl
          unfold startPrefix
          rw [hag1, hinc1_log]
          have hlen_eq : (inc.log ++ [Ev.entry (.user t .close)]).length = inc.log.length + 1 := by simp
          rw [hlen_eq, List.range_succ, List.filter_append]
          have hlast_false : (phase inc.agreed (proj (entries ((inc.log ++ [Ev.entry (.user t .close)]).take
              (inc.log.length + 1)))) == Phase.start) = false := by
            have htk : (inc.log ++ [Ev.entry (.user t .close)]).take (inc.log.length + 1) =
                inc.log ++ [Ev.entry (.user t .close)] := List.take_of_length_le (by simp)
            rw [htk, ← hinc1_log]
            change (phase inc.agreed inc1.proto == Phase.start) = false
            rw [hinc1_proto, phase_snoc_closeRequested, hm.phase_eq]
            unfold rowPhase; rw [hsr0]; rfl
          have hfil_last : ([inc.log.length + 1].filter fun n =>
              phase inc.agreed (proj (entries ((inc.log ++ [Ev.entry (.user t .close)]).take n))) == Phase.start) = [] := by
            simp [hlast_false]
          rw [hfil_last, List.append_nil]
          have hfil_eq : (List.range (inc.log.length + 1)).filter (fun n =>
                phase inc.agreed (proj (entries ((inc.log ++ [Ev.entry (.user t .close)]).take n))) == Phase.start) =
              (List.range (inc.log.length + 1)).filter (fun n =>
                phase inc.agreed (proj (entries (inc.log.take n))) == Phase.start) := by
            apply List.filter_congr; intro n hn
            have hnle : n ≤ inc.log.length := by have := List.mem_range.mp hn; omega
            rw [List.take_append_of_le_length hnle]
          rw [hfil_eq]
          have hget_le : (((List.range (inc.log.length + 1)).filter fun n =>
              phase inc.agreed (proj (entries (inc.log.take n))) == Phase.start).getLast?.getD 0) ≤ inc.log.length := by
            cases hgl : ((List.range (inc.log.length + 1)).filter fun n =>
                phase inc.agreed (proj (entries (inc.log.take n))) == Phase.start).getLast? with
            | none => simp
            | some n0 =>
              have := List.mem_range.mp (List.mem_filter.mp (List.mem_of_getLast? hgl)).1; simp; omega
          exact List.take_append_of_le_length hget_le
        have hlc_eq : listenCarried inc1.agreed inc1.log = listenCarried inc.agreed inc.log := by
          unfold listenCarried
          rw [hsp_eq, hinc1_log]
          have hle : (startPrefix inc.agreed inc.log).length ≤ inc.log.length := by
            unfold startPrefix; simp [List.length_take]
          dsimp only
          rw [List.drop_append_of_le_length hle, List.filter_append]
          simp [isListenerSetting, UserCall.isSetting]
        rw [hlc_eq]
        have hawl : awaitsAt nmId (toHostLog (l ++ es)) = awaitsAt nmId (toHostLog l) := by
          rw [hhost_eq]; exact TcpLayerTopRecoverable.awaitsAt_snoc nmId nmId x1 (toHostLog l) rfl
        rw [hawl]
        exact hm.syn_recv_listen_carried hsr0 hop hftw
    case agreed_scaling_sync =>
      change TcpLayerTopFrame.Fld.holds _ _ _ _ r1 inc1 .agreed_scaling_sync
      exact fun _ _ => by
        rw [hinc1_proto, peerSyns_snoc_closeRequested, hr1_eq']
        exact hm.agreed_scaling_sync hft_r hr_ne_ss
    case agreed_sack_sync =>
      change TcpLayerTopFrame.Fld.holds _ _ _ _ r1 inc1 .agreed_sack_sync
      exact fun _ _ _ => by
        rw [hinc1_proto, TcpLayerTopInv.peerSyn_snoc_nonRx_keep _ _ (fun _ h => by cases h),
          TcpLayerTopInv.ourSyns_snoc_nonSent_keep _ _ (fun _ h => by cases h), hr1_eq']
        exact hm.agreed_sack_sync hft_r hr_ne_ss
          (by rcases hsync_st with h | h | h <;> rw [h] <;> intro h' <;> cases h')
    case repair_sack_sync =>
      change TcpLayerTopFrame.Fld.holds _ _ _ _ r1 inc1 .repair_sack_sync
      exact fun _ => by rw [hr1_eq']; exact hm.repair_sack_sync hft_r
    case live_sync =>
      change TcpLayerTopFrame.Fld.holds _ _ _ _ r1 inc1 .live_sync
      exact fun _ => ⟨by rw [hinc1_ent, connectionLive_snoc_close]; exact (hm.live_sync hft_r).1,
        fun hss1 => by
          exfalso; rcases hsync_st with hst | hst | hst <;> simp [hr1_eq', TcpLayerTopCloseSpec.finQueuedState, hst] at hss1⟩
    case state_sync =>
      change TcpLayerTopFrame.Fld.holds _ _ _ _ r1 inc1 .state_sync
      exact fun _ => by
        rw [hinc1_proto, ourFinAcked_snoc_closeRequested]
        obtain ⟨htw, hcl0, hla, hofa⟩ := hm.state_sync hft_r
        have hnfa0 : ourFinAcked inc.agreed inc.proto = false := by
          rcases hsync_st with hst | hst | hst <;> (rw [hst] at hofa; exact hofa)
        have htw1 : timeWait inc.agreed (inc.proto ++ [.closeRequested t]) = false :=
          timeWait_snoc_closeRequested_of_not_ourFinAcked inc.agreed inc.proto t hnfa0
        have hcl1 : closing inc.agreed (inc.proto ++ [.closeRequested t]) = false :=
          closing_snoc_closeRequested_of_not_closing inc.agreed inc.proto t
            (by rcases hsync_st with hst | hst | hst <;> (rw [hst] at hcl0; exact hcl0))
            hnfa0
        have hla1 : lastAck inc.agreed (inc.proto ++ [.closeRequested t]) = false := by
          unfold lastAck
          rw [ourFinSeq_snoc_closeRequested, (hm.fin_sent_iff hft_r).2 (Or.inl hfin_none)]
          simp
        rcases hsync_st with hst | hst | hst <;>
          simp [hr1_eq', TcpLayerTopCloseSpec.finQueuedState, hst] at htw hcl0 hla hofa ⊢ <;>
          exact ⟨htw1, hcl1, hla1, hofa⟩
    case fin_called_iff =>
      change TcpLayerTopFrame.Fld.holds _ _ _ _ r1 inc1 .fin_called_iff
      exact fun _ => by
        rw [hinc1_ent, List.any_append, hr1_eq']; simp [Entry.closeCall]
    case fin_in_closing =>
      change TcpLayerTopFrame.Fld.holds _ _ _ _ r1 inc1 .fin_in_closing
      exact fun _ => by rw [hr1_eq']; simp
    case fin_sent_iff =>
      change TcpLayerTopFrame.Fld.holds _ _ _ _ r1 inc1 .fin_sent_iff
      exact fun _ => by
        rw [hinc1_proto, ourFinSeq_snoc_closeRequested]
        refine ⟨(fun at' h0 => by rw [hr1_eq'] at h0; cases h0),
          fun _ => (hm.fin_sent_iff hft_r).2 (Or.inl hfin_none)⟩
    case snd_sync =>
      change TcpLayerTopFrame.Fld.holds _ _ _ _ r1 inc1 .snd_sync
      exact fun _ hlt0 => by
        rw [hinc1_proto, sndState_snoc_closeRequested,
          TcpLayerTopInv.peerSyn_snoc_nonRx_keep _ _ (fun _ h => by cases h)]; rw [hr1_eq'] at hlt0 ⊢
        have h0 := hm.snd_sync hft_r hlt0
        have hntw : r.state ≠ .TimeWait := by rcases hsync_st with hst | hst | hst <;> simp [hst]
        exact ⟨h0.1, h0.2.1, h0.2.2.1, h0.2.2.2.1, h0.2.2.2.2.1,
          fun _ => h0.2.2.2.2.2.1 hntw, fun _ => h0.2.2.2.2.2.2 hntw⟩
    case unsent_syn_no_syns =>
      change TcpLayerTopFrame.Fld.holds _ _ _ _ r1 inc1 .unsent_syn_no_syns
      exact fun _ heq0 => by
        rw [hinc1_proto, ourSyns_snoc_closeRequested,
          TcpLayerTopInv.peerSyn_snoc_nonRx_keep _ _ (fun _ h => by cases h)]; rw [hr1_eq'] at heq0 ⊢
        exact hm.unsent_syn_no_syns hft_r heq0
    case rcv_sync =>
      change TcpLayerTopFrame.Fld.holds _ _ _ _ r1 inc1 .rcv_sync
      exact fun _ _ => by
        rw [hinc1_proto, receiveState_snoc_closeRequested, peerFinSeq_snoc_closeRequested,
          sentAcks_snoc_closeRequested, hr1_eq']
        exact hm.rcv_sync hft_r hr_ne_ss
    case rx_ack_window_sync =>
      change TcpLayerTopFrame.Fld.holds _ _ _ _ r1 inc1 .rx_ack_window_sync
      exact fun _ => by
        rw [hinc1_proto, rxs_snoc_closeRequested, hr1_eq']; exact hm.rx_ack_window_sync hft_r
    case rx_urgent_sync =>
      change TcpLayerTopFrame.Fld.holds _ _ _ _ r1 inc1 .rx_urgent_sync
      exact fun _ _ hnf => by
        rw [hinc1_proto, hinc1_ent, receivedStream_snoc_close, rcvUpOffset_snoc_closeRequested, hr1_eq']
        rw [hr1_eq'] at hnf
        exact hm.rx_urgent_sync hft_r hr_ne_ss hnf
    case agreed_sync =>
      change TcpLayerTopFrame.Fld.holds _ _ _ _ r1 inc1 .agreed_sync
      exact fun _ _ => by
        rw [hinc1_proto, established_snoc_closeRequested, crossingSyns_snoc_closeRequested,
          crossingOptionsSettled_snoc_closeRequested, hr1_eq']
        exact hm.agreed_sync hft_r hr_ne_ss
    case our_syns_ws =>
      change TcpLayerTopFrame.Fld.holds _ _ _ _ r1 inc1 .our_syns_ws
      dsimp (config := { zeta := false }) only [TcpLayerTopFrame.Fld.holds]
      rw [hinc1_proto, crossingSyns_snoc_closeRequested, ourSyns_snoc_closeRequested]
      exact hm.our_syns_ws
    case ts_sync =>
      change TcpLayerTopFrame.Fld.holds _ _ _ _ r1 inc1 .ts_sync
      exact fun _ hts0 => by
        rw [hinc1_proto, tsState_snoc_closeRequested]
        have hbs : ∀ t0, bytesSent (inc.proto ++ [.closeRequested t]) t0 = bytesSent inc.proto t0 :=
          fun t0 => bytesSent_snoc_closeRequested inc.proto t t0
        rw [hr1_eq'] at hts0 ⊢
        obtain ⟨t1, t2, t3, t4, t5, t6, t7⟩ := hm.ts_sync hft_r hts0
        refine ⟨fun _ => t1 hr_ne_ss, t2, Nat.le_trans t3 hX.1,
          fun t0 => by rw [hbs]; split_ifs with hz
                       · simpa [hz] using t4 t0
                       · rw [hbs]; simpa [hz] using t4 t0,
          by rw [hbs]; split_ifs with hz
             · simpa [hz] using t5
             · rw [hbs]; simpa [hz] using t5,
          fun t0 ht0 => by rw [hbs]; split_ifs with hz
                           · simpa [hz] using t6 t0 ht0
                           · rw [hbs]; simpa [hz] using t6 t0 ht0,
          fun tc htc => ?_⟩
        obtain ⟨h1, h2, h3, h4, h5, h6⟩ := t7 tc htc
        exact ⟨h1, h2, h3, fun hinv => by
          have h4' := h4 hinv; have := hX.1
          dsimp only [conn.Conn.recv_cold] at h4' ⊢; omega, h5, h6⟩
    case settings_sync =>
      change TcpLayerTopFrame.Fld.holds _ _ _ _ r1 inc1 .settings_sync
      dsimp (config := { zeta := false }) only [TcpLayerTopFrame.Fld.holds]
      rw [hinc1_ent, nagleOn_snoc_close, cubicOn_snoc_close, r2Now_snoc_close,
        userTimeoutNow_snoc_close, keepAliveNow_snoc_close, reportsOn_snoc_close,
        diffservNow_snoc_close, ttlNow_snoc_close, openedPassively_snoc_close, hr1_eq']
      exact hm.settings_sync
    case cong_sync =>
      change TcpLayerTopFrame.Fld.holds _ _ _ _ r1 inc1 .cong_sync
      exact fun _ hest => by
        rw [hinc1_proto, established_snoc_closeRequested] at hest
        have previous := hm.cong_sync hft_r hest
        unfold rowCongestionHistory rowPreviousLoss rowAvoidanceHistory at previous ⊢
        obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩ := previous
        have hrep : rowRepairHistory r1 inc1 :=
          rowRepairHistory_append [Entry.user t .close] h14 hinc1_ent rfl
            (le_of_eq (by rw [hr1_eq'])) (le_of_eq (by rw [hr1_eq'])) (Or.inl (by rw [hr1_eq']))
            (by rw [hr1_eq']) (by rw [hr1_eq'])
            (fun _ => by rcases hsync_st with hst | hst | hst <;> rw [hst] <;> intro h <;> cases h)
            (fun j x m hj => by cases j <;> simp at hj)
            (fun j t' cv pc hj => by cases j <;> simp at hj)
        refine ⟨by rw [hinc1_ent, congestionNow_snoc_close, hr1_eq']; exact h1,
          by rw [hr1_eq']; exact h2, by rw [hr1_eq']; exact h3,
          by rw [hinc1_ent, dupAcks_snoc_close, hr1_eq']; exact h4,
          by rw [hinc1_ent, dupAcks_snoc_close, hr1_eq']; exact h5,
          by rw [hinc1_ent, inRecovery_snoc_close, lossEpisode_snoc_close, hr1_eq']; exact h6,
          by rw [hinc1_ent, inRecovery_snoc_close, lossEpisode_snoc_close]; exact h7,
          fun ep hep => ?_,
          by rw [hinc1_ent, rtoRecoveryPoint_snoc_close, hr1_eq']; exact h9,
          by rw [hinc1_proto, rxs_snoc_closeRequested, hr1_eq']; exact h10,
          by rw [hinc1_proto, rxs_snoc_closeRequested, hr1_eq']; exact h11,
          by rw [hinc1_ent, lossEpisode_snoc_close, hr1_eq']; exact h12,
          fun i s0 n hi hget hss y hy1 hy2 hocc hstay => ?_, hrep⟩
        · rw [hinc1_ent, lossEpisode_snoc_close] at hep
          obtain ⟨e1, e2, e3, e4, e5, e6, e7⟩ := h8 ep hep
          rw [hr1_eq', hinc1_ent]
          exact ⟨e1, e2, e3, e4, e5, round_part_append (es := [Entry.user t .close])
            (fun e he s n => by rw [List.mem_singleton.mp he]; intro h; cases h)
            e6 e7 (Nat.le_refl _) rfl rfl (Nat.le_refl _)⟩
        · rw [hr1_eq'] at hy1 hy2
          rw [hinc1_ent] at hi hget hss hstay ⊢
          have hilt : i < (entries inc.log).length := by
            simp only [List.length_append, List.length_singleton] at hi
            by_contra hge
            have hieq : i = (entries inc.log).length := by omega
            subst hieq; simp at hget
          rw [List.getElem?_append_left hilt] at hget
          rw [List.take_append_of_le_length (Nat.le_of_lt hilt)] at hss
          have hbase := h13 i s0 n hilt hget hss y hy1 hy2 hocc (stay_of_prefix (by simp) hstay)
          have hlen_sub : (entries inc.log ++ [Entry.user t .close]).length - 1 = (entries inc.log).length := by simp
          have hlen_succ : (entries inc.log ++ [Entry.user t .close]).length = (entries inc.log).length + 1 := by simp
          have hsum_gen : ∀ (n : Nat) (f g : Nat → Nat) (p1 p2 : Nat → Bool),
              f n = 0 → (∀ k < n, f k = g k) → (∀ k < n, p1 k = p2 k) →
              (((List.range (n + 1)).filter p1).map f).sum = (((List.range n).filter p2).map g).sum := by
            intro n f g p1 p2 hlast hfg hp
            rw [List.range_succ, List.filter_append, List.map_append, List.sum_append]
            have htail : (([n].filter p1).map f).sum = 0 := by
              cases hp1 : p1 n <;> simp [hp1, hlast]
            rw [htail, Nat.add_zero]
            congr 1
            have hfil : (List.range n).filter p1 = (List.range n).filter p2 :=
              List.filter_congr fun k hk => hp k (List.mem_range.mp hk)
            rw [hfil]
            exact List.map_congr_left fun k hk => hfg k (List.mem_range.mp (List.mem_filter.mp hk).1)
          have hfm_gen : ∀ (n : Nat) (f g : Nat → Option Nat) (p1 p2 : Nat → Bool),
              f n = none → (∀ k < n, f k = g k) → (∀ k < n, p1 k = p2 k) →
              ((List.range (n + 1)).filter p1).filterMap f = ((List.range n).filter p2).filterMap g := by
            intro n f g p1 p2 hlast hfg hp
            rw [List.range_succ, List.filter_append, List.filterMap_append]
            have htail : ([n].filter p1).filterMap f = [] := by
              cases hp1 : p1 n <;> simp [hp1, hlast]
            rw [htail, List.append_nil]
            have hfil : (List.range n).filter p1 = (List.range n).filter p2 :=
              List.filter_congr fun k hk => hp k (List.mem_range.mp hk)
            rw [hfil]
            have hcongr : ∀ (xs : List Nat), (∀ k ∈ xs, f k = g k) → xs.filterMap f = xs.filterMap g := by
              intro xs; induction xs with
              | nil => intro _; rfl
              | cons a rest ih =>
                intro h; simp only [List.filterMap_cons, h a (List.mem_cons_self ..)]
                cases g a <;> simp [ih fun k hk => h k (List.mem_cons_of_mem _ hk)]
            exact hcongr _ fun k hk => hfg k (List.mem_range.mp (List.mem_filter.mp hk).1)
          have hmax_eq : maxSmssInRange (entries inc.log ++ [Entry.user t .close]) i
                ((entries inc.log ++ [Entry.user t .close]).length - 1) =
              maxSmssInRange (entries inc.log) i ((entries inc.log).length - 1) := by
            unfold maxSmssInRange
            rw [hlen_sub, hlen_succ]
            congr 1
            exact hfm_gen (entries inc.log).length _ _ _ _
              (by simp)
              (fun k hk => by rw [List.getElem?_append_left hk])
              (fun k hk => by simp only [decide_eq_decide]; omega)
          dsimp only
          rw [hmax_eq, hlen_sub, hlen_succ, hr1_eq']
          have hca_eq := hsum_gen (entries inc.log).length
            (fun k => match (entries inc.log ++ [Entry.user t .close])[k]?,
                congestionNow ((entries inc.log ++ [Entry.user t .close]).take k) with
              | some (Entry.congestion _ c), some pc =>
                if cubicOn ((entries inc.log ++ [Entry.user t .close]).take k) = false ∧
                   pc.ssthresh ≤ pc.cwnd ∧
                   caGrowth inc1.agreed ((entries inc.log ++ [Entry.user t .close]).take k) = true
                then c.cwnd - pc.cwnd else 0
              | _, _ => 0)
            (fun k => match (entries inc.log)[k]?, congestionNow ((entries inc.log).take k) with
              | some (Entry.congestion _ c), some pc =>
                if cubicOn ((entries inc.log).take k) = false ∧ pc.ssthresh ≤ pc.cwnd ∧
                   caGrowth inc.agreed ((entries inc.log).take k) = true
                then c.cwnd - pc.cwnd else 0
              | _, _ => 0)
            (fun k => decide (i < k ∧ k ≤ (entries inc.log).length))
            (fun k => decide (i < k ∧ k ≤ (entries inc.log).length - 1))
            (by simp)
            (fun k hk => by
              rw [List.getElem?_append_left hk, List.take_append_of_le_length (Nat.le_of_lt hk)]; rfl)
            (fun k hk => by simp only [decide_eq_decide]; omega)
          exact ⟨fun hy => hca_eq.trans (hbase.1 hy), fun hy => hca_eq.symm ▸ hbase.2 hy⟩
    case cubic_sync =>
      change TcpLayerTopFrame.Fld.holds _ _ _ _ r1 inc1 .cubic_sync
      dsimp (config := { zeta := false }) only [TcpLayerTopFrame.Fld.holds]
      unfold rowCubicSync
      intro _ _ active
      rw [hr1_eq'] at active ⊢
      rw [hinc1_proto, established_snoc_closeRequested, hinc1_ent,
        cubicCaBounds_snoc_quiet _ _ (.user t .close)
          (fun _ _ h => by cases h) (fun _ _ h => by cases h) (fun _ h => by cases h)]
      have notTimeWait : r.state ≠ .TimeWait := by
        rcases hsync_st with state | state | state <;> simp [state]
      exact hm.cubic_sync hft_r notTimeWait active
    case ecn_sync =>
      change TcpLayerTopFrame.Fld.holds _ _ _ _ r1 inc1 .ecn_sync
      exact fun _ => by
        obtain ⟨e1, e2, e3, e4, e5, e6, e7, e9, e10⟩ := hm.ecn_sync hft_r
        have hr_ne_tw : r.state ≠ .TimeWait := by rcases hsync_st with hst | hst | hst <;> simp [hst]
        -- CLOSE queues the FIN (`Fin::Queued`): no FIN is sent, the data end stays SND.MAX.
        have hde1 : TcpLayerTier1.eceDataEnd r1.send = TcpLayerTier1.eceDataEnd r.send := by
          rw [hr1_eq']
          unfold TcpLayerTier1.eceDataEnd
          rw [hfin_none]
        refine ⟨by rw [hinc1_proto, ectEver_snoc_closeRequested, hr1_eq']; exact e1,
          by rw [hinc1_proto, ecnMayMark_snoc_closeRequested, hr1_eq']; exact e2,
          by rw [hinc1_proto, ecnRequired_snoc_closeRequested, peerSyn_snoc_closeRequested, hr1_eq']; exact e3,
          by rw [hinc1_proto, eceOn_snoc_closeRequested, hr1_eq']; exact e4,
          by rw [hinc1_proto, cwrPending_snoc_closeRequested, hr1_eq']; exact e5,
          by rw [hinc1_proto, ectEver_snoc_closeRequested, cwrPending_snoc_closeRequested, hr1_eq']; exact e6,
          fun hlt0 => by
            rw [hinc1_ent, reducedThisWindow_snoc_close]; rw [hde1] at hlt0; rw [hr1_eq'] at hlt0
            exact e7 hlt0,
          fun _ i x m hi hact hece hmay hred c hc hcwnd hno_tim => ?_,
          by
            rw [hinc1_ent, hinc1_proto, lastReductionOffset_snoc_close, sentNew_snoc_close,
              ackedStreamOffset_snoc_closeRequested, hde1, hr1_eq']
            obtain ⟨e10a, e10b, e10c⟩ := e10
            -- CLOSE keeps the agreed ECN and moves the state to SYN-RECEIVED, FIN-WAIT-1 or
            -- CLOSE-WAIT, never SYN-SENT: the old guard covers the new one.
            refine ⟨e10a, e10b, fun g off hoff => ?_⟩
            have hg : r.agreed.ecn = .On ∨ r.state = .SynSent := g.imp_right (fun h => by
              exfalso
              rcases hsync_st with hst | hst | hst <;>
                simp [TcpLayerTopCloseSpec.finQueuedState, hst] at h)
            rw [lastReductionOffset_snoc_close] at hoff
            rw [sentNew_snoc_close]
            exact e10c hg off hoff⟩
        rw [hinc1_ent] at hi hmay hred hc hno_tim ⊢
        have hilt : i < (entries inc.log).length := by
          have hlt' := (List.getElem?_eq_some_iff.mp hi).1
          simp only [List.length_append, List.length_singleton] at hlt'
          by_contra hge
          have hieq : i = (entries inc.log).length := by omega
          subst hieq; simp at hi
        rw [List.getElem?_append_left hilt] at hi
        rw [List.take_append_of_le_length (Nat.le_of_lt hilt)] at hmay hred hc
        have hno_tim0 : ∀ j, i < j → j < (entries inc.log).length → ∀ e',
            (entries inc.log)[j]? = some e' → e'.ecnHoldExpiry? = none :=
          fun j hij hjlt e' hj => hno_tim j hij (by simp; omega) e' (by rwa [List.getElem?_append_left hjlt])
        have hbase := e9 hr_ne_tw i x m hi hact hece hmay hred c hc hcwnd hno_tim0
        have hrto_eq : rtoAtReaction tcpEndpointConfig.rto inc1.agreed
            (entries inc.log ++ [Entry.user t .close]) i =
            rtoAtReaction tcpEndpointConfig.rto inc.agreed (entries inc.log) i := by
          unfold rtoAtReaction
          have hre := reactionEnd_snoc_nonReaction (entries inc.log) (Entry.user t .close) rfl hilt
          have hle := TcpLayerTopHandshakeUserTrace.reactionEnd_le_length (entries inc.log) hilt
          rw [hre, List.take_append_of_le_length hle]; rfl
        rw [hrto_eq, hr1_eq', htm_rto]
        exact hbase
    case owed_sync =>
      change TcpLayerTopFrame.Fld.holds _ _ _ _ r1 inc1 .owed_sync
      exact fun _ r0 hr0 => by
        rw [hinc1_proto, owedReplies_snoc_closeRequested] at hr0
        rw [hr1_eq']; exact hm.owed_sync hft_r r0 hr0
    case receive_mss_ok =>
      change TcpLayerTopFrame.Fld.holds _ _ _ _ r1 inc1 .receive_mss_ok
      exact fun _ => by rw [hr1_eq']; exact hm.receive_mss_ok hft_r
    case syn_unacked_no_text =>
      change TcpLayerTopFrame.Fld.holds _ _ _ _ r1 inc1 .syn_unacked_no_text
      exact fun _ huna hfw => by
        rw [hr1_eq'] at huna hfw
        exfalso
        have h0 := (hrows.syn_una_iss_sync nm.row r hslI hft_r).2 huna
        rcases hsync_st with hst | hst | hst <;>
          simp [TcpLayerTopCloseSpec.finQueuedState, hst] at h0 hfw
    case syn_ack_peer_sync =>
      change TcpLayerTopFrame.Fld.holds _ _ _ _ r1 inc1 .syn_ack_peer_sync
      exact fun _ hst_or huna => by
        rw [hr1_eq'] at huna ⊢
        have hsr : r.state = .SynReceived := by
          have h0 := (hrows.syn_una_iss_sync nm.row r hslI hft_r).2 huna
          rcases hsync_st with hst | hst | hst <;> simp [hst] at h0 ⊢
        have hps_eq : peerSyn inc1.proto = peerSyn inc.proto := by
          rw [hinc1_proto]; unfold peerSyn; rw [rxs_snoc_closeRequested]
        rw [hps_eq]
        exact hm.syn_ack_peer_sync hft_r hsr huna
    case ecn_setup_syn_ack =>
      change TcpLayerTopFrame.Fld.holds _ _ _ _ r1 inc1 .ecn_setup_syn_ack
      exact fun _ hecn huna => by
        rw [hr1_eq'] at hecn huna
        rw [hinc1_proto, peerSyns_snoc_closeRequested]
        exact hm.ecn_setup_syn_ack hft_r hecn huna
    case urgent_sync =>
      change TcpLayerTopFrame.Fld.holds _ _ _ _ r1 inc1 .urgent_sync
      exact fun _ => by
        rw [hinc1_ent, urgentEndOffset_snoc_close, hinc1_proto, ackedStreamOffset_snoc_closeRequested, hr1_eq']
        exact hm.urgent_sync hft_r
    case alive_sync =>
      change TcpLayerTopFrame.Fld.holds _ _ _ _ r1 inc1 .alive_sync
      exact fun _ => by
        rw [hinc1_proto, keepAlivesUnanswered_snoc_closeRequested, rxs_snoc_closeRequested,
          lastKeepAliveTime_snoc_closeRequested, probesAnswered_snoc_closeRequested, hr1_eq']
        obtain ⟨count, clocks, answered, lkaL⟩ := hm.alive_sync hft_r
        have live : r.state ≠ .TimeWait := by rcases hsync_st with h | h | h <;> simp [h]
        exact ⟨count, clocks, fun _ => answered live, fun _ => lkaL live⟩
    case ack_allowance_sync =>
      change TcpLayerTopFrame.Fld.holds _ _ _ _ r1 inc1 .ack_allowance_sync
      exact fun _ _ => by
        rw [hinc1_proto, ackAllowance_snoc_closeRequested, owedReplies_snoc_closeRequested, hr1_eq']
        exact hm.ack_allowance_sync hft_r hr_ne_ss
    case ack_owed_read =>
      change TcpLayerTopFrame.Fld.holds _ _ _ _ r1 inc1 .ack_owed_read
      exact fun _ _ hao h0 hno => by
        rw [hinc1_proto, ackAllowance_snoc_closeRequested] at h0
        rw [hinc1_proto, owedReplies_snoc_closeRequested] at hno
        rw [hr1_eq'] at hao
        rw [hinc1_ent]
        exact readSinceAck_append (by simp [AckSend]) (hm.ack_owed_read hft_r hr_ne_ss hao h0 hno)
    case ack_timer_unacked =>
      change TcpLayerTopFrame.Fld.holds _ _ _ _ r1 inc1 .ack_timer_unacked
      exact fun _ _ hack => by
        have hack1 : r1.timers.ack = r.timers.ack := by rw [hr1_eq']; exact htm_ack
        have hrecv1 : r1.recv = r.recv := by rw [hr1_eq']
        rw [hrecv1]
        exact hm.ack_timer_unacked hft_r hr_ne_ss (by rwa [hack1] at hack)
    case syn_probe_unanswered =>
      change TcpLayerTopFrame.Fld.holds _ _ _ _ r1 inc1 .syn_probe_unanswered
      exact fun _ huna => by
        rw [hr1_eq'] at huna ⊢
        exact hm.syn_probe_unanswered hft_r huna
    case tw_una_max =>
      change TcpLayerTopFrame.Fld.holds _ _ _ _ r1 inc1 .tw_una_max
      exact fun htw => by
        exfalso
        rw [hr1_eq'] at htw
        rcases hsync_st with hst | hst | hst <;>
          simp [TcpLayerTopCloseSpec.finQueuedState, hst] at htw
    case tw_retransmit_clear =>
      change TcpLayerTopFrame.Fld.holds _ _ _ _ r1 inc1 .tw_retransmit_clear
      exact fun htw => by
        exfalso
        rw [hr1_eq'] at htw
        rcases hsync_st with hst | hst | hst <;>
          simp [TcpLayerTopCloseSpec.finQueuedState, hst] at htw
    case settings_reads =>
      change TcpLayerTopFrame.Fld.holds _ _ _ _ r1 inc1 .settings_reads
      dsimp (config := { zeta := false }) only [TcpLayerTopFrame.Fld.holds]
      rw [hinc1_ent]
      exact settingsReads_of_append (by simp [Entry.setting, UserCall.isSetting]) (by rw [hr1_eq']) hm.settings_reads
    case retrans_sync =>
      change TcpLayerTopFrame.Fld.holds _ _ _ _ r1 inc1 .retrans_sync
      exact fun _ hlt0 => by
        rw [hr1_eq'] at hlt0
        have hiss_lt : r.send.iss.val < r.send.max.val := Nat.lt_of_le_of_lt b2_iss_le hlt0
        have hsnd0 := hm.snd_sync hft_r hiss_lt
        have hout0 : outstanding (sndState inc.agreed inc.proto) (UInt32.ofNat r.send.una.val) = true :=
          outstanding_una_of_lt (by rw [hsnd0.1]; rfl) hsnd0.2.1 hsnd0.2.2.1 hlt0 (span_of_room b6_span)
        obtain ⟨r1s, r2s, r3s, r4s⟩ := hm.retrans_sync hft_r hlt0
        have huna1 : r1.send.una = r.send.una := by rw [hr1_eq']
        have hag1 : inc1.agreed = inc.agreed := rfl
        refine ⟨by rw [hag1, hinc1_ent, huna1, stalledSince_snoc_close _ _ _ _ hout0, hr1_eq']; exact r1s,
          by rw [hr1_eq']; exact r2s,
          by rw [hag1, hinc1_ent, huna1, TcpLayerTopInv.rtoProbeSince_congr
              (deferredRtoOrigin_snoc_close _ _ _) (probeTransmissions_snoc_close _ _ _ _ hout0),
              hr1_eq']; exact r3s,
          fun hrad hrep => ?_⟩
        rw [hinc1_ent, reportsOn_snoc_close] at hrep
        rw [hr1_eq'] at hrad ⊢
        obtain ⟨k, tk, hss, hreach, hgetk⟩ := r4s hrad hrep
        have hklt : k < (entries inc.log).length := (List.getElem?_eq_some_iff.mp hgetk).1
        exact ⟨k, tk, by
            rw [hinc1_ent]
            exact TcpLayerTopFrame.sameR1Stall_snoc_of_stall
              (sameStall_snoc_close inc.agreed (entries inc.log) t _ k) (fun _ _ e => nomatch e)
              (by rw [proj_snoc_close_user, earliestOutstanding_snoc_closeRequested])
              (deferredRtoOrigin_snoc_close _ _ _)
              (fun _ => stalledSince_snoc_close _ _ _ _ hout0) hss,
          by rw [hinc1_ent, List.take_append_of_le_length (Nat.le_of_lt hklt)]; exact hreach,
          by rw [hinc1_ent, List.getElem?_append_left hklt]; exact hgetk⟩
    case probe_at_sync =>
      change TcpLayerTopFrame.Fld.holds _ _ _ _ r1 inc1 .probe_at_sync
      dsimp (config := { zeta := false }) only [TcpLayerTopFrame.Fld.holds]
      rw [hinc1_proto, hr1_eq']
      exact TcpLayerTopFrame.probeAt_same hm.probe_at_sync hft_r
        (by rcases hsync_st with hst | hst | hst <;> simp [hst])
        rfl rfl (Nat.le_refl _)
        (by rcases hsync_st with hst | hst | hst <;> simp [TcpLayerTopCloseSpec.finQueuedState, hst])
        (fun e => by
          rcases hsync_st with hst | hst | hst <;>
            simp [TcpLayerTopCloseSpec.finQueuedState, hst] at e ⊢)
        (fun h => by
          rw [TcpLayerTopInv.probeLatched_snoc_of _ _ _ (fun _ h0 => by cases h0)
            (fun _ h0 => by cases h0) (fun _ _ h0 => by cases h0)]
          exact h)
    case rto_sync =>
      change TcpLayerTopFrame.Fld.holds _ _ _ _ r1 inc1 .rto_sync
      exact fun _ => by
        rw [hinc1_ent, rtoAfter_snoc_close, hr1_eq']; exact hm.rto_sync hft_r
    case retrans_timer_ge_lastSend =>
      change TcpLayerTopFrame.Fld.holds _ _ _ _ r1 inc1 .retrans_timer_ge_lastSend
      exact fun _ hrt_ne hlt0 t0 r0 hls => by
        rw [hinc1_ent, lastSend_snoc_close] at hls
        rw [hr1_eq', htm_rto] at hrt_ne ⊢
        rw [hr1_eq'] at hlt0 hls
        exact hm.retrans_timer_ge_lastSend hft_r hrt_ne hlt0 t0 r0 hls
    case last_send_rto =>
      change TcpLayerTopFrame.Fld.holds _ _ _ _ r1 inc1 .last_send_rto
      exact fun _ he y t0 r0 hout hls => by
        rw [hinc1_ent, lastSend_snoc_close] at hls
        rw [hinc1_ent, rtoAfter_snoc_close]
        rw [hinc1_proto, established_snoc_closeRequested] at he
        rw [hinc1_proto, sndState_snoc_closeRequested] at hout
        exact hm.last_send_rto hft_r he y t0 r0 hout hls
    case karn_sync =>
      change TcpLayerTopFrame.Fld.holds _ _ _ _ r1 inc1 .karn_sync
      exact fun _ => by
        obtain ⟨k1, k2⟩ := hm.karn_sync hft_r
        refine ⟨fun hact => ?_, fun hst0 hact i s0 n hi hget hss honce y hy1 hy2 hocc => ?_⟩
        · rw [hr1_eq'] at hact ⊢
          obtain ⟨ha, hb0, i, s0, n, hi, hget, hst_at, hss, honce, hocc⟩ := k1 hact
          refine ⟨ha, hb0, i, s0, n, by rw [hinc1_ent]; simp; omega,
            by rw [hinc1_ent, List.getElem?_append_left hi]; exact hget, hst_at,
            by rw [hinc1_ent, List.take_append_of_le_length (Nat.le_of_lt hi)]; exact hss,
            by rw [hinc1_ent]; exact (sentOnce_snoc_close_iff inc.agreed (entries inc.log) t i hi s0).mpr honce,
            hocc⟩
        · rw [hr1_eq'] at hst0 hact hy1 hy2
          rw [hinc1_ent] at hi hget hss honce ⊢
          have hilt : i < (entries inc.log).length := by
            simp only [List.length_append, List.length_singleton] at hi
            by_contra hge
            have hieq : i = (entries inc.log).length := by omega
            subst hieq; simp at hget
          rw [List.getElem?_append_left hilt] at hget
          rw [List.take_append_of_le_length (Nat.le_of_lt hilt)] at hss
          have honce0 := (sentOnce_snoc_close_iff inc.agreed (entries inc.log) t i hilt s0).mp honce
          rcases k2 hst0 hact i s0 n hilt hget hss honce0 y hy1 hy2 hocc with
            ⟨k, tk, rtt, hik, hklt, hgetk⟩ | ⟨k, evk, hik, hklt, hgetk, hmk⟩
          · exact Or.inl ⟨k, tk, rtt, hik, by simp; omega, by rw [List.getElem?_append_left hklt]; exact hgetk⟩
          · refine Or.inr ⟨k, evk, hik, by simp; omega, by rw [List.getElem?_append_left hklt]; exact hgetk, ?_⟩
            cases evk with
            | lossDetected _ _ | timerExpired _ => exact hmk
            | sent z m =>
              rw [List.take_append_of_le_length (Nat.le_of_lt hklt)]; exact hmk
            | _ => exact hmk
    case sent_before =>
      change TcpLayerTopFrame.Fld.holds _ _ _ _ r1 inc1 .sent_before
      exact fun _ => by rw [hinc1_proto, hr1_eq']; intro y hy1 hy2; rw [sentBefore_snoc_closeRequested]; exact hm.sent_before hft_r y hy1 hy2
    case written_eq =>
      change TcpLayerTopFrame.Fld.holds _ _ _ _ r1 inc1 .written_eq
      exact fun _ => by
        rw [hinc1_ent, show written (entries inc.log ++ [.user t .close]) = written (entries inc.log) from
          by unfold written; rw [sendStream_snoc_close], sentNew_snoc_close, hr1_eq']
        exact hm.written_eq hft_r
    case send_buf_bytes =>
      change TcpLayerTopFrame.Fld.holds _ _ _ _ r1 inc1 .send_buf_bytes
      exact fun _ => by
        have h0 := hm.send_buf_bytes hft_r
        dsimp only at h0 ⊢
        rw [hfin_none] at h0
        rw [hinc1_ent, sendStream_snoc_close]
        have hts : textStart r1 = textStart r := by unfold textStart; rw [hr1_eq']
        have hbuf : r1.send_buffer = r.send_buffer := by rw [hr1_eq']
        have huna : r1.send.una = r.send.una := by rw [hr1_eq']
        have hiss : r1.send.iss = r.send.iss := by rw [hr1_eq']
        have hfin1 : r1.send.fin = conn.Fin.Queued := by rw [hr1_eq']
        rw [hts, hbuf, huna, hiss, hfin1]; exact h0
    case recv_buf_bytes =>
      change TcpLayerTopFrame.Fld.holds _ _ _ _ r1 inc1 .recv_buf_bytes
      exact fun _ _ => by
        have h0 := hm.recv_buf_bytes hft_r hr_ne_ss
        dsimp only at h0 ⊢
        have hag1 : inc1.agreed = inc.agreed := rfl
        unfold peerOctets at h0 ⊢
        rw [hag1, hinc1_proto, hinc1_ent, receivedStream_snoc_close, rcvdData_snoc_closeRequested,
          recvOctets_snoc_closeRequested, acceptedBytes_snoc_closeRequested, hr1_eq']
        exact h0
    case recv_early_bytes =>
      change TcpLayerTopFrame.Fld.holds _ _ _ _ r1 inc1 .recv_early_bytes
      exact fun _ _ => by
        rw [hinc1_proto, recvOctets_snoc_closeRequested, acceptedBytes_snoc_closeRequested, hr1_eq']
        exact hm.recv_early_bytes hft_r hr_ne_ss
    case early_above_next =>
      change TcpLayerTopFrame.Fld.holds _ _ _ _ r1 inc1 .early_above_next
      exact fun _ => by
        rw [hr1_eq']; exact hm.early_above_next hft_r
    case kept_fin_backed =>
      change TcpLayerTopFrame.Fld.holds _ _ _ _ r1 inc1 .kept_fin_backed
      exact fun _ => by
        rw [hr1_eq']; exact hm.kept_fin_backed hft_r
    case rx_urgent_floor =>
      change TcpLayerTopFrame.Fld.holds _ _ _ _ r1 inc1 .rx_urgent_floor
      exact fun _ _ hnf => by
        rw [hinc1_proto, hinc1_ent, receivedStream_snoc_close, rcvUpOffset_snoc_closeRequested, hr1_eq']
        rw [hr1_eq'] at hnf
        exact hm.rx_urgent_floor hft_r hr_ne_ss hnf
    case crossing_offers =>
      change TcpLayerTopFrame.Fld.holds _ _ _ _ r1 inc1 .crossing_offers
      exact fun _ he hcr hst => by
        rw [hinc1_proto, established_snoc_closeRequested] at he
        rw [hinc1_proto, crossingSyns_snoc_closeRequested] at hcr
        rw [hinc1_proto, crossingOptionsSettled_snoc_closeRequested] at hst
        rw [hinc1_proto, ourSyns_snoc_closeRequested, peerSyns_snoc_closeRequested, hr1_eq']
        exact hm.crossing_offers hft_r he hcr hst
    case syn_recv_crossing_offer =>
      change TcpLayerTopFrame.Fld.holds _ _ _ _ r1 inc1 .syn_recv_crossing_offer
      exact fun hsr1 hcr1 => by
        have hsr0 : r.state = .SynReceived := by
          rw [hr1_eq'] at hsr1
          rcases hsync_st with hst | hst | hst <;> simp [TcpLayerTopCloseSpec.finQueuedState, hst] at hsr1 ⊢
        rw [hr1_eq'] at hcr1
        intro hpo
        rw [hinc1_proto, ourSyns_snoc_closeRequested] at hpo
        rw [hinc1_proto, ourSyns_snoc_closeRequested, hr1_eq']
        exact hm.syn_recv_crossing_offer hsr0 hcr1 hpo
    case syn_unacked_fin_sent =>
      change TcpLayerTopFrame.Fld.holds _ _ _ _ r1 inc1 .syn_unacked_fin_sent
      exact fun _ huna hfw => by
        rw [hr1_eq'] at huna hfw
        exfalso
        have h0 := (hrows.syn_una_iss_sync nm.row r hslI hft_r).2 huna
        rcases hsync_st with hst | hst | hst <;>
          simp [TcpLayerTopCloseSpec.finQueuedState, hst] at h0 hfw
    case early_fin_below_edge =>
      change TcpLayerTopFrame.Fld.holds _ _ _ _ r1 inc1 .early_fin_below_edge
      exact fun _ hrf => by
        rw [hr1_eq'] at hrf ⊢
        rcases hm.early_fin_below_edge hft_r hrf with h | ⟨_, h⟩
        · exact Or.inl h
        · refine Or.inr ⟨?_, h⟩
          rcases hsync_st with hst | hst | hst <;> simp [TcpLayerTopCloseSpec.finQueuedState, hst]
    case syn_unacked_syn_acks =>
      change TcpLayerTopFrame.Fld.holds _ _ _ _ r1 inc1 .syn_unacked_syn_acks
      exact fun _ huna _ hnc => by
        rw [hr1_eq'] at huna
        rw [hinc1_proto, crossingSyns_snoc_closeRequested] at hnc
        rw [hinc1_proto, ourSyns_snoc_closeRequested, hr1_eq']
        exact hm.syn_unacked_syn_acks hft_r huna hr_ne_ss hnc
    case syn_ack_ts_stamps =>
      change TcpLayerTopFrame.Fld.holds _ _ _ _ r1 inc1 .syn_ack_ts_stamps
      exact fun _ s0 hf => by
        rw [hinc1_proto, ourSyns_snoc_closeRequested] at hf
        obtain ⟨h1, h2⟩ := hm.syn_ack_ts_stamps hft_r s0 hf
        rw [hr1_eq']
        refine ⟨?_, h2⟩
        rcases hsync_st with hst | hst | hst <;> simp [TcpLayerTopCloseSpec.finQueuedState, hst]
    case syn_sent_edge =>
      change TcpLayerTopFrame.Fld.holds _ _ _ _ r1 inc1 .syn_sent_edge
      exact fun h0 => absurd h0 hst1_ne_ss
    case syn_ack_ts_offer =>
      change TcpLayerTopFrame.Fld.holds _ _ _ _ r1 inc1 .syn_ack_ts_offer
      exact syn_ack_ts_offer_of_append' hm (fun _ => hft_r) (fun _ => hr_ne_ss) (by rw [hr1_eq'])
        (by rw [hr1_eq']) (by rw [hr1_eq']) (by rw [hinc1_proto, ourSyns_snoc_closeRequested])
        (by rw [hinc1_proto]; exact peerInitialSyn_snoc_of (fun y hy => by cases hy)) ⟨_, hinc1_ent⟩
    case unacked_rx_le =>
      change TcpLayerTopFrame.Fld.holds _ _ _ _ r1 inc1 .unacked_rx_le
      exact unackedRxLe_quiet hm.unacked_rx_le (fun _ => hft_r) (fun h => absurd h hst1_ne_ss)
        (fun _ => ⟨rfl, Nat.le_of_eq (by rw [hr1_eq']), Nat.le_of_eq (by rw [hr1_eq'])⟩) _ hinc1_proto
        (fun r hr => by simp at hr)
    case stream_closed =>
      change TcpLayerTopFrame.Fld.holds _ _ _ _ r1 inc1 .stream_closed
      exact hm.stream_closed.append_eq rfl hinc1_ent
          (by intro e he; rw [List.mem_singleton] at he; subst he; trivial)
    case early_last_newest =>
      change TcpLayerTopFrame.Fld.holds _ _ _ _ r1 inc1 .early_last_newest
      exact TcpLayerTopSackNewest.EarlyLastNewest.of_same hm.early_last_newest (fun _ => hft_r)
        (by rw [hr1_eq']) (by rw [hr1_eq']) (by rw [hr1_eq']) (fun y h => by
          rw [hinc1_proto, TcpLayerTopSackNewest.newestOctet_snoc_nonrx _ _ _ rfl] at h
          exact h)
    case ka_owed_rxs_due =>
      change TcpLayerTopFrame.Fld.holds _ _ _ _ r1 inc1 .ka_owed_rxs_due
      exact fun _ ho hmu hpu r hr => by
        rw [hr1_eq'] at ho hmu hpu ⊢
        have hr' : r ∈ (rxs inc.proto).filter (fun r => r.d.action == .process) := by
          have hrxs : rxs inc1.proto = rxs inc.proto := by
            rw [hinc1_proto]; unfold rxs; rw [List.filterMap_append]; simp [Event.rx?]
          rwa [hrxs] at hr
        exact le_trans (hm.ka_owed_rxs_due hft_r ho hmu hpu r hr') hX.1
    case invalid_ack_sync =>
      change TcpLayerTopFrame.Fld.holds _ _ _ _ r1 inc1 .invalid_ack_sync
      exact TcpLayerTopInv.invalidAckSync_of_nonReceived hm.invalid_ack_sync (fun _ => hft_r)
        (by rw [hr1_eq']) rfl hinc1_proto (fun _ h => by cases h)
  have hwf_r1 : SlotWf laws config cs' (l ++ es) nm.row r1 :=
    slotWf_close_queued hwfI hft_r hr1_eq' hfin_none hst1_ne_cl hst1_cases hX.1 hgen1
      (by rw [show slotRecordId nm.row r1 = nmId from by show slotRecordId nm.row r1 = slotRecordId nm.row r; unfold slotRecordId; rw [hgen1], hcs'_nm]; simp)
      hrmi_r1
  have hall_syns' : ∀ n ∈ names (toHostLog (l ++ es)), ∀ c ∈ cs' n,
      TcpProtoSpec.crossingSyns c.proto = false →
      (∀ s1 ∈ TcpProtoSpec.ourSyns c.proto, ∀ s2 ∈ TcpProtoSpec.ourSyns c.proto,
        s1.wsValues.isEmpty = s2.wsValues.isEmpty) ∧
      (∀ s1 ∈ TcpProtoSpec.peerSyns c.proto, ∀ s2 ∈ TcpProtoSpec.peerSyns c.proto,
        s1.wsValues.isEmpty = s2.wsValues.isEmpty) := by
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
        rw [hinc1_proto, ourSyns_snoc_closeRequested, peerSyns_snoc_closeRequested]
        exact hrows.all_syns_ws nmId hm.in_names inc hinc_mem hnc
    · rw [hcs'_ne n hnn] at hc'; exact hrows.all_syns_ws n hn0 c hc' hnc
  have hactBack : ∀ j r' c, ActiveRowInc mem laws s' cs' (l ++ es) j r' c →
      (j = nm.row ∧ r' = r1 ∧ c = inc1 ∧ ActiveRowInc mem laws s cs l nm.row r inc) ∨
      (j ≠ nm.row ∧ ActiveRowInc mem laws s cs l j r' c) := by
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
  have hclk' : ClockInv mem laws config.receive_bytes key s' (l ++ es) := by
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
          intro _ _ held far
          rw [hr1_eq'] at held
          rw [hr1_eq', htm_rto] at far
          have live : r.state ≠ .TimeWait := by
            rcases hsync_st with state | state | state <;> rw [state] <;> exact nofun
          exact Nat.le_trans (hc.row_ecn_hold_clock nm.row r hslI hft_r0 live held far) hle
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
    deferred_tw_live := fun j r' hsl hst' hcd' => by
      rcases hslotBack j r' hsl with ⟨rfl, rfl⟩ | ⟨_, hsl0⟩
      · exact TcpLayerTopInv.DeferredTwLive.of_ne (by
          rcases hst1_cases with h0 | h0 | h0 <;> (rw [h0]; intro h1; cases h1))
      · deferred_tw (hq.deferred_tw_live j r' hsl0 hst' hcd')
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
  have hrows' : RowsInv mem laws config key s' cs' (l ++ es) := (hrows.keep (fun j g hnm' => by
      have hnm0 : tcpNameId { row := j, generation := g } ∈ names (toHostLog l) := by
        rw [hhost_eq, TcpLayerTopRecoverable.names_append] at hnm'
        rcases List.mem_append.mp hnm' with h0 | h0
        · exact h0
        · simp [names] at h0; rw [h0]; exact hm.in_names
      exact hnm0)
                                                                {
    count_ok := by obtain ⟨n, hn, hle0⟩ := hrows.count_ok; exact ⟨n, by rw [show s'.rows = t_rows from rfl, hset.1]; exact hn, hle0⟩
    rows := fun j r' hsl => by
      rcases hslotBack j r' hsl with ⟨rfl, rfl⟩ | ⟨_, hsl0⟩
      · exact
          (hrows.rows nm.row r hslI).frame [.coldMask, .coldTx, .coldRx, .state, .sendFin,
              .closeReport, .reset]
              (by row_same <;> rw [hr1_eq'])
              (by
                row_rest
                case coldMaskSound =>
                  have htx : coldTx r' = coldTx r := by
                    rcases hsync_st with hst | hst | hst <;> simp [coldTx, hr1_eq', TcpLayerTopCloseSpec.finQueuedState, hst]
                  have hrx : coldRx r' = coldRx r := by unfold coldRx; rw [hr1_eq']
                  have h0 := hrows.cold_mask_sound nm.row r hslI
                  exact ⟨(fun h => by
                      rw [hr1_eq']; dsimp only
                      rw [TcpLayerTopCloseSpec.closeIwMask_bits r _ (Or.inl rfl)]
                      exact h0.1 (by rwa [htx] at h)),
                    (fun h => by
                      rw [hr1_eq']; dsimp only
                      rw [TcpLayerTopCloseSpec.closeIwMask_bits r _ (Or.inr (Or.inl rfl))]
                      exact h0.2 (by rwa [hrx] at h))⟩
                case liveNoReset =>
                  exact fun hst => by
                    rw [hr1_eq']; exact hlive_nr
                case liveNoCloseReport =>
                  exact fun hst => by
                    rw [hrep_eq]; exact hrows.live_no_close_report nm.row r hslI hne_cl
                case estFinNone =>
                  exact fun established => by
                    rcases hst1_cases with state | state | state <;> rw [state] at established <;> cases established
                case estRecvFin =>
                  exact fun established => by
                    rcases hst1_cases with state | state | state <;> rw [state] at established <;> cases established
                case synUnaIssSync =>
                  exact fun hft => by
                    refine ⟨fun h0 => by
                        rw [hr1_eq'] at h0 ⊢
                        have hsr0 : r.state = .SynReceived := by
                          rcases h0 with h0 | h0 <;> rcases hsync_st with hst | hst | hst <;>
                            simp [TcpLayerTopCloseSpec.finQueuedState, hst] at h0 ⊢
                        exact (hrows.syn_una_iss_sync nm.row r hslI hft_r).1 (Or.inr hsr0),
                      fun huna => by
                        rw [hr1_eq'] at huna ⊢
                        have h0 := (hrows.syn_una_iss_sync nm.row r hslI hft_r).2 huna
                        rcases hsync_st with hst | hst | hst <;> simp [TcpLayerTopCloseSpec.finQueuedState, hst] at h0 ⊢⟩
                case tsOffsetSync =>
                  exact (hrows.ts_offset_sync nm.row r hslI).of_stamps (fun _ => hft_r)
                    (by rw [hr1_eq']; rcases hsync_st with hst | hst | hst <;>
                      simp [TcpLayerTopCloseSpec.finQueuedState, hst])
                    (by rw [hr1_eq']) (by rw [hr1_eq']) (by rw [hr1_eq'])
                case receiveShiftSync =>
                  exact fun hft => by
                    have h0 := hrows.receive_shift_sync nm.row r hslI hft_r
                    rw [hr1_eq']
                    rcases hsync_st with hst | hst | hst <;>
                      (rw [hst] at h0; cases hsc : r.agreed.scaling <;>
                        simpa [TcpLayerTopCloseSpec.finQueuedState, hst, hsc] using h0)
                case preSyncClean =>
                  exact ⟨(fun h0 => absurd h0 hst1_ne_cl),
                    (fun h0 => by rcases hst1_cases with h1 | h1 | h1 <;> (rw [h1] at h0; cases h0)),
                    (fun h0 => by rcases hst1_cases with h1 | h1 | h1 <;> (rw [h1] at h0; cases h0))⟩
                case sendMaxLeBuf =>
                  exact fun hft => by
                    have h0 := hrows.send_max_le_buf nm.row r hslI hft_r
                    rw [hfin_none] at h0
                    have h1 : r'.send.max = r.send.max ∧ textStart r' = textStart r ∧
                        r'.send_buffer = r.send_buffer ∧ r'.send.fin = conn.Fin.Queued := by
                      rw [hr1_eq']; exact ⟨rfl, by unfold textStart; rfl, rfl, rfl⟩
                    rw [h1.1, h1.2.1, h1.2.2.1, h1.2.2.2]; exact h0)
      · exact hrows.rows j r' hsl0
    reopen_no_syn_data := hreop'
    all_syns_ws := hall_syns'
    listen_start_clean := hls'
    slot_wf := fun j r' hsl => by
      rcases hslotBack j r' hsl with ⟨rfl, rfl⟩ | ⟨hji, hsl0⟩
      · exact hwf_r1
      · exact slotWf_other_slot hji (fun _ _ => hne_nmId j r' hji) hcs'_ne hhost_eq
          (hne_nmId j r' hji) (hrows.slot_wf j r' hsl0)
    closed_inc_ended := fun n hn c hc' hnot => by
      have hn0 : n ∈ names (toHostLog l) := by
        rw [hhost_eq, TcpLayerTopRecoverable.names_append] at hn
        rcases List.mem_append.mp hn with h0 | h0
        · exact h0
        · simp [names] at h0; rw [h0]; exact hm.in_names
      have hnot_self : ¬ (n = nmId ∧ c = inc1) := by
        rintro ⟨rfl, rfl⟩
        have hid1 : slotRecordId nm.row r1 = nmId := by
          show slotRecordId nm.row r1 = slotRecordId nm.row r; unfold slotRecordId; rw [hgen1]
        exact hnot ⟨nm.row, r1, hslotI', hst1_ne_cl, hid1, by rw [← hid1]; exact hrmi_r1⟩
      have hc0 : c ∈ cs n := by
        by_cases hnn : n = nmId
        · subst hnn; rw [hcs'_nm, List.mem_append, List.mem_singleton] at hc'
          rcases hc' with hpre | rfl
          · rw [hcs_eq]; exact List.mem_append_left _ hpre
          · exact absurd ⟨rfl, rfl⟩ hnot_self
        · rwa [hcs'_ne n hnn] at hc'
      have hnot0 : ¬ ActiveRowOwns mem laws s l n c := by
        rintro ⟨j, rj, hslj, hstj, hidj, hrmij⟩
        by_cases hji : j = nm.row
        · subst hji; obtain ⟨_, _, _, h1⟩ := hslj; obtain ⟨_, _, _, h2⟩ := hslI
          rw [h1] at h2; obtain rfl := Option.some.inj (Result.ok_injective h2)
          subst hidj; rw [hcs'_nm, List.mem_append, List.mem_singleton] at hc'
          rcases hc' with hpre | rfl
          · have he := ended_pre_of_linked none pre inc (by rw [← hcs_eq]; exact (hreads.1 nmId hm.in_names).2.1) c hpre
            rw [hrmij.not_ended] at he; cases he
          · exact hnot_self ⟨rfl, rfl⟩
        · exact hnot ⟨j, rj, hslotFwd_ne j rj hji hslj, hstj, hidj,
            rmi_other_slot (by rw [← hidj]; exact hne_nmId j rj hji) hhost_eq hrmij⟩
      obtain ⟨hend0, hpack, _⟩ := hrows.closed_inc_ended n hn0 c hc0 hnot0
      exact ⟨hend0, hpack, fun hrec' =>
        closed_inc_ack_of_recoverable hR1 (hreop' n hn) (hls' n hn)
          (hall_syns' n hn c hc') (by rw [hlat', ht_eq]; exact hhost_le') hrec' hn hc' hend0⟩
    unique_tcb := fun j1 j2 r1' r2' hj12 hs1 hs2 hf1 hf2 => by
      rcases hslotBack j1 r1' hs1 with ⟨rfl, rfl⟩ | ⟨_, hs10⟩
      · rcases hslotBack j2 r2' hs2 with ⟨rfl, rfl⟩ | ⟨_, hs20⟩
        · exact absurd rfl hj12
        · rw [hr1_eq']; exact hrows.unique_tcb nm.row j2 r r2' hj12 hslI hs20 hft_r hf2
      · rcases hslotBack j2 r2' hs2 with ⟨rfl, rfl⟩ | ⟨_, hs20⟩
        · rw [hr1_eq']; exact hrows.unique_tcb j1 nm.row r1' r hj12 hs10 hslI hf1 hft_r
        · exact hrows.unique_tcb j1 j2 r1' r2' hj12 hs10 hs20 hf1 hf2
    reopen_saved_sync := fun j r' c hact hftw => by
      rcases hactBack j r' c hact with ⟨rfl, rfl, rfl, ha0⟩ | ⟨hji, ha0⟩
      · rw [hr1_eq'] at hftw
        obtain ⟨hst_sr, hact_sv, sv, pre0, prev, hsaved, hcs_prev, body, bodySeat⟩ :=
          hrows.reopen_saved_sync nm.row r inc ha0 hftw
        have hpre_eq : pre = pre0 ++ [prev] := by
          have h1 : pre ++ [inc] = (pre0 ++ [prev]) ++ [inc] := by
            rw [← hcs_eq, hcs_prev]; simp [List.append_assoc]
          exact List.append_inj_left' h1 rfl
        have hrid1 : slotRecordId nm.row r' = nmId := by
          show slotRecordId nm.row r' = slotRecordId nm.row r; unfold slotRecordId; rw [hgen1]
        rw [hrid1, hcs'_nm, hpre_eq, hr1_eq']
        refine ⟨by simp [TcpLayerTopCloseSpec.finQueuedState, hst_sr],
          hact_sv, sv, pre0, prev, hsaved, by simp [List.append_assoc], ?_, by reopen_seat bodySeat⟩
        exact reopenBody_snoc_close
          (TcpLayerTopTimersTickSlot.reopenBody_now_mono body hX.1) rfl hinc1_ent
      · have hnid := hne_nmId j r' hji
        obtain ⟨h1, h2, sv, pre0, prev, hsv, hcs_prev, hrest, hrestSeat⟩ := hrows.reopen_saved_sync j r' c ha0 hftw
        exact ⟨h1, h2, sv, pre0, prev, hsv, by rw [hcs'_ne _ hnid]; exact hcs_prev, hrest, hrestSeat⟩ })
  have hnbdue : NotBeforeInv mem laws s' cs' (l ++ es) ∧ DueInv mem laws s' cs' (l ++ es) := by
    constructor
    · exact {
        rto_floor := fun j r' c hact hne0 => by
          rcases hactBack j r' c hact with ⟨rfl, rfl, rfl, ha0⟩ | ⟨_, ha0⟩
          · rw [hr1_eq', htm_rto] at hne0 ⊢
            obtain ⟨ta, hta, hle0⟩ := hnb.rto_floor nm.row r inc ha0 hne0
            exact ⟨ta, Nat.le_trans hta hX.1, hle0⟩
          · exact hnb.rto_floor j r' c ha0 hne0
        persist_floor := fun j r' c hact hne0 => by
          rcases hactBack j r' c hact with ⟨rfl, rfl, rfl, ha0⟩ | ⟨_, ha0⟩
          · rw [hr1_eq', htm_per] at hne0 ⊢
            obtain ⟨ta, hta, hle0⟩ := hnb.persist_floor nm.row r inc ha0 hne0
            exact ⟨ta, Nat.le_trans hta hX.1, hle0⟩
          · exact hnb.persist_floor j r' c ha0 hne0
        persist_at_una := fun j r' c hact => by
          rcases hactBack j r' c hact with ⟨rfl, rfl, rfl, ha0⟩ | ⟨_, ha0⟩
          · have wake := (hnb.persist_at_una nm.row r inc ha0).clock_mono (after := now1) hle
            simpa only [PersistWake, hr1_eq', conn.Conn.timers, conn.Conn.send, conn.Conn.agreed, htm_per] using wake
          · exact (hnb.persist_at_una j r' c ha0).clock_mono hle
        time_wait_exact := fun j r' c hact htw => by
          rcases hactBack j r' c hact with ⟨rfl, rfl, rfl, _⟩ | ⟨_, ha0⟩
          · rcases hst1_cases with h0 | h0 | h0 <;> (rw [h0] at htw; cases htw)
          · exact hnb.time_wait_exact j r' c ha0 htw
        time_wait_only := fun j r' hsl hntw => by
          rcases hslotBack j r' hsl with ⟨rfl, rfl⟩ | ⟨_, hsl0⟩
          · have inactive : ClosingTimerInactive r := by
              rcases hsync_st with h0 | h0 | h0 <;> simp [ClosingTimerInactive, h0]
            obtain ⟨htw_far, htw_fl⟩ := hnb.time_wait_only nm.row r hslI inactive
            exact ⟨by rw [hr1_eq', htm_tw]; exact htw_far, by rw [hr1_eq']; exact htw_fl⟩
          · exact hnb.time_wait_only j r' hsl0 hntw
        user_timeout_valid := fun j r' hsl hut_ne => by
          rcases hslotBack j r' hsl with ⟨rfl, rfl⟩ | ⟨_, hsl0⟩
          · have hft1 : HasFourTuple r'.state := by
              rcases hst1_cases with h0 | h0 | h0 <;> simp [HasFourTuple, h0]
            rcases hsync_st with hst | hst | hst
            · have hut_eq : r'.user_timeout_at = r.user_timeout_at := by
                have h0 := (hsr_cw_sp hfin_none (Or.inl hst)).2; rw [h0]
              rw [hut_eq] at hut_ne
              obtain ⟨h1, _, h3⟩ := hnb.user_timeout_valid nm.row r hslI hut_ne
              exact ⟨by rw [hr1_eq']; exact h1, hft1, by rw [hr1_eq']; exact h3⟩
            · cases hi : r.idle with
              | Off =>
                have hut_eq : r'.user_timeout_at = r.user_timeout_at := by
                  have h0 := (hest_sp hfin_none hst).2.1 hi; rw [h0]
                rw [hut_eq] at hut_ne
                obtain ⟨h1, _, h3⟩ := hnb.user_timeout_valid nm.row r hslI hut_ne
                exact ⟨by rw [hr1_eq']; exact h1, hft1, by rw [hr1_eq']; exact h3⟩
              | On =>
                obtain ⟨_, _, hr1_on⟩ := (hest_sp hfin_none hst).2.2 hi
                have hut_eq : r'.user_timeout_at = TcpLayerTopCloseSpec.finWait1UserTimeout r := by
                  rw [hr1_on]; rfl
                have hne_fut : TcpLayerTopCloseSpec.finWait1UserTimeout r ≠ seq.FAR := by rwa [← hut_eq]
                have clocks := (hrows.connected hslI hft_r)
                have hnb_fw := arm_idle_finWait1_notBefore hi hwfI.user_timeout_ms_ok
                  (Nat.le_trans clocks.outstanding_since hX.1)
                  (Nat.le_trans clocks.last_heard hX.1) b2_iss_le hne_fut
                rcases hnb_fw.1.2 with ⟨hka_ne, _⟩ | ⟨_, hms_ne, _, _, hdisj⟩
                · exact absurd rfl hka_ne
                · exact ⟨by rw [hr1_eq']; exact hms_ne, hft1, by rw [hr1_eq']; exact hdisj⟩
            · have hut_eq : r'.user_timeout_at = r.user_timeout_at := by
                have h0 := (hsr_cw_sp hfin_none (Or.inr hst)).2; rw [h0]
              rw [hut_eq] at hut_ne
              obtain ⟨h1, _, h3⟩ := hnb.user_timeout_valid nm.row r hslI hut_ne
              exact ⟨by rw [hr1_eq']; exact h1, hft1, by rw [hr1_eq']; exact h3⟩
          · exact hnb.user_timeout_valid j r' hsl0 hut_ne
        idle_positive_and_eligible := fun j r' hsl hne0 => by
          rcases hslotBack j r' hsl with ⟨rfl, rfl⟩ | ⟨_, hsl0⟩
          · rw [hr1_eq'] at hne0
            obtain ⟨hel, ta, hta, hlt0⟩ := htm_idle hne0
            exact ⟨hel, ta, by rw [hr1_eq']; exact hta, by rw [hr1_eq']; exact hlt0⟩
          · exact hnb.idle_positive_and_eligible j r' hsl0 hne0
        idle_deadlines_exact := fun j r' hsl => by
          rcases hslotBack j r' hsl with ⟨rfl, rfl⟩ | ⟨_, hsl0⟩
          · obtain ⟨hmin0, hka_far0, hoff0, hon0, hdue0⟩ := hnb.idle_deadlines_exact nm.row r hslI
            rcases hsync_st with hst | hst | hst
            · have hr1_s := (hsr_cw_sp hfin_none (Or.inl hst)).2
              rw [hr1_s]
              exact ⟨hmin0, hka_far0, hoff0, fun hi => by
                obtain ⟨hka0, hut0⟩ := hon0 hi
                exact ⟨by rw [hka0]; rfl, by rw [hut0]; rfl⟩,
                KaOwedDue.frame hdue0 rfl rfl rfl rfl rfl rfl rfl hX.1⟩
            · cases hi : r.idle with
              | Off =>
                have hr1_s := (hest_sp hfin_none hst).2.1 hi
                rw [hr1_s]
                exact ⟨hmin0, hka_far0, fun _ => hoff0 hi, (fun h => by rw [hi] at h; cases h),
                  KaOwedDue.frame hdue0 rfl rfl rfl rfl rfl rfl rfl hX.1⟩
              | On =>
                obtain ⟨w, _, hr1_s⟩ := (hest_sp hfin_none hst).2.2 hi
                have hfut_eq : TcpLayerTopCloseSpec.finWait1UserTimeout { r with now := X } =
                    TcpLayerTopCloseSpec.finWait1UserTimeout r := rfl
                rw [hfut_eq] at hr1_s
                rw [hr1_s]
                have hfar : seq.FAR.val = 18446744073709551615 := by
                  simp [seq.FAR_eq, core.num.U64.MAX, U64.rMax]
                have hfut_le : (TcpLayerTopCloseSpec.finWait1UserTimeout r).val ≤ seq.FAR.val := by
                  have hb := (TcpLayerTopCloseSpec.finWait1UserTimeout r).hBounds
                  change _ < 2 ^ 64 at hb; omega
                refine ⟨by dsimp only [conn.Conn.timers, conn.Conn.keep_alive_at, conn.Conn.user_timeout_at]; omega,
                  hka_far0, (fun h => by rw [hi] at h; cases h), (fun _ => ⟨?_, ?_⟩),
                  KaOwedDue.frame hdue0 rfl rfl rfl rfl rfl rfl rfl hX.1⟩
                · unfold keepAliveDeadline; simp
                · exact finWait1UserTimeout_val_eq_userTimeoutDeadline r _ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl b2_iss_le
            · have hr1_s := (hsr_cw_sp hfin_none (Or.inr hst)).2
              rw [hr1_s]
              exact ⟨hmin0, hka_far0, hoff0, fun hi => by
                obtain ⟨hka0, hut0⟩ := hon0 hi
                exact ⟨by rw [hka0]; rfl, by rw [hut0]; rfl⟩,
                KaOwedDue.frame hdue0 rfl rfl rfl rfl rfl rfl rfl hX.1⟩
          · exact hnb.idle_deadlines_exact j r' hsl0
        rtt_min_floor := fun j r' hsl => by
          rcases hslotBack j r' hsl with ⟨rfl, rfl⟩ | ⟨_, hsl0⟩
          · rw [hr1_eq']; exact hnb.rtt_min_floor nm.row r hslI
          · exact hnb.rtt_min_floor j r' hsl0
        timers_wake_eq := fun j r' hsl => by
          rcases hslotBack j r' hsl with ⟨rfl, rfl⟩ | ⟨_, hsl0⟩
          · rw [hr1_eq']; exact htm_wake
          · exact hnb.timers_wake_eq j r' hsl0 }
    · exact {
        owed_conn_replies := fun j r' c hact ho => by
          rcases hactBack j r' c hact with ⟨rfl, rfl, rfl, _⟩ | ⟨_, ha0⟩
          · exact Or.inl (by rw [hr1_eq'])
          · exact hdue.owed_conn_replies j r' c ha0 ho
        active_open_syn_due := fun j r' c hact hst hni => by
          rcases hactBack j r' c hact with ⟨rfl, rfl, rfl, _⟩ | ⟨_, ha0⟩
          · exact Or.inl (Or.inl (by rw [hr1_eq']))
          · exact (hdue.active_open_syn_due j r' c ha0 hst hni).imp id (fun h2 => ⟨h2.1, h2.2.imp id (fun h3 => by change seq.FAR.val ≤ now1.val + _; omega)⟩)
        ack_deadline_armed := fun j r' c idx rx hact hrx hna hno => by
          rcases hactBack j r' c hact with ⟨rfl, rfl, rfl, ha0⟩ | ⟨_, ha0⟩
          · rw [hinc1_proto] at hrx hna hno
            have hidx_lt : idx < inc.proto.length := by
              by_contra hge
              rw [List.getElem?_append_right (by omega)] at hrx
              have := List.mem_of_getElem? hrx; simp at this
            rw [List.getElem?_append_left hidx_lt] at hrx
            rw [List.take_append_of_le_length (Nat.le_of_lt hidx_lt)] at hna
            have hno0 : ∀ k tx, idx < k → inc.proto[k]? = some (.sent tx) →
                TcpProtoSpec.acksRx inc.agreed (inc.proto.take idx) rx tx = false := by
              intro k tx hik hk
              have hklt : k < inc.proto.length := (List.getElem?_eq_some_iff.mp hk).1
              have h0 := hno k tx hik (by rw [List.getElem?_append_left hklt]; exact hk)
              rwa [List.take_append_of_le_length (Nat.le_of_lt hidx_lt)] at h0
            obtain ⟨_, _, _, hdisj⟩ := hdue.ack_deadline_armed nm.row r inc idx rx ha0 hrx hna hno0
            refine ⟨hst1_ne_cl, by rcases hst1_cases with h0 | h0 | h0 <;> simp [h0],
              by rcases hst1_cases with h0 | h0 | h0 <;> simp [h0], ?_⟩
            rcases hdisj with ⟨ha_o, _⟩ | ⟨ha_o, hcd, hd⟩ | ⟨ht_ne, ht_lt⟩
            · exact Or.inl ⟨by rw [hr1_eq']; exact ha_o, by rw [hr1_eq']⟩
            · exact Or.inl ⟨by rw [hr1_eq']; exact ha_o, by rw [hr1_eq']⟩
            · exact Or.inr (Or.inr ⟨by rw [hr1_eq', htm_ack]; exact ht_ne, by rw [hr1_eq', htm_ack]; exact ht_lt⟩)
          · obtain ⟨h1, h2, h3, hdisj⟩ := hdue.ack_deadline_armed j r' c idx rx ha0 hrx hna hno
            refine ⟨h1, h2, h3, ?_⟩
            rcases hdisj with h | ⟨a, b0, hd⟩ | h
            · exact Or.inl h
            · exact Or.inr (Or.inl ⟨a, b0, hd.imp (ackDeferredBelow_mono (fun _ _ hx => List.mem_append_left _ hx)) (fun h0 => Nat.le_trans h0 hle)⟩)
            · exact Or.inr (Or.inr h)
        unacked_rto_armed := fun j r' c t0 hact heo => by
          rcases hactBack j r' c hact with ⟨rfl, rfl, rfl, ha0⟩ | ⟨_, ha0⟩
          · rw [hinc1_proto, earliestOutstanding_snoc_closeRequested] at heo
            obtain ⟨h1, _⟩ := hdue.unacked_rto_armed nm.row r inc t0 ha0 heo
            exact ⟨by rw [hr1_eq']; exact h1, Or.inl (Or.inl (by rw [hr1_eq']))⟩
          · obtain ⟨h1, hdisj⟩ := hdue.unacked_rto_armed j r' c t0 ha0 heo
            refine ⟨h1, ?_⟩
            rcases hdisj with h | h | h
            · exact Or.inl h
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr (h.clock_mono hle))
        unacked_retransmit_armed := fun j r' c hact hlt => by
          rcases hactBack j r' c hact with ⟨rfl, rfl, rfl, ha0⟩ | ⟨_, ha0⟩
          · -- CLOSE keeps SND.UNA, SND.MAX, the timer, the estimator and the hold.
            have hlt0 : r.send.una.val < r.send.max.val := by rw [hr1_eq'] at hlt; exact hlt
            rcases hdue.unacked_retransmit_armed nm.row r inc ha0 hlt0 with h | h | h
            · exact Or.inl (by rw [hr1_eq']; show tm1.retransmit ≠ seq.FAR; rw [htm_rto]; exact h)
            · exact Or.inr (Or.inl (by rw [hr1_eq']; exact h.clock_mono hle))
            · exfalso; rcases hsync_st with hst | hst | hst <;> rw [hst] at h <;> cases h
          · rcases hdue.unacked_retransmit_armed j r' c ha0 hlt with h | h | h
            · exact Or.inl h
            · exact Or.inr (Or.inl (h.clock_mono hle))
            · exact Or.inr (Or.inr h)
        zwp_armed := fun j r' c b0 hact hpw hlen0 => by
          rcases hactBack j r' c hact with ⟨rfl, rfl, rfl, _⟩ | ⟨_, ha0⟩
          · exact ⟨fun _ => Or.inl (Or.inl (by rw [hr1_eq'])), fun _ => Or.inl (Or.inl (by rw [hr1_eq']))⟩
          · obtain ⟨h1, h2⟩ := hdue.zwp_armed j r' c b0 ha0 hpw hlen0
            refine ⟨fun h => ?_, fun h => ?_⟩
            · rcases h1 h with h0 | h0 | hrt_zwp | h0
              · exact Or.inl h0
              · exact Or.inr (Or.inl h0)
              · exact Or.inr (Or.inr (Or.inl hrt_zwp))
              · exact Or.inr (Or.inr (Or.inr (h0.clock_mono hle)))
            · rcases h2 h with h0 | h0 | h0
              · exact Or.inl h0
              · exact Or.inr (Or.inl h0)
              · exact Or.inr (Or.inr (h0.clock_mono hle))
        fin_queued_ready := fun j r' c hact h1 h2 h3 hfree => by
          rcases hactBack j r' c hact with ⟨rfl, rfl, rfl, _⟩ | ⟨_, ha0⟩
          · exact Or.inl (by rw [hr1_eq'])
          · exact hdue.fin_queued_ready j r' c ha0 h1 h2 h3 hfree
        fin_queued_progress := fun j r' c hact hfq => by
          rcases hactBack j r' c hact with ⟨rfl, rfl, rfl, _⟩ | ⟨_, ha0⟩
          · exact Or.inl (Or.inl (by rw [hr1_eq']))
          · rcases hdue.fin_queued_progress j r' c ha0 hfq with h | h | h | h
            · exact Or.inl h
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr (Or.inl h))
            · exact Or.inr (Or.inr (Or.inr (by change seq.FAR.val ≤ now1.val + _; omega)))
        unsent_progress := fun j r' c hact hft hne hbuf huna => by
          rcases hactBack j r' c hact with ⟨rfl, rfl, rfl, _⟩ | ⟨_, ha0⟩
          · exact Or.inl (Or.inl (by rw [hr1_eq']))
          · rcases hdue.unsent_progress j r' c ha0 hft hne hbuf huna with h | h | h
            · exact Or.inl h
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr (by change seq.FAR.val ≤ now1.val + _; omega))
        pending_reset_tracked := fun j r' hsl hrst' => by
          rcases hslotBack j r' hsl with ⟨rfl, rfl⟩ | ⟨_, hsl0⟩
          · rw [hr1_eq', hlive_nr] at hrst'; exact absurd rfl hrst'
          · exact hdue.pending_reset_tracked j r' hsl0 hrst'
        pending_report_pullable := fun j r' c hact hnp => by
          rcases hactBack j r' c hact with ⟨rfl, rfl, rfl, _⟩ | ⟨_, ha0⟩
          · exact absurd (by rw [hinc1_ent]; exact hno1) hnp
          · obtain ⟨h1, h2⟩ := hdue.pending_report_pullable j r' c ha0 hnp
            exact ⟨h1, by rw [show s'.reports_owed = reports from rfl, hb_eq]; exact h2⟩ }
  have hrel' : TcpTopRel mem laws config key s' (l ++ es)
      (h ++ [.above (.call (.Close nm, data)), .up (.answer (.Taken, []))]) := by
    refine
      { kept := hkept'
        clock_inv := hclk'
        host_queue := hq'
        witness := ⟨cs', hR1, hrows', hnbdue.1, hnbdue.2⟩
        no_wire_close := by
          rw [hhost_eq]
          apply hrel.no_wire_close.append
          apply NoWireClose.taggedList
          intro tag member _
          obtain rfl := List.mem_singleton.mp member
          all_goals (intro equal; cases equal)
        no_rtt_cleared := by
          rw [hhost_eq]
          apply hrel.no_rtt_cleared.append
          apply NoRttClearLog.taggedList
          intro tag member _
          obtain rfl := List.mem_singleton.mp member
          all_goals (intro equal; cases equal)
        open_first := by
          rw [hhost_eq]
          apply hrel.open_first.append
          apply NoActiveOpen.taggedList
          intro tag member _ _ _ _
          obtain rfl := List.mem_singleton.mp member
          all_goals (intro equal; cases equal) }
  have hrecs : TcpLayerTopRowsInvPlus.RecordsInv laws s cs →
      TcpLayerTopRowsInvPlus.RecordsInv laws s' cs' := by
    intro hrec
    have hid1 : slotRecordId nm.row r1 = nmId := by
      show slotRecordId nm.row r1 = slotRecordId nm.row r; unfold slotRecordId; rw [hgen1]
    obtain ⟨-, -, -, -, -, hsr1⟩ := finQueued_facts (st' := r1.state) hsync_st (by rw [hr1_eq'])
    refine TcpLayerTopRowsInvPlus.recordsInv_step (row := r) (row' := r1) hrec hset.1
      (fun j hj => (hset.2 j).trans (ite_eq_right hj)) hcs'_ne hslI
      ((hset.2 nm.row).trans (ite_eq_left rfl)) (fun old => ?_)
    change TcpLayerTopRowsInvPlus.LastRecords (runsLaw laws) r (cs nmId) at old
    rw [hcs_eq] at old
    rw [hid1, hcs'_nm]
    refine old.of_snoc (inc' := inc1)
      (fun st ftw => ⟨hsr1 st, by rw [hr1_eq'] at ftw; exact ftw, by rw [hr1_eq'],
        by rw [hr1_eq']; exact hX.1⟩)
      (fun rr => by
        rw [hr1_eq']
        exact rowRecords_snoc_close (openedEq := rfl) (persistTimer := htm_per)
          (sendLen := rfl) (keepIwBit := fun una queued bit => by
            show ((TcpLayerTopCloseSpec.closeIwMask r).val &&& conn.COLD_IW.val) ≠ 0
            unfold textStart at queued
            rw [Nat.max_eq_left (by omega)] at queued
            unfold TcpLayerTopCloseSpec.closeIwMask TcpLayerTopCloseSpec.unsentNat
            rw [ite_eq_right (by omega)]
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
      ?_
    intro _ _ waiting
    rw [hr1_eq'] at waiting
    rcases hsync_st with state | state | state <;>
      simp [TcpLayerTopCloseSpec.finQueuedState, state] at waiting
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
    (hrel : TcpTopRel mem laws config key s l h)
    {cs : Nat → List (Inc Msg)}
    (hreads : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hrows : RowsInv mem laws config key s cs l)
    (hnb : NotBeforeInv mem laws s cs l) (hdue : DueInv mem laws s cs l)
    (r : conn.Conn Bf Rn)
    (hrow : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows nm.row = ok (some r))
    (howner : TcpEffect.ownsName r nm.generation)
    (hfin_none : r.send.fin = conn.Fin.None)
    (hsync_st : r.state = conn.State.SynReceived ∨ r.state = conn.State.Established ∨
      r.state = conn.State.CloseWait) :
    TcpLayerTopRowsInvPlus.CallOblRecords mem laws config key s cs l h now (.Close nm, data) := by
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
  exact ⟨(.Taken, []), _, _, hcall, related, atTime, onTime, records⟩

end main
end TcpLayerTopCloseCall
