import TcpLayer.Lemmas.RowsInvPlus.Kit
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
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Assembly.Phase3Close
import TcpLayer.Lemmas.Close.Call.Records.CallCloseRecords
import TcpLayer.Effect.User.Release
import TcpLayer.Lemmas.Data.General.Go.TakesText.FinWait2UnaEqMax
import TcpLayer.Lemmas.Data.Send.SendRoomWrite
import TcpLayer.Lemmas.Frame.Reads.KeptTo
import TcpLayer.Lemmas.Handshake.StatusSet.Observers
import TcpLayer.Lemmas.Handshake.StatusSet.StepConn
import TcpLayer.Lemmas.Timers.Tick.Close.Row
import TcpLayer.Lemmas.Timers.Tick.Frame.Log
import TcpLayer.Lemmas.Timers.Tick.Close.Slot
import TcpLayer.Lemmas.Timers.Reset.PopOwedRelCore
import TcpLayer.Lemmas.RowsInvPlus.Host.Setting.Fields
import TcpLayer.Lemmas.RowsInvPlus.Prepare.SameFields
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Inv.PathRetry.Kept
import TcpLayer.Lemmas.Cookie.Tag
import TcpLayer.Lemmas.Cookie.NoRebuilt

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTopCloseLog TcpLayerTopCloseFrame TcpLayerTopCloseStale
open TcpLayerTopCloseUserRfc TcpLayerTopCloseUserRfc2 TcpLayerTopCloseReopen
open TcpLayerTopCloseHelpers
open TcpLayerTopHandshakeReclaim
open TcpLayerTopTimersTickSlot
set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopCloseCall

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

section main

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}
variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-- Record the release before any ordinary CLOSE entries it produces. -/
theorem release_call_reads {l : List (CallsEv Msg)} {cs : Nat → List (Inc Msg)}
    {nm t : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg} {init : List (Inc Msg)}
    (hreads : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (matched : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l nm row inc)
    (last : cs nm = init ++ [inc])
    (times : ∀ ev ∈ toHostLog l, ∀ time, ev.time = some time → time ≤ t)
    (complete : TcpLayerTopFrameToListen.HandOffsComplete (toHostLog l)) :
    let released := TcpLayerTopFrame.Inc.appendOwn inc [.entry (.user t .release)]
    HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog (l ++ [.release t nm false])) (fun n => if n = nm then init ++ [released] else cs n) (tcpCookieTags cookieKey) ∧
    NoPendingEndpointObligations tcpEndpointConfig inc.agreed (entries released.log) inc.start.isReopened (cookie := inc.own.any Ev.isRebuilt) ∧
    OrphanReleaseRecorded row (entries released.log) := by
  have member : inc ∈ cs nm := by rw [last]; simp
  obtain ⟨net, networkEq, own, trace⟩ := (hreads.1 nm matched.in_names).2.2.2.2.2.2.2.2 inc member
  have entryTimes := entries_time_le_of_host hreads matched.in_names member times
  obtain ⟨trace', pending⟩ :=
    TcpLayerTopHandshakeUserTrace.endpointTraceUntimed_and_noPending_snoc_status_setting_or_release
      (tcpLocalConfigOf config.receive_bytes deviceMtu) key net 0 tcpEndpointConfig
      inc.agreed (entries inc.log) inc.start.isReopened t .release trace matched.no_pending_obl
      entryTimes (Or.inr rfl) (by intro impossible; cases impossible)
  obtain ⟨reads', _, _⟩ := TcpLayerTopHandshakeStatusSet.hostReads_snoc_status_setting_or_release
    hreads (Or.inr rfl) matched.in_names last matched.not_ended times networkEq own trace' complete
  refine ⟨?_, ?_, ?_⟩
  · rw [toHostLog_append]
    exact reads'
  · rw [TcpLayerTopFrame.appendOwn_entries]
    exact pending
  · rw [TcpLayerTopFrame.appendOwn_entries]
    exact .snoc_release matched.settings_reads.2.2.2

/-- Releasing an existing FIN-WAIT-2 row arms the deadline at that release. -/
theorem release_finWait2_arming {l : List (CallsEv Msg)} {nm : Nat}
    {row : conn.Conn Bf Rn} {inc : Inc Msg} {t : Nat}
    (matched : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l nm row inc)
    (state : row.state = .FinWait2) (clock : row.now.val = t)
    (times : ∀ entry ∈ entries inc.log, entry.time ≤ t)
    (bounded : row.rtt.rto.val ≤ 60000) :
    OrphanDeadlineMatches (TcpEffect.releasedRow row)
      (TcpLayerTopFrame.Inc.appendOwn inc [.entry (.user t .release)]) := by
  let tr := entries inc.log
  let released := TcpLayerTopFrame.Inc.appendOwn inc [.entry (.user t .release)]
  let armed := { row with orphaned := true }
  have logEq : entries released.log = tr ++ [.user t .release] :=
    TcpLayerTopFrame.appendOwn_entries inc _
  have protocol : proj (entries released.log) = inc.proto := by
    rw [logEq, TcpLayerTopHandshakeUserTrace.proj_snoc_user _ _ _ (by decide)]
    rfl
  have live : HasFourTuple row.state := by rw [state]; trivial
  have waiting := (TcpLayerTopDataGeneralGoTakesText.finWait2_record matched state).1
  obtain ⟨n, entry, entered, before, stays⟩ :=
    TcpLayerTopTimersTickCloseRow.finWait2_current_entry inc.agreed tr waiting matched.not_ended
  have earlier := (List.getElem?_eq_some_iff.1 entered).1
  have index : tr.length < (entries released.log).length := by rw [logEq]; simp
  have time : entry.time ≤ t := times entry (List.mem_of_getElem? entered)
  have nowMax : max t entry.time = armed.now.val := (max_eq_left time).trans clock.symm
  have nativeRto : (TcpEffect.rtoMs armed).val = row.rtt.rto.val :=
    TcpEffect.rtoMs_val_of_bounded armed bounded
  have lastReaction : reactionEnd (tr ++ [.user t .release]) tr.length = tr.length + 1 := by
    unfold reactionEnd
    have gone : (tr ++ [Entry.user t .release]).drop (tr.length + 1) = [] := by
      apply List.drop_eq_nil_iff.mpr
      simp
    rw [gone]
    rfl
  have nativeState : row.incarnation.state = .FinWait2 := state
  simp only [TcpEffect.releasedRow, nativeState, TcpEffect.finWait2State, ↓reduceIte]
  refine TcpLayerTopTimersTickCloseRow.OrphanDeadlineMatches.arm armed released
    (j := tr.length) (n := n) (releaseTime := t) (entry := entry) rfl index ?_
    (earlier.trans index) ?_ ?_ ?_ nowMax ?_ ?_ (nativeRto.symm ▸ bounded)
  · rw [logEq, List.getElem?_append_right (Nat.le_refl _)]
    simp
  · rw [logEq, List.getElem?_append_left earlier]
    exact entered
  · rw [logEq, List.take_append_of_le_length (Nat.le_of_lt earlier)]
    exact before
  · intro m lower upper
    by_cases remains : m ≤ tr.length
    · rw [logEq, List.take_append_of_le_length remains]
      exact stays m lower remains
    · have total : (entries released.log).length = tr.length + 1 := by rw [logEq]; simp
      have last : m = (entries released.log).length := by omega
      rw [last, List.take_length, protocol]
      exact ⟨waiting, matched.not_ended⟩
  · rw [logEq, List.take_append_of_le_length (Nat.le_refl _), List.take_length]
    exact matched.settings_reads.2.2.2.symm
  · rw [nativeRto, logEq, max_eq_left (Nat.le_of_lt earlier), rtoAtReaction, lastReaction]
    rw [List.take_of_length_le (by simp)]
    rw [TcpLayerTopHandshakeStatusSet.rtoAfter_snoc_user _ _ _ _ _ (by decide)]
    exact (matched.rto_sync live).1

/-- The armed row matches the incarnation with its release entry. -/
theorem release_same_state_match     {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg} {t : Nat}
    (matched : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l nm row inc)
    (notListen : row.state ≠ .Listen)
    (bounds : HasFourTuple row.state → TcpLayerTopFrame.RowBounds row)
    (obligations : NoPendingEndpointObligations tcpEndpointConfig inc.agreed
      (entries inc.log ++ [.user t .release]) inc.start.isReopened (cookie := inc.own.any Ev.isRebuilt)) :
    RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) (l ++ [.release t nm false]) nm
      (TcpEffect.releasedRow row) (TcpLayerTopFrame.Inc.appendOwn inc [.entry (.user t .release)]) := by
  apply TcpLayerTopFrame.rowMatchesInc_frame_extendLast matched bounds [.orphaned]
    (kept := .calls :: .settingsRead :: TcpLayerTopStatusSetFrame.statusSetKept)
  · intro part kept
    rw [← TcpLayerTopHandshakeStatusSet.sameStateUserRow_release]
    cases part <;>
      first
      | exact (kept (by decide)).elim
      | simp only [TcpLayerTopHandshakeStatusSet.sameStateUserRow, ↓reduceIte, TcpLayerTopFrame.Part.Same, TcpLayerUser.connSynTimestampOffer, and_self, Nat.le_refl]
  · exact TcpLayerTopStatusSetFrame.release_log_kept nm l inc t obligations
  · frame_rest
    case release_orphaned =>
      intro _
      unfold TcpEffect.releasedRow
      dsimp only
      split <;> rfl
    case orphan_release =>
      intro _ _ _ _
      rw [TcpLayerTopFrame.appendOwn_entries, ← TcpLayerTopHandshakeStatusSet.sameStateUserRow_release]
      exact .snoc_release matched.settings_reads.2.2.2
    case listen_sync =>
      rw [← TcpLayerTopHandshakeStatusSet.sameStateUserRow_release]
      exact fun listening => (notListen listening).elim
    case syn_recv_listen_carried =>
      rw [← TcpLayerTopHandshakeStatusSet.sameStateUserRow_release]
      intro received passive
      have phaseRead : phase inc.agreed inc.proto ≠ .start := by
        rw [matched.phase_eq, rowPhase, (show row.state = .SynReceived from received)]
        simp
      have carried : listenCarried (TcpLayerTopFrame.Inc.appendOwn inc [.entry (.user t .release)]).agreed
          (TcpLayerTopFrame.Inc.appendOwn inc [.entry (.user t .release)]).log = listenCarried inc.agreed inc.log := by
        rw [TcpLayerTopFrame.appendOwn_agreed, TcpLayerTopFrame.appendOwn_log]
        have sameProto : proj (entries (inc.log ++ [.entry (.user t .release)])) = inc.proto := by
          rw [TcpLayerTopHandshakeStatusSet.entries_snoc_entry,
            TcpLayerTopHandshakeUserTrace.proj_snoc_user _ _ _ (by decide)]
          rfl
        rw [TcpLayerTopRowsInvPlusHost.listenCarried_snoc_user_of_ne_start _ _ _ _
          (by rw [sameProto]; exact phaseRead)]
        rfl
      have awaits : awaitsAt nm (toHostLog (l ++ [.release t nm false])) = awaitsAt nm (toHostLog l) := by
        rw [toHostLog_append]
        exact TcpLayerTopRecoverable.awaitsAt_snoc nm nm
          ⟨none, none, .entry (.user t .release)⟩ (toHostLog l) rfl
      rw [carried, awaits]
      exact matched.syn_recv_listen_carried received passive

/-- When CLOSE leaves the live row in place, RELEASE only stamps it and transfers ownership. -/
private theorem release_same_state_native
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {row : conn.Conn Bf Rn}
    (now : U64) (nm : fictionet_interface_streams.tcp.TcpName) (data : Slice U8)
    (rel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (slot : SlotSome mem s nm.row row) (owned : TcpEffect.ownsName row nm.generation)
    (notClosed : row.state ≠ .Closed)
    (refusal : row.send.fin ≠ .None ∨ TcpLayerTopCloseSpec.ClosingState row.state) :
    let stepped := TcpLayerStepClock.stepped s now
    let row' := TcpEffect.releasedRow { row with now := stepped.clock }
    ∃ after,
      (tcpHostApi mem).call s now (.Release nm, data) = ok ((.Taken, []), after) ∧
      TcpLayerTopTimersTickFrame.SlotUpdate mem stepped after nm.row row' ∧
      after.prepared = s.prepared ∧ after.built = s.built ∧
      after.reports_owed = (s.reports_owed || row'.reports.pending) ∧ after.advice_owed = s.advice_owed := by
  dsimp only
  obtain ⟨eff, clock, time, _, _⟩ := TcpLayerStepClock.step_clock_spec mem s now
  let before : Tcp M Bf Rn Rw Ow := { s with clock := eff }
  have rowClock : row.now.val ≤ eff.val := by
    exact (rel.clock_inv.row_now_le _ _ slot).trans (by rw [time]; omega)
  have bump : (if eff > row.now then eff else row.now) = eff := by
    split
    · rfl
    · rename_i later
      have noLater : ¬ row.now.val < eff.val := later
      exact UScalar.eq_of_val_eq (by omega)
  obtain ⟨_, _, _, rowRead⟩ := slot
  obtain ⟨out, back, named, _, live, installed⟩ :=
    TcpLayerTopDataSendRoom.named_mut_spec mem laws before nm
  have selected : out = some row := live row rowRead notClosed owned
  subst out
  obtain ⟨ans, closed, close, fin, _, closing, _, _, _, _⟩ :=
    TcpLayerTopCloseSpec.close_spec mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst { row with now := eff }
  have same : closed = { row with now := eff } := by
    rcases refusal with hasFin | state
    · exact (fin hasFin).2
    · by_cases empty : row.send.fin = .None
      · exact (closing empty state).2
      · exact (fin empty).2
  subst closed
  have released := TcpEffect.Tcp.host_release_of_close named (by rw [bump]; exact close)
  let row' := TcpEffect.releasedRow { row with now := eff }
  obtain ⟨placed, afterEq, count, afterRows⟩ := (installed row rfl).2 row'
  let next := back (some row')
  let after : Tcp M Bf Rn Rw Ow := { next with reports_owed := next.reports_owed || row'.reports.pending }
  have seated : before = TcpLayerStepClock.stepped s now := by
    have actual := TcpLayerStepClock.step_clock_eq mem s now
    rw [clock] at actual
    exact (Prod.mk.inj (Result.ok_injective actual)).2
  have installedHost : after = { before with
      rows := placed, reports_owed := before.reports_owed || row'.reports.pending } := by
    dsimp only [after, next]
    rw [afterEq]
  refine ⟨after, api_release s now nm data clock released, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← seated, installedHost]
    exact {
      clock := rfl, owed := rfl, owed_start := rfl, owed_len := rfl, key_eq := rfl,
      turn := rfl, deferred_mask := rfl, deferred_at := rfl, count := count,
      other := fun j different => (afterRows j).trans (ite_eq_right different),
      at_row := (afterRows nm.row).trans (ite_eq_left rfl) }
  · rw [installedHost]
  · rw [installedHost]
  · rw [← seated, installedHost]
  · rw [installedHost]

/-- Establish the release record on the exact selected row installed by the host write. -/
private theorem release_prefix_step
    {s after : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {row : conn.Conn Bf Rn}
    (now : U64) (nm : fictionet_interface_streams.tcp.TcpName) (data : Slice U8)
    (rel : TcpTopRel mem laws config key cookieKey deviceMtu s l h) {cs : Nat → List (Inc Msg)}
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (rows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (nb : NotBeforeInv deviceMtu mem laws s cs l) (due : DueInv deviceMtu mem laws s cs l)
    (slot : SlotSome mem s nm.row row) (owned : TcpEffect.ownsName row nm.generation)
    (notClosed : row.state ≠ .Closed) (notListen : row.state ≠ .Listen)
    (write : TcpLayerTopTimersTickFrame.SlotUpdate mem (TcpLayerStepClock.stepped s now) after nm.row
      (TcpEffect.releasedRow { row with now := (TcpLayerStepClock.stepped s now).clock }))
    (prepared : after.prepared = s.prepared) (built : after.built = s.built)
    (reports : after.reports_owed = (s.reports_owed ||
      (TcpEffect.releasedRow { row with now := (TcpLayerStepClock.stepped s now).clock }).reports.pending))
    (advice : after.advice_owed = s.advice_owed) :
    let r := tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)
    let t := r.clock l now
    let log := l ++ [.release t (slotRecordId nm.row row) false]
    TcpTopRel mem laws config key cookieKey deviceMtu after log
        (h ++ [.above (.call (.Release nm, data)), .up (.answer (.Taken, []))]) ∧
      r.At t [.release t (slotRecordId nm.row row) false] ∧
      OnTime r l [.release t (slotRecordId nm.row row) false] t t ∧
      ∃ cs' : Nat → List (Inc Msg),
        HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog log) cs' (tcpCookieTags cookieKey) ∧
        RowsInv mem laws config key cookieKey deviceMtu after cs' log ∧ NotBeforeInv deviceMtu mem laws after cs' log ∧
        DueInv deviceMtu mem laws after cs' log ∧
        (∀ inc, (cs' (slotRecordId nm.row row)).getLast? = some inc →
          OrphanReleaseRecorded
            (TcpEffect.releasedRow { row with now := (TcpLayerStepClock.stepped s now).clock })
            (entries inc.log)) ∧
        (TcpLayerTopRowsInvPlus.RecordsInv deviceMtu laws s cs → TcpLayerTopRowsInvPlus.RecordsInv deviceMtu laws after cs') := by
  have bounds := TcpLayerTopFrame.rowBounds_of_rowsInv rows slot
  let clock := (TcpLayerStepClock.stepped s now).clock
  have clockEq : clock.val = max s.clock.val (callTime now) := by
    dsimp only [clock]
    rw [TcpLayerStepClock.stepped_clock, TcpLayerStepClock.effNow_val, Nat.max_comm]
  have earlier : row.now.val ≤ clock.val := (rel.clock_inv.row_now_le nm.row row slot).trans
    (by rw [clockEq]; exact Nat.le_max_left _ _)
  have stepped := TcpLayerStepClock.stepped_eq s now
  have reportEq : after.reports_owed = s.reports_owed := by
    rw [reports, ← TcpLayerTopHandshakeStatusSet.sameStateUserRow_release]
    change (s.reports_owed || row.reports.pending) = s.reports_owed
    cases sound : s.reports_owed
    · simp [rel.host_queue.reports_owed_sound sound nm.row row slot]
    · rfl
  have nameEq : slotRecordId nm.row row = tcpNameId nm := by
    unfold slotRecordId; rw [owned.1]
  have step := TcpLayerTopHandshakeStatusSet.step_same_state_user_conn (s' := after)
    (hs'_ck := by simpa only [stepped] using write.cookies) (hs'_am := by simpa only [stepped] using write.cookie_ack_mtu) (hs'_dev := by simpa only [stepped] using write.device_mtu)
    (xs := [.above (.call (.Release nm, data)), .up (.answer (.Taken, []))])
    now clock nm.row row { row with now := clock } .release rel reads rows nb due clockEq slot
    notClosed owned.2
    ⟨by simpa only [stepped] using write.owed, by simpa only [stepped] using write.owed_start,
      by simpa only [stepped] using write.owed_len, by simpa only [stepped] using write.key_eq,
      by simpa only [stepped] using write.turn, prepared, built, reportEq, advice,
      by simpa only [stepped] using write.deferred_mask, by simpa only [stepped] using write.deferred_at,
      write.clock⟩
    (by simpa only [stepped] using write.count)
    (fun j => by
      by_cases selected : j = nm.row
      · subst j; simpa only [↓reduceIte, TcpLayerTopHandshakeStatusSet.sameStateUserRow_release] using write.at_row
      · simpa only [ite_eq_right selected, stepped] using write.other j selected)
    (TcpLayerTopHandshakeStatusSet.rowStepOk_of_clock rows nb slot earlier)
    (rows.ts_offset_sync nm.row row slot) earlier (Nat.le_refl _)
    (Or.inr rfl) (by intro impossible; exact (impossible rfl).elim)
    (by intro impossible; exact (impossible rfl).elim)
    (by simp [tookBelow])
    (by simp [tookAbove, tcpReading, nameEq, UserCall.toAsk])
    (by simp only [ups, HostEv.up, Tagged.up, TcpProtoSpec.Ev.up, tcpReading]; exact .cons ⟨_, rfl⟩ .nil)
    (by simp [downs])
    (fun _ inc old obligations => by
      let event : Entry Msg := .user ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now) .release
      have appended : entries ({ inc with own := inc.own ++ [.entry event] } : Inc Msg).log =
          entries inc.log ++ [event] := TcpLayerTopFrame.appendOwn_entries inc _
      rw [appended] at obligations
      rw [TcpLayerTopHandshakeStatusSet.sameStateUserRow_release]
      refine ⟨release_same_state_match (rmi_now old rfl clock earlier) notListen bounds obligations, ?_⟩
      rw [appended]
      rw [← TcpLayerTopHandshakeStatusSet.sameStateUserRow_release]
      exact .snoc_release old.settings_reads.2.2.2)
    rfl
    (by simpa only [stepped] using write.generation)
  obtain ⟨related, atTime, onTime, witness⟩ := step
  obtain ⟨records, postReads, postRows, postBefore, postDue, recorded, unchanged, init, inc,
    oldList, newList, matched⟩ := witness rfl
  refine ⟨related, atTime, onTime, records, postReads, postRows, postBefore, postDue, ?_, ?_⟩
  · intro inc last
    rw [← TcpLayerTopHandshakeStatusSet.sameStateUserRow_release]
    exact recorded inc last
  · intro old
    let stamped : conn.Conn Bf Rn := { row with now := clock }
    let t := (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now
    let extended := TcpLayerTopFrame.Inc.appendOwn inc [.entry (.user t .release)]
    let next := TcpLayerTopHandshakeStatusSet.sameStateUserRow .release stamped
    have count := write.count
    have other := write.other
    rw [stepped] at count other
    have finalRead : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row after.rows nm.row =
        ok (some next) := by
      rw [show next = TcpEffect.releasedRow stamped from TcpLayerTopHandshakeStatusSet.sameStateUserRow_release _]
      exact write.at_row
    refine TcpLayerTopRowsInvPlus.recordsInv_step old count other unchanged slot finalRead ?_
    intro previous
    have sameName : slotRecordId nm.row next = slotRecordId nm.row row := rfl
    rw [oldList] at previous
    rw [sameName, newList]
    change TcpLayerTopRowsInvPlus.LastRecords deviceMtu (runsLaw laws) next (init ++ [extended])
    have keeps : next.flight = row.flight ∧ next.send = row.send ∧ next.agreed = row.agreed ∧
        next.state = row.state := by
      rw [show next = TcpEffect.releasedRow stamped from
        TcpLayerTopHandshakeStatusSet.sameStateUserRow_release _]
      unfold TcpEffect.releasedRow
      dsimp only
      split
      · obtain ⟨timers, marker, shape⟩ :=
          TcpEffect.armedFinWait2_row_shape ({ stamped with orphaned := true } : conn.Conn Bf Rn)
        rw [shape]
        exact ⟨rfl, rfl, rfl, rfl⟩
      · exact ⟨rfl, rfl, rfl, rfl⟩
    refine previous.of_snoc
      (retry := fun r => r.of_silent_one (e := .user t .release) keeps.1 (congrArg conn.Sending.una keeps.2.1)
        (congrArg conn.Sending.max keeps.2.1) (congrArg conn.Sending.fin keeps.2.1)
        (congrArg conn.Agreed.send_mss keeps.2.2.1)
        (fun four => by rw [keeps.2.2.2] at four; exact four) rfl
        (by rw [TcpLayerTopFrame.appendOwn_entries]; simp [entries]) rfl)
      (fun record => ?_) ?_
    · have stampStep := TcpLayerTopHandshakeStatusSet.rowStepOk_of_clock (t := t) rows nb slot earlier
      have recorded := TcpLayerTopRowsInvPlusHost.rowRecords_of_rowStepOk (inc' := extended) record stampStep
        (show TcpLayerTopRowsInvPlusHost.SettingRecordsKept row stamped from
          ⟨rfl, rfl, rfl, rfl, Nat.le_refl _, fun h => Or.inl h, id, rfl, id⟩)
        earlier (Or.inr rfl) rfl (TcpLayerTopFrame.appendOwn_entries inc _)
      exact TcpLayerTopRowsInvPlusPrepare.rowRecords_of_same_fields (r1 := next) recorded
        rfl (Nat.le_refl _) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
        rfl rfl rfl rfl rfl rfl rfl
        (fun syn => (recorded.2.1.syn_sent syn).ack_far)
        (fun syn => (recorded.2.1.syn_sent syn).hold_clear)
        rfl rfl (fun old => TcpLayerTopRowReads.finAckOwed_of_same old rfl rfl rfl id)
        rfl rfl rfl
        (fun old => old.append_quiet (es := []) rfl rfl rfl rfl rfl rfl rfl (by simp) (by simp))
        (fun old => old.of_same id rfl rfl rfl rfl rfl) id rfl rfl
        (fun old => TcpLayerTopRowReads.rtoArmed_of_same old rfl rfl rfl rfl rfl rfl (Nat.le_refl _))
    · intro _ _ waiting
      have clockValue : stamped.now.val = t := by
        change clock.val = max (callTime now) ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).latest l)
        rw [clockEq, ← rel.clock_inv.clock_eq, Nat.max_comm]
      have times : ∀ ev ∈ toHostLog l, ∀ at_, ev.time = some at_ → at_ ≤ t :=
        fun e present at_ atTime =>
          (rel.clock_inv.host_time_le e present at_ atTime).trans
            (by rw [rel.clock_inv.clock_eq]; exact Nat.le_max_right _ _)
      have member : inc ∈ cs (slotRecordId nm.row row) := by rw [oldList]; simp
      have entryTimes := entries_time_le_of_host reads matched.in_names member times
      have bumped := rmi_now matched rfl clock earlier
      have cap := ((rows.slot_wf nm.row row slot).connected
        (by rw [show row.state = .FinWait2 from waiting]; trivial)).rto_max
      change OrphanDeadlineMatches next extended
      rw [show next = TcpEffect.releasedRow stamped from TcpLayerTopHandshakeStatusSet.sameStateUserRow_release _]
      exact release_finWait2_arming bumped waiting clockValue entryTimes cap

/-- A public RELEASE that keeps the protocol history appends only its release entry. -/
theorem call_release_same_state
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {row : conn.Conn Bf Rn}
    (now : U64) (nm : fictionet_interface_streams.tcp.TcpName) (data : Slice U8)
    (rel : TcpTopRel mem laws config key cookieKey deviceMtu s l h) {cs : Nat → List (Inc Msg)}
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (rows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (nb : NotBeforeInv deviceMtu mem laws s cs l) (due : DueInv deviceMtu mem laws s cs l)
    (slot : SlotSome mem s nm.row row) (owned : TcpEffect.ownsName row nm.generation)
    (notClosed : row.state ≠ .Closed) (notListen : row.state ≠ .Listen)
    (refusal : row.send.fin ≠ .None ∨ TcpLayerTopCloseSpec.ClosingState row.state) :
    TcpLayerTopRowsInvPlus.CallOblRecords mem laws config key cookieKey deviceMtu s cs l h now (.Release nm, data) := by
  obtain ⟨after, native, write, prepared, built, reports, advice⟩ :=
    release_same_state_native now nm data rel slot owned notClosed refusal
  obtain ⟨related, atTime, onTime, records, reads', rows', nb', due', _, recordStep⟩ :=
    release_prefix_step now nm data rel reads rows nb due slot owned notClosed notListen
      write prepared built reports advice
  exact ⟨(.Taken, []), after, _, native, related, atTime, onTime, records, reads', rows', nb', due', recordStep⟩

private theorem release_close_reads (l tail : List (CallsEv Msg)) (t n : Nat) :
    let close : CallsEv Msg := .host (.conn n ⟨none, none, .entry (.user t .close)⟩)
    let before := l ++ .release t n false :: close :: tail
    let final := l ++ .release t n true :: tail
    toHostLog final = toHostLog before ∧ owedState final = owedState before ∧
      pendingReports final = pendingReports before ∧
      (∀ at_ n, .deferred at_ n ∈ before → .deferred at_ n ∈ final) := by
  intro close before final
  have host : toHostLog final = toHostLog before := by
    dsimp only [before, final]
    rw [toHostLog_append, toHostLog_append]
    rfl
  have owed : owedState final = owedState before := by
    unfold owedState
    simp only [before, final, owedFrom_append, owedFrom, HostCalls.owedStep, close,
      noDeferredReply, ↓reduceIte]
  have reported : pendingReports final = pendingReports before := by
    unfold pendingReports
    simp only [before, final, pendingReportsFrom_append, pendingReportsFrom, reportsStep, close]
  have defer : ∀ at_ n, .deferred at_ n ∈ before → .deferred at_ n ∈ final := by
    intro at_ n belongs
    simp only [before, close, List.mem_append, List.mem_cons, CallsEv.deferred.injEq,
      reduceCtorEq, false_or] at belongs
    exact List.mem_append.2 (belongs.imp_right (List.mem_cons_of_mem _))
  exact ⟨host, owed, reported, defer⟩

/-- Folding the close entry into the release keeps `PathLimitOk`: every event
after them reads the same host log before it. -/
private theorem pathLimitOk_fold_release (l rest : List (CallsEv Msg)) (t n : Nat)
    (h : PathLimitOk (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (l ++ .release t n false :: .host (.conn n ⟨none, none, .entry (.user t .close)⟩) :: rest)
      (tcpCookieTags cookieKey)) :
    PathLimitOk (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (l ++ .release t n true :: rest) (tcpCookieTags cookieKey) := by
  have tk : ∀ (a r : List (CallsEv Msg)) (j : Nat), (a ++ r).take (a.length + j) = a ++ r.take j := by
    intro a r j
    rw [List.take_append, List.take_of_length_le (by omega), Nat.add_sub_cancel_left]
  intro i x hi cs reads
  by_cases hlt : i < l.length
  · have hi' : (l ++ .release t n false :: .host (.conn n ⟨none, none, .entry (.user t .close)⟩) :: rest)[i]? =
        some x := by
      rw [List.getElem?_append_left hlt]; rwa [List.getElem?_append_left hlt] at hi
    have ht1 : (l ++ .release t n true :: rest).take i = l.take i :=
      List.take_append_of_le_length (Nat.le_of_lt hlt)
    have ht2 : (l ++ .release t n false :: .host (.conn n ⟨none, none, .entry (.user t .close)⟩) :: rest).take i =
        l.take i := List.take_append_of_le_length (Nat.le_of_lt hlt)
    rw [ht1] at reads ⊢
    have := h i x hi' cs (by rwa [ht2])
    rwa [ht2] at this
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt hlt)
    cases k with
    | zero =>
      rw [Nat.add_zero, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self] at hi
      cases hi
      trivial
    | succ k =>
      have hi' : (l ++ .release t n false :: .host (.conn n ⟨none, none, .entry (.user t .close)⟩) :: rest)[
          l.length + (k + 2)]? = some x := by
        rw [List.getElem?_append_right (by omega)]
        rw [List.getElem?_append_right (by omega)] at hi
        simpa [show l.length + (k + 1) - l.length = k + 1 by omega,
          show l.length + (k + 2) - l.length = k + 2 by omega] using hi
      have hostEq : toHostLog ((l ++ .release t n true :: rest).take (l.length + (k + 1))) =
          toHostLog ((l ++ .release t n false :: .host (.conn n ⟨none, none, .entry (.user t .close)⟩) :: rest).take
            (l.length + (k + 2))) := by
        rw [tk, tk]
        simp [toHostLog_append, toHostLog]
      rw [hostEq] at reads ⊢
      exact h (l.length + (k + 2)) x hi' cs reads

/-- Folding the release and close entries also preserves the recovery continuation. -/
private theorem onTime_fold_release_close (l tail : List (CallsEv Msg)) (t n : Nat)
    (nonDecreasing : NonDecreasing l) (latest : (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).latest l ≤ t)
    (icmp : UnmatchedIcmpOk (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig l (tcpCookieTags cookieKey))
    (atTime : ∀ e ∈ tail, e.time = some t)
    (noIcmp : ∀ e ∈ tail, ∀ at_ err, e ≠ .unmatchedIcmp at_ err) :
    let close : CallsEv Msg := .host (.conn n ⟨none, none, .entry (.user t .close)⟩)
    OnTime (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)) l (.release t n false :: close :: tail) t t →
    OnTime (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)) l (.release t n true :: tail) t t := by
  intro close staged recover
  obtain ⟨extra, owned, later, finished⟩ := staged recover
  let before := l ++ .release t n false :: close :: tail
  let final := l ++ .release t n true :: tail
  obtain ⟨host, owed, reports, defer⟩ := release_close_reads l (tail ++ extra) t n
  have hostEq : toHostLog final = toHostLog before := (release_close_reads l tail t n).1
  change (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).Finished (before ++ extra) at finished
  obtain ⟨⟨cs, reads, ack, live⟩, drained, pulled, nd, unmatched, throttle, path⟩ := finished
  have hostAll : toHostLog (final ++ extra) = toHostLog (before ++ extra) := by
    simp only [toHostLog_append, hostEq]
  have owedAll : owedState (final ++ extra) = owedState (before ++ extra) := by
    simpa only [before, final, List.append_assoc, List.cons_append] using owed
  have reportsAll : pendingReports (final ++ extra) = pendingReports (before ++ extra) := by
    simpa only [before, final, List.append_assoc, List.cons_append] using reports
  have deferredAll : ∀ at_ who, .deferred at_ who ∈ before ++ extra → .deferred at_ who ∈ final ++ extra := by
    simpa only [before, final, List.append_assoc, List.cons_append] using defer
  have finalTime : ∀ e ∈ .release t n true :: tail, e.time = some t := by
    intro e member
    rcases List.mem_cons.1 member with rfl | rest
    · rfl
    · exact atTime e rest
  have prefixNd : NonDecreasing final := nonDecreasing_append_const nonDecreasing latest finalTime
  have prefixIcmp : UnmatchedIcmpOk (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig final (tcpCookieTags cookieKey) := by
    apply unmatchedIcmpOk_append icmp
    intro e member at_ err
    rcases List.mem_cons.1 member with rfl | rest
    · intro eq; cases eq
    · exact noIcmp e rest at_ err
  change (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).Recoverable final t
  refine ⟨extra, owned, later, ⟨⟨cs, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · rwa [hostAll]
  · rw [hostAll]
    exact fun who hwho c hc => ackDeadlinesOkCalls_mono deferredAll (ack who hwho c hc)
  · rw [hostAll]
    exact fun who hwho => incLive_mono (fun _ h => incFinishedCalls_mono deferredAll h) _ (live who hwho)
  · rwa [owedAll]
  · rwa [reportsAll]
  · unfold NonDecreasing at nd prefixNd ⊢
    rw [List.pairwise_append] at nd ⊢
    refine ⟨prefixNd, nd.2.1, ?_⟩
    intro a ha b hb ta tb timeA timeB
    apply Nat.le_trans _ (later b hb tb timeB)
    rcases List.mem_append.1 ha with oldMember | suffix
    · exact (TcpLayerTopCloseLog.time_le_latest config.receive_bytes key l a oldMember ta timeA).trans latest
    · rw [finalTime a suffix] at timeA
      cases timeA
      exact Nat.le_refl _
  · obtain ⟨_, after⟩ := TcpLayerTopHandshakeSpecs.unmatchedIcmpOk_append_iff.mp unmatched
    refine TcpLayerTopHandshakeSpecs.unmatchedIcmpOk_append_iff.mpr ⟨prefixIcmp, ?_⟩
    simpa only [toHostLog_append, hostEq] using after
  · unfold HostChallengeThrottleOk at *
    rwa [hostAll]
  · have folded := pathLimitOk_fold_release l (tail ++ extra) t n
      (by simpa only [before, List.append_assoc, List.cons_append] using path)
    simpa only [final, List.append_assoc, List.cons_append] using folded

private theorem release_log_observation
    {l tail : List (CallsEv Msg)} {h : List LayerEv} {t : Nat}
    (nm : fictionet_interface_streams.tcp.TcpName) (data : Slice U8)
    (before : Kept (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)) tcpReading l h)
    (silent : ∀ e ∈ tail, e.below = [] ∧ e.above = [] ∧ e.up = [] ∧ e.down = [])
    (noIcmp : ∀ e ∈ tail, ∀ t err, e ≠ .unmatchedIcmp t err) :
    TcpLayerTopTimersTickFrameLog.SlotLogObservation config.receive_bytes key cookieKey deviceMtu l
      (.release t (tcpNameId nm) true :: tail)
      (h ++ [.above (.call (.Release nm, data)), .up (.answer (.Taken, []))]) := by
  let n := tcpNameId nm
  let release : List LayerEv := [.above (.call (.Release nm, data)), .up (.answer (.Taken, []))]
  let final := l ++ .release t n true :: tail
  refine ⟨?_, ?_⟩
  · intro allowed
    have belowQuiet : tail.flatMap CallsEv.below = [] := List.flatMap_eq_nil_iff.2 (fun e he => (silent e he).1)
    have aboveQuiet : tail.flatMap CallsEv.above = [] := List.flatMap_eq_nil_iff.2 (fun e he => (silent e he).2.1)
    have upQuiet : tail.flatMap CallsEv.up = [] := List.flatMap_eq_nil_iff.2 (fun e he => (silent e he).2.2.1)
    have downQuiet : tail.flatMap CallsEv.down = [] := List.flatMap_eq_nil_iff.2 (fun e he => (silent e he).2.2.2)
    refine ⟨allowed, ?_, ?_, ?_, ?_⟩
    · show final.flatMap CallsEv.below = tookBelow tcpReading [] (h ++ release)
      rw [tookBelow_append, ← before.below]
      simp [final, List.flatMap_append, CallsEv.below, belowQuiet, tookBelow, release]; rfl
    · show final.flatMap CallsEv.above = tookAbove tcpReading [] (h ++ release)
      rw [tookAbove_append, ← before.above]
      simp [final, List.flatMap_append, CallsEv.above, aboveQuiet, tookAbove, release, tcpReading, n]; rfl
    · show List.Forall₂ tcpReading.up (ups (h ++ release)) (final.flatMap CallsEv.up)
      rw [ups_append, show final.flatMap CallsEv.up = l.flatMap CallsEv.up ++ [.user n .taken] by
        simp [final, List.flatMap_append, CallsEv.up, upQuiet]]
      exact forall₂_append before.up (by exact .cons ⟨_, rfl⟩ .nil)
    · show List.Forall₂ tcpReading.down (downs (h ++ release)) (final.flatMap CallsEv.down)
      rw [downs_append, show final.flatMap CallsEv.down = l.flatMap CallsEv.down ++ [] by
        simp [final, List.flatMap_append, CallsEv.down, downQuiet]]
      exact forall₂_append before.down (by exact .nil)
  · intro e member at_ err
    rcases List.mem_cons.1 member with rfl | rest
    · intro eq; cases eq
    · exact noIcmp e rest at_ err

/-- The recorded release and CLOSE entries belong to one public RELEASE operation. -/
private theorem fold_release_close
    {s after : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {tail : List (CallsEv Msg)} {cs : Nat → List (Inc Msg)}
    (now : U64) (nm : fictionet_interface_streams.tcp.TcpName) (data : Slice U8)
    (rel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (atTime : ∀ e ∈ tail, e.time = some ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now))
    (silent : ∀ e ∈ tail, e.below = [] ∧ e.above = [] ∧ e.up = [] ∧ e.down = [])
    (noIcmp : ∀ e ∈ tail, ∀ t err, e ≠ .unmatchedIcmp t err) :
    let t := (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now
    let n := tcpNameId nm
    let close : CallsEv Msg := .host (.conn n ⟨none, none, .entry (.user t .close)⟩)
    let release : List LayerEv := [.above (.call (.Release nm, data)), .up (.answer (.Taken, []))]
    TcpTopRel mem laws config key cookieKey deviceMtu after (l ++ .release t n false :: close :: tail)
        ((h ++ release) ++ [.above (.call (.Close nm, data)), .up (.answer (.Taken, []))]) →
    TcpLayerTopRowsInvPlus.RecordsStep mem laws config key cookieKey deviceMtu s cs after
      (l ++ .release t n false :: close :: tail) →
    TcpTopRel mem laws config key cookieKey deviceMtu after (l ++ .release t n true :: tail) (h ++ release) ∧
      TcpLayerTopRowsInvPlus.RecordsStep mem laws config key cookieKey deviceMtu s cs after (l ++ .release t n true :: tail) := by
  intro t n close release staged recordStep
  let before := l ++ .release t n false :: close :: tail
  let final := l ++ .release t n true :: tail
  obtain ⟨host, owed, reported, defer⟩ := release_close_reads l tail t n
  have times : ∀ e ∈ .release t n true :: tail, e.time = some t := by
    intro e belongs
    rcases List.mem_cons.1 belongs with rfl | inTail
    · rfl
    · exact atTime e inTail
  have nd : NonDecreasing final := nonDecreasing_append_const rel.clock_inv.non_decreasing
    (Nat.le_max_right (callTime now) _) times
  have latest : (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).latest final =
      (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).latest before := by
    simp only [before, final, TcpLayerTopCloseLog.latest_append (cookieKey := cookieKey) (deviceMtu := deviceMtu)]
    change max _ (max t _) = max _ (max t (max t _))
    omega
  have kept : Kept (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)) tcpReading final (h ++ release) := by
    obtain ⟨allowed, resets, reports, _, _, throttle, path⟩ := staged.kept.allowed
    have noUnmatched : ∀ e ∈ .release t n true :: tail, ∀ at_ err, e ≠ .unmatchedIcmp at_ err := by
      intro e member at_ err
      rcases List.mem_cons.1 member with rfl | rest
      · intro eq; cases eq
      · exact noIcmp e rest at_ err
    have observed := release_log_observation nm data rel.kept silent noIcmp (t := t)
    exact observed.kept ⟨by rwa [host], by rwa [owed], by rwa [reported], nd,
      unmatchedIcmpOk_append rel.kept.allowed.2.2.2.2.1 noUnmatched,
      by unfold HostChallengeThrottleOk at *; rwa [host],
      pathLimitOk_fold_release l tail t n path⟩
  obtain ⟨records, reads, rows, nb, due, carry⟩ := recordStep
  obtain ⟨related, postReads, postRows, postNb, postDue⟩ :=
    TcpLayerTopCloseFrame.frame_with laws config staged reads rows nb due (step_same staged (Nat.le_refl _))
      ⟨host, owed, reported, defer, nd⟩ (staged.clock_inv.clock_eq.trans latest.symm)
      staged.clock_inv.clock_lt_far kept
  exact ⟨related, records, postReads, postRows, postNb, postDue, carry⟩

/-- An accepted synchronized RELEASE uses the ordinary close transition on its recorded release prefix. -/
theorem call_release_sync_records
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {row : conn.Conn Bf Rn}
    (now : U64) (nm : fictionet_interface_streams.tcp.TcpName) (data : Slice U8)
    (rel : TcpTopRel mem laws config key cookieKey deviceMtu s l h) {cs : Nat → List (Inc Msg)}
    (oldReads : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (oldRows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (oldNb : NotBeforeInv deviceMtu mem laws s cs l) (oldDue : DueInv deviceMtu mem laws s cs l)
    (slot : SlotSome mem s nm.row row) (owned : TcpEffect.ownsName row nm.generation)
    (empty : row.send.fin = .None)
    (synchronized : row.state = .SynReceived ∨ row.state = .Established ∨ row.state = .CloseWait) :
    TcpLayerTopRowsInvPlus.CallOblRecords mem laws config key cookieKey deviceMtu s cs l h now (.Release nm, data) := by
  have notClosed : row.state ≠ .Closed := by
    rcases synchronized with state | state | state <;> rw [state] <;> exact conn.State.noConfusion
  have notListen : row.state ≠ .Listen := by
    rcases synchronized with state | state | state <;> rw [state] <;> exact conn.State.noConfusion
  obtain ⟨eff, clock, time, later, _⟩ := TcpLayerStepClock.step_clock_spec mem s now
  let before : Tcp M Bf Rn Rw Ow := { s with clock := eff }
  have seated : before = TcpLayerStepClock.stepped s now := by
    have actual := TcpLayerStepClock.step_clock_eq mem s now
    rw [clock] at actual
    exact (Prod.mk.inj (Result.ok_injective actual)).2
  have rowClock := (rel.clock_inv.row_now_le nm.row row slot).trans later
  have bump : (if eff > row.now then eff else row.now) = eff := by
    split
    · rfl
    · rename_i beforeRow
      have bound : ¬ row.now.val < eff.val := beforeRow
      exact UScalar.eq_of_val_eq (by omega)
  obtain ⟨out, back, selected, _, live, installed⟩ :=
    TcpLayerTopDataSendRoom.named_mut_spec mem laws before nm
  have found : out = some row := by
    obtain ⟨_, _, _, read⟩ := slot
    exact live row read notClosed owned
  subst out
  let stamped : conn.Conn Bf Rn := { row with now := eff }
  let prefixRow := TcpEffect.releasedRow stamped
  have prefixShape : prefixRow = { stamped with orphaned := true } := by
    rcases synchronized with state | state | state <;>
      simp only [prefixRow, stamped, TcpEffect.releasedRow,
        (show row.incarnation.state = _ from state), TcpEffect.finWait2State, Bool.false_eq_true, ↓reduceIte]
  obtain ⟨answer, closed, run, _, _, _, _, _, closeSynRecvOrWait, closeEstablished⟩ :=
    TcpLayerTopCloseSpec.close_spec mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst stamped
  have accepted : answer = .Ok () ∧ closed.state ≠ .FinWait2 := by
    rcases synchronized with synRecv | established | closeWait
    · obtain ⟨taken, shape⟩ := closeSynRecvOrWait empty (Or.inl synRecv)
      exact ⟨taken, by rw [shape]; change row.state ≠ .FinWait2; rw [synRecv]; exact conn.State.noConfusion⟩
    · obtain ⟨taken, off, on⟩ := closeEstablished empty established
      refine ⟨taken, ?_⟩
      cases idle : row.idle with
      | Off => rw [off idle]; exact conn.State.noConfusion
      | On =>
        obtain ⟨_, _, shape⟩ := on idle
        rw [shape]
        exact conn.State.noConfusion
    · obtain ⟨taken, shape⟩ := closeSynRecvOrWait empty (Or.inr closeWait)
      exact ⟨taken, by rw [shape]; change row.state ≠ .FinWait2; rw [closeWait]; exact conn.State.noConfusion⟩
  rw [accepted.1] at run
  let next := TcpEffect.releasedRow closed
  have nextShape : next = { closed with orphaned := true } := by
    have noWait : TcpEffect.finWait2State closed.incarnation.state = false := by
      cases state : closed.incarnation.state <;> first | rfl | exact (accepted.2 state).elim
    simp only [next, TcpEffect.releasedRow, noWait, Bool.false_eq_true, ↓reduceIte]
  obtain ⟨prefixRows, prefixHost, prefixCount, prefixRead⟩ := (installed row rfl).2 prefixRow
  obtain ⟨nextRows, nextHost, nextCount, nextRead⟩ := (installed row rfl).2 next
  let prefixState := back (some prefixRow)
  let nextState := back (some next)
  let after : Tcp M Bf Rn Rw Ow :=
    { nextState with reports_owed := nextState.reports_owed || next.reports.pending }
  have prefixHostEq : prefixState = { before with rows := prefixRows } := prefixHost
  have nextHostEq : nextState = { before with rows := nextRows } := nextHost
  have ready : TcpLayerTopTimersTickFrame.SlotUpdate mem (TcpLayerStepClock.stepped s now)
      prefixState nm.row (TcpEffect.releasedRow { row with now := (TcpLayerStepClock.stepped s now).clock }) := by
    rw [← seated, prefixHostEq]
    exact {
      clock := rfl, owed := rfl, owed_start := rfl, owed_len := rfl, key_eq := rfl,
      turn := rfl, deferred_mask := rfl, deferred_at := rfl, count := prefixCount,
      other := fun j different => (prefixRead j).trans (ite_eq_right different),
      at_row := (prefixRead nm.row).trans (ite_eq_left rfl) }
  have stageReports : prefixState.reports_owed = (s.reports_owed ||
      (TcpEffect.releasedRow { row with now := (TcpLayerStepClock.stepped s now).clock }).reports.pending) := by
    rw [← seated, prefixHostEq]
    change s.reports_owed = (s.reports_owed || prefixRow.reports.pending)
    rw [prefixShape]
    change s.reports_owed = (s.reports_owed || row.reports.pending)
    cases flag : s.reports_owed
    · simp [rel.host_queue.reports_owed_sound flag nm.row row slot]
    · rfl
  obtain ⟨prefixRel, _, prefixOnTime, prefixCs, reads, rows, nb, due, recorded, prefixRecords⟩ :=
    release_prefix_step now nm data rel oldReads oldRows oldNb oldDue slot owned notClosed notListen ready
      (by rw [prefixHostEq]) (by rw [prefixHostEq]) stageReports (by rw [prefixHostEq])
  have afterRows : TcpLayerTopCloseSpec.RowSet mem prefixState.rows nextRows nm.row next := by
    rw [prefixHostEq]
    refine ⟨nextCount.trans prefixCount.symm, fun j => ?_⟩
    rw [nextRead j]
    by_cases atRow : j = nm.row
    · simp [atRow]
    · rw [ite_eq_right atRow, ite_eq_right atRow, prefixRead j, ite_eq_right atRow]
  have effective : (TcpLayerStepClock.stepped s now).clock = eff :=
    (congrArg (fun host : Tcp M Bf Rn Rw Ow => host.clock) seated).symm
  have prefixClock : prefixRow.now = eff := by rw [prefixShape]
  have prefixStateEq : prefixRow.state = row.state := by rw [prefixShape]
  have syncPrefix : prefixRow.state = .SynReceived ∨ prefixRow.state = .Established ∨
      prefixRow.state = .CloseWait := by rwa [prefixStateEq]
  have prefixId : slotRecordId nm.row prefixRow = slotRecordId nm.row row := by rw [prefixShape]; rfl
  have closeRun : user.Conn.close mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst
      { prefixRow with now := if prefixRow.now.val < eff.val then eff else prefixRow.now } =
        ok (.Ok (), next) := by
    rw [prefixClock, ite_eq_right (Nat.lt_irrefl _), prefixShape, nextShape]
    exact TcpEffect.close_orphaned _ _ _ _ (row := stamped) (next := closed) true run
  have prefixEff : eff.val = max prefixState.clock.val (callTime now) := by
    rw [prefixHostEq]
    change eff.val = max eff.val (callTime now)
    exact (Nat.max_eq_left (by omega)).symm
  obtain ⟨closedRel, _, closedOnTime, closeRecords⟩ :=
    close_sync_transition now nm data prefixRel reads rows nb due prefixRow next eff nextRows
      after.reports_owed (by rw [prefixHostEq]; exact (prefixRead nm.row).trans (ite_eq_left rfl))
      (by rw [prefixShape]; exact owned.1) prefixEff closeRun afterRows
      (by dsimp only [after]; rw [prefixHostEq, nextHostEq]; exact Bool.or_comm _ _)
      (fun inc last _ => by
        rw [prefixId] at last
        simpa only [effective] using recorded inc last)
      (by rw [prefixShape]; exact empty) syncPrefix
  have native := api_release s now nm data clock
    (TcpEffect.Tcp.host_release_of_close selected (by rw [bump]; exact run))
  let form := tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)
  let t := form.clock l now
  let n := slotRecordId nm.row row
  have nameEq : slotRecordId nm.row row = tcpNameId nm := by unfold slotRecordId; rw [owned.1]
  have atEff : t = eff.val := by
    change max (callTime now) (form.latest l) = eff.val
    rw [← rel.clock_inv.clock_eq, time]
    exact Nat.max_comm _ _
  have clockAfter : form.clock (l ++ [.release t n false]) now = t := by
    change max (callTime now) (form.latest _) = t
    rw [← prefixRel.clock_inv.clock_eq, prefixHostEq, ← atEff]
    exact Nat.max_eq_right (Nat.le_max_left _ _)
  have closeClock : (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock
      (l ++ [.release ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now) (slotRecordId nm.row row) false]) now =
      (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now := clockAfter
  let release : List LayerEv := [.above (.call (.Release nm, data)), .up (.answer (.Taken, []))]
  let close : CallsEv Msg := .host (.conn n ⟨none, none, .entry (.user t .close)⟩)
  have sameAfter : { prefixState with clock := eff, rows := nextRows, reports_owed := after.reports_owed } =
      after := by dsimp only [after]; rw [prefixHostEq, nextHostEq]
  rw [sameAfter, prefixId] at closedRel closeRecords
  have stagedRel : TcpTopRel mem laws config key cookieKey deviceMtu after (l ++ [.release t n false, close])
      ((h ++ release) ++ [.above (.call (.Close nm, data)), .up (.answer (.Taken, []))]) := by
    simpa only [form, t, n, close, release, List.append_assoc, List.singleton_append, closeClock] using closedRel
  have stagedOnTime : OnTime form l [.release t n false, close] t t := by
    intro recover
    have timed := prefixOnTime recover
    have closeStep : OnTime form (l ++ [.release t n false]) [close] t t := by
      simpa only [form, t, n, close, prefixId, closeClock] using closedOnTime
    simpa only [List.append_assoc, List.singleton_append] using closeStep timed
  have stagedRecords : TcpLayerTopRowsInvPlus.RecordsStep mem laws config key cookieKey deviceMtu s cs after
      (l ++ [.release t n false, close]) := by
    obtain ⟨records, reads, rows, nb, due, carry⟩ := closeRecords
    refine ⟨records, ?_, ?_, ?_, ?_, fun old => carry (prefixRecords old)⟩
    · simpa only [form, t, n, close, List.append_assoc, List.singleton_append, closeClock] using reads
    · simpa only [form, t, n, close, List.append_assoc, List.singleton_append, closeClock] using rows
    · simpa only [form, t, n, close, List.append_assoc, List.singleton_append, closeClock] using nb
    · simpa only [form, t, n, close, List.append_assoc, List.singleton_append, closeClock] using due
  obtain ⟨finalRel, finalRecords⟩ := fold_release_close (after := after) (tail := []) now nm data rel
     (by intro e member; cases member) (by intro e member; cases member)
     (by intro e member; cases member)
     (by simpa only [form, t, n, close, release, nameEq] using stagedRel)
     (by simpa only [form, t, n, close, nameEq] using stagedRecords)
  have finalOnTime := onTime_fold_release_close (config := config) (key := key)
    l [] t n rel.clock_inv.non_decreasing (Nat.le_max_right _ _)
    rel.kept.allowed.2.2.2.2.1 (by intro e member; cases member)
    (by intro e member; cases member) stagedOnTime
  refine ⟨(.Taken, []), after, [.release t n true], native, ?_, ?_, finalOnTime, ?_⟩
  · simpa only [form, t, n, nameEq, release] using finalRel
  · intro e member time actual
    obtain rfl := List.mem_singleton.mp member
    exact (Option.some.inj actual).symm
  · simpa only [form, t, n, nameEq] using finalRecords

/-- Prepare the same early CLOSE trace after recording the application's RELEASE. -/
private theorem release_early_endpoint {l : List (CallsEv Msg)} {cs : Nat → List (Inc Msg)}
    {nm t : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg} {init : List (Inc Msg)}
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (matched : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l nm row inc)
    (last : cs nm = init ++ [inc])
    (times : ∀ ev ∈ toHostLog l, ∀ time, ev.time = some time → time ≤ t)
    (complete : TcpLayerTopFrameToListen.HandOffsComplete (toHostLog l))
    (phaseRead : phase inc.agreed inc.proto = .start ∨ phase inc.agreed inc.proto = .synSent)
    (stillEarly : lastAck inc.agreed inc.proto = false ∧ timeWait inc.agreed inc.proto = false)
    (live : connectionLive inc.agreed (entries inc.log) inc.start.isReopened = true)
    (notClosing : (entries inc.log).any Entry.closeCall = false) :
    let ev : Ev Msg := .entry (.user t .release)
    let released := TcpLayerTopFrame.Inc.appendOwn inc [ev]
    let host := toHostLog l ++ [.conn nm ⟨none, none, ev⟩]
    let record := fun n => if n = nm then init ++ [released] else cs n
    let tr := entries released.log
    let first := tr ++ [Entry.user t .close]
    let closed := first ++ [Entry.wire (.closed t .userClose)]
    HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig host record (tcpCookieTags cookieKey) ∧
    released.proto = inc.proto ∧
    ∃ net, network inc.pair = some net ∧ (∀ e ∈ released.own, e.Ok net) ∧
      EndpointTraceUntimed (tcpLocalConfigOf config.receive_bytes deviceMtu) key net 0 tcpEndpointConfig
        inc.agreed first inc.start.isReopened
          (hostStaleOffer host record nm released) (hostHandedOff host record nm released)
          (released.own.any Ev.isRebuilt) ∧
      EndpointTraceUntimed (tcpLocalConfigOf config.receive_bytes deviceMtu) key net 0 tcpEndpointConfig
        inc.agreed closed inc.start.isReopened
          (hostStaleOffer host record nm released) (hostHandedOff host record nm released)
          (released.own.any Ev.isRebuilt) ∧
      (queued inc.agreed (entries inc.log) = 0 →
        NoPendingEndpointObligations tcpEndpointConfig inc.agreed closed inc.start.isReopened (cookie := released.own.any Ev.isRebuilt)) ∧
      (0 < queued inc.agreed (entries inc.log) →
        EndpointTraceUntimed (tcpLocalConfigOf config.receive_bytes deviceMtu) key net 0 tcpEndpointConfig
          inc.agreed (closed ++ [.report t .closing]) inc.start.isReopened
          (hostStaleOffer host record nm released) (hostHandedOff host record nm released)
          (released.own.any Ev.isRebuilt) ∧
        NoPendingEndpointObligations tcpEndpointConfig inc.agreed
          (closed ++ [.report t .closing]) inc.start.isReopened (cookie := released.own.any Ev.isRebuilt)) := by
  intro ev released host record tr first closed
  obtain ⟨reads', obligations, _⟩ := release_call_reads reads matched last times complete
  have hostReads : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig host record (tcpCookieTags cookieKey) := by
    rw [toHostLog_append] at reads'
    exact reads'
  have original : nm ∈ names host := by
    rw [show host = toHostLog l ++ [_] from rfl, TcpLayerTopRecoverable.names_append]
    exact List.mem_append_left _ matched.in_names
  have member : released ∈ record nm := by simp [record]
  obtain ⟨net, netEq, own, trace⟩ := (hostReads.1 nm original).2.2.2.2.2.2.2.2 released member
  have entriesEq : tr = entries inc.log ++ [.user t .release] := TcpLayerTopFrame.appendOwn_entries inc _
  have protoEq : released.proto = inc.proto := by
    change proj tr = proj (entries inc.log)
    rw [entriesEq, TcpLayerTopHandshakeUserTrace.proj_snoc_user _ _ _ (by decide)]
  have eachTime : ∀ e ∈ tr, e.time ≤ t := by
    apply entries_time_le_of_host hostReads original member
    intro ev member time stamp
    change ev ∈ toHostLog l ++ [_] at member
    rcases List.mem_append.1 member with old | new
    · exact times ev old time stamp
    · obtain rfl := List.mem_singleton.1 new
      cases stamp
      exact Nat.le_refl _
  have stillLive : connectionLive inc.agreed tr inc.start.isReopened = true := by
    rw [entriesEq]
    unfold connectionLive
    rw [List.any_append, TcpLayerTopHandshakeUserTrace.proj_snoc_user _ _ _ (by decide)]
    simpa only [connectionLive, List.any_cons, List.any_nil, show Entry.openCall (.user t .release : Entry Msg) = false from rfl,
      Bool.or_false] using live
  have noClose : tr.any Entry.closeCall = false := by rw [entriesEq, List.any_append, notClosing]; rfl
  have noAbort : tr.any Entry.abortCall = false := by rw [entriesEq, List.any_append, matched.no_abort_call]; rfl
  have queueEq : queued inc.agreed tr = queued inc.agreed (entries inc.log) := by
    unfold queued
    rw [entriesEq, TcpLayerTopHandshakeStatusSet.sentNew_snoc_status_or_setting]
    simp [written, sendStream, List.filterMap_append]
  obtain ⟨closeTrace, endTrace, noReport, report⟩ :=
    endpoint_close_early_steps (tcpLocalConfigOf config.receive_bytes deviceMtu) key net 0 tcpEndpointConfig
      inc.agreed tr inc.start.isReopened t trace (by exact_flag obligations) eachTime
      (by rw [show proj tr = inc.proto from protoEq]; exact matched.not_ended)
      (by rw [show proj tr = inc.proto from protoEq]; exact matched.not_awaiting_rst)
      (by rw [show proj tr = inc.proto from protoEq]; exact matched.not_pending_abort)
      (by rw [show proj tr = inc.proto from protoEq]; exact phaseRead)
      (by rw [show proj tr = inc.proto from protoEq]; exact stillEarly.1)
      (by rw [show proj tr = inc.proto from protoEq]; exact stillEarly.2)
      stillLive noClose noAbort
  exact ⟨hostReads, protoEq, net, netEq, own, closeTrace, endTrace,
    fun h => noReport (queueEq ▸ h), fun h => report (queueEq ▸ h)⟩

/-- Append the early CLOSE and its closed observation to the selected release record. -/
private theorem release_early_reads {l : List (CallsEv Msg)} {cs : Nat → List (Inc Msg)}
    {nm t : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg} {init : List (Inc Msg)}
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (matched : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l nm row inc)
    (last : cs nm = init ++ [inc])
    (times : ∀ ev ∈ toHostLog l, ∀ time, ev.time = some time → time ≤ t)
    (complete : TcpLayerTopFrameToListen.HandOffsComplete (toHostLog l))
    (phaseRead : phase inc.agreed inc.proto = .start ∨ phase inc.agreed inc.proto = .synSent)
    (stillEarly : lastAck inc.agreed inc.proto = false ∧ timeWait inc.agreed inc.proto = false)
    (live : connectionLive inc.agreed (entries inc.log) inc.start.isReopened = true)
    (notClosing : (entries inc.log).any Entry.closeCall = false)
    (report : Bool)
    (hasQueued : if report then 0 < queued inc.agreed (entries inc.log)
      else queued inc.agreed (entries inc.log) = 0) :
    let wire : CallsEv Msg := .host (.conn nm ⟨none, none, .entry (.wire (.closed t .userClose))⟩)
    let es := [.release t nm true, wire] ++ if report then [.queueReport nm t .closing] else []
    let log : List (Ev Msg) := [.entry (.user t .release), .entry (.user t .close),
      .entry (.wire (.closed t .userClose))] ++ if report then [.entry (.report t .closing)] else []
    let next := TcpLayerTopFrame.Inc.appendOwn inc log
    let records := fun n => if n = nm then init ++ [next] else cs n
    HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog (l ++ es)) records (tcpCookieTags cookieKey) ∧
    next.proto = inc.proto ++ [.closeRequested t, .closed t .userClose] ∧
    ∃ net, network inc.pair = some net ∧
      EndpointTraceUntimed (tcpLocalConfigOf config.receive_bytes deviceMtu) key net 0 tcpEndpointConfig
        inc.agreed (entries next.log) inc.start.isReopened
        (hostStaleOffer (toHostLog (l ++ es)) records nm next)
        (hostHandedOff (toHostLog (l ++ es)) records nm next) (next.own.any Ev.isRebuilt) ∧
      NoPendingEndpointObligations tcpEndpointConfig inc.agreed (entries next.log) inc.start.isReopened (cookie := inc.own.any Ev.isRebuilt) := by
  intro wire es log next records
  obtain ⟨afterRelease, keptProto, net, networkEq, releaseOwn, closeTrace, endTrace, noReport, queueReport⟩ :=
    release_early_endpoint reads matched last times complete phaseRead stillEarly live notClosing
  let release : Ev Msg := .entry (.user t .release)
  let close : Ev Msg := .entry (.user t .close)
  let closed : Ev Msg := .entry (.wire (.closed t .userClose))
  let r0 := TcpLayerTopFrame.Inc.appendOwn inc [release]
  let r1 := TcpLayerTopRecoverable.extendLast r0 close
  let r2 := TcpLayerTopRecoverable.extendLast r1 closed
  let c0 := fun n => if n = nm then init ++ [r0] else cs n
  let c1 := TcpLayerTopRecoverable.csSnoc c0 nm init r0 close
  let c2 := TcpLayerTopRecoverable.csSnoc c1 nm init r1 closed
  let L0 := toHostLog l ++ [.conn nm ⟨none, none, release⟩]
  let L1 := L0 ++ [.conn nm ⟨none, none, close⟩]
  let L2 := L1 ++ [.conn nm ⟨none, none, closed⟩]
  have read0 : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig L0 c0 (tcpCookieTags cookieKey) := afterRelease
  have names0 : nm ∈ names L0 := by
    dsimp only [L0]
    rw [TcpLayerTopRecoverable.names_append]; exact List.mem_append_left _ matched.in_names
  have names1 : nm ∈ names L1 := by
    dsimp only [L1]
    rw [TcpLayerTopRecoverable.names_append]; exact List.mem_append_left _ names0
  have names2 : nm ∈ names L2 := by
    dsimp only [L2]
    rw [TcpLayerTopRecoverable.names_append]; exact List.mem_append_left _ names1
  have snocTimes (L : List (HostEv Msg)) (e : Ev Msg) (atTime : e.time = some t)
      (old : ∀ ev ∈ L, ∀ time, ev.time = some time → time ≤ t) :
      ∀ ev ∈ L ++ [.conn nm ⟨none, none, e⟩], ∀ time, ev.time = some time → time ≤ t := by
    intro ev member time stamp
    rcases List.mem_append.1 member with before | single
    · exact old ev before time stamp
    · obtain rfl := List.mem_singleton.1 single
      exact Nat.le_of_eq (Option.some.inj (stamp.symm.trans atTime))
  have time0 := snocTimes (toHostLog l) release rfl times
  have time1 := snocTimes L0 close rfl time0
  have time2 := snocTimes L1 closed rfl time1
  have r1Entry : entries r1.log = entries r0.log ++ [.user t .close] := entries_extendLast_entry _ _
  have r2Entry : entries r2.log = entries r1.log ++ [.wire (.closed t .userClose)] := entries_extendLast_entry _ _
  have r1Proto : r1.proto = inc.proto ++ [.closeRequested t] := by
    change proj (entries r1.log) = _
    rw [r1Entry, proj_snoc_close_user, show proj (entries r0.log) = inc.proto from keptProto]
  have r2Proto : r2.proto = inc.proto ++ [.closeRequested t, .closed t .userClose] := by
    change proj (entries r2.log) = _
    rw [r2Entry, proj_snoc_closed, show proj (entries r1.log) = _ from r1Proto, List.append_assoc]
    rfl
  have ended2 : ended r2.proto = true := by
    change ended (proj (entries r2.log)) = true
    rw [r2Entry, proj_snoc_closed]
    exact ended_snoc_closed _ _ _
  have addOwn (c : Inc Msg) (e : Ev Msg) (entry : e.Ok net) (own : ∀ x ∈ c.own, x.Ok net) :
      ∀ x ∈ (TcpLayerTopRecoverable.extendLast c e).own, x.Ok net := by
    intro x member
    rcases List.mem_append.1 member with before | added
    · exact own x before
    · obtain rfl := List.mem_singleton.1 added
      exact entry
  have own1 := addOwn r0 close trivial releaseOwn
  have own2 := addOwn r1 closed trivial own1
  have good1Before : r1.Ok (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (hostStaleOffer L0 c0 nm r0) (hostHandedOff L0 c0 nm r0) :=
    ⟨net, networkEq, own1, by rw [r1Entry]; exact_flag closeTrace⟩
  have good2Before : r2.Ok (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (hostStaleOffer L0 c0 nm r0) (hostHandedOff L0 c0 nm r0) :=
    ⟨net, networkEq, own2, by rw [r2Entry, r1Entry]; exact_flag endTrace⟩
  have last0 : c0 nm = init ++ [r0] := by simp [c0]
  have complete0 : TcpLayerTopFrameToListen.HandOffsComplete L0 := by
    apply TcpLayerTopFrameToListen.handOffsComplete_append_safe complete
    intro n x u member same
    obtain ⟨_, rfl⟩ := HostEv.conn.inj (List.mem_singleton.mp member)
    dsimp only [release] at same
    cases same
  have good1 := TcpLayerTopRecoverable.incOk_snoc_no_receive read0 names0 last0
    ⟨none, none, close⟩ (by intro r m bad; simp [close, entries] at bad) complete0 good1Before
  have last1 : c1 nm = init ++ [r1] := by simp [c1, TcpLayerTopRecoverable.csSnoc, r1]
  have last2 : c2 nm = init ++ [r2] := by simp [c2, TcpLayerTopRecoverable.csSnoc, r2]
  have r0Live : ended r0.proto = false := by rw [keptProto]; exact matched.not_ended
  have r1Live : ended r1.proto = false := by rw [r1Proto, ended_snoc_closeRequested]; exact matched.not_ended
  have beforeClosed : phase r0.agreed r1.proto = phase r0.agreed r0.proto := by
    rw [r1Proto, keptProto, phase_snoc_closeRequested]
  have read1 : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig L1 c1 (tcpCookieTags cookieKey) := by
    exact TcpLayerTopRecoverable.hostReads_snoc read0 names0 last0 ⟨none, none, close⟩ time0 rfl
      (tagOk_none r0.pair (.user t .close) rfl rfl rfl) rfl rfl (fun _ _ => trivial)
      (fun endNow => by change ended r1.proto = true at endNow; rw [r1Live] at endNow; cases endNow)
      (stateOf_same_phase_tcbs init r0 close _ beforeClosed r1Live r0Live
        (fun _ _ _ _ h => by dsimp only [close] at h; cases h) (fun _ _ h => by dsimp only [close] at h; cases h))
      complete0 (by intro u same; dsimp only [close] at same; cases same)
      (TcpLayerTopRecoverable.HandoffIssChange.of_eq (by
        change (sndState inc.agreed r1.proto).iss = (sndState inc.agreed r0.proto).iss
        rw [r1Proto, keptProto, sndState_snoc_closeRequested]))
      good1 (incReopens_extendLast_closeAbort read0 names0 last0 time0 rfl
        (fun _ _ h => by dsimp only [close] at h; cases h) (fun _ h => by dsimp only [close] at h; cases h)
        (by change (sndState inc.agreed r1.proto).iss = (sndState inc.agreed r0.proto).iss
            rw [r1Proto, keptProto, sndState_snoc_closeRequested]) good1)
  have complete1 : TcpLayerTopFrameToListen.HandOffsComplete L1 := by
    apply TcpLayerTopFrameToListen.handOffsComplete_append_safe complete0
    intro n x u member same
    obtain ⟨_, rfl⟩ := HostEv.conn.inj (List.mem_singleton.mp member)
    dsimp only [close] at same
    cases same
  have carry {suffix : List (HostEv Msg)} {tailEntries : List (Ev Msg)}
      {after : Inc Msg} {afterRecords : Nat → List (Inc Msg)}
      (extension : TcpLayerTopTimersTickReads.extendMany r0 tailEntries = after)
      (afterLast : afterRecords nm = init ++ [after])
      (other : ∀ n, n ≠ nm → afterRecords n = c0 n)
      (noReceive : ∀ r m, Entry.received r m ∉ entries tailEntries)
      (ordinary : ∀ n x u, HostEv.conn n x ∈ suffix → x.ev ≠ .entry (.wire (.closed u .handOff)))
      (before : after.Ok (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
        (hostStaleOffer L0 c0 nm r0) (hostHandedOff L0 c0 nm r0)) :
      after.Ok (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
        (hostStaleOffer (L0 ++ suffix) afterRecords nm after)
        (hostHandedOff (L0 ++ suffix) afterRecords nm after) := by
    subst after
    have length : (subLog nm L0).length = TcpLayerTopRecoverable.total init + r0.own.length := by
      have flat := congrArg List.length (read0.1 nm names0).ownEvents
      rw [last0] at flat
      simpa [TcpLayerTopRecoverable.total] using flat
    have frame (i n : Nat) :
        (current (afterRecords n) (subLog n (L0.take i)).length).map TcpLayerTopRecoverable.key =
        (current (c0 n) (subLog n (L0.take i)).length).map TcpLayerTopRecoverable.key := by
      by_cases named : n = nm
      · subst n
        rw [afterLast, last0]
        apply TcpLayerTopTimersTickReads.current_key_extendMany
        rw [← length]
        exact TcpLayerTopRecoverable.subLog_take_length_le nm L0 i
      · rw [other n named]
    exact TcpLayerTopRecoverable.incOk_extendOwn_no_receive last0 afterLast (read0.1 nm names0)
      rfl rfl rfl rfl rfl noReceive complete0
      (by intro j donor x u y outside found closes paired
          rw [List.getElem?_append_right outside] at found
          exact (ordinary donor x u (List.mem_of_getElem? found) closes).elim)
      frame before
  have good2 : r2.Ok (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (hostStaleOffer L2 c2 nm r2) (hostHandedOff L2 c2 nm r2) := by
    have result := carry (suffix := [HostEv.conn nm ⟨none, none, close⟩, HostEv.conn nm ⟨none, none, closed⟩])
      (tailEntries := [close, closed])
      (by simp [TcpLayerTopTimersTickReads.extendMany, r1, r2, TcpLayerTopRecoverable.extendLast, List.append_assoc])
      last2 (by intro n named; simp [c2, c1, TcpLayerTopRecoverable.csSnoc, named])
      (by intro r m bad; simp [close, closed, entries] at bad)
      (by intro donor x u member closes
          simp only [List.mem_cons, List.not_mem_nil, or_false] at member
          rcases member with equal | equal <;>
            obtain ⟨_, rfl⟩ := HostEv.conn.inj equal <;>
            dsimp only [close, closed] at closes <;> cases closes)
      good2Before
    simpa only [L2, L1, List.append_assoc, List.singleton_append] using result
  have read2 : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig L2 c2 (tcpCookieTags cookieKey) := by
    exact TcpLayerTopRecoverable.hostReads_snoc read1 names1 last1 ⟨none, none, closed⟩ time1 rfl
      (tagOk_none r1.pair (.wire (.closed t .userClose)) rfl rfl rfl) rfl rfl (fun _ _ => trivial)
      (fun _ => nextStart_of_closed r1 t .userClose (by decide))
      (fun pair held => by rw [stateOf_end_tcbs_empty init r1 closed _ ended2] at held; cases held)
      complete1 (by intro u same; dsimp only [closed] at same; cases same)
      (TcpLayerTopRecoverable.HandoffIssChange.of_eq (by
        change (sndState inc.agreed r2.proto).iss = (sndState inc.agreed r1.proto).iss
        rw [show r2.proto = r1.proto ++ [.closed t .userClose] by
          change proj (entries r2.log) = _
          rw [r2Entry, proj_snoc_closed]
          rfl, sndState_snoc_closed]))
      good2 (incReopens_extendLast_closeAbort read1 names1 last1 time1 rfl
        (fun _ _ h => by dsimp only [closed] at h; cases h) (fun _ h => by dsimp only [closed] at h; cases h)
        (by change (sndState inc.agreed r2.proto).iss = (sndState inc.agreed r1.proto).iss
            rw [show r2.proto = r1.proto ++ [.closed t .userClose] by
              change proj (entries r2.log) = _
              rw [r2Entry, proj_snoc_closed]
              rfl, sndState_snoc_closed]) good2)
  cases report with
  | false =>
    have same : next = r2 := by simp [next, log, r0, r1, r2, release, close, closed,
      TcpLayerTopFrame.Inc.appendOwn, TcpLayerTopRecoverable.extendLast, List.append_assoc]
    rw [same]
    have exactRecords : records = c2 := by
      funext n
      by_cases here : n = nm <;>
        simp [records, c2, c1, c0, TcpLayerTopRecoverable.csSnoc, here, same, r2]
    refine ⟨?_, r2Proto, net, networkEq, ?_, ?_⟩
    · rw [exactRecords]
      simpa only [es, wire, toHostLog_append, toHostLog, L2, L1, L0, release, close, closed,
        Bool.false_eq_true, ↓reduceIte, List.append_nil, List.append_assoc, List.singleton_append,
        List.cons_append, List.nil_append] using read2
    · obtain ⟨net', netRead, _, tr⟩ := good2
      have sameNet : net' = net := Option.some.inj (netRead.symm.trans networkEq)
      subst net'
      rw [show r2.agreed = inc.agreed from rfl, show r2.start = inc.start from rfl] at tr
      rw [exactRecords]
      simpa only [es, wire, toHostLog_append, toHostLog, L2, L1, L0, release, close, closed,
        Bool.false_eq_true, ↓reduceIte, List.append_nil, List.append_assoc, List.singleton_append,
        List.cons_append, List.nil_append] using tr
    · rw [r2Entry, r1Entry]; exact_flag noReport hasQueued
  | true =>
    let closing : Ev Msg := .entry (.report t .closing)
    let r3 := TcpLayerTopRecoverable.extendLast r2 closing
    have same : next = r3 := by simp [next, log, r0, r1, r2, r3, release, close, closed, closing,
      TcpLayerTopFrame.Inc.appendOwn, TcpLayerTopRecoverable.extendLast, List.append_assoc]
    have r3Entry : entries r3.log = entries r2.log ++ [.report t .closing] := entries_extendLast_entry _ _
    have r3Proto : r3.proto = r2.proto := by
      change proj (entries r3.log) = proj (entries r2.log)
      rw [r3Entry, TcpLayerTopCloseUserRfc.proj_snoc_report]
    obtain ⟨trace, pending⟩ := queueReport hasQueued
    have good3Before : r3.Ok (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
        (hostStaleOffer L0 c0 nm r0) (hostHandedOff L0 c0 nm r0) :=
      ⟨net, networkEq, addOwn r2 closing trivial own2, by rw [r3Entry, r2Entry, r1Entry]; exact_flag trace⟩
    let c3 := TcpLayerTopRecoverable.csSnoc c2 nm init r2 closing
    let L3 := L2 ++ [HostEv.conn nm ⟨none, none, closing⟩]
    have complete2 : TcpLayerTopFrameToListen.HandOffsComplete L2 := by
      apply TcpLayerTopFrameToListen.handOffsComplete_append_safe complete1
      intro n x u member same
      obtain ⟨_, rfl⟩ := HostEv.conn.inj (List.mem_singleton.mp member)
      dsimp only [closed] at same
      cases same
    have good3 : r3.Ok (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
        (hostStaleOffer L3 c3 nm r3) (hostHandedOff L3 c3 nm r3) := by
      have result := carry (suffix := [HostEv.conn nm ⟨none, none, close⟩,
        HostEv.conn nm ⟨none, none, closed⟩, HostEv.conn nm ⟨none, none, closing⟩])
        (tailEntries := [close, closed, closing])
        (by simp [TcpLayerTopTimersTickReads.extendMany, r1, r2, r3,
          TcpLayerTopRecoverable.extendLast, List.append_assoc])
        (show c3 nm = init ++ [r3] by simp [c3, TcpLayerTopRecoverable.csSnoc, r3])
        (by intro n named; simp [c3, c2, c1, TcpLayerTopRecoverable.csSnoc, named])
        (by intro r m bad; simp [close, closed, closing, entries] at bad)
        (by intro donor x u member closes
            simp only [List.mem_cons, List.not_mem_nil, or_false] at member
            rcases member with equal | equal | equal <;>
              obtain ⟨_, rfl⟩ := HostEv.conn.inj equal <;>
              dsimp only [close, closed, closing] at closes <;> cases closes)
        good3Before
      simpa only [L3, L2, L1, List.append_assoc, List.singleton_append] using result
    have ended3 : ended r3.proto = true := r3Proto ▸ ended2
    have read3 := TcpLayerTopRecoverable.hostReads_snoc read2 names2 last2 ⟨none, none, closing⟩ time2 rfl
      (tagOk_none r2.pair (.report t .closing) rfl rfl rfl) rfl rfl (fun _ _ => trivial)
      (fun _ => by unfold nextStart; rw [show r3.toConn.proto = r3.proto from rfl,
        r3Proto, r2Proto, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]; rfl)
      (fun pair held => by rw [stateOf_end_tcbs_empty init r2 closing _ ended3] at held; cases held)
      complete2 (by intro u same; dsimp only [closing] at same; cases same)
      (TcpLayerTopRecoverable.HandoffIssChange.of_eq (by
        change (sndState inc.agreed r3.proto).iss = (sndState inc.agreed r2.proto).iss
        rw [r3Proto]))
      good3 (incReopens_extendLast_closeAbort read2 names2 last2 time2 rfl
        (fun _ _ h => by dsimp only [closing] at h; cases h) (fun _ h => by dsimp only [closing] at h; cases h)
        (by change (sndState inc.agreed r3.proto).iss = (sndState inc.agreed r2.proto).iss; rw [r3Proto]) good3)
    have exactRecords : records = TcpLayerTopRecoverable.csSnoc c2 nm init r2 closing := by
      funext n
      by_cases here : n = nm <;> simp [records, c2, c1, c0, TcpLayerTopRecoverable.csSnoc, here, same, r3]
    refine ⟨?_, same ▸ r3Proto.trans r2Proto, net, networkEq, ?_, ?_⟩
    · rw [exactRecords]
      simpa only [es, wire, toHostLog_append, toHostLog, L2, L1, L0, release, close, closed, closing,
        ↓reduceIte, List.append_nil, List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] using read3
    · obtain ⟨net', netRead, _, tr⟩ := good3
      have sameNet : net' = net := Option.some.inj (netRead.symm.trans networkEq)
      subst net'
      rw [show r3.agreed = inc.agreed from rfl, show r3.start = inc.start from rfl] at tr
      rw [same, exactRecords]
      simpa only [c3, es, wire, toHostLog_append, toHostLog, L3, L2, L1, L0, release, close, closed,
        closing, ↓reduceIte, List.append_nil, List.append_assoc, List.singleton_append,
        List.cons_append, List.nil_append] using tr
    · rw [same, r3Entry, r2Entry, r1Entry]; exact (by exact_flag pending)

private def earlyReleaseRow (row : conn.Conn Bf Rn) (clock : U64) (clear report : Bool) :
    conn.Conn Bf Rn :=
  { TcpLayerTopCloseSpec.closedRow { row with
      now := clock
      send_buffer := if clear then { row.send_buffer with start := 0#usize, len := 0#usize }
        else row.send_buffer
      reports := if report then { row.reports with close := .Closing, pending := true }
        else row.reports } with orphaned := true }

private theorem early_release_slot
    {cs cs' : Nat → List (Inc Msg)} {l l' : List (CallsEv Msg)} {clock : U64} {ro ao : Bool}
    {i : Usize} {row : conn.Conn Bf Rn} {clear report : Bool}
    (old : SlotInv laws config key cookieKey deviceMtu cs l clock ro ao i row)
    (window : row.recv.edge.val - row.recv.next.val ≤ 1073741824) :
    let next := earlyReleaseRow row clock clear report
    SlotInv laws config key cookieKey deviceMtu cs' l' clock (ro || next.reports.pending) ao i next := by
  intro next
  have sendStorage : next.send_buffer.storage = row.send_buffer.storage := by
    cases clear <;> rfl
  have sendRing : RingWf (bufLaw laws) next.send_buffer := by
    cases clear
    · exact old.slot_wf.send_ring
    · exact TcpLayerTopTimersTickCloseRow.ringWf_cleared old.slot_wf.send_ring
  exact TcpLayerTopTimersTickCloseSlot.slotInv_closed_of_challenge_count (row1 := next) old window rfl (Nat.le_refl _)
    (fun h => (Bool.or_eq_false_iff.mp h).2) old.advice_owed_sound
    (TcpLayerTopTimersTickCloseSlot.coldMaskSound_closed rfl
      (fun cold => old.cold_mask_sound.1 (TcpLayerTopTimersTickCloseRow.coldTx_close_row
        cold rfl rfl rfl rfl rfl rfl rfl (Nat.le_refl _) rfl))
      (fun cold => old.cold_mask_sound.2 (TcpLayerTopTimersTickCloseRow.coldRx_close_row
        cold rfl rfl (Nat.le_refl _) rfl rfl rfl rfl rfl rfl)))
    rfl sendStorage rfl rfl old.slot_wf.recv_ring sendRing old.slot_wf.sack_board old.slot_wf.early_runs
    rfl rfl rfl old.slot_wf.challenge_le rfl rfl rfl rfl rfl rfl
    rfl rfl (TcpLayerTopCloseHelpers.coldMask_clear_deferred_iw _).1 rfl rfl rfl rfl

private theorem early_release_frame
    {before after : Tcp M Bf Rn Rw Ow} {L : List (CallsEv Msg)} {h : List LayerEv}
    {cs : Nat → List (Inc Msg)} {row : conn.Conn Bf Rn} {t : Nat}
    {inc : Inc Msg} {init : List (Inc Msg)} {placed : Rw}
    (nm : fictionet_interface_streams.tcp.TcpName) (data : Slice U8) (clear report : Bool)
    (rel0 : TcpTopRel mem laws config key cookieKey deviceMtu before L h)
    (reads0 : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog L) cs (tcpCookieTags cookieKey))
    (rows0 : RowsInv mem laws config key cookieKey deviceMtu before cs L)
    (nb0 : NotBeforeInv deviceMtu mem laws before cs L) (due0 : DueInv deviceMtu mem laws before cs L)
    (slot0 : SlotSome mem before nm.row row) (notClosed : row.state ≠ .Closed)
    (hn : slotRecordId nm.row row = tcpNameId nm) (ht : before.clock.val = t)
    (last : (cs (slotRecordId nm.row row)).getLast? = some inc)
    (matched : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) L (slotRecordId nm.row row) row inc)
    (initEq : cs (slotRecordId nm.row row) = init ++ [inc])
    (window : row.recv.edge.val - row.recv.next.val ≤ 1073741824)
    (phaseRead : phase inc.agreed inc.proto = .start ∨ phase inc.agreed inc.proto = .synSent)
    (stillEarly : lastAck inc.agreed inc.proto = false ∧ timeWait inc.agreed inc.proto = false)
    (live : connectionLive inc.agreed (entries inc.log) inc.start.isReopened = true)
    (noClose : (entries inc.log).any Entry.closeCall = false)
    (queue : if report then 0 < queued inc.agreed (entries inc.log)
      else queued inc.agreed (entries inc.log) = 0)
    (update : TcpLayerTopTimersTickFrame.SlotUpdate mem before after nm.row
      (earlyReleaseRow row before.clock clear report))
    (afterEq : after = { before with
      rows := placed
      reports_owed := before.reports_owed || (earlyReleaseRow row before.clock clear report).reports.pending }) :
    let n := slotRecordId nm.row row
    let wire : CallsEv Msg := .host (.conn n ⟨none, none, .entry (.wire (.closed t .userClose))⟩)
    let tail := wire :: if report then [.queueReport n t .closing] else []
    let es := .release t n true :: tail
    TcpTopRel mem laws config key cookieKey deviceMtu after (L ++ es)
      (h ++ [.above (.call (.Release nm, data)), .up (.answer (.Taken, []))]) ∧
    (∀ e ∈ es, e.time = some t) ∧ OnTime (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)) L es t t ∧
    TcpLayerTopRowsInvPlus.RecordsStep mem laws config key cookieKey deviceMtu before cs after (L ++ es) := by
  intro n wire tail es
  let next := earlyReleaseRow row before.clock clear report
  let old := slotInv_of_invs rel0.clock_inv rel0.host_queue rows0 nb0 due0 slot0
  have member := List.mem_of_getLast? last
  have times : ∀ ev ∈ toHostLog L, ∀ time, ev.time = some time → time ≤ t := by
    rw [← ht]
    exact rel0.clock_inv.host_time_le
  let suffix : List (Ev Msg) := [.entry (.user t .release), .entry (.user t .close),
    .entry (.wire (.closed t .userClose))] ++ if report then [.entry (.report t .closing)] else []
  let record := TcpLayerTopFrame.Inc.appendOwn inc suffix
  let records := fun j => if j = n then init ++ [record] else cs j
  obtain ⟨reads1, proto, net, netEq, trace, pending⟩ :=
    release_early_reads reads0 matched initEq times rows0.handOffs_complete phaseRead stillEarly live noClose report queue
  have reads1 : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog (L ++ es)) records (tcpCookieTags cookieKey) := reads1
  have proto : record.proto = inc.proto ++ [.closeRequested t, .closed t .userClose] := proto
  let tags : List (Tagged Msg) := suffix.map (fun e => ⟨none, none, e⟩)
  have hostLog : toHostLog es = tags.map (HostEv.conn n) := by
    cases showReport : report <;> simp [es, tail, wire, tags, suffix, showReport, toHostLog]
  have tagCases (x : Tagged Msg) (hx : x ∈ tags) :
      x.ev = .entry (.user t .release) ∨ x.ev = .entry (.user t .close) ∨
      x.ev = .entry (.wire (.closed t .userClose)) ∨ x.ev = .entry (.report t .closing) := by
    obtain ⟨event, inSuffix, rfl⟩ := List.mem_map.mp hx
    cases report
    · simp only [suffix, Bool.false_eq_true, ↓reduceIte, List.append_nil, List.mem_cons,
        List.not_mem_nil, or_false] at inSuffix
      exact inSuffix.imp_right (Or.imp_right Or.inl)
    · simpa only [suffix, ↓reduceIte, List.cons_append, List.nil_append, List.mem_cons,
        List.not_mem_nil, or_false] using inSuffix
  have tailCases (e : CallsEv Msg) (inTail : e ∈ tail) :
      e = wire ∨ e = .queueReport n t .closing := by
    cases showReport : report <;> simp [tail, showReport] at inTail
    · exact Or.inl inTail
    · exact inTail
  have stepCases (e : CallsEv Msg) (member : e ∈ es) :
      e = .release t n true ∨ e = wire ∨ e = .queueReport n t .closing :=
    (List.mem_cons.1 member).imp_right (tailCases e)
  have times1 : ∀ e ∈ es, e.time = some t := by
    intro e member
    rcases stepCases e member with rfl | rfl | rfl <;> rfl
  have observed := release_log_observation nm data rel0.kept (tail := tail) (t := t)
    (by intro e member; rcases tailCases e member with rfl | rfl <;> exact ⟨rfl, rfl, rfl, rfl⟩)
    (by
      intro e member at_ feedback
      rcases tailCases e member with rfl | rfl
      · intro eq; dsimp only [wire] at eq; cases eq
      · intro eq; cases eq)
  have observed : TcpLayerTopTimersTickFrameLog.SlotLogObservation config.receive_bytes key cookieKey deviceMtu L es
      (h ++ [.above (.call (.Release nm, data)), .up (.answer (.Taken, []))]) := by
    rw [show es = .release t n true :: tail from rfl, show n = tcpNameId nm from hn]
    exact observed
  have reportNone := old.live_no_close_report notClosed
  have reports : rowPendingReports next =
      if report then .closing :: rowPendingReports row else rowPendingReports row := by
    cases showReport : report <;> simp [next, earlyReleaseRow, rowPendingReports, reportNone, showReport]
  have endPending : next.reports.pending = true ↔ rowPendingReports next ≠ [] := by
    rw [reports]
    cases showReport : report
    · obtain ⟨_, _, _, pendingMatches, _⟩ := rel0.host_queue.pending_reports_match
      simpa [next, earlyReleaseRow, showReport] using pendingMatches nm.row row slot0
    · simp [next, earlyReleaseRow, showReport]
  have ended : ended record.proto = true := by
    rw [proto, show [Event.closeRequested t, .closed t .userClose] =
      [Event.closeRequested t] ++ [.closed t .userClose] from rfl, ← List.append_assoc]
    exact ended_snoc_closed _ _ _
  have protoSnoc : record.proto = (inc.proto ++ [.closeRequested t]) ++ [.closed t .userClose] := by
    rw [proto, List.append_assoc]
    rfl
  have keepOther : ∀ j, j ≠ n → records j = cs j := by
    intro j other
    simp [records, other]
  have keepName : records n = init ++ [record] := by simp [records]
  have result := TcpLayerTopTimersTickFrameLog.rel_of_slot_update_log
    (xs := tags) (recordsFit := fun result => result = records)
    (stillReopen := fun nonclosed => (nonclosed rfl).elim)
    (ordinary := by
      intro i tag t present impossible
      rw [hostLog] at present
      obtain ⟨x, member, same⟩ := List.mem_map.mp present
      obtain rfl := (HostEv.conn.inj same).2
      rcases tagCases x member with equal | equal | equal | equal <;>
        rw [equal] at impossible <;> cases impossible)
    rel0 slot0 update
    (by intro owed; rw [afterEq]; simp [owed]) (by rw [afterEq]; exact id)
    rfl rfl rfl (Or.inl rfl) notClosed (Or.inr rfl) (fun nonclosed => (nonclosed rfl).elim)
    hostLog
    (by
      rw [hostLog]; apply NoWireClose.taggedList
      intro x hx at_
      rcases tagCases x hx with equal | equal | equal | equal <;> rw [equal] <;>
        (intro impossible; cases impossible))
    (by
      rw [hostLog]; apply NoRttClearLog.taggedList
      intro x hx at_
      rcases tagCases x hx with equal | equal | equal | equal <;> rw [equal] <;>
        (intro impossible; cases impossible))
    (by intro x hx; rcases tagCases x hx with equal | equal | equal | equal <;> rw [equal] <;> rfl)
    (by intro x hx; rw [ht]; rcases tagCases x hx with equal | equal | equal | equal <;> rw [equal] <;> rfl)
    observed (by rw [ht]; exact times1)
    (by intro _ st e member; rcases stepCases e member with rfl | rfl | rfl <;> rfl)
    (by
      intro prs read nodup own
      rw [reports]
      have oldAbsent : (n, Report.closing) ∉ prs := by
        intro added
        have inRow := (own .closing).mp added
        simp [rowPendingReports, reportNone] at inRow
      have splitOld (j : Nat) (r : Report) : (j, r) ∈ prs ↔
          ((j, r) ∈ prs ∧ j ≠ n) ∨ (j = n ∧ r ∈ rowPendingReports row) := by
        by_cases here : j = n
        · subst j; simpa using own r
        · simp [here]
      cases showReport : report
      · refine ⟨prs, ?_, nodup, splitOld⟩
        unfold pendingReports at read ⊢
        rw [pendingReportsFrom_append, read]
        simp [es, tail, wire, showReport, pendingReportsFrom, reportsStep]
      · refine ⟨prs ++ [(n, .closing)], ?_, ?_, ?_⟩
        · unfold pendingReports at read ⊢
          rw [pendingReportsFrom_append, read]
          simp [es, tail, wire, showReport, pendingReportsFrom, reportsStep, upsertReport_closing]
        · rw [List.nodup_append]
          refine ⟨nodup, List.nodup_singleton _, ?_⟩
          intro x hx y hy eq
          obtain rfl := List.mem_singleton.1 hy
          exact oldAbsent (eq ▸ hx)
        · intro j r
          change (j, r) ∈ prs ++ [(n, .closing)] ↔
            (((j, r) ∈ prs ∧ j ≠ n) ∨ (j = n ∧ r ∈ .closing :: rowPendingReports row))
          rw [List.mem_append, List.mem_singleton, Prod.mk.injEq, List.mem_cons]
          by_cases here : j = n
          · subst j
            have oldReport : (n, r) ∈ prs ↔ r ∈ rowPendingReports row := own r
            simp [oldReport, or_comm]
          · simp [here])
    endPending reads0 rows0 nb0 due0
    (by
      intro _
      refine ⟨records, record, reads1, keepOther, ?_, ?_, ?_, ?_, ?_, ?_,
        fun nonclosed => (nonclosed rfl).elim, rfl⟩
      · exact ⟨init, inc, initEq, keepName, rfl, rfl, rfl, rfl⟩
      · exact rows0.reopen_no_syn_data n matched.in_names inc member
      · intro listens
        unfold nextStart at listens
        rw [show record.toConn.proto = record.proto from rfl, protoSnoc,
          List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)] at listens
        cases listens
      · intro noCross
        have our : ourSyns record.proto = ourSyns inc.proto := by
          rw [protoSnoc, ourSyns_snoc_closed, ourSyns_snoc_closeRequested]
        have peer : peerSyns record.proto = peerSyns inc.proto := by
          rw [protoSnoc, peerSyns_snoc_nonrx _ _ (fun _ h => by cases h), peerSyns_snoc_closeRequested]
        have received : rxs record.proto = rxs inc.proto := by
          rw [proto]
          simp [rxs, List.filterMap_append, Event.rx?]
        unfold crossingSyns at noCross
        rw [our, received] at noCross
        rw [our, peer]
        exact rows0.all_syns_ws n matched.in_names inc member noCross
      · rw [afterEq]
        exact early_release_slot old window
      · intro _ timed
        exact ⟨ended, ⟨net, netEq, by rw [protoSnoc]; exact owedReplies_snoc_closed _ _ _ _,
          by rw [protoSnoc]; exact pendingAbort_snoc_closed _ _ _ _, fun _ => ended, (by exact_flag pending),
          fun _ => Or.inr ended, fun _ => ended, fun _ _ _ _ _ => Or.inr (Or.inr ended),
          fun _ _ _ _ _ _ _ => Or.inr ended⟩, timed ended⟩)
    (hdtw := fun _ _ nonclosed _ => (nonclosed rfl).elim)
  obtain ⟨related, found, readAfter, rowsAfter, nbAfter, dueAfter, _, rfl⟩ := result
  have logAfter : toHostLog (L ++ es) = toHostLog L ++ tags.map (HostEv.conn n) := by
    rw [toHostLog_append, hostLog]
  have nameBack : ∀ j, j ∈ names (toHostLog (L ++ es)) → j ∈ names (toHostLog L) := by
    intro j hj
    rw [logAfter, TcpLayerTopRecoverable.names_append] at hj
    rcases List.mem_append.1 hj with h | h
    · exact h
    · rw [TcpLayerTopTimersTickFrameLog.names_conns h]
      exact matched.in_names
  have onTime : OnTime (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)) L es t t := by
    apply onTime_of_close_abort_step rel0.clock_inv reads0 rows0 related.clock_inv related.host_queue
      readAfter rowsAfter (Nat.le_of_eq ht) (Nat.le_of_eq ((congrArg (fun time : U64 => time.val) update.clock).trans ht))
      ⟨slot0, notClosed, last, matched⟩ initEq keepName keepOther nameBack rfl
    · rintro j held c ⟨atSlot, active, last, agrees⟩
      rcases (TcpLayerTopTimersTickFrame.slot_cases update slot0 j held).1 atSlot with
        ⟨rfl, rfl⟩ | ⟨different, prior⟩
      · exact (active rfl).elim
      · have nameDifferent : slotRecordId j held ≠ n :=
          fun eq => different (TcpLayerTopTimersTickFrameLog.slotRecordId_eq_iff eq)
        rw [keepOther _ nameDifferent] at last
        exact Or.inr ⟨different, nameDifferent, prior, active, last,
          rmi_other_slot_back nameDifferent logAfter agrees⟩
    · refine Or.inr ⟨[.closeRequested t, .closed t .userClose], proto, ?_, ?_, by simp, ended⟩
      · intro v member rx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at member
        rcases member with rfl | rfl <;> (intro impossible; cases impossible)
      · intro v member
        simp only [List.mem_cons, List.not_mem_nil, or_false] at member
        rcases member with rfl | rfl <;> rfl
    · exact observed.noIcmp
  refine ⟨related, times1, onTime, records, readAfter, rowsAfter, nbAfter, dueAfter, ?_⟩
  intro previous
  exact TcpLayerTopRowsInvPlus.recordsInv_gone previous update.count update.other slot0 update.at_row
    (by change ¬ HasFourTuple .Closed; simp [HasFourTuple]) keepOther

/-- An early RELEASE closes the selected LISTEN or SYN-SENT row in one native write. -/
theorem call_release_early_records
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {row : conn.Conn Bf Rn}
    (now : U64) (nm : fictionet_interface_streams.tcp.TcpName) (data : Slice U8)
    (rel : TcpTopRel mem laws config key cookieKey deviceMtu s l h) {cs : Nat → List (Inc Msg)}
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (rows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (nb : NotBeforeInv deviceMtu mem laws s cs l) (due : DueInv deviceMtu mem laws s cs l)
    (slot : SlotSome mem s nm.row row) (owned : TcpEffect.ownsName row nm.generation)
    (empty : row.send.fin = .None) (early : row.state = .Listen ∨ row.state = .SynSent) :
    TcpLayerTopRowsInvPlus.CallOblRecords mem laws config key cookieKey deviceMtu s cs l h now (.Release nm, data) := by
  open TcpLayerStepClock in
  let clocks : List (CallsEv Msg) := if clockAt now > s.clock then [.clockTick (clockAt now).val] else []
  let L := l ++ clocks
  let before := TcpLayerStepClock.stepped s now
  obtain ⟨clock, sameRows, clockEq, time, rel0, reads0, rows0, nb0, due0, atClock, clockOnTime⟩ :=
    TcpLayerTopTimersReset.step_clock_rel_with_reads now rel reads rows nb due
  let t := (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now
  have ht : before.clock.val = t :=
    (congrArg (fun clock : U64 => clock.val) clockEq).trans time
  have slot0 : SlotSome mem before nm.row row := by
    obtain ⟨count, counted, index, read⟩ := slot
    exact ⟨count, by rw [sameRows]; exact counted, index,
      by rw [sameRows]; exact read⟩
  have notClosed : row.state ≠ .Closed := by
    rcases early with state | state <;> rw [state] <;> exact conn.State.noConfusion
  let n := slotRecordId nm.row row
  have hn : n = tcpNameId nm := by unfold n slotRecordId; rw [owned.1]
  have old := slotInv_of_invs rel0.clock_inv rel0.host_queue rows0 nb0 due0 slot0
  obtain ⟨inc, last, matched⟩ : ∃ inc, (cs n).getLast? = some inc ∧
      RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) L n row inc := by
    rcases early with listens | synSent
    · obtain ⟨_, c, last, matchedRow, _⟩ := old.slot_wf.listener listens
      exact ⟨c, last, matchedRow⟩
    · obtain ⟨c, last, matchedRow, _⟩ := (old.slot_wf.connected (by simp [HasFourTuple, synSent])).matched
      exact ⟨c, last, matchedRow⟩
  obtain ⟨init, initEq⟩ := List.getLast?_eq_some_iff.mp last
  have member := List.mem_of_getLast? last
  have oldTrace := ((reads0.1 n matched.in_names).2.2.2.2.2.2.2.2 inc member)
  have phaseRead : phase inc.agreed inc.proto = .start ∨ phase inc.agreed inc.proto = .synSent := by
    rw [matched.phase_eq]
    unfold rowPhase
    rcases early with listens | synSent
    · rw [listens]; exact Or.inl rfl
    · rw [synSent]; dsimp only; split
      · exact Or.inr rfl
      · exact Or.inl rfl
  have stillEarly : lastAck inc.agreed inc.proto = false ∧ timeWait inc.agreed inc.proto = false := by
    rcases early with listens | synSent
    · rw [(matched.listen_sync listens).2.2.1]
      exact ⟨rfl, rfl⟩
    · obtain ⟨tw, _, lastAck, _⟩ := matched.state_sync (by simp [HasFourTuple, synSent])
      rw [synSent] at tw lastAck
      exact ⟨lastAck, tw⟩
  have live : connectionLive inc.agreed (entries inc.log) inc.start.isReopened = true := by
    rcases early with listens | synSent
    · exact connectionLive_of_listening _ _ _ (matched.listen_sync listens).2.1
    · exact (matched.live_sync (by simp [HasFourTuple, synSent])).1
  have noClose : (entries inc.log).any Entry.closeCall = false := by
    rcases early with listens | synSent
    · apply List.any_eq_false.mpr
      intro e he
      have allowed := (matched.listen_sync listens).2.2.2.2.1 e he
      cases e with
      | user time call =>
        cases call <;> simp [Entry.closeCall]
        change UserCall.isSetting .close = true at allowed
        cases allowed
      | _ => simp [Entry.closeCall]
    · cases logged : (entries inc.log).any Entry.closeCall with
      | false => rfl
      | true => exact (((matched.fin_called_iff (by simp [HasFourTuple, synSent])).2 logged) empty).elim
  let clear := match row.state with | .SynSent => true | _ => false
  let report := clear && decide (0 < row.send_buffer.len.val)
  have queue : if report then 0 < queued inc.agreed (entries inc.log)
      else queued inc.agreed (entries inc.log) = 0 := by
    rcases early with listens | synSent
    · obtain ⟨_, _, _, trace⟩ := oldTrace
      simpa [report, clear, listens]
        using queued_zero_of_listen _ _ _ (userCallsStateOk_of_endpoint trace) (matched.listen_sync listens).2.1
    · have written := matched.written_eq (by simp [HasFourTuple, synSent])
      have sent := (old.pre_sync_clean.2.2 synSent).2.2.1
      have bound : max row.send.max.val (textStart row) = textStart row :=
        Nat.max_eq_right (sent.trans (Nat.le_max_right _ _))
      have length : queued inc.agreed (entries inc.log) = row.send_buffer.len.val := by
        unfold queued
        rw [written, bound]
        omega
      by_cases positive : 0 < row.send_buffer.len.val
      · simp [report, clear, synSent, length, positive]
      · simp [report, clear, synSent, length, positive, Nat.eq_zero_of_not_pos positive]
  let wire : CallsEv Msg := .host (.conn n ⟨none, none, .entry (.wire (.closed t .userClose))⟩)
  let tail := wire :: if report then [.queueReport n t .closing] else []
  let es := .release t n true :: tail
  let next := earlyReleaseRow row before.clock clear report
  let stamped : conn.Conn Bf Rn := { row with now := before.clock }
  obtain ⟨ans, closed, closeRun, _, _, _, closeListen, closeSynSent, _, _⟩ :=
    TcpLayerTopCloseSpec.close_spec mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst stamped
  have nativeRow : TcpEffect.releasedRow closed = next := by
    rcases early with listens | synSent
    · rw [(closeListen empty listens).2]
      simp [next, earlyReleaseRow, clear, report, listens, TcpEffect.releasedRow, TcpEffect.finWait2State, stamped]
    · rw [(closeSynSent empty synSent).2]
      simp [next, earlyReleaseRow, clear, report, synSent, TcpEffect.releasedRow, TcpEffect.finWait2State, stamped]
  have bump : (if TcpLayerStepClock.effNow s now > row.now then TcpLayerStepClock.effNow s now
      else row.now) = before.clock := by
    rw [← clockEq]
    split
    · rfl
    · have le : row.now.val ≤ before.clock.val := rel0.clock_inv.row_now_le nm.row row slot0
      rename_i notBefore
      have ge : ¬ row.now.val < before.clock.val := notBefore
      exact UScalar.eq_of_val_eq (by omega)
  obtain ⟨out, back, selected, _, liveName, installed⟩ :=
    TcpLayerTopDataSendRoom.named_mut_spec mem laws before nm
  have found : out = some row := by
    obtain ⟨_, _, _, read⟩ := slot0
    exact liveName row read notClosed owned
  subst out
  obtain ⟨nextRows, host, count, read⟩ := (installed row rfl).2 next
  let after : Tcp M Bf Rn Rw Ow :=
    { back (some next) with reports_owed := (back (some next)).reports_owed || next.reports.pending }
  have afterEq : after = { before with
      rows := nextRows
      reports_owed := before.reports_owed || next.reports.pending } := by
    dsimp only [after]
    rw [host]
  have update : TcpLayerTopTimersTickFrame.SlotUpdate mem before after nm.row next := by
    rw [afterEq]
    exact {
      clock := rfl, owed := rfl, owed_start := rfl, owed_len := rfl, key_eq := rfl, turn := rfl,
      deferred_mask := rfl, deferred_at := rfl, count := count,
      other := fun j different => (read j).trans (ite_eq_right different),
      at_row := (read nm.row).trans (ite_eq_left rfl) }
  have release := TcpEffect.Tcp.host_release_of_close (now := TcpLayerStepClock.effNow s now)
    selected (by rw [bump]; exact closeRun)
  rw [nativeRow, show before = { s with clock := TcpLayerStepClock.effNow s now }
    from TcpLayerStepClock.stepped_eq s now] at release
  rw [TcpLayerStepClock.stepped_eq] at clock
  have native := api_release s now nm data clock release

  have window : row.recv.edge.val - row.recv.next.val ≤ 1073741824 := by
    rcases early with listens | synSent
    · exact (old.pre_sync_clean.2.1 listens).2.2.2
    · exact (old.slot_wf.connected (by simp [HasFourTuple, synSent])).window_limit
  obtain ⟨related, times1, onTime, recordStep⟩ := early_release_frame nm data clear report
    rel0 reads0 rows0 nb0 due0 slot0 notClosed hn ht last matched initEq window
    phaseRead stillEarly live noClose queue update afterEq
  refine ⟨(.Taken, []), after, clocks ++ es, native, ?_, ?_, ?_, ?_⟩
  · simpa only [L, List.append_assoc] using related
  · intro e member time stamp
    rcases List.mem_append.1 member with tick | close
    · exact atClock e tick time stamp
    · change e.time = some time at stamp
      rw [times1 e close] at stamp
      exact (Option.some.inj stamp).symm
  · intro recovery
    simpa only [L, List.append_assoc] using onTime (clockOnTime recovery)

  · obtain ⟨afterCs, postReads, postRows, postBefore, postDue, records⟩ := recordStep
    simpa only [L, List.append_assoc] using
      (show TcpLayerTopRowsInvPlus.RecordsStep mem laws config key cookieKey deviceMtu s cs after (L ++ es) from
        ⟨afterCs, postReads, postRows, postBefore, postDue,
          fun old => records (TcpLayerTopRowsInvPlus.recordsInv_of_rows_eq old sameRows)⟩)

/-- Dispatch public RELEASE at the named row and use the close transition when it starts a close. -/
theorem call_release_records
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (nm : fictionet_interface_streams.tcp.TcpName) (data : Slice U8)
    (rel : TcpTopRel mem laws config key cookieKey deviceMtu s l h) {cs : Nat → List (Inc Msg)}
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (rows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (nb : NotBeforeInv deviceMtu mem laws s cs l) (due : DueInv deviceMtu mem laws s cs l) :
    TcpLayerTopRowsInvPlus.CallOblRecords mem laws config key cookieKey deviceMtu s cs l h now (.Release nm, data) := by
  by_cases live : ∃ row, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows nm.row =
      ok (some row) ∧ TcpEffect.namesLiveRow nm row
  · obtain ⟨row, read, named⟩ := live
    have slot := slot_of_row rel read
    by_cases refusal : row.send.fin ≠ .None ∨ TcpLayerTopCloseSpec.ClosingState row.state
    · have notListen : row.state ≠ .Listen := by
        intro listen
        rcases refusal with fin | closing
        · exact fin ((rows.rows nm.row row slot).pre_sync_clean.2.1 listen).1
        · rw [listen] at closing
          exact closing
      exact call_release_same_state now nm data rel reads rows nb due slot named.2 named.1 notListen refusal
    · have empty : row.send.fin = .None := by
        by_contra fin
        exact refusal (Or.inl fin)
      cases state : row.state with
      | Listen => exact call_release_early_records now nm data rel reads rows nb due slot named.2 empty (Or.inl state)
      | SynSent => exact call_release_early_records now nm data rel reads rows nb due slot named.2 empty (Or.inr state)
      | SynReceived => exact call_release_sync_records now nm data rel reads rows nb due slot named.2 empty (Or.inl state)
      | Established => exact call_release_sync_records now nm data rel reads rows nb due slot named.2 empty (Or.inr (Or.inl state))
      | CloseWait => exact call_release_sync_records now nm data rel reads rows nb due slot named.2 empty (Or.inr (Or.inr state))
      | Closed => exact (named.1 state).elim
      | FinWait1 | FinWait2 | Closing | LastAck | TimeWait =>
          exact (refusal (Or.inr (by simp [TcpLayerTopCloseSpec.ClosingState, state]))).elim
  · exact call_release_stale_records now nm data rel reads rows nb due
      (fun row read named => live ⟨row, read, named⟩)

theorem call_release
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (nm : fictionet_interface_streams.tcp.TcpName) (data : Slice U8)
    (rel : TcpTopRel mem laws config key cookieKey deviceMtu s l h) :
    CallObl mem laws config key cookieKey deviceMtu s l h now (.Release nm, data) := by
  obtain ⟨cs, reads, rows, nb, due⟩ := rel.witness
  exact (call_release_records now nm data rel reads rows nb due).toCallObl

/-- **Phase 3, Field 2 (`call_close`).** -/
theorem call_close
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (nm : fictionet_interface_streams.tcp.TcpName) (data : Slice U8)
    (hrel : TcpTopRel mem laws config key cookieKey deviceMtu s l h) :
    CallObl mem laws config key cookieKey deviceMtu s l h now (.Close nm, data) := by
  obtain ⟨cs, hreads, hrows, hnb, hdue⟩ := hrel.witness
  exact (call_close_records now nm data hrel hreads hrows hnb hdue).toCallObl

end main

end TcpLayerTopCloseCall

#print axioms TcpLayerTopCloseCall.call_release_sync_records
#print axioms TcpLayerTopCloseCall.call_release_early_records
#print axioms TcpLayerTopCloseCall.call_release
#print axioms TcpLayerTopCloseCall.call_close
