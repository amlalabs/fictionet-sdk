import RfcFormTcpCalls.PathAndReceive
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
    (kept := .calls :: .settingsRead :: .windowProbes :: TcpLayerTopStatusSetFrame.statusSetKept)
  · intro part kept
    rw [← TcpLayerTopHandshakeStatusSet.sameStateUserRow_release]
    cases part <;>
      first
      | exact (kept (by decide)).elim
      | simp only [TcpLayerTopHandshakeStatusSet.sameStateUserRow, ↓reduceIte, TcpLayerTopFrame.Part.Same, TcpLayerUser.connSynTimestampOffer, probeFields, and_self, imp_self, Nat.le_refl]
  · exact TcpLayerTopStatusSetFrame.release_log_kept nm l inc t obligations
  · frame_rest
    case release_orphaned =>
      refine ⟨fun _ => ?_, Eq.trans ?_ matched.release_orphaned.2⟩ <;>
        · unfold TcpEffect.releasedRow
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
    rfl (fun _ _ _ => .inr)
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
    have keeps : next.flight = row.flight ∧ next.send = row.send ∧ next.agreed = row.agreed ∧
        next.state = row.state ∧ next.timers.retransmit = row.timers.retransmit := by
      rw [show next = TcpEffect.releasedRow stamped from
        TcpLayerTopHandshakeStatusSet.sameStateUserRow_release _]
      unfold TcpEffect.releasedRow
      dsimp only
      split
      · exact ⟨rfl, rfl, rfl, rfl, rfl⟩
      · exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    refine TcpLayerTopRowsInvPlus.recordsInv_step old count other unchanged slot finalRead ?_
      (fun _ => .of_open (by rw [keeps.2.2.2.1]; exact notClosed))
    intro previous
    have sameName : slotRecordId nm.row next = slotRecordId nm.row row := rfl
    rw [oldList] at previous
    rw [sameName, newList]
    change TcpLayerTopRowsInvPlus.LastRecords deviceMtu (runsLaw laws) next (init ++ [extended])
    have log : entries extended.log = entries inc.log ++ [.user t .release] :=
      TcpLayerTopFrame.appendOwn_entries inc _
    refine previous.of_snoc
      (expiry := fun expiry => expiry.frame_entries keeps.2.2.2.1 keeps.2.2.2.2 log rfl
        (TcpLayerSynExpiry.activeOpen_frame log rfl) (by simp [TcpLayerSynExpiry.Arm])
        (by rw [TcpLayerTopHandshakeStatusSet.rtoAfter_snoc_user _ _ _ _ _ (by decide)]))
      (retry := fun r => r.of_silent_one (e := .user t .release) keeps.1 (congrArg conn.Sending.una keeps.2.1)
        (congrArg conn.Sending.max keeps.2.1) (congrArg conn.Sending.fin keeps.2.1)
        (congrArg conn.Agreed.send_mss keeps.2.2.1)
        (fun four => by rw [keeps.2.2.2.1] at four; exact four) rfl
        (by rw [TcpLayerTopFrame.appendOwn_entries]; simp [entries]) rfl)
      (fun record => ?_) ?_
    · have stampStep := TcpLayerTopHandshakeStatusSet.rowStepOk_of_clock (t := t) rows nb slot earlier
      have recorded := TcpLayerTopRowsInvPlusHost.rowRecords_of_rowStepOk (inc' := extended) record stampStep
        (show TcpLayerTopRowsInvPlusHost.SettingRecordsKept row stamped from
          ⟨rfl, rfl, rfl, rfl, Nat.le_refl _, fun h => Or.inl h, id, id⟩)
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
    TcpLayerTopRowsInvPlus.CallStepsRecords mem laws config key cookieKey deviceMtu s cs l h now (.Release nm, data)
      (TcpLayerTopRowsInvPlus.releaseSteps mem s nm data) := by
  obtain ⟨after, native, write, prepared, built, reports, advice⟩ :=
    release_same_state_native now nm data rel slot owned notClosed refusal
  obtain ⟨related, atTime, onTime, records, reads', rows', nb', due', _, recordStep⟩ :=
    release_prefix_step now nm data rel reads rows nb due slot owned notClosed notListen
      write prepared built reports advice
  have closing : TcpLayerTopRowsInvPlus.startsClose row = false := by
    unfold TcpLayerTopRowsInvPlus.startsClose
    rcases refusal with fin | closing
    · split <;> first | rfl | exact (fin ‹_›).elim
    · split <;> first | rfl | (rename_i is; rw [is] at closing; exact closing.elim)
  refine ⟨(.Taken, []), after, _, ?_, native, related, atTime, onTime, records, reads', rows', nb', due', recordStep⟩
  obtain ⟨_, _, _, read⟩ := slot
  rw [TcpLayerTopRowsInvPlus.releaseSteps_closing read owned closing, TcpLayerTopRowsInvPlus.slotRecordId_owned owned]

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

/-- The close entry folds into the release: every other event stays, and the host log before it. -/
private theorem at_fold_release_close (l rest : List (CallsEv Msg)) (t n : Nat) :
    ∀ i x, (l ++ .release t n true :: rest)[i]? = some x → x = .release t n true ∨
    ∃ j, (l ++ .release t n false :: .host (.conn n ⟨none, none, .entry (.user t .close)⟩) ::
        rest)[j]? = some x ∧
      toHostLog ((l ++ .release t n true :: rest).take i) =
        toHostLog ((l ++ .release t n false ::
          .host (.conn n ⟨none, none, .entry (.user t .close)⟩) :: rest).take j) := by
  have tk : ∀ (a r : List (CallsEv Msg)) (j : Nat), (a ++ r).take (a.length + j) = a ++ r.take j := by
    intro a r j
    rw [List.take_append, List.take_of_length_le (by omega), Nat.add_sub_cancel_left]
  intro i x hi
  by_cases hlt : i < l.length
  · refine .inr ⟨i, ?_, ?_⟩
    · rw [List.getElem?_append_left hlt]; rwa [List.getElem?_append_left hlt] at hi
    · rw [List.take_append_of_le_length (Nat.le_of_lt hlt),
        List.take_append_of_le_length (Nat.le_of_lt hlt)]
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt hlt)
    cases k with
    | zero =>
      rw [Nat.add_zero, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self] at hi
      exact .inl (Option.some.inj hi).symm
    | succ k =>
      refine .inr ⟨l.length + (k + 2), ?_, ?_⟩
      · rw [List.getElem?_append_right (by omega)]
        rw [List.getElem?_append_right (by omega)] at hi
        simpa [show l.length + (k + 1) - l.length = k + 1 by omega,
          show l.length + (k + 2) - l.length = k + 2 by omega] using hi
      · rw [tk, tk]
        simp [toHostLog_append, toHostLog]

private theorem atEach_fold_release_close {P : List (HostEv Msg) → CallsEv Msg → Prop} {l rest : List (CallsEv Msg)}
    {t n : Nat}
    (before : AtEach P (l ++ .release t n false :: .host (.conn n ⟨none, none, .entry (.user t .close)⟩) :: rest))
    (new : ∀ pre, P pre (.release t n true)) : AtEach P (l ++ .release t n true :: rest) := by
  intro i x at_
  rcases at_fold_release_close l rest t n i x at_ with rfl | ⟨j, found, host⟩
  · exact new _
  · exact host ▸ before j x found

/-- Folding the close entry into the release keeps the timer of each kept segment running. -/
private theorem timerRuns_fold_release {cs : Nat → List (Inc Msg)} {l rest : List (CallsEv Msg)} {t n : Nat}
    (runs : TimerRunsWhileKept cs
      (l ++ .release t n false :: .host (.conn n ⟨none, none, .entry (.user t .close)⟩) :: rest)) :
    TimerRunsWhileKept cs (l ++ .release t n true :: rest) :=
  TimerRunsWhileKept.iff_atEach.mpr
    (atEach_fold_release_close (TimerRunsWhileKept.iff_atEach.mp runs) fun _ _ _ _ _ _ => nofun)

/-- Folding the close entry into the release keeps `PathAndReceiveOk`: every event
after them reads the same host log before it. -/
private theorem pathAndReceiveOk_fold_release (l rest : List (CallsEv Msg)) (t n : Nat)
    (h : PathAndReceiveOk (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (l ++ .release t n false :: .host (.conn n ⟨none, none, .entry (.user t .close)⟩) :: rest)
      (tcpCookieTags cookieKey)) :
    PathAndReceiveOk (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (l ++ .release t n true :: rest) (tcpCookieTags cookieKey) := by
  refine ⟨pathLimitOk_iff.mpr (atEach_fold_release_close (pathLimitOk_iff.mp h.1) fun _ _ _ => trivial), ?_⟩
  intro i t' nm why hi
  rcases at_fold_release_close l rest t n i _ hi with same | ⟨j, hj, host⟩
  · cases same
  · obtain ⟨told, given⟩ := h.2 j t' nm why hj
    refine ⟨told, given.imp id fun up => ?_⟩
    unfold NameGivenUp NameGiven at up ⊢
    rwa [host]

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
  obtain ⟨⟨cs, reads, runs, ack, live⟩, drained, pulled, nd, unmatched, throttle, path⟩ := finished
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
  refine ⟨extra, owned, later, ⟨⟨cs, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · rwa [hostAll]
  · rw [List.append_assoc] at runs ⊢
    exact timerRuns_fold_release runs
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
  · have folded := pathAndReceiveOk_fold_release l (tail ++ extra) t n
      (by simpa only [before, List.append_assoc, List.cons_append] using path)
    simpa only [final, List.append_assoc, List.cons_append] using folded

namespace CallCloseInternal

theorem release_log_observation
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

end CallCloseInternal

open CallCloseInternal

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
    obtain ⟨⟨records, readsAll, runs⟩, resets, reports, _, _, throttle, path⟩ := staged.kept.allowed
    have noUnmatched : ∀ e ∈ .release t n true :: tail, ∀ at_ err, e ≠ .unmatchedIcmp at_ err := by
      intro e member at_ err
      rcases List.mem_cons.1 member with rfl | rest
      · intro eq; cases eq
      · exact noIcmp e rest at_ err
    have observed := release_log_observation nm data rel.kept silent noIcmp (t := t)
    exact observed.kept ⟨⟨records, by rwa [host], timerRuns_fold_release runs⟩, by rwa [owed], by rwa [reported], nd,
      unmatchedIcmpOk_append rel.kept.allowed.2.2.2.2.1 noUnmatched,
      by unfold HostChallengeThrottleOk at *; rwa [host],
      pathAndReceiveOk_fold_release l tail t n path⟩
  have dated : OwedResets final := rel.clock_inv.owed_resets.append (.of_below fun e member =>
    (List.mem_cons.mp member).elim (fun same => same ▸ rfl) fun inTail => (silent e inTail).1)
  obtain ⟨records, reads, rows, nb, due, carry⟩ := recordStep
  obtain ⟨related, postReads, postRows, postNb, postDue⟩ :=
    TcpLayerTopCloseFrame.frame_with laws config staged reads rows nb due (step_same staged (Nat.le_refl _))
      ⟨host, owed, reported, defer, nd, fun _ => dated, fun _ => timerRuns_fold_release⟩ (staged.clock_inv.clock_eq.trans latest.symm)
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
    TcpLayerTopRowsInvPlus.CallStepsRecords mem laws config key cookieKey deviceMtu s cs l h now (.Release nm, data)
      (TcpLayerTopRowsInvPlus.releaseSteps mem s nm data) := by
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
  have named : [.release t n true] = TcpLayerTopRowsInvPlus.releaseSteps mem s nm data t (.Taken, []) := by
    obtain ⟨_, _, _, read⟩ := slot
    rw [TcpLayerTopRowsInvPlus.releaseSteps_open read owned empty synchronized,
      ← TcpLayerTopRowsInvPlus.slotRecordId_owned owned]
  refine ⟨(.Taken, []), after, [.release t n true], named, native, ?_, ?_, finalOnTime, ?_⟩
  · simpa only [form, t, n, nameEq, release] using finalRel
  · intro e member time actual
    obtain rfl := List.mem_singleton.mp member
    exact (Option.some.inj actual).symm
  · simpa only [form, t, n, nameEq] using finalRecords


end main

end TcpLayerTopCloseCall
