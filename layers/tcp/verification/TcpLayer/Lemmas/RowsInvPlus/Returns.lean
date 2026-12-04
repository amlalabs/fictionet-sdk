import TcpLayer.Lemmas.RowsInvPlus.Steps
import TcpLayer.Lemmas.Timers.Tick.Return.Tw.Step
import TcpLayer.Lemmas.Timers.Tick.Return.Out
import TcpLayer.Lemmas.Timers.Tick.Ecn.Rel
import TcpLayer.Lemmas.Row.Reads.Frame
/-! # `RowsInvPlus` over the R2 return to TIME-WAIT

A SYN-RECEIVED row reopened from TIME-WAIT whose SYN,ACK went unacknowledged
until R2 goes back to the saved TIME-WAIT (RFC 9293 section 3.6.1, RFC 6191).
The record of the slot then ends with the TIME-WAIT log `prev` resumed after the
reopened log `inc` (`resumedNext prev inc`). The `_records` forms of the plain
theorems name that last log; the carried forms here take, for the restored
TIME-WAIT row, its records against the resumed log from the reopened row's
records against `inc` (`hnew`). When the restored TIME-WAIT already ran out,
the slot is left CLOSED and needs nothing.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopRowsInvPlus
open TcpLayerTopTimersTickTake (raiseFlags)
open TcpLayerTopTimersTickCalmIdle (IdleKept IdleNoClose)
open TcpLayerTopTimersTickReturnRun
open TcpLayerTopTimersTickReturnRows (r1Fresh)
open TcpLayerTopTimersTickReturnListenStep (retEvs SynRetryMatches)
open TcpLayerTopTimersTickReturnTwSlot (twOf)
open TcpLayerTopHandshakeSynRecvResumed (resumedNext)
open TcpLayerTopTimersTickRelOut (TickRowOut)

set_option autoImplicit false

namespace TcpLayerTopRowsInvPlusReturns

section
variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-- The restored TIME-WAIT row's estimator against the resumed log: the restore
copies the saved incarnation's estimator (`hrtt`), and the resumed log reads
the TIME-WAIT log without its reopening SYN, followed only by setting calls,
which leave the estimate unchanged (RFC 6298 section 2). -/
theorem rtoEst_of_saved {row : conn.Conn Bf Rn} {sv : conn.Incarnation} {prev inc : Inc Msg}
    (hrtt : row.rtt = sv.rtt)
    (saved : RttSpec.Precision.ContainsEstimate (RttProofs.tcp sv.rtt).estimate
      (rtoAfter tcpEndpointConfig.rto prev.agreed (entries prev.log.dropLast)).estimate) :
    TcpLayerTopRowRecovery.RtoEst row (resumedNext prev inc) := fun _ => by
  have history := TcpLayerTopHandshakeSynRecvResumed.resumedNext_read_previous prev inc
    (rtoAfter tcpEndpointConfig.rto prev.agreed)
    (fun tr t c hc => TcpLayerTopHandshakeStatusSet.rtoAfter_snoc_user _ _ tr t c
      (TcpLayerTopHandshakeStatusSet.ne_close_of_isStatusOrSetting hc))
  change RttSpec.Precision.ContainsEstimate (RttProofs.tcp row.rtt).estimate
    (rtoAfter tcpEndpointConfig.rto prev.agreed (entries (resumedNext prev inc).log)).estimate
  rw [hrtt, history]
  exact saved

/-- `rtoEst_of_saved` for the row an R2 return leaves in TIME-WAIT, from the
reopened row's saved estimator. -/
theorem rtoEst_twOf {row rI : conn.Conn Bf Rn} {L pre : List (Inc Msg)} {prev inc : Inc Msg}
    {sv : conn.Incarnation} {mask : U8} (saved : SavedEst row L)
    (st : row.state = .SynReceived) (ftw : row.reopen.from_tw = true)
    (hsv : row.reopen.saved = some sv) (hL : L = pre ++ [prev, inc]) :
    TcpLayerTopRowRecovery.RtoEst (twOf rI sv mask) (resumedNext prev inc) :=
  rtoEst_of_saved (sv := sv) rfl (saved.estimate st ftw hsv hL)

/-- The records of a restored TIME-WAIT row against the resumed log, from the
reopened row's records against the record's last log and its saved estimator. -/
theorem lastRecords_resumed {row row' : conn.Conn Bf Rn} {L L' : List (Inc Msg)}
    (tw : row'.state = .TimeWait)
    (last : ∃ pre prev inc, L = pre ++ [prev, inc] ∧ L'.getLast? = some (resumedNext prev inc))
    (hnew : ∀ pre prev inc, L = pre ++ [prev, inc] → RowRecords (runsLaw laws) row inc →
      SavedEst row L → RowRecords (runsLaw laws) row' (resumedNext prev inc)) :
    LastRecords (runsLaw laws) row L → LastRecords (runsLaw laws) row' L' := by
  intro old
  refine ⟨fun inc0 last0 => ?_, SavedEst.of_not_synReceived (by rw [tw]; exact fun h => nomatch h)⟩
  obtain ⟨pre, prev, inc, hL, hL'⟩ := last
  rw [hL'] at last0
  obtain rfl := Option.some.inj last0
  exact hnew pre prev inc hL (old.last inc (by rw [hL]; simp)) old.saved

/-- `RecordsInv` over a tick frame whose slot is left CLOSED, or TIME-WAIT
with the resumed log last. -/
theorem recordsInv_tw_return {s s' : Tcp M Bf Rn Rw Ow} {cs cs' : Nat → List (Inc Msg)}
    {at_ : Usize} {row : conn.Conn Bf Rn}
    (hold : RecordsInv laws s cs) (frame : TcpLayerTopTimersTickRelOut.TickFrame mem s s' at_)
    (hslot : SlotSome mem s at_ row)
    (off : ∀ n, n ≠ slotRecordId at_ row → cs' n = cs n)
    (last : ∀ r, SlotSome mem s' at_ r → r.state = .Closed ∨ (r.state = .TimeWait ∧
      ∃ pre prev inc, cs (slotRecordId at_ row) = pre ++ [prev, inc] ∧
        (cs' (slotRecordId at_ r)).getLast? = some (resumedNext prev inc)))
    (hnew : ∀ r pre prev inc, SlotSome mem s' at_ r → r.state = .TimeWait →
      cs (slotRecordId at_ row) = pre ++ [prev, inc] → RowRecords (runsLaw laws) row inc →
      SavedEst row (cs (slotRecordId at_ row)) →
      RowRecords (runsLaw laws) r (resumedNext prev inc))
    (r : conn.Conn Bf Rn) (slot' : SlotSome mem s' at_ r) :
    RecordsInv laws s' cs' := by
  refine TcpLayerTopRowsInvPlusSteps.recordsInv_of_tickFrame hold frame hslot slot' off ?_
  rcases last r slot' with closed | ⟨tw, lastLog⟩
  · exact fun _ => LastRecords.of_closed closed
  · exact lastRecords_resumed tw lastLog (fun pre prev inc hL => hnew r pre prev inc slot' tw hL)

/-- **Carried** `TcpLayerTopTimersTickReturnTwStep.return_tw_keep_step_onTime_records`. -/
theorem return_tw_keep_step_plus {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
    {h : List LayerEv} {at_ : Usize} {row rowI : conn.Conn Bf Rn} {now : U64}
    {back : Option (conn.Conn Bf Rn) → Rw} {saved : conn.Incarnation} {mask : U8}
    {cs : Nat → List (Inc Msg)}
    (hslot : SlotSome mem s at_ row)
    (hmut : mem.fictionet_corelayerRowsSelf_RowsConnInst.row_mut s.rows at_ = ok (some row, back))
    (H : (TcpTopRel mem laws config key
        (raiseFlags (twOf rowI saved mask)
          { s with rows := back (some (twOf rowI saved mask)) })
        (l ++ retEvs at_ row now (r1Fresh rowI)) h ∧
      (tcpHostForm config.receive_bytes key).At now.val (retEvs at_ row now (r1Fresh rowI)) ∧
      (∀ e ∈ retEvs at_ row now (r1Fresh rowI), (tcpHostForm config.receive_bytes key).Own e) ∧
      ∃ cs',
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog (l ++ retEvs at_ row now (r1Fresh rowI))) cs' ∧
      RowsInv mem laws config key (raiseFlags (twOf rowI saved mask) { s with rows := back (some (twOf rowI saved mask)) }) cs' (l ++ retEvs at_ row now (r1Fresh rowI)) ∧
      NotBeforeInv mem laws (raiseFlags (twOf rowI saved mask) { s with rows := back (some (twOf rowI saved mask)) }) cs' (l ++ retEvs at_ row now (r1Fresh rowI)) ∧ DueInv mem laws (raiseFlags (twOf rowI saved mask) { s with rows := back (some (twOf rowI saved mask)) }) cs' (l ++ retEvs at_ row now (r1Fresh rowI)) ∧
      (∀ n, n ≠ slotRecordId at_ row → cs' n = cs n) ∧
      ∃ pre prev inc, cs (slotRecordId at_ row) = pre ++ [prev, inc] ∧
        (cs' (slotRecordId at_ (twOf rowI saved mask))).getLast? = some (resumedNext prev inc)) ∧
    OnTime (tcpHostForm config.receive_bytes key) l
      (retEvs at_ row now (r1Fresh rowI)) now.val now.val)
    (hrec : RecordsInv laws s cs)
    (hnew : ∀ pre prev inc, cs (slotRecordId at_ row) = pre ++ [prev, inc] →
      RowRecords (runsLaw laws) row inc → SavedEst row (cs (slotRecordId at_ row)) →
      RowRecords (runsLaw laws) (twOf rowI saved mask) (resumedNext prev inc)) :
    (TcpTopRel mem laws config key
        (raiseFlags (twOf rowI saved mask)
          { s with rows := back (some (twOf rowI saved mask)) })
        (l ++ retEvs at_ row now (r1Fresh rowI)) h ∧
      (tcpHostForm config.receive_bytes key).At now.val (retEvs at_ row now (r1Fresh rowI)) ∧
      (∀ e ∈ retEvs at_ row now (r1Fresh rowI), (tcpHostForm config.receive_bytes key).Own e) ∧
      ∃ cs',
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog (l ++ retEvs at_ row now (r1Fresh rowI))) cs' ∧
      RowsInvPlus mem laws config key (raiseFlags (twOf rowI saved mask) { s with rows := back (some (twOf rowI saved mask)) }) cs' (l ++ retEvs at_ row now (r1Fresh rowI)) ∧
      NotBeforeInv mem laws (raiseFlags (twOf rowI saved mask) { s with rows := back (some (twOf rowI saved mask)) }) cs' (l ++ retEvs at_ row now (r1Fresh rowI)) ∧ DueInv mem laws (raiseFlags (twOf rowI saved mask) { s with rows := back (some (twOf rowI saved mask)) }) cs' (l ++ retEvs at_ row now (r1Fresh rowI)) ∧
      (∀ n, n ≠ slotRecordId at_ row → cs' n = cs n) ∧
      ∃ pre prev inc, cs (slotRecordId at_ row) = pre ++ [prev, inc] ∧
        (cs' (slotRecordId at_ (twOf rowI saved mask))).getLast? = some (resumedNext prev inc)) ∧
    OnTime (tcpHostForm config.receive_bytes key) l
      (retEvs at_ row now (r1Fresh rowI)) now.val now.val := by
  obtain ⟨⟨rel, atNow, own, cs', reads, rows, notBefore, due, off, last⟩, timing⟩ := H
  have hup := TcpLayerTopTimersTickHost.slotUpdate_raise (laws := laws)
    (row1 := twOf rowI saved mask) hmut
  exact ⟨⟨rel, atNow, own, cs', reads,
    ⟨rows, TcpLayerTopRowsInvPlusSteps.recordsInv_of_slotUpdate hrec hup hslot off
      (lastRecords_resumed rfl last hnew)⟩, notBefore, due, off, last⟩, timing⟩

/-- **Carried** `TcpLayerTopTimersTickReturnTwRel.tick_return_tw_rel_with_timing_records`. -/
theorem tick_return_tw_rel_with_timing_plus {s s' : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
    {h : List LayerEv} {at_ : Usize} {row row1 : conn.Conn Bf Rn} {now : U64}
    {back : Option (conn.Conn Bf Rn) → Rw} {closed : Bool} {cs : Nat → List (Inc Msg)}
    (hslot : SlotSome mem s at_ row)
    (hmut : mem.fictionet_corelayerRowsSelf_RowsConnInst.row_mut s.rows at_ = ok (some row, back))
    (hrun : output.Conn.tick mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst
      { row with now := if now > row.now then now else row.now } now = ok row1)
    (hdue : ReturnTimeWait row now)
    (htick : Tcp.tick_row_for_take mem s at_ now = ok (closed, s'))
    (H : ∃ es, TcpTopRel mem laws config key s' (l ++ es) h ∧
      (tcpHostForm config.receive_bytes key).At now.val es ∧
      (∀ e ∈ es, (tcpHostForm config.receive_bytes key).Own e) ∧
      row1.generation = row.generation ∧ row1.ends = row.ends ∧
      (row1.state = .TimeWait ∨ row1.state = .Closed) ∧
      SlotSome mem s' at_ row1 ∧ (closed = true ↔ row1.state = .Closed) ∧
      (es = retEvs at_ row now (r1Fresh row) ∨
        es = retEvs at_ row now (r1Fresh row) ++
          (TcpLayerTopTimersTickCloseRel.closeEntries now.val false false false .timeWaitDone .closedNormally).map
          (TcpLayerTopTimersTickCloseLog.closeEv (slotRecordId at_ row) (endsToPair row.ends))) ∧
      ∃ cs',
          HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog (l ++ es)) cs' ∧
          RowsInv mem laws config key s' cs' (l ++ es) ∧
          NotBeforeInv mem laws s' cs' (l ++ es) ∧ DueInv mem laws s' cs' (l ++ es) ∧
          (∀ n, n ≠ slotRecordId at_ row → cs' n = cs n) ∧
          (row1.state = .TimeWait → ∃ pre prev inc, cs (slotRecordId at_ row) = pre ++ [prev, inc] ∧
            (cs' (slotRecordId at_ row1)).getLast? = some (resumedNext prev inc)) ∧
          OnTime (tcpHostForm config.receive_bytes key) l es now.val now.val)
    (hrec : RecordsInv laws s cs)
    (hnew : row1.state = .TimeWait → ∀ pre prev inc, cs (slotRecordId at_ row) = pre ++ [prev, inc] →
      RowRecords (runsLaw laws) row inc → SavedEst row (cs (slotRecordId at_ row)) →
      RowRecords (runsLaw laws) row1 (resumedNext prev inc)) :
    ∃ es, TcpTopRel mem laws config key s' (l ++ es) h ∧
      (tcpHostForm config.receive_bytes key).At now.val es ∧
      (∀ e ∈ es, (tcpHostForm config.receive_bytes key).Own e) ∧
      row1.generation = row.generation ∧ row1.ends = row.ends ∧
      (row1.state = .TimeWait ∨ row1.state = .Closed) ∧
      SlotSome mem s' at_ row1 ∧ (closed = true ↔ row1.state = .Closed) ∧
      (es = retEvs at_ row now (r1Fresh row) ∨
        es = retEvs at_ row now (r1Fresh row) ++
          (TcpLayerTopTimersTickCloseRel.closeEntries now.val false false false .timeWaitDone .closedNormally).map
          (TcpLayerTopTimersTickCloseLog.closeEv (slotRecordId at_ row) (endsToPair row.ends))) ∧
      ∃ cs',
          HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog (l ++ es)) cs' ∧
          RowsInvPlus mem laws config key s' cs' (l ++ es) ∧
          NotBeforeInv mem laws s' cs' (l ++ es) ∧ DueInv mem laws s' cs' (l ++ es) ∧
          (∀ n, n ≠ slotRecordId at_ row → cs' n = cs n) ∧
          (row1.state = .TimeWait → ∃ pre prev inc, cs (slotRecordId at_ row) = pre ++ [prev, inc] ∧
            (cs' (slotRecordId at_ row1)).getLast? = some (resumedNext prev inc)) ∧
          OnTime (tcpHostForm config.receive_bytes key) l es now.val now.val := by
  obtain ⟨es, rel, atNow, own, gen, ends, state, slot', closedState, suffix, cs', reads, rows,
    notBefore, due, off, last, timing⟩ := H
  have hrun' : TcpLayerTopTimersTickTake.TickRun mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row now row1 := by
    unfold TcpLayerTopTimersTickTake.TickRun
    simp only [hdue.1.2.1]
    exact hrun
  have frame := TcpLayerTopTimersTickReturnOut.tick_frame_of_run (laws := laws) hslot hmut hrun'
    htick
  refine ⟨es, rel, atNow, own, gen, ends, state, slot', closedState, suffix, cs', reads,
    ⟨rows, ?_⟩, notBefore, due, off, last, timing⟩
  refine recordsInv_tw_return hrec frame hslot off ?_ ?_ row1 slot'
  · intro r slot
    obtain ⟨_, _, _, at_row⟩ := id slot'
    obtain rfl := slotSome_eq_of_row slot at_row
    rcases state with tw | cl
    · exact Or.inr ⟨tw, last tw⟩
    · exact Or.inl cl
  · intro r pre prev inc slot tw hL old saved
    obtain ⟨_, _, _, at_row⟩ := id slot'
    obtain rfl := slotSome_eq_of_row slot at_row
    exact hnew tw pre prev inc hL old saved

/-- The `TickRowOut` slot clause of the R2 return to TIME-WAIT. -/
abbrev TwLast (mem : memory.Memory M Bf Rn Rw Ow) (s' : Tcp M Bf Rn Rw Ow) (at_ : Usize)
    (row : conn.Conn Bf Rn) (cs cs' : Nat → List (Inc Msg)) : Prop :=
  ∀ r, SlotSome mem s' at_ r → r.state = .Closed ∨ (r.state = .TimeWait ∧
    ∃ pre prev inc, cs (slotRecordId at_ row) = pre ++ [prev, inc] ∧
      (cs' (slotRecordId at_ r)).getLast? = some (resumedNext prev inc))

/-- `RowsInvPlus` from the `TickRowOut` form of an R2 return to TIME-WAIT. -/
theorem recordsInv_out_tw {s s' : Tcp M Bf Rn Rw Ow} {cs cs' : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {h : List LayerEv} {at_ : Usize} {row : conn.Conn Bf Rn}
    {now : U64} {closed : Bool}
    (hold : RecordsInv laws s cs) (hslot : SlotSome mem s at_ row)
    (out : TickRowOut mem laws config key s l h at_ row now closed s')
    (off : ∀ n, n ≠ slotRecordId at_ row → cs' n = cs n)
    (last : TwLast mem s' at_ row cs cs')
    (hnew : ∀ r pre prev inc, SlotSome mem s' at_ r → r.state = .TimeWait →
      cs (slotRecordId at_ row) = pre ++ [prev, inc] → RowRecords (runsLaw laws) row inc →
      SavedEst row (cs (slotRecordId at_ row)) →
      RowRecords (runsLaw laws) r (resumedNext prev inc)) :
    RecordsInv laws s' cs' := by
  obtain ⟨_, _, _, _, frame, _, row', slot', _⟩ := out
  exact recordsInv_tw_return hold frame hslot off last hnew row' slot'

/-- **Carried** `TcpLayerTopTimersTickReturnOut.tick_row_out_return_tw_of_run_with_timing_records`
and `tick_row_out_return_tw_with_timing_records` (the same conclusion). -/
theorem tick_row_out_return_tw_with_timing_plus {s s' : Tcp M Bf Rn Rw Ow}
    {l : List (CallsEv Msg)} {h : List LayerEv} {at_ : Usize} {row : conn.Conn Bf Rn} {now : U64}
    {closed : Bool} {cs : Nat → List (Inc Msg)}
    (hslot : SlotSome mem s at_ row)
    (H : TickRowOut mem laws config key s l h at_ row now closed s' ∧
      ∃ es, TcpTopRel mem laws config key s' (l ++ es) h ∧
        (tcpHostForm config.receive_bytes key).At now.val es ∧
        (∀ e ∈ es, (tcpHostForm config.receive_bytes key).Own e) ∧
        (es = retEvs at_ row now (r1Fresh row) ∨
        es = retEvs at_ row now (r1Fresh row) ++
          (TcpLayerTopTimersTickCloseRel.closeEntries now.val false false false .timeWaitDone .closedNormally).map
          (TcpLayerTopTimersTickCloseLog.closeEv (slotRecordId at_ row) (endsToPair row.ends))) ∧
        ∃ cs',
          HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog (l ++ es)) cs' ∧
          RowsInv mem laws config key s' cs' (l ++ es) ∧
          NotBeforeInv mem laws s' cs' (l ++ es) ∧ DueInv mem laws s' cs' (l ++ es) ∧
          (∀ n, n ≠ slotRecordId at_ row → cs' n = cs n) ∧
          TwLast mem s' at_ row cs cs' ∧
          OnTime (tcpHostForm config.receive_bytes key) l es now.val now.val)
    (hrec : RecordsInv laws s cs)
    (hnew : ∀ r pre prev inc, SlotSome mem s' at_ r → r.state = .TimeWait →
      cs (slotRecordId at_ row) = pre ++ [prev, inc] → RowRecords (runsLaw laws) row inc →
      SavedEst row (cs (slotRecordId at_ row)) →
      RowRecords (runsLaw laws) r (resumedNext prev inc)) :
    TickRowOut mem laws config key s l h at_ row now closed s' ∧
      ∃ es, TcpTopRel mem laws config key s' (l ++ es) h ∧
        (tcpHostForm config.receive_bytes key).At now.val es ∧
        (∀ e ∈ es, (tcpHostForm config.receive_bytes key).Own e) ∧
        (es = retEvs at_ row now (r1Fresh row) ∨
        es = retEvs at_ row now (r1Fresh row) ++
          (TcpLayerTopTimersTickCloseRel.closeEntries now.val false false false .timeWaitDone .closedNormally).map
          (TcpLayerTopTimersTickCloseLog.closeEv (slotRecordId at_ row) (endsToPair row.ends))) ∧
        ∃ cs',
          HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog (l ++ es)) cs' ∧
          RowsInvPlus mem laws config key s' cs' (l ++ es) ∧
          NotBeforeInv mem laws s' cs' (l ++ es) ∧ DueInv mem laws s' cs' (l ++ es) ∧
          (∀ n, n ≠ slotRecordId at_ row → cs' n = cs n) ∧
          TwLast mem s' at_ row cs cs' ∧
          OnTime (tcpHostForm config.receive_bytes key) l es now.val now.val := by
  obtain ⟨out, es, rel, atNow, own, suffix, cs', reads, rows, notBefore, due, off, last, timing⟩ := H
  exact ⟨out, es, rel, atNow, own, suffix, cs', reads,
    ⟨rows, recordsInv_out_tw hrec hslot out off last hnew⟩, notBefore, due, off, last, timing⟩

/-- **Carried** `TcpLayerTopTimersTickEcnRel.tick_row_out_ecn_release_with_last`: the released
row keeps its records against the same last log in TIME-WAIT (`hnewTw`), and against that log
with the expiry appended outside it (`hnewLive`). -/
theorem tick_row_out_ecn_release_with_last_plus {s s' : Tcp M Bf Rn Rw Ow}
    {l : List (CallsEv Msg)} {h : List LayerEv} {at_ : Usize} {row row1 : conn.Conn Bf Rn}
    {now : U64} {closed : Bool} {cs : Nat → List (Inc Msg)}
    (slot : SlotSome mem s at_ row)
    (H : TickRowOut mem laws config key s l h at_ row now closed s' ∧
      ∃ es, TcpTopRel mem laws config key s' (l ++ es) h ∧
        (tcpHostForm config.receive_bytes key).At now.val es ∧
        (∀ e ∈ es, (tcpHostForm config.receive_bytes key).Own e) ∧
        OnTime (tcpHostForm config.receive_bytes key) l es now.val now.val ∧
        TcpLayerTopTimersTickRelOut.TickFrame mem s s' at_ ∧
        ∃ cs',
          HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
            (toHostLog (l ++ es)) cs' ∧
          RowsInv mem laws config key s' cs' (l ++ es) ∧
          NotBeforeInv mem laws s' cs' (l ++ es) ∧ DueInv mem laws s' cs' (l ++ es) ∧
          (∀ n, n ≠ slotRecordId at_ row → cs' n = cs n) ∧
          row1.generation = row.generation ∧ SlotSome mem s' at_ row1 ∧
          (∃ pre inc, cs (slotRecordId at_ row) = pre ++ [inc] ∧
            ((row.state = .TimeWait ∧ cs' (slotRecordId at_ row) = pre ++ [inc]) ∨
            (row.state ≠ .TimeWait ∧ cs' (slotRecordId at_ row) =
              pre ++ [TcpLayerTopRecoverable.extendLast inc (.entry (.timerExpired now.val))]))))
    (hrec : RecordsInv laws s cs)
    (kept : ReopenKept row row1)
    (hnewTw : row.state = .TimeWait → ∀ inc, RowRecords (runsLaw laws) row inc →
      RowRecords (runsLaw laws) row1 inc)
    (hnewLive : row.state ≠ .TimeWait → ∀ inc, RowRecords (runsLaw laws) row inc →
      RowRecords (runsLaw laws) row1
        (TcpLayerTopRecoverable.extendLast inc (.entry (.timerExpired now.val)))) :
    TickRowOut mem laws config key s l h at_ row now closed s' ∧
      ∃ es, TcpTopRel mem laws config key s' (l ++ es) h ∧
        (tcpHostForm config.receive_bytes key).At now.val es ∧
        (∀ e ∈ es, (tcpHostForm config.receive_bytes key).Own e) ∧
        OnTime (tcpHostForm config.receive_bytes key) l es now.val now.val ∧
        TcpLayerTopTimersTickRelOut.TickFrame mem s s' at_ ∧
        ∃ cs',
          HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
            (toHostLog (l ++ es)) cs' ∧
          RowsInvPlus mem laws config key s' cs' (l ++ es) ∧
          NotBeforeInv mem laws s' cs' (l ++ es) ∧ DueInv mem laws s' cs' (l ++ es) ∧
          (∀ n, n ≠ slotRecordId at_ row → cs' n = cs n) ∧
          row1.generation = row.generation ∧ SlotSome mem s' at_ row1 ∧
          (∃ pre inc, cs (slotRecordId at_ row) = pre ++ [inc] ∧
            ((row.state = .TimeWait ∧ cs' (slotRecordId at_ row) = pre ++ [inc]) ∨
            (row.state ≠ .TimeWait ∧ cs' (slotRecordId at_ row) =
              pre ++ [TcpLayerTopRecoverable.extendLast inc (.entry (.timerExpired now.val))]))) := by
  obtain ⟨out, es, rel, atNow, own, timed, frame, cs', reads, rows, notBefore, due, off, gen,
    slot1, lastLog⟩ := H
  have records : RecordsInv laws s' cs' := by
    refine TcpLayerTopRowsInvPlusSteps.recordsInv_of_tickFrame hrec frame slot slot1 off ?_
    intro old
    rw [TcpLayerTopRowsInvPlusSteps.recordId_of_generation gen]
    obtain ⟨pre, inc, lastOld, cases⟩ := lastLog
    rw [lastOld] at old
    rcases cases with ⟨tw, lastNew⟩ | ⟨live, lastNew⟩
    · rw [lastNew]
      exact old.of_snoc kept (hnewTw tw inc)
    · rw [lastNew]
      exact old.of_snoc kept (hnewLive live inc)
  exact ⟨out, es, rel, atNow, own, timed, frame, cs', reads, ⟨rows, records⟩, notBefore, due, off,
    gen, slot1, lastLog⟩

/-- **Carried** `TcpLayerTopTimersTickFrameRe.rel_of_slot_reincarnate_fit`. Call the plain
theorem with `recordsFit := fun cs' => fit cs' ∧ LastRecords (runsLaw laws) row' (cs' (slotRecordId at_ row'))`:
the new row's records against the witness it builds are then part of its `hnew`. -/
theorem rel_of_slot_reincarnate_plus {s s' : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
    {h : List LayerEv} {es : List (CallsEv Msg)} {at_ : Usize} {row row' : conn.Conn Bf Rn}
    {cs : Nat → List (Inc Msg)} {fit : (Nat → List (Inc Msg)) → Prop}
    (H : TcpTopRel mem laws config key s' (l ++ es) h ∧
      ∃ cs',
        HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
          (toHostLog (l ++ es)) cs' ∧
        RowsInv mem laws config key s' cs' (l ++ es) ∧
        NotBeforeInv mem laws s' cs' (l ++ es) ∧
        DueInv mem laws s' cs' (l ++ es) ∧
        (∀ n, n ≠ slotRecordId at_ row → cs' n = cs n) ∧
        (fit cs' ∧ LastRecords (runsLaw laws) row' (cs' (slotRecordId at_ row'))))
    (hrec : RecordsInv laws s cs)
    (hslot : SlotSome mem s at_ row)
    (hup : TcpLayerTopTimersTickFrame.SlotUpdate mem s s' at_ row') :
    TcpTopRel mem laws config key s' (l ++ es) h ∧
      ∃ cs',
        HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
          (toHostLog (l ++ es)) cs' ∧
        RowsInvPlus mem laws config key s' cs' (l ++ es) ∧
        NotBeforeInv mem laws s' cs' (l ++ es) ∧
        DueInv mem laws s' cs' (l ++ es) ∧
        (∀ n, n ≠ slotRecordId at_ row → cs' n = cs n) ∧ fit cs' :=
  TcpLayerTopRowsInvPlusSteps.rel_of_slot_update_log_plus H hrec hslot hup

/-- **Carried** `TcpLayerTopTimersTickReturnListenRel.tick_return_listen_rel_with_timing`: the
slot is left LISTEN or CLOSED, and the tick frame comes from the run (`tick_frame_of_run`). -/
theorem tick_return_listen_rel_with_timing_plus {s s' : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
    {h : List LayerEv} {at_ : Usize} {row row1 : conn.Conn Bf Rn} {now : U64}
    {back : Option (conn.Conn Bf Rn) → Rw} {closed : Bool} {cs : Nat → List (Inc Msg)}
    (hslot : SlotSome mem s at_ row)
    (hmut : mem.fictionet_corelayerRowsSelf_RowsConnInst.row_mut s.rows at_ = ok (some row, back))
    (hrun : output.Conn.tick mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst
      { row with now := if now > row.now then now else row.now } now = ok row1)
    (hdue : ReturnListen row now)
    (htick : Tcp.tick_row_for_take mem s at_ now = ok (closed, s'))
    (H : ∃ es, TcpTopRel mem laws config key s' (l ++ es) h ∧
      (tcpHostForm config.receive_bytes key).At now.val es ∧
      (∀ e ∈ es, (tcpHostForm config.receive_bytes key).Own e) ∧
      row1.generation = row.generation ∧ row1.ends = row.ends ∧ row1.state = .Listen ∧
      ∃ row', SlotSome mem s' at_ row' ∧ (closed = true ↔ row'.state = .Closed) ∧
        (closed = false → row' = row1) ∧
        es = retEvs at_ row now (r1Fresh row) ∧
        ∃ cs',
          HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog (l ++ es)) cs' ∧
          RowsInv mem laws config key s' cs' (l ++ es) ∧
          NotBeforeInv mem laws s' cs' (l ++ es) ∧ DueInv mem laws s' cs' (l ++ es) ∧
          (∀ n, n ≠ slotRecordId at_ row → cs' n = cs n) ∧
          OnTime (tcpHostForm config.receive_bytes key) l es now.val now.val)
    (hrec : RecordsInv laws s cs) :
    ∃ es, TcpTopRel mem laws config key s' (l ++ es) h ∧
      (tcpHostForm config.receive_bytes key).At now.val es ∧
      (∀ e ∈ es, (tcpHostForm config.receive_bytes key).Own e) ∧
      row1.generation = row.generation ∧ row1.ends = row.ends ∧ row1.state = .Listen ∧
      ∃ row', SlotSome mem s' at_ row' ∧ (closed = true ↔ row'.state = .Closed) ∧
        (closed = false → row' = row1) ∧
        es = retEvs at_ row now (r1Fresh row) ∧
        ∃ cs',
          HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog (l ++ es)) cs' ∧
          RowsInvPlus mem laws config key s' cs' (l ++ es) ∧
          NotBeforeInv mem laws s' cs' (l ++ es) ∧ DueInv mem laws s' cs' (l ++ es) ∧
          (∀ n, n ≠ slotRecordId at_ row → cs' n = cs n) ∧
          OnTime (tcpHostForm config.receive_bytes key) l es now.val now.val := by
  obtain ⟨es, rel, atNow, own, gen, ends, listen, row', slot', closedState, kept, suffix, cs',
    reads, rows, notBefore, due, off, timing⟩ := H
  have hrun' : TcpLayerTopTimersTickTake.TickRun mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row now row1 := by
    unfold TcpLayerTopTimersTickTake.TickRun
    simp only [hdue.1.2.1]
    exact hrun
  have frame := TcpLayerTopTimersTickReturnOut.tick_frame_of_run (laws := laws) hslot hmut hrun'
    htick
  have gone : ¬ HasFourTuple row'.state := by
    cases hc : closed
    · rw [kept hc, listen]; exact id
    · rw [closedState.1 hc]; exact id
  obtain ⟨_, _, _, at_row⟩ := id slot'
  exact ⟨es, rel, atNow, own, gen, ends, listen, row', slot', closedState, kept, suffix, cs',
    reads, ⟨rows, recordsInv_gone hrec frame.count frame.other hslot at_row gone off⟩, notBefore,
    due, off, timing⟩



/-! ## The restored TIME-WAIT row's records -/

open TcpLayerTopHandshakeSynRecvEndNextResumed (SavedTw)
open TcpLayerTopRowRecovery (RowRecovery)
open TcpLayerTopRowReads (RowReads)
open TcpLayerTopRowPath (RowPathCong)
open TcpLayerTopRowSack (RowSackCong)
open TcpLayerTopHandshakeSynRecvResumed (resumedNext_entries)

theorem quiet_of_setting {e : Entry Msg} (hs : e.setting = true) :
    TcpLayerTopRowRecovery.Quiet e := by
  cases e with
  | user t c =>
    exact ⟨Or.inl (by cases c <;> simp_all [Entry.setting, UserCall.isSetting, Entry.event?]),
      fun _ => nofun, fun _ _ _ => nofun, fun _ _ => nofun⟩
  | _ => cases hs

theorem saved_una_karn {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {row : conn.Conn Bf Rn} {inc prev : Inc Msg} {sv : conn.Incarnation}
    (hsv : SavedTw laws config key row inc prev sv) :
    sv.send.una = sv.send.max ∧ sv.karn.active = false := by
  refine ⟨?_, ?_⟩
  · have body := hsv
    unfold SavedTw TcpLayerTopTimersTickSlot.ReopenBody at body
    dsimp only at body
    repeat (first | exact body.1 | replace body := body.2)
  · have body := hsv
    unfold SavedTw TcpLayerTopTimersTickSlot.ReopenBody at body
    dsimp only at body
    repeat (first | exact body.1 | replace body := body.2)

/-- The saved TIME-WAIT incarnation sent its FIN below SND.MAX (`ReopenBody`). -/
theorem saved_fin_sent {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {row : conn.Conn Bf Rn} {inc prev : Inc Msg} {sv : conn.Incarnation}
    (hsv : SavedTw laws config key row inc prev sv) :
    ∃ at' : U64, sv.send.fin = conn.Fin.Sent at' ∧ at'.val < sv.send.max.val := by
  have body := hsv
  unfold SavedTw TcpLayerTopTimersTickSlot.ReopenBody at body
  dsimp only at body
  repeat (first | (obtain ⟨at', h1, -, h3⟩ := body.1; exact ⟨at', h1, h3⟩) | replace body := body.2)

/-- Restore `RowRecords` on the `TIME-WAIT` row `{ timeWaitRestoreRow rowR1 sv with
incarnation.cold_mask := mask, changed := true }` against `resumedNext prev inc`,
combining `SavedTw` (`SND.UNA = SND.MAX`, `karn.active = false`), `SavedEst`
(`rtoEst_of_saved`), and `SavedTwRecords`. -/
theorem rowRecords_restore_time_wait {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {row rowR1 row1 : conn.Conn Bf Rn} {L pre : List (Inc Msg)} {prev inc : Inc Msg}
    {sv : conn.Incarnation} {mask : U8}
    (savedTw : SavedTw laws config key row inc prev sv)
    (savedEst : SavedEst row L)
    (savedRec : SavedTwRecords sv prev row.now.val)
    (hsr : row.state = .SynReceived)
    (hftw : row.reopen.from_tw = true)
    (hsv : row.reopen.saved = some sv)
    (hL : L = pre ++ [prev, inc])
    (hle_now : row.now.val ≤ rowR1.now.val)
    (hrow1 : row1 = { TcpLayerTopTimersTickRto.timeWaitRestoreRow rowR1 sv with
      incarnation.cold_mask := mask, changed := true })
    (hmaskLim : (mask.val &&& conn.COLD_LIMITED.val) = (sv.cold_mask.val &&& conn.COLD_LIMITED.val)) :
    RowRecords (runsLaw laws) row1 (resumedNext prev inc) := by
  obtain ⟨hunaMax, hkarnFalse⟩ := saved_una_karn savedTw
  let d := resumedNext prev inc
  let sfx := (entries inc.own).filter Entry.setting
  have hag : d.agreed = prev.agreed := rfl
  have hent : entries d.log = entries prev.log.dropLast ++ sfx := resumedNext_entries prev inc
  have hquiet : ∀ e ∈ sfx, TcpLayerTopRowRecovery.Quiet e :=
    fun _ hm => quiet_of_setting (List.mem_filter.mp hm).2
  have hproto : d.proto = proj (entries prev.log.dropLast) := by
    change proj (entries (resumeCarried prev.log inc.own ++ [])) = _
    rw [List.append_nil, resumeCarried_proj]
  have hnewreno_eq : newRenoRecoveryEnd d.agreed (entries d.log) =
      newRenoRecoveryEnd prev.agreed (entries prev.log.dropLast) := by
    rw [hag, hent]
    exact TcpLayerTopRowRecovery.append_quiet_of_snoc (newRenoRecoveryEnd prev.agreed)
      (TcpLayerTopRowRecovery.newRenoRecoveryEnd_snoc_quiet prev.agreed) _ sfx hquiet
  have hloss_eq : lossEpisode d.agreed (entries d.log) =
      lossEpisode prev.agreed (entries prev.log.dropLast) := by
    rw [hag, hent]
    exact TcpLayerTopRowRecovery.append_quiet_of_snoc (lossEpisode prev.agreed)
      (TcpLayerTopRowRecovery.lossEpisode_snoc_quiet prev.agreed) _ sfx hquiet
  have hdup_eq : dupAcks d.agreed (entries d.log) =
      dupAcks prev.agreed (entries prev.log.dropLast) := by
    rw [hag, hent]
    exact TcpLayerTopRowRecovery.append_quiet_of_snoc (dupAcks prev.agreed)
      (TcpLayerTopRowRecovery.dupAcks_snoc_quiet prev.agreed) _ sfx hquiet
  have hlim_eq : limitedSent d.agreed (entries d.log) =
      limitedSent prev.agreed (entries prev.log.dropLast) := by
    rw [hag, hent]
    exact TcpLayerTopRowRecovery.append_quiet_of_snoc (limitedSent prev.agreed)
      (TcpLayerTopRowRecovery.limitedSent_snoc_quiet prev.agreed) _ sfx hquiet
  have hrto_eq : rtoRecoveryPoint d.agreed (entries d.log) =
      rtoRecoveryPoint prev.agreed (entries prev.log.dropLast) := by
    rw [hag, hent]
    exact TcpLayerTopRowRecovery.append_quiet_of_snoc (rtoRecoveryPoint prev.agreed)
      (TcpLayerTopRowRecovery.rtoRecoveryPoint_snoc_quiet prev.agreed) _ sfx hquiet
  have hdef_eq : deferredRtoOrigin d.agreed (entries d.log) =
      deferredRtoOrigin prev.agreed (entries prev.log.dropLast) := by
    rw [hag, hent]
    exact TcpLayerTopRowRecovery.append_quiet_of_snoc (deferredRtoOrigin prev.agreed)
      (TcpLayerTopRowRecovery.deferredRtoOrigin_snoc_quiet prev.agreed) _ sfx hquiet
  have hlastText_eq : TcpLayerTopRowRecovery.lastTextSendAt (entries d.log) =
      TcpLayerTopRowRecovery.lastTextSendAt (entries prev.log.dropLast) := by
    unfold TcpLayerTopRowRecovery.lastTextSendAt
    change ((txs d.proto).filter (fun t => !t.seg.data.isEmpty)).getLast?.map (·.t) = _
    rw [hproto]
  have htw1 : row1.state = .TimeWait := by rw [hrow1]; rfl
  have hsend1 : row1.send = sv.send := by rw [hrow1]; rfl
  have hcong1 : row1.congestion = sv.congestion := by rw [hrow1]; rfl
  have hlim_sent1 : row1.send_cold.limited_sent = sv.send_cold.limited_sent := by rw [hrow1]; rfl
  have hhf1 : row1.retrans.first_handoff = sv.retrans.first_handoff := by rw [hrow1]; rfl
  have hkarn1 : row1.karn.active = false := by rw [hrow1]; exact hkarnFalse
  have hrtt1 : row1.rtt = sv.rtt := by rw [hrow1]; rfl
  have hls1 : row1.incarnation.last_send = sv.last_send := by rw [hrow1]; rfl
  have hprobes1 : row1.probes_unanswered = 0#u8 := by rw [hrow1]; exact savedRec.probes_zero
  have hag1 : row1.agreed = sv.agreed := by rw [hrow1]; rfl
  have hece1 : row1.ecn.ece_owed = sv.ecn.ece_owed := by rw [hrow1]; rfl
  have hpseen1 : row1.retrans.probe_seen = sv.retrans.probe_seen := by rw [hrow1]; rfl
  have hpans1 : row1.probe_answered = sv.probe_answered := by rw [hrow1]; rfl
  have hnow1 : row1.now = rowR1.now := by rw [hrow1]; rfl
  have hchal_win : row1.challenge.window_ms = sv.challenge.window_ms := by rw [hrow1]; rfl
  have hchal_le : row1.challenge.count.val ≤ sv.challenge.count.val := by
    rw [hrow1]
    show (if sv.challenge.count > rowR1.settings.challenge_limit
      then rowR1.settings.challenge_limit else sv.challenge.count).val ≤ sv.challenge.count.val
    by_cases hgt : sv.challenge.count > rowR1.settings.challenge_limit
    · have hlt : rowR1.settings.challenge_limit.val < sv.challenge.count.val := hgt
      simp only [hgt, ↓reduceIte]; omega
    · simp only [hgt, ↓reduceIte]; exact Nat.le_refl _
  have hsacked1 : row1.sacked.len = 0#usize := by rw [hrow1]; rfl
  have hnotFast : sv.congestion.recovery ≠ .Fast := fun hf => by
    have hle := savedRec.fast_una_le hf
    obtain ⟨at', hfin, _⟩ := saved_fin_sent savedTw
    have hiss := (savedRec.fin_past_iss at' hfin).1
    have hlt2 := (savedRec.fin_past_iss at' hfin).2
    obtain ⟨hsome, hnone⟩ := savedRec.newreno_sync (by omega)
    have hu := congrArg UScalar.val hunaMax
    cases he : newRenoRecoveryEnd prev.agreed (entries prev.log.dropLast) with
    | none => have := hnone he; omega
    | some e =>
      rcases (hsome e he).2.2 with h3 | ⟨_, _, h3⟩
      · omega
      · exact h3 hf
  have hRec1 : RowRecovery row1 d :=
    TcpLayerTopRowRecovery.RowRecovery.of_idle (Nat.le_of_eq (by rw [hsend1, hunaMax]))
    { r1 := fun _ => by
        have notRun : ¬ (row1.send.una.val < row1.send.max.val ∨
            row1.retrans.first_handoff = .Deferred) := by
          rintro (lt | held)
          · rw [hsend1, hunaMax] at lt; exact Nat.lt_irrefl _ lt
          · rw [hhf1, savedRec.no_handoff] at held; cases held
        have hpos1 : TcpLayerTopRowRecovery.r1Pos row1 = UInt32.ofNat sv.send.una.val := by
          show UInt32.ofNat row1.send.una.val = _; rw [hsend1]
        refine ⟨fun _ run => absurd run notRun, fun _ nx cnt pa _ => ?_, fun _ => ?_,
          fun _ run => absurd run notRun, fun _ run => absurd run notRun⟩
        · rw [hpos1, hag, hent] at cnt ⊢
          have pa' : probesAnswered prev.agreed (proj (entries prev.log.dropLast)) = false := by
            have e : probesAnswered prev.agreed (proj (entries prev.log.dropLast ++ sfx)) =
                probesAnswered prev.agreed (proj (entries prev.log.dropLast)) :=
              TcpLayerTopRowRecovery.append_quiet_of_snoc
                (fun tr => probesAnswered prev.agreed (proj tr))
                (TcpLayerTopRowRecovery.probesAnswered_snoc_quiet' prev.agreed) _ _ hquiet
            change probesAnswered d.agreed (proj (entries d.log)) = false at pa
            rw [hag, hent] at pa
            exact e.symm.trans pa
          exact (savedRec.r1_advice (by rw [← hsend1]; exact nx)
            (Nat.le_trans cnt (TcpLayerTopRowRecovery.retransmissionTimeouts_append_le _ _ _ _
              (fun e he => (hquiet e he).2.1))) pa').append_nosend
            (fun e he => (hquiet e he).not_sent)
        · rw [hpos1, hag, hent]
          exact savedRec.r1_report.append_quiet hquiet
      iw_count := TcpLayerTopRowIwCount.IwCount.of_tw htw1
      lt_credit := TcpLayerTopRowIwCount.LtCredit.of_tw htw1
      newreno_sync := fun _ hlt => by
        rw [hsend1] at hlt ⊢
        rw [hcong1, hnewreno_eq]
        exact savedRec.newreno_sync hlt
      limited_sync := fun _ hest hloss hdup => by
        rw [hag, hproto] at hest
        rw [hloss_eq] at hloss
        rw [hdup_eq] at hdup
        rw [hlim_eq, hlim_sent1]
        exact savedRec.limited_sync hest hloss hdup
      rto_sync := fun _ hlt rp hrp => by
        rw [hsend1] at hlt ⊢
        rw [hcong1]
        rw [hrto_eq] at hrp
        exact savedRec.rto_sync hlt rp hrp
      handoff_sync := fun _ _ => by
        rw [hhf1, savedRec.no_handoff, hdef_eq]
        exact And.intro (fun h => nomatch h) (fun _ => savedRec.deferred_none)
      syn_resent_timeout := fun hss => by rw [htw1] at hss; cases hss
      karn_unsampled := TcpLayerTopRowRecovery.karnUnsampled_of_at fun _ => by
        rw [hag, hent, hsend1, show row1.agreed = sv.agreed by rw [hrow1]; rfl,
          show row1.karn = sv.karn by rw [hrow1]; rfl]
        exact savedRec.karn_unsampled.append (fun act => ⟨act, rfl⟩) (Nat.le_refl _)
          (Nat.le_refl _) (fun e he z m' h' => absurd h' ((hquiet e he).not_sent z m'))
      rto_est_sync := rtoEst_of_saved (sv := sv) hrtt1 (savedEst.estimate hsr hftw hsv hL)
      last_send_sync := fun _ t0 ht0 => by
        rw [hlastText_eq] at ht0; rw [hls1]; exact savedRec.last_send_sync t0 ht0
      deferred_origin := fun _ =>
        { unheld_deferred := fun _ _ htw _ _ _ => absurd htw1 htw
          flight_no_handoff := fun _ => by rw [hhf1]; exact savedRec.no_handoff
          non_live_no_handoff := fun _ => by rw [hhf1]; exact savedRec.no_handoff
          fin_acked_no_handoff := fun _ => by rw [hhf1]; exact savedRec.no_handoff
          syn_prefix_sync := by
            rw [hag, hent]
            exact TcpLayerTopRowRecovery.syn_prefix_sync_append_quiet prev.agreed _ sfx hquiet
              savedRec.syn_prefix
          idle_probe_sync := fun _ _ held => by
            rw [hhf1, savedRec.no_handoff] at held; cases held
          idle_probe_far := fun _ idle hcase => by
            rw [show row1.retrans.probe_since = sv.retrans.probe_since by rw [hrow1]; rfl]
            rw [hsend1] at idle
            rw [hsend1, hhf1] at hcase
            exact savedRec.idle_probe_far idle hcase }
      una_since_far := fun _ hcase _ => by
        rcases hcase with hout | held
        · rw [hsend1, hunaMax] at hout; exact (Nat.lt_irrefl _ hout).elim
        · rw [hhf1, savedRec.no_handoff] at held; cases held
      spec_round := fun _ _ _ fast => (hnotFast (by rw [← hcong1]; exact fast)).elim
      fast_gate :=
        TcpLayerTopRowRecovery.FastGate.of_not_fast
          (fun _ hne => by
            rw [hcong1, hsend1]
            exact savedRec.fast_gate.1 (by rw [← hsend1]; exact hne))
          (fun _ _ ho => by
            rw [hcong1]
            exact savedRec.fast_gate.2.1 (by rw [← hag1]; exact ho))
          (fun _ c h0 => savedRec.fast_gate.2.2
            (by rw [hrow1] at c; exact c)
            (hmaskLim.symm.trans (by rw [hrow1] at h0; exact h0)))
          (by rw [hcong1]; exact hnotFast)
      dup_idle := TcpLayerTopRowRecovery.dupIdle_of_zero (by rw [hdup_eq]; exact savedRec.dup_zero)
      resent_sync :=
        have hend1 : row1.send_cold.timer_resent_end = sv.send_cold.timer_resent_end := by
          rw [hrow1]; rfl
        TcpLayerTopRowRecovery.ResentSync.of_idle (Nat.le_of_eq (by rw [hsend1, hunaMax]))
          (by rw [hend1, hsend1]; exact savedRec.resent.1)
          (by rw [hend1, hsend1]; exact savedRec.resent.2.1)
          (by
            rw [hag, hent, TcpLayerTopRowRecovery.timerResentPosition_append_quiet _ _ _ hquiet]
            exact savedRec.resent.2.2.1)
          (by rw [hcong1]; exact savedRec.resent.2.2.2) }
  have hReads1 : RowReads row1 d := by
    -- The restored row is in TIME-WAIT: only the clauses TIME-WAIT leaves to prove.
    refine TcpLayerTopRowReads.RowReads.of_states [.TimeWait]
      (TcpLayerTopRowReads.state_mem_single htw1) ?_
    states_rest
    case fin_past_iss =>
      exact fun _ at' h => by rw [hsend1] at h ⊢; exact savedRec.fin_past_iss at' h
    case closing_tw_early =>
      -- the restore empties the out-of-order runs (`timeWaitRestoreRow`)
      exact fun _ => by subst hrow1; rfl
    case timer_resend_cursor =>
      exact TcpLayerTopRowReads.timeoutResendCursor_of_not_timeout (by
        rw [hcong1]; exact savedRec.resent.2.2.2)
    case fast_una_le =>
      intro _ fast
      rw [hcong1] at fast
      rw [hsend1, hcong1]
      exact savedRec.fast_una_le fast
    case fast_recover_lt_ru =>
      intro _ on fast
      have hru1 : row1.ecn.reduced_until = sv.ecn.reduced_until := by rw [hrow1]; rfl
      rw [hag1] at on
      rw [hcong1] at fast
      rw [hcong1, hru1]
      exact savedRec.fast_recover_lt_ru on fast
    case cwnd_le_largest =>
      intro _
      rw [hcong1]
      exact savedRec.cwnd_le_largest
    case cwnd_floor =>
      -- the restored row is the saved TIME-WAIT incarnation
      intro _
      have hs1 : row1.send = sv.send := by rw [hrow1]; rfl
      have hr1 : row1.retrans.probe_at = sv.retrans.probe_at := by rw [hrow1]; rfl
      rw [hcong1, hs1, hr1]
      exact savedRec.cwnd_floor
    case mss_pos =>
      intro _
      rw [hcong1]
      exact savedRec.mss_pos
    case ka_off_probes =>
      exact TcpLayerTopRowReads.kaOffProbes_of_zero hprobes1
    case tw_probes_zero =>
      exact TcpLayerTopRowReads.twProbesZero_of_zero hprobes1
    case ecn_off_quiet =>
      exact fun _ hoff => by
        rw [hece1]; exact savedRec.ecn_off_quiet (hag1 ▸ hoff)
    case ecn_may_mark =>
      exact fun _ _ _ hon => by
        rw [hproto]; exact savedRec.ecn_may_mark (hag1 ▸ hon)
    case tw_no_handoff =>
      exact fun _ => hhf1.trans savedRec.no_handoff
    case challenge_sync =>
      exact fun _ =>
        ⟨by rw [hchal_win, hnow1]; exact Nat.le_trans savedRec.challenge_window hle_now,
         fun rb k => by
           rw [hag, hent, hchal_win]
           exact Nat.le_trans hchal_le (Nat.le_trans (savedRec.challenge_count rb k)
             (TcpLayerTopDataRfcRx.challengeCountSince_le_append
               (tcpLocalConfigOf rb k) prev.agreed (entries prev.log.dropLast) sfx
               sv.challenge.window_ms.val))⟩
    case probe_sync =>
      exact fun _ => by
        refine ⟨?_, ?_⟩
        · change row1.retrans.probe_seen = true ↔
            ((withPrefix d.proto).any fun pe => match pe.2 with
              | .sent x => isEffProbe d.agreed pe.1 x.seg | _ => false) = true
          rw [hpseen1, hag, hproto]; exact savedRec.probe_seen
        · rw [hpans1, hpseen1]; exact savedRec.probe_answered
    case shift_off =>
      exact fun _ _ off => by
        rw [hag1] at off ⊢
        exact savedRec.shift_off off
    case rto_armed =>
      exact TcpLayerTopRowReads.rtoArmed_of_una_eq_max (by rw [hsend1]; exact hunaMax)
  exact ⟨hRec1, hReads1, RowPathCong.of_idle (fun _ => htw1),
    RowSackCong.of_empty (first := TcpLayerTopRowSack.FirstOwed.of_none_out (by rw [hsend1]; have := congrArg UScalar.val hunaMax; omega)) (by rw [hsacked1]; rfl) (fun _ => by
      show sackedBlocksSinceRto d.agreed (entries d.log) = []
      rw [hag, hent, TcpLayerTopRowSack.sackedBlocks_append _ _ sfx
        (fun e he t => (hquiet e he).2.1 t)
        (fun e he x m heq => by
          have hq := (hquiet e he).1
          subst heq
          simp [Entry.event?] at hq)]
      exact savedRec.sack_nil)⟩


/-- **The restored TIME-WAIT row's records from the rows invariant.** The
reopened SYN-RECEIVED row `row` in slot `i` has the record `pre ++ [prev, inc]`
and the saved incarnation `sv`; the restore writes
`{ timeWaitRestoreRow rowR1 sv with incarnation.cold_mask := mask, changed := true }`
for the row `rowR1` the R2 return hands it. `RowsInv.reopen_saved_sync` gives
`SavedTw`, and the reopened row's `SavedEst` gives the saved estimator and
records. -/
theorem rowRecords_restored_of_rows {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} (hRows : RowsInv mem laws config key s cs l)
    {i : Usize} {row rowR1 row1 : conn.Conn Bf Rn} {pre : List (Inc Msg)} {prev inc : Inc Msg}
    {sv : conn.Incarnation} {mask : U8}
    (hslot : SlotSome mem s i row) (hsr : row.state = .SynReceived)
    (hftw : row.reopen.from_tw = true) (hsv : row.reopen.saved = some sv)
    (hL : cs (slotRecordId i row) = pre ++ [prev, inc])
    (savedEst : SavedEst row (cs (slotRecordId i row)))
    (hle_now : row.now.val ≤ rowR1.now.val)
    (hrow1 : row1 = { TcpLayerTopTimersTickRto.timeWaitRestoreRow rowR1 sv with
      incarnation.cold_mask := mask, changed := true })
    (hmaskLim : (mask.val &&& conn.COLD_LIMITED.val) = (sv.cold_mask.val &&& conn.COLD_LIMITED.val)) :
    RowRecords (runsLaw laws) row1 (resumedNext prev inc) := by
  have hft : HasFourTuple row.state := by rw [hsr]; trivial
  have hlastInc : (cs (slotRecordId i row)).getLast? = some inc := by rw [hL]; simp
  have hft4 := (hRows.slot_wf i row hslot).connected
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, inc0, last0, rmi0, _⟩ := hft4 hft
  rw [hlastInc] at last0
  obtain rfl := Option.some.inj last0
  have hact : ActiveRowInc mem laws s cs l i row inc :=
    ⟨hslot, by rw [hsr]; exact conn.State.noConfusion, hlastInc, rmi0⟩
  obtain ⟨_, _, sv0, pre0, prev0, hsv0, hcs0, hbody0, -⟩ := hRows.reopen_saved_sync i row inc hact hftw
  obtain rfl := Option.some.inj (hsv.symm.trans hsv0)
  obtain ⟨_, hcons⟩ := List.append_inj' (hL.symm.trans hcs0) rfl
  obtain rfl := (List.cons.inj hcons).1
  exact rowRecords_restore_time_wait hbody0 savedEst
    (savedEst hsr hftw sv pre prev inc hsv hL).2 hsr hftw hsv hL hle_now hrow1 hmaskLim


/-- The run facts `tick_return_tw_run` needs, from the slot invariant of a
four-tuple row. -/
theorem runPre_of_slotInv {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {clk : U64} {ro ao : Bool} {slot : Usize} {row : conn.Conn Bf Rn}
    (hinv : TcpLayerTopTimersTickSlot.SlotInv laws config key cs l clk ro ao slot row)
    (hft : HasFourTuple row.state) :
    RunPre row := by
  have hfr := hinv.slot_wf.connected
  obtain ⟨_, a2, a3, a4, _, a6, _, _, _, _, _, _, _, _, _, _, a17, a18, a19, a20, _, _, _, _,
    _, a26, _⟩ := hfr hft
  obtain ⟨e1, _, e3, e4, -⟩ := hinv.idle_deadlines_exact
  exact
    { iss := fun _ => a2
      una := Nat.le_trans a3 a4
      diff := (span_of_room a6)
      mss := a26.1
      cfg := hinv.rtt_min_floor.2
      valid := a17
      bounded := a18
      rto_lo := a19
      rto_hi := a20
      idle_exact := ⟨e1, fun hoff => ⟨(e3 hoff).1, (e3 hoff).2.1⟩, e4⟩ }

/-- The R2 return of a reopened SYN-RECEIVED row leaves it in TIME-WAIT, or
CLOSED when the restored 2 MSL already ran out. -/
theorem return_tw_run_state {row row1 : conn.Conn Bf Rn} {clk : U64}
    (hle : row.now.val ≤ clk.val) (hpre : RunPre row) (hdue : ReturnTimeWait row clk)
    (hrun : output.Conn.tick mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row clk = ok row1) :
    row1.state = .TimeWait ∨ row1.state = .Closed := by
  obtain ⟨rowI, rowR1, self1, hk, hmark, hres, hclIfDue, hkeepIfNotDue⟩ :=
    tick_return_tw_run mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row row1 clk hle hpre hdue hrun
  by_cases hdueSelf : TwDue self1 clk
  · right
    obtain ⟨_, r', _, hcl', hr', _, _, _, _⟩ :=
      TcpLayerTopTimersTickRow.close_row_spec
        mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
        { self1 with reports := { self1.reports with close := conn.CloseReport.Normal, pending := true } }
    rw [TcpLayerArrive.ok_inj ((hclIfDue hdueSelf).symm.trans hcl'), hr']
  · left
    obtain ⟨sv, hsv⟩ := Option.isSome_iff_exists.mp hdue.2.2
    have hpresR1 : rowR1.reopen.saved = some sv := by
      rw [marked_restore_saved hk hmark]; exact hsv
    obtain ⟨mask, hactual, _⟩ :=
      TcpLayerTopTimersTickRto.restore_time_wait_spec
        mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
        rowR1 sv hpresR1
    rw [hkeepIfNotDue hdueSelf, TcpLayerArrive.ok_inj (hres.symm.trans hactual)]
    all_goals rfl

/-- **The restored TIME-WAIT row's records from an R2 return run** of the
reopened SYN-RECEIVED row `row` in slot `i` whose saved TIME-WAIT is still
running (`row1.state = .TimeWait`). -/
theorem rowRecords_return_tw_of_run {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {clk : U64} {ro ao : Bool}
    (hRows : RowsInv mem laws config key s cs l)
    {i : Usize} {row row1 : conn.Conn Bf Rn} {pre : List (Inc Msg)} {prev inc : Inc Msg}
    (hinv : TcpLayerTopTimersTickSlot.SlotInv laws config key cs l clk ro ao i row)
    (hslot : SlotSome mem s i row)
    (hle : row.now.val ≤ clk.val)
    (hdue : ReturnTimeWait row clk)
    (hrun : output.Conn.tick mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row clk = ok row1)
    (htw : row1.state = .TimeWait)
    (hL : cs (slotRecordId i row) = pre ++ [prev, inc])
    (savedEst : SavedEst row (cs (slotRecordId i row))) :
    RowRecords (runsLaw laws) row1 (resumedNext prev inc) := by
  have hsr : row.state = .SynReceived := hdue.1.1
  have hft : HasFourTuple row.state := by rw [hsr]; trivial
  have hpre : RunPre row := runPre_of_slotInv hinv hft
  obtain ⟨rowI, rowR1, self1, hk, hmark, hres, hclIfDue, hkeepIfNotDue⟩ :=
    tick_return_tw_run mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row row1 clk hle hpre hdue hrun
  have hnotTwSelf : ¬ TwDue self1 clk := by
    intro hdueSelf
    obtain ⟨_, r', _, hcl', hr', _, _, _, _⟩ :=
      TcpLayerTopTimersTickRow.close_row_spec
        mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
        { self1 with reports := { self1.reports with close := conn.CloseReport.Normal, pending := true } }
    have hr1eq : row1 = r' := TcpLayerArrive.ok_inj ((hclIfDue hdueSelf).symm.trans hcl')
    rw [hr1eq, hr'] at htw; cases htw
  obtain ⟨sv, hsv⟩ := Option.isSome_iff_exists.mp hdue.2.2
  have hpresR1 : rowR1.reopen.saved = some sv := by
    rw [marked_restore_saved hk hmark]; exact hsv
  obtain ⟨mask, hactual, _⟩ :=
    TcpLayerTopTimersTickRto.restore_time_wait_spec
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      rowR1 sv hpresR1
  have hmaskLim := TcpLayerTopTimersTickRto.restore_time_wait_lim
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    rowR1 sv hpresR1 mask hactual
  have hselfEq : self1 = { TcpLayerTopTimersTickRto.timeWaitRestoreRow rowR1 sv with
      incarnation.cold_mask := mask, changed := true } :=
    TcpLayerArrive.ok_inj (hres.symm.trans hactual)
  have hnowI : rowI.now = clk := by
    rcases hk with rfl | ⟨_, r1, ka, ut, it, wt, hr1, rfl, _⟩
    · rfl
    · rcases hr1 with rfl | ⟨_, _, ⟨_, _, rfl⟩ | rfl⟩ <;> rfl
  have hnowR1 : rowR1.now = rowI.now := by
    by_cases h1 : R1Hit rowI clk
    · rw [hmark.1 h1]
    · rw [hmark.2 h1]
  exact rowRecords_restored_of_rows hRows hslot hsr hdue.2.1 hsv hL savedEst
    (by rw [hnowR1, hnowI]; exact hle) ((hkeepIfNotDue hnotTwSelf).trans hselfEq) hmaskLim

end

end TcpLayerTopRowsInvPlusReturns

#print axioms TcpLayerTopRowsInvPlusReturns.rowRecords_restore_time_wait
#print axioms TcpLayerTopRowsInvPlusReturns.rowRecords_restored_of_rows
#print axioms TcpLayerTopRowsInvPlusReturns.return_tw_run_state
#print axioms TcpLayerTopRowsInvPlusReturns.rowRecords_return_tw_of_run
#print axioms TcpLayerTopRowsInvPlusReturns.lastRecords_resumed
#print axioms TcpLayerTopRowsInvPlusReturns.recordsInv_tw_return
#print axioms TcpLayerTopRowsInvPlusReturns.return_tw_keep_step_plus
#print axioms TcpLayerTopRowsInvPlusReturns.tick_return_tw_rel_with_timing_plus
#print axioms TcpLayerTopRowsInvPlusReturns.recordsInv_out_tw
#print axioms TcpLayerTopRowsInvPlusReturns.tick_row_out_return_tw_with_timing_plus
#print axioms TcpLayerTopRowsInvPlusReturns.tick_row_out_ecn_release_with_last_plus
#print axioms TcpLayerTopRowsInvPlusReturns.rel_of_slot_reincarnate_plus
#print axioms TcpLayerTopRowsInvPlusReturns.tick_return_listen_rel_with_timing_plus
