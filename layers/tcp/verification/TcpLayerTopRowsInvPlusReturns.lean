import TcpLayerTopRowsInvPlusSteps
import TcpLayerTopTimersTickReturnTwStep
import TcpLayerTopTimersTickReturnOut
import TcpLayerTopTimersTickEcnRel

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


end

end TcpLayerTopRowsInvPlusReturns

#print axioms TcpLayerTopRowsInvPlusReturns.lastRecords_resumed
#print axioms TcpLayerTopRowsInvPlusReturns.recordsInv_tw_return
#print axioms TcpLayerTopRowsInvPlusReturns.return_tw_keep_step_plus
#print axioms TcpLayerTopRowsInvPlusReturns.tick_return_tw_rel_with_timing_plus
#print axioms TcpLayerTopRowsInvPlusReturns.recordsInv_out_tw
#print axioms TcpLayerTopRowsInvPlusReturns.tick_row_out_return_tw_with_timing_plus
#print axioms TcpLayerTopRowsInvPlusReturns.tick_row_out_ecn_release_with_last_plus
#print axioms TcpLayerTopRowsInvPlusReturns.rel_of_slot_reincarnate_plus
#print axioms TcpLayerTopRowsInvPlusReturns.tick_return_listen_rel_with_timing_plus
