import TcpLayerTopTimersTickEcnRel
import TcpLayerTopTimersTickDeferredReceipt
import TcpLayerTopTimersPrepareCompose
import TcpLayerTopRowsInvPlusKit
import TcpLayerTopTimersRowEmitInputs

/-! # Phase 4 (`TcpLayerTopTimersTickHeldFuture`): ECN hold release with pending deferred first-send deadline

Discharges and audits the `timerHeldFuture` binder of `TcpLayerTopTimersTickDeferredReceipt`:
```
SelectedTickReceipt laws config key
  (fun row now => TickHeldDeferred row now ∧ ¬ DeferredDeadlineDue row now)
  (some fun es => ∀ nm pair t, closeEv nm pair (.timerExpired t) ∉ es)
```

When `TickHeldDeferred row now ∧ ¬ DeferredDeadlineDue row now` holds on a live row:
1. `output.Conn.tick` runs `idle_due` with `closed = false` (`IdleKept`), releases the ECN
   timer hold (`ecn.timer_hold := false`), restores the retransmission deadline to
   `min (row.retrans.una_since.val + row.rtt.rto.val) seq.FAR.val`, refreshes `cold_mask`,
   and observes that the restored deadline is not yet reached (`¬ DeferredDeadlineDue`), so it
   skips `retransmit_timeout` (keeping `rtt.rto` and `retrans.retransmissions` unchanged) and
   settles `ack_owed`, `timers.ack`, `timers.persist`, and `timers.wake`.
2. Because the native step does not back off `rtt.rto` or increment `retrans.retransmissions`
   (and the receipt's event constraint forbids logging `.timerExpired`), the step logs no
   call events (`es = []`, `cs' = cs`, `inc' = inc`).
3. Every `SlotInv` clause (`rto_floor` included, using `1000 ≤ row.rtt.rto.val` and
   `row.retrans.una_since.val ≤ row.now.val` from `RowsInv.slot_wf`), every `RowMatchesInc`
   clause except `ecn_sync`'s unanswered 1-SMSS ECE timer-hold clause outside `TIME-WAIT` and
   `tw_retransmit_clear` in `TIME-WAIT`, and `RecordsInv` (`RowRecords` + `SavedEst`) hold
   unconditionally.
4. Under `RowReads` (`RowsInvPlus`), `RowReads.tw_no_handoff` rules out `row.state = .TimeWait`
   whenever `row.retrans.first_handoff = .Deferred`, discharging `tw_retransmit_clear`
   unconditionally.
5. The single remaining obligation is `NoUnansweredOneSmssEce inc` (the 9th conjunct of
   `RowMatchesInc.ecn_sync` when `ecn.timer_hold = false` outside `TIME-WAIT`). We prove formal
   obstruction witnesses (`tick_held_future_clears_timer_hold`,
   `tick_held_future_unanswered_ece_no_rmi_same_inc`, and
   `tick_held_future_unanswered_ece_no_rmi_no_timer_ext`) showing that if `inc.log` contains an
   unanswered 1-SMSS ECE reaction while `row.state ≠ .TimeWait`, clearing
   `ecn.timer_hold := false` without logging `.timerExpired` makes `RowMatchesInc`
   impossible.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopFrame
open TcpLayerTopTimersTickSlot
open TcpLayerTopTimersTickNow
open TcpLayerTopTimersTickFrame
open TcpLayerTopTimersTickTake
open TcpLayerTopTimersTickHost
open TcpLayerTopTimersTickCalmIdle
open TcpLayerTopTimersTickCalmTail
open TcpLayerTopTimersTickEcnShape
open TcpLayerTopTimersTickRelOut
open TcpLayerTopTimersTickCloseLog (closeEv)
open TcpLayerTopTimersTickRtoOk (TickRowRecordsAfter TickRowRecords TickHeldDeferred
  DeferredDeadlineDue SelectedTickReceipt TickDeferredReceipt)
open TcpLayerTopTimersTickDeferredReceipt (DeferredHostInputs tickDeferredReceipt_of_inputs)
open TcpLayerTopRowsInvPlus (RowRecords LastRecords RecordsInv RowsInvPlus ReopenKept
  recordsInv_step)
open TcpLayerTopRowsInvPlusSteps (SendColdKept rowRecords_of_append_finAckOwed)
open TcpLayerScoreboard (ok_inj)

set_option autoImplicit false

namespace TcpLayerTopTimersTickHeldFuture

/-! ## Section 1: Minimal residual predicate and `RowReads` reduction -/

/-- Every 1-SMSS congestion-window reaction to a processed ECE segment in `inc.log` has
already been answered by a subsequent `.timerExpired` entry (the exact 9th conjunct of
`RowMatchesInc.ecn_sync` outside `TIME-WAIT` when `ecn.timer_hold = false`). -/
def NoUnansweredOneSmssEce (inc : Inc Msg) : Prop :=
  ∀ i x m, (entries inc.log)[i]? = some (.received x m) → x.d.action = .process →
    x.seg.header.flags.ece = true → ecnMayMark (proj ((entries inc.log).take i)) = true →
    reducedThisWindow inc.agreed ((entries inc.log).take i) = false →
    ∀ c, congestionNow ((entries inc.log).take i) = some c → c.cwnd ≤ c.smss →
    ¬ (∀ j, i < j → j < (entries inc.log).length → ∀ e', (entries inc.log)[j]? = some e' →
      e'.ecnHoldExpiry? = none)

/-- Minimal per-slot residual for the `heldFuture` branch (`TickHeldDeferred row now ∧
¬ DeferredDeadlineDue row now`):
* in `TIME-WAIT` (unreachable under `RowReads.tw_no_handoff`), the restored retransmit
  deadline must be `seq.FAR`;
* outside `TIME-WAIT`, `inc.log` has no unanswered 1-SMSS ECE reaction
  (`NoUnansweredOneSmssEce inc`). -/
def HeldFutureResidual {B E : Type} (row : conn.Conn B E) (inc : Inc Msg) (now : U64) : Prop :=
  TickHeldDeferred row now → ¬ DeferredDeadlineDue row now →
    (row.state = .TimeWait →
      min (row.retrans.una_since.val + row.rtt.rto.val) seq.FAR.val = seq.FAR.val) ∧
    (row.state ≠ .TimeWait → NoUnansweredOneSmssEce inc)

/-- Per-host `HeldFutureResidual` for every live slot against its record's last incarnation. -/
def HeldFutureHostResidual {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)
    (s : Tcp M Bf Rn Rw Ow) (cs : Nat → List (Inc Msg)) (now : U64) : Prop :=
  ∀ i row, SlotSome mem s i row → ∀ inc, (cs (slotRecordId i row)).getLast? = some inc →
    HeldFutureResidual row inc now

/-- Under `RowReads`, a row with `retrans.first_handoff = .Deferred` cannot be in `TIME-WAIT`
(`RowReads.tw_no_handoff`). -/
theorem no_timeWait_of_rowReads_deferred {Bf Rn : Type} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (reads : TcpLayerTopRowReads.RowReads row inc)
    (deferred : row.retrans.first_handoff = .Deferred) :
    row.state ≠ .TimeWait := by
  intro htw
  have hnone := reads.tw_no_handoff htw
  rw [deferred] at hnone
  cases hnone

/-- Under `RowReads` (carried by `RowsInvPlus`), `HeldFutureResidual` reduces strictly to
`NoUnansweredOneSmssEce inc`. -/
theorem heldFutureResidual_of_rowReads {Bf Rn : Type} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    {now : U64}
    (reads : TcpLayerTopRowReads.RowReads row inc)
    (noUnanswered : TickHeldDeferred row now → ¬ DeferredDeadlineDue row now →
      NoUnansweredOneSmssEce inc) :
    HeldFutureResidual row inc now := by
  intro held notDue
  refine ⟨fun htw => (no_timeWait_of_rowReads_deferred reads held.2 htw).elim,
    fun _ => noUnanswered held notDue⟩

/-! ## Section 2: Formal counterexample / obstruction audit theorems -/

section CounterexampleAudit

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-- **Native state after a `heldFuture` tick.**
On any slot satisfying `SlotInv` and `TickHeldDeferred row now ∧ ¬ DeferredDeadlineDue row now`
at the host clock `now = clk`, `output.Conn.tick` clears `ecn.timer_hold := false`, keeps
`state`, `send`, `retrans`, `rtt`, `karn`, `resend`, `send_cold`, and `reports`, and sets
`timers.retransmit.val = min (row.retrans.una_since.val + row.rtt.rto.val) seq.FAR.val`. -/
theorem tick_held_future_clears_timer_hold
    {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {clk : U64} {ro ao : Bool} {i : Usize} {row row1 : conn.Conn Bf Rn} {now : U64}
    (inv : SlotInv laws config key cs l clk ro ao i row)
    (clock : now = clk)
    (held : TickHeldDeferred row now)
    (notDue : ¬ DeferredDeadlineDue row now)
    (run : output.Conn.tick mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row now = ok row1) :
    row1.ecn.timer_hold = false ∧
    row1.state = row.state ∧
    row1.send = row.send ∧
    row1.retrans = row.retrans ∧
    row1.rtt = row.rtt ∧
    row1.timers.retransmit.val = min (row.retrans.una_since.val + row.rtt.rto.val) seq.FAR.val := by
  obtain ⟨hstate, hsend, hretrans, hrtt, _, _, _, _, hecn, hret⟩ :=
    tick_ecn_pacing_only_fields
      mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst
      inv clock held.1 held.2 notDue run
  have hhold : row1.ecn.timer_hold = false := by
    rw [hecn]
  exact ⟨hhold, hstate, hsend, hretrans, hrtt, hret⟩

/-- Appending any entries `esEntries` that contain no `.timerExpired` cannot answer a
previously unanswered 1-SMSS ECE reaction in `RowMatchesInc.ecn_sync`. -/
theorem noUnansweredOneSmssEce_of_append_no_timer {inc : Inc Msg} {esEntries : List (Entry Msg)}
    (noTimer : ∀ e ∈ esEntries, e.ecnHoldExpiry? = none)
    (hok :
      ∀ i x m, (entries inc.log ++ esEntries)[i]? = some (.received x m) → x.d.action = .process →
        x.seg.header.flags.ece = true →
        ecnMayMark (proj ((entries inc.log ++ esEntries).take i)) = true →
        reducedThisWindow inc.agreed ((entries inc.log ++ esEntries).take i) = false →
        ∀ c, congestionNow ((entries inc.log ++ esEntries).take i) = some c → c.cwnd ≤ c.smss →
        (∀ j, i < j → j < (entries inc.log ++ esEntries).length →
          ∀ e', (entries inc.log ++ esEntries)[j]? = some e' →
            e'.ecnHoldExpiry? = none) →
        False) :
    NoUnansweredOneSmssEce inc := by
  intro idx x m hget hact hece hmay hred c hcong hcwnd hno
  have hlt : idx < (entries inc.log).length := by
    by_contra hge
    have hnone : (entries inc.log)[idx]? = none :=
      List.getElem?_eq_none (Nat.le_of_not_lt hge)
    rw [hget] at hnone
    cases hnone
  have hgetApp : (entries inc.log ++ esEntries)[idx]? = some (.received x m) := by
    rw [List.getElem?_append_left hlt]
    exact hget
  have htakeApp : (entries inc.log ++ esEntries).take idx =
      (entries inc.log).take idx :=
    List.take_append_of_le_length (Nat.le_of_lt hlt)
  have hmayApp : ecnMayMark (proj ((entries inc.log ++ esEntries).take idx)) = true := by
    rw [htakeApp]; exact hmay
  have hredApp : reducedThisWindow inc.agreed
      ((entries inc.log ++ esEntries).take idx) = false := by
    rw [htakeApp]; exact hred
  have hcongApp : congestionNow ((entries inc.log ++ esEntries).take idx) = some c := by
    rw [htakeApp]; exact hcong
  refine hok idx x m hgetApp hact hece hmayApp hredApp c hcongApp hcwnd ?_
  intro j hjgt _ e' hje
  by_cases hjlt : j < (entries inc.log).length
  · rw [List.getElem?_append_left hjlt] at hje
    exact hno j hjgt hjlt e' hje
  · have hjle : (entries inc.log).length ≤ j := Nat.le_of_not_lt hjlt
    rw [List.getElem?_append_right hjle] at hje
    have hmem : e' ∈ esEntries := List.mem_of_getElem? hje
    exact noTimer e' hmem

/-- **Formal obstruction theorem (any non-`.timerExpired` extension).**
If `row.state ≠ .TimeWait` and `¬ NoUnansweredOneSmssEce inc`, then after `output.Conn.tick`
runs on `TickHeldDeferred row now ∧ ¬ DeferredDeadlineDue row now` producing `row1`,
`RowMatchesInc` cannot hold between `row1` and any incarnation `inc'` with
`inc'.agreed = inc.agreed` and `entries inc'.log = entries inc.log ++ esEntries` when
`esEntries` contains no `.timerExpired`. -/
theorem tick_held_future_unanswered_ece_no_rmi_no_timer_ext
    {cs : Nat → List (Inc Msg)} {l l' : List (CallsEv Msg)}
    {clk : U64} {ro ao : Bool} {i : Usize} {nm : Nat}
    {row row1 : conn.Conn Bf Rn} {inc inc' : Inc Msg} {now : U64}
    {esEntries : List (Entry Msg)}
    (inv : SlotInv laws config key cs l clk ro ao i row)
    (clock : now = clk)
    (held : TickHeldDeferred row now)
    (notDue : ¬ DeferredDeadlineDue row now)
    (notTw : row.state ≠ .TimeWait)
    (unanswered : ¬ NoUnansweredOneSmssEce inc)
    (agreedEq : inc'.agreed = inc.agreed)
    (logEq : entries inc'.log = entries inc.log ++ esEntries)
    (noTimer : ∀ e ∈ esEntries, e.ecnHoldExpiry? = none)
    (run : output.Conn.tick mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row now = ok row1) :
    ¬ RowMatchesInc (bufLaw laws) (runsLaw laws) l' nm row1 inc' := by
  intro hrm1
  have hft : HasFourTuple row.state :=
    TcpLayerTopTimersTickRelCalm.hasFourTuple_of_due inv (Or.inl held.1.2.1)
  obtain ⟨hhold1, hstate1, _, _, _, _⟩ :=
    tick_held_future_clears_timer_hold inv clock held notDue run
  have hft1 : HasFourTuple row1.state := by rw [hstate1]; exact hft
  have hntw1 : row1.state ≠ .TimeWait := by rw [hstate1]; exact notTw
  have hece9 := (hrm1.ecn_sync hft1).2.2.2.2.2.2.2.2.1 hntw1
  dsimp only at hece9
  have hok :
      ∀ idx x m, (entries inc.log ++ esEntries)[idx]? = some (.received x m) →
        x.d.action = .process → x.seg.header.flags.ece = true →
        ecnMayMark (proj ((entries inc.log ++ esEntries).take idx)) = true →
        reducedThisWindow inc.agreed ((entries inc.log ++ esEntries).take idx) = false →
        ∀ c, congestionNow ((entries inc.log ++ esEntries).take idx) = some c →
          c.cwnd ≤ c.smss →
          (∀ j, idx < j → j < (entries inc.log ++ esEntries).length →
            ∀ e', (entries inc.log ++ esEntries)[j]? = some e' →
              e'.ecnHoldExpiry? = none) →
          False := by
    intro idx x m hget hact hece hmay hred c hcong hcwnd hno
    rw [← logEq] at hget hmay hred hcong hno
    rw [← agreedEq] at hred
    have hhold_true := (hece9 idx x m hget hact hece hmay hred c hcong hcwnd hno).1
    rw [hhold1] at hhold_true
    cases hhold_true
  exact unanswered (noUnansweredOneSmssEce_of_append_no_timer noTimer hok)

/-- **Formal obstruction theorem (unchanged incarnation `inc`).**
Specializing `tick_held_future_unanswered_ece_no_rmi_no_timer_ext` to `esEntries = []`:
when `row.state ≠ .TimeWait` and `¬ NoUnansweredOneSmssEce inc`, the post-tick row `row1`
cannot satisfy `RowMatchesInc` against `inc`. -/
theorem tick_held_future_unanswered_ece_no_rmi_same_inc
    {cs : Nat → List (Inc Msg)} {l l' : List (CallsEv Msg)}
    {clk : U64} {ro ao : Bool} {i : Usize} {nm : Nat}
    {row row1 : conn.Conn Bf Rn} {inc : Inc Msg} {now : U64}
    (inv : SlotInv laws config key cs l clk ro ao i row)
    (clock : now = clk)
    (held : TickHeldDeferred row now)
    (notDue : ¬ DeferredDeadlineDue row now)
    (notTw : row.state ≠ .TimeWait)
    (unanswered : ¬ NoUnansweredOneSmssEce inc)
    (run : output.Conn.tick mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row now = ok row1) :
    ¬ RowMatchesInc (bufLaw laws) (runsLaw laws) l' nm row1 inc :=
  tick_held_future_unanswered_ece_no_rmi_no_timer_ext (esEntries := [])
    inv clock held notDue notTw unanswered rfl (by simp)
    (fun _ h => by cases h) run

end CounterexampleAudit

/-! ## Section 3: `RowMatchesInc`, `SlotInv`, and `RowRecords` across `heldFuture` -/

private def holdReleaseKept : List Obs :=
  [.names, .awaits, .live, .owed, .obl, .bytesSent, .phase, .calls, .syns,
   .stateFlags, .snd, .streams, .rcv, .sentAcks, .ts, .rxProc, .alive, .rto, .stall,
   .pfx, .karnF, .pathRoom, .ackAllowance, .settingsRead]

private theorem holdRelease_log_kept (nm : Nat) (l : List (CallsEv Msg)) (inc : Inc Msg)
    (t : Nat)
    (obligations : NoPendingEndpointObligations tcpEndpointConfig inc.agreed
      (entries inc.log ++ [.ecnHoldReleased t]) inc.start.isReopened) :
    let release : Entry Msg := .ecnHoldReleased t
    let events := [TcpLayerTopTimersTickCloseLog.closeEv nm inc.pair release]
    ∀ o ∈ holdReleaseKept, o.Kept nm l inc (l ++ events) [Ev.entry release] := by
  dsimp only
  set release : Entry Msg := .ecnHoldReleased t
  set es : List (Entry Msg) := [release]
  have hentries : entries (Inc.appendOwn inc [Ev.entry release]).log = entries inc.log ++ es := by
    rw [appendOwn_entries]
    simp [entries, es]
  have hproto : (Inc.appendOwn inc [Ev.entry release]).proto = inc.proto := by
    unfold Conn.proto
    rw [show (Inc.appendOwn inc [Ev.entry release]).toConn.log = (Inc.appendOwn inc [Ev.entry release]).log from rfl]
    rw [show inc.toConn.log = inc.log from rfl]
    rw [hentries]
    simp [es, release, proj, List.filterMap_append, Entry.event?]
  have hquiet : ∀ e ∈ es, TcpLayerTopTimersUserTimeout.IsNonWireTxRx e := by
    intro e member
    obtain rfl := List.mem_singleton.mp member
    exact ⟨(fun _ _ h => by cases h), (fun _ _ h => by cases h),
      (fun _ h => by cases h), (fun _ h => by cases h)⟩
  have hstall_q : ∀ e ∈ es, TcpLayerTopTimersTickRtoRmiLog.StallQuiet e := fun e he => by
    obtain rfl := List.mem_singleton.mp he
    exact ⟨hquiet release (by simp [es, release]),
      (fun _ _ h => by dsimp only [release] at h; cases h),
      (fun _ _ h => by dsimp only [release] at h; cases h),
      (fun _ _ _ h => by dsimp only [release] at h; cases h)⟩
  have hnoSet : ∀ e ∈ es, e.setting = false := fun e he => by
    obtain rfl := List.mem_singleton.mp he; rfl
  have hlast_eq : ∀ {α : Type} (f : UserCall → Option α),
      lastCall (entries inc.log ++ es) f = lastCall (entries inc.log) f := fun f => by
    simp [lastCall, es, release, List.reverse_append, List.filterMap_append]
  have hany_eq : ∀ (g : Entry Msg → Bool), g release = false →
      (entries inc.log ++ es).any g = (entries inc.log).any g := fun g hg => by
    simp [es, List.any_append, hg]
  have hproj_eq : proj (entries inc.log ++ es) = proj (entries inc.log) := by
    rw [TcpLayerTopDataRfc.proj_append]
    simp [es, release, proj, Entry.event?]
  intro o ho
  cases o <;>
    first
    | exact False.elim ((by decide : _ ∉ holdReleaseKept) ho)
    | simp only [Obs.Kept, keptOf, appendOwn_agreed, appendOwn_start, hentries, hproto]
  case names =>
    rw [toHostLog_append]
    exact fun _ member => TcpLayerTopTimersTickLogParts.names_subset_append _ _ member
  case awaits =>
    rw [toHostLog_append,
      show [TcpLayerTopTimersTickCloseLog.closeEv nm inc.pair release] =
        [release].map (TcpLayerTopTimersTickCloseLog.closeEv nm inc.pair) from rfl,
      TcpLayerTopTimersTickCloseLog.toHostLog_closeEvs]
    apply TcpLayerTopTimersTickLogParts.awaitsAt_append_conns
    intro tag member
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp member
    obtain rfl := List.mem_singleton.mp he
    rfl
  case live =>
    refine ⟨id, id, id, ?_, ?_⟩
    · rw [hany_eq Entry.abortCall rfl]
      exact id
    · unfold connectionLive
      rw [hany_eq Entry.openCall rfl, hproj_eq]
      exact id
  case obl => exact fun _ => obligations
  case bytesSent => exact fun _ => trivial
  case calls =>
    refine ⟨?_, ?_, ?_, ?_⟩
    · unfold listening
      rw [hlast_eq, hproj_eq]
    · rw [appendOwn_log]
      apply TcpLayerTopTimersTickReads.listens_append_noOpen
      intro event member
      obtain rfl := List.mem_singleton.mp member
      rfl
    · exact hany_eq Entry.closeCall rfl
    · simp only [es, nagleOn, cubicOn, r2Now, userTimeoutNow, keepAliveNow, reportsOn, diffservNow,
        ttlNow, openedPassively, settingsNow, Settings.read_append,
        Settings.read_of_noSettings _ _ hnoSet, hlast_eq, and_self, trivial]
  case syns => simp
  case stateFlags => simp
  case snd => simp
  case streams =>
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · unfold sendStream; simp [es, release, List.filterMap_append]
    · unfold written sendStream; simp [es, release, List.filterMap_append]
    · exact TcpLayerTopTimersTickRtoRmiLog.sentNew_append_noSent inc.agreed es (entries inc.log)
        (fun e he => by obtain rfl := List.mem_singleton.mp he; exact fun _ _ h => by dsimp only [release] at h; cases h)
    · unfold receivedStream; simp [es, release, List.filterMap_append]
    · unfold urgentEndOffset
      rw [show es = [release] from rfl, TcpLayerTopHandshakeUserTrace.prefixes_snoc, List.foldl_append]
      rfl
  case rcv => simp
  case sentAcks => exact ⟨trivial, fun _ _ _ h => h⟩
  case ts => exact ⟨id, fun state hstate => ⟨state, hstate, rfl, rfl, rfl, rfl⟩⟩
  case rxProc => simp
  case alive => simp
  case rto =>
    exact ⟨TcpLayerTopHandshakeTickTrace.rtoAfter_snoc_neutral tcpEndpointConfig.rto
        inc.agreed (entries inc.log) release rfl
        (fun _ _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h),
      fun y => TcpLayerTopDataProcRetransObs.lastSend_snoc_nonSent_nonRtt tcpEndpointConfig.rto
        inc.agreed (entries inc.log) release y trivial⟩
  case stall =>
    refine ⟨by rw [hproj_eq], fun y hout => ?_⟩
    obtain ⟨_, hstall, hprobes, _⟩ := TcpLayerTopTimersTickRtoRmiLog.stall_append tcpEndpointConfig
      inc.agreed y t es (entries inc.log) hstall_q hout
    exact ⟨hstall, hprobes, fun k hss =>
      TcpLayerTopTimersTickRtoRmiLog.sameStall_append inc.agreed _ es y k hquiet hss⟩
  case pfx => exact ⟨es, rfl⟩
  case karnF =>
    intro Bf Rn bR bM eR eM lwB lwE rw h hft
    dsimp only [Fld.holds] at h ⊢
    simp only [appendOwn_agreed, appendOwn_entries, entries] at h ⊢
    obtain ⟨k1, k2⟩ := h hft
    refine ⟨fun ha => ?_, fun hst hna i s n hi hget hss honce y hy1 hy2 hocc => ?_⟩
    · obtain ⟨h1, h2, i, s, n, hi, hget, hs_at, hss, honce, hocc⟩ := k1 ha
      refine ⟨h1, h2, i, s, n, by simp; omega, by rwa [List.getElem?_append_left hi], hs_at,
        by rwa [List.take_append_of_le_length (Nat.le_of_lt hi)],
        (TcpLayerTopRowRecovery.sentOnce_snoc_iff (fun _ _ h => by cases h) hi).mpr honce, hocc⟩
    · have hilt : i < (entries inc.log).length :=
        TcpLayerTopHandshakeUserTrace.lt_of_getElem?_snoc_ne hget (fun h0 => by dsimp only [release] at h0; cases h0)
      rw [List.getElem?_append_left hilt] at hget
      rw [List.take_append_of_le_length (Nat.le_of_lt hilt)] at hss
      have honce0 := (TcpLayerTopRowRecovery.sentOnce_snoc_iff (fun _ _ h => by cases h) hilt).mp honce
      rcases k2 hst hna i s n hilt hget hss honce0 y hy1 hy2 hocc with
        ⟨k, tk, rk, hik, hklt, hkt⟩ | ⟨k, e', hik, hklt, hke, hmat⟩
      · exact Or.inl ⟨k, tk, rk, hik, by simp; omega, by rwa [List.getElem?_append_left hklt]⟩
      · exact Or.inr ⟨k, e', hik, by simp; omega, by rwa [List.getElem?_append_left hklt],
          by rwa [List.take_append_of_le_length (Nat.le_of_lt hklt)]⟩
  case pathRoom => exact fun old e hmem t0 n0 hkind => old e hmem t0 n0 hkind
  case settingsRead =>
    exact TcpLayerTopInv.settingsReads_append_noSettings inc.agreed inc.agreed
      inc.start.isReopened inc.start.isReopened (entries inc.log) es hnoSet

/-- The pacing release records the expiry while preserving the existing
retransmission history. The selected row has no transmitted flight. -/
theorem rmi_ecn_hold_released {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    {mask : U8} {deadline : U64} {now : Nat}
    (hrm : RowMatchesInc lwB lwE l nm row inc)
    (bounds : HasFourTuple row.state → RowBounds row)
    (four : HasFourTuple row.state)
    (emptyFlight : row.send.una = row.send.max)
    (notTimeWait : row.state ≠ .TimeWait)
    (clean : established inc.agreed inc.proto = true →
      inRecovery inc.agreed (entries inc.log) = false ∧
      (lossEpisode inc.agreed (entries inc.log)).1 = none)
    (pending : NoPendingEndpointObligations tcpEndpointConfig inc.agreed
      (entries inc.log ++ [.ecnHoldReleased now]) inc.start.isReopened) :
    let release : Entry Msg := .ecnHoldReleased now
    let out := { row with
      incarnation.ecn.timer_hold := false,
      incarnation.timers.retransmit := deadline,
      incarnation.cold_mask := mask }
    RowMatchesInc lwB lwE (l ++ [closeEv nm inc.pair release]) nm out
      (Inc.appendOwn inc [.entry release]) := by
  dsimp only
  set release : Entry Msg := .ecnHoldReleased now
  set inc' := Inc.appendOwn inc [Ev.entry release]
  have logEq : entries inc'.log = entries inc.log ++ [release] := by
    rw [appendOwn_entries]; simp [entries, release]
  have protoEq : inc'.proto = inc.proto := by
    unfold Conn.proto
    rw [show inc'.toConn.log = inc'.log from rfl, show inc.toConn.log = inc.log from rfl, logEq]
    simp [release, proj, List.filterMap_append, Entry.event?]
  have agb : inc'.agreed = inc.agreed := rfl
  have quiet : TcpLayerTopRowRecovery.Quiet release :=
    ⟨Or.inl rfl, (fun _ h => by cases h), (fun _ _ h => by cases h), (fun _ _ h => by cases h)⟩
  have congEq : congestionNow (entries inc'.log) = congestionNow (entries inc.log) := by
    unfold congestionNow
    rw [logEq, List.reverse_append]
    rfl
  have dupEq : dupAcks inc'.agreed (entries inc'.log) = dupAcks inc.agreed (entries inc.log) := by
    rw [agb, logEq]
    exact TcpLayerTopRowRecovery.dupAcks_snoc_quiet _ _ _ quiet
  have lossEq : lossEpisode inc'.agreed (entries inc'.log) = lossEpisode inc.agreed (entries inc.log) := by
    rw [agb, logEq]
    exact TcpLayerTopRowRecovery.lossEpisode_snoc_quiet _ _ _ quiet
  have noOutstanding : ¬ row.send.una.val < row.send.max.val := by
    rw [emptyFlight]
    exact Nat.lt_irrefl _
  have kept := holdRelease_log_kept nm l inc now pending
  refine rowMatchesInc_frame hrm bounds [.ecnState, .timersRetransmit] ?_ holdReleaseKept kept ?_
  · intro part unchanged
    cases part <;> simp [Part.Same, TcpLayerUser.connSynTimestampOffer] <;>
      exact False.elim (unchanged (by decide))
  frame_rest
  case listen_sync =>
    intro listens
    change row.state = .Listen at listens
    simpa [listens, HasFourTuple] using four
  case syn_recv_listen_carried =>
    intro sr hs hr
    change row.state = .SynReceived at sr
    have started : phase inc.agreed inc.proto ≠ .start := by
      rw [hrm.phase_eq]
      simp [rowPhase, sr]
    have carried : listenCarried inc'.agreed inc'.log = listenCarried inc.agreed inc.log := by
      change listenCarried inc.agreed (inc.log ++ [Ev.entry release]) = _
      exact TcpLayerTopTimersTickShared.listenCarried_snoc_nonUser_nonStart _ inc.log release started
        (fun _ _ eq => by cases eq) (fun _ eq => by cases eq)
    have awaits : awaitsAt nm (toHostLog (l ++ [closeEv nm inc.pair release])) =
        awaitsAt nm (toHostLog l) := by
      rw [toHostLog_append]
      exact TcpLayerTopRecoverable.awaitsAt_snoc nm nm
        ⟨some inc.pair, none, .entry release⟩ (toHostLog l) rfl
    simpa only [carried, awaits] using hrm.syn_recv_listen_carried sr hs hr
  case cong_sync =>
    intro _ est'
    have est : established inc.agreed inc.proto = true := by rwa [agb, protoEq] at est'
    obtain ⟨_, noEpisode⟩ := clean est
    obtain ⟨nowCong, smssLo, smssHi, dupAtLeast, dupBelow, fast, openEpisode, _, rto,
      hasWindow, lastWindow, prev, avoid, repair⟩ := hrm.cong_sync four est
    have recoveryEq : inRecovery inc'.agreed (entries inc'.log) = inRecovery inc.agreed (entries inc.log) := by
      unfold inRecovery
      rw [agb, logEq, TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
    have rtoEq : rtoRecoveryPoint inc'.agreed (entries inc'.log) = rtoRecoveryPoint inc.agreed (entries inc.log) := by
      unfold rtoRecoveryPoint
      rw [agb, logEq, TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
    refine ⟨by rw [congEq]; exact nowCong, smssLo, smssHi,
      by rw [dupEq]; exact dupAtLeast, by rw [dupEq]; exact dupBelow,
      by rw [recoveryEq, lossEq]; exact fast, by rw [recoveryEq, lossEq]; exact openEpisode,
      fun ep episode => by rw [lossEq, noEpisode] at episode; cases episode,
      by rw [rtoEq]; exact rto, by rw [protoEq]; exact hasWindow,
      by rw [protoEq]; exact lastWindow, ?_, ?_, ?_⟩
    · unfold rowPreviousLoss at prev ⊢
      rw [lossEq]
      exact prev
    · intro i tx more hi hget hsend y hlo hhi hocc
      exact False.elim (noOutstanding (lt_of_le_of_lt hlo hhi))
    · exact rowRepairHistory_append [release] repair logEq agb (Nat.le_refl _) (Nat.le_refl _)
        (Or.inl rfl) (Nat.le_refl _) (Nat.le_refl _) id
        (fun j x m found => by cases j <;> simp [release] at found)
        (fun j t cv pc found => by cases j <;> simp [release] at found)
  case ecn_sync =>
    intro _
    obtain ⟨ever, mark, must, echo, cwr, owed, reduced, _, _, offset, bound⟩ := hrm.ecn_sync four
    have sentEq : sentNew inc'.agreed (entries inc'.log) = sentNew inc.agreed (entries inc.log) := by
      unfold sentNew
      rw [agb, logEq, TcpLayerUser.prefixes_snoc, List.map_append, List.sum_append]
      simp [release]
    have offsetEq : lastReductionOffset inc'.agreed (entries inc'.log) =
        lastReductionOffset inc.agreed (entries inc.log) := by
      unfold lastReductionOffset
      rw [agb, logEq, TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
    refine ⟨by rw [protoEq]; exact ever, by rw [protoEq]; exact mark,
      by rw [protoEq]; exact must, by rw [protoEq]; exact echo,
      by rw [protoEq]; exact cwr, by rw [protoEq]; exact owed, ?_, (fun _ h => by cases h), ?_, ?_, bound⟩
    · unfold reducedThisWindow at reduced ⊢
      rw [offsetEq, sentEq, show proj (entries inc'.log) = inc.proto from protoEq]
      exact reduced
    · intro _ tr i x m hi _ _ _ _ _ _ _ noExpiry
      have beforeRelease : i < (entries inc.log).length := by
        dsimp only [tr] at hi
        rw [logEq] at hi
        exact TcpLayerTopHandshakeUserTrace.lt_of_getElem?_snoc_ne hi (fun h => by cases h)
      have contradiction := noExpiry (entries inc.log).length beforeRelease
        (by dsimp only [tr]; rw [logEq]; simp) release
        (by dsimp only [tr]; rw [logEq]; simp)
      cases contradiction
    · rw [offsetEq, sentEq, protoEq]
      exact offset
  case agreed_sync =>
    rw [protoEq]
    exact hrm.agreed_sync
  case retrans_sync => exact fun _ hlt => False.elim (noOutstanding hlt)
  case retrans_timer_ge_lastSend => exact fun _ _ hlt => False.elim (noOutstanding hlt)
  case tw_retransmit_clear => exact fun tw => False.elim (notTimeWait tw)

/-- Releasing the ECN timer hold while re-arming `timers.retransmit := deadline` on a row
with `send.una = send.max` preserves `RowMatchesInc` against the same incarnation `inc`
provided `deadline = seq.FAR` in `TIME-WAIT` and `NoUnansweredOneSmssEce inc` outside
`TIME-WAIT`. -/
theorem rmi_ecn_release_held_future {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    {mask : U8} {deadline : U64}
    (hrm : RowMatchesInc lwB lwE l nm row inc)
    (huna : row.send.una = row.send.max)
    (htw : row.state = .TimeWait → deadline = seq.FAR)
    (hece : row.state ≠ .TimeWait → NoUnansweredOneSmssEce inc) :
    RowMatchesInc lwB lwE l nm
      { row with
        incarnation.ecn.timer_hold := false,
        incarnation.timers.retransmit := deadline,
        incarnation.cold_mask := mask } inc := by
  refine TcpLayerTopFrame.rowMatchesInc_row_step hrm [.ecnState, .timersRetransmit] ?_ ?_
  · intro part unchanged
    cases part <;> simp [TcpLayerTopFrame.Part.Same, TcpLayerUser.connSynTimestampOffer] <;>
      exact False.elim (unchanged (by decide))
  frame_rest
  case ecn_sync =>
    intro hft
    obtain ⟨e1, e2, e3, e4, e5, e6, e7, _, _, e10⟩ := hrm.ecn_sync hft
    refine ⟨e1, e2, e3, e4, e5, e6, e7, ?_, ?_, e10⟩
    · intro _ hhold
      cases hhold
    · intro hntw
      dsimp only
      intro idx x m hget hact hece0 hmay hred c hcong hcwnd hno
      exact False.elim (hece hntw idx x m hget hact hece0 hmay hred c hcong hcwnd hno)
  case retrans_timer_ge_lastSend =>
    intro _ _ hlt
    change row.send.una.val < row.send.max.val at hlt
    rw [huna] at hlt
    exact (Nat.lt_irrefl _ hlt).elim
  case tw_retransmit_clear =>
    exact htw

section HeldFutureSlotAndRecords

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

private theorem rrd_of_bit {r r' : conn.Conn Bf Rn} (ho : r'.owes = r.owes)
    (hb : (r'.cold_mask.val &&& conn.COLD_DEFERRED.val) = (r.cold_mask.val &&& conn.COLD_DEFERRED.val)) :
    RowReadyOrDeferred r → RowReadyOrDeferred r' := fun hr =>
  hr.elim (fun h => Or.inl (ho.trans h)) (fun h => Or.inr (fun h0 => h (hb.symm.trans h0)))

/-- **Slot invariant across the `heldFuture` ECN timer-hold release.**
When `timers.retransmit` is set to `deadline` with
`deadline.val = min (row.retrans.una_since.val + row.rtt.rto.val) seq.FAR.val`,
`rto_floor` holds unconditionally using `t_arm := row.retrans.una_since.val`
(`row.retrans.una_since.val ≤ row.now.val` and `1000 ≤ row.rtt.rto.val` from `slot_wf`). -/
theorem slotInv_ecn_release_held_future
    (bR : core.convert.AsRef Bf (Slice U8)) (bM : core.convert.AsMut Bf (Slice U8))
    (eR : core.convert.AsRef Rn (Slice assemble.Run)) (eM : core.convert.AsMut Rn (Slice assemble.Run))
    {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {clk : U64} {ro ao : Bool} {i : Usize} {row r : conn.Conn Bf Rn} {deadline w : U64}
    {pre : List (Inc Msg)} {inc : Inc Msg}
    (h : SlotInv laws config key cs l clk ro ao i row) (hft : HasFourTuple row.state)
    (hmax : row.send.una = row.send.max)
    (hdeadline : deadline.val = min (row.retrans.una_since.val + row.rtt.rto.val) seq.FAR.val)
    (hr : conn.Conn.refresh_cold_mask bR bM eR eM
      { row with
        incarnation.ecn.timer_hold := false,
        incarnation.timers.retransmit := deadline } = ok r)
    (hw : w.val = min r.timers.retransmit.val
      (min r.timers.ack.val (min r.timers.time_wait.val
        (min r.timers.persist.val r.timers.idle.val))))
    (hcs : cs (slotRecordId i row) = pre ++ [inc])
    (hno : NoPendingEndpointObligations tcpEndpointConfig inc.agreed (entries inc.log)
      inc.start.isReopened)
    (hrm' : ∀ mask : U8,
      r = { row with
        incarnation.ecn.timer_hold := false,
        incarnation.timers.retransmit := deadline,
        incarnation.cold_mask := mask } →
      RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId i row)
        { r with incarnation.timers := { r.timers with wake := w } } inc) :
    SlotInv laws config key cs l clk ro ao i
      { r with incarnation.timers := { r.timers with wake := w } } ∧
    r = { row with
      incarnation.ecn.timer_hold := false,
      incarnation.timers.retransmit := deadline,
      incarnation.cold_mask := r.cold_mask } ∧
    (r.cold_mask.val &&& conn.COLD_DEFERRED.val) =
      (row.cold_mask.val &&& conn.COLD_DEFERRED.val) := by
  obtain ⟨mask, hm, hbit⟩ := TcpLayerTopTimersTickRow.refresh_cold_mask_spec bR bM eR eM
    { row with
      incarnation.ecn.timer_hold := false,
      incarnation.timers.retransmit := deadline }
  have hsound := (TcpLayerTopTimersTickCalmMask.refresh_cold_mask_sound bR bM eR eM _ _ hm).2
  rw [hm] at hr
  obtain rfl := ok_inj hr
  have hrm := hrm' mask rfl
  refine ⟨?_, rfl, hbit⟩
  set row' : conn.Conn Bf Rn :=
    { row with
      incarnation.ecn.timer_hold := false,
      incarnation.timers := { row.timers with retransmit := deadline, wake := w },
      incarnation.cold_mask := mask } with hrow'
  have hbit' : (mask.val &&& conn.COLD_DEFERRED.val) =
      (row.cold_mask.val &&& conn.COLD_DEFERRED.val) := hbit
  have hsound' : ColdMaskSound row' := hsound
  have hw' : w.val = min deadline.val (min row.timers.ack.val (min row.timers.time_wait.val
      (min row.timers.persist.val row.timers.idle.val))) := hw
  show SlotInv laws config key cs l clk ro ao i row'
  have hrd := rrd_of_bit (r := row) (r' := row') rfl hbit'
  have hid : slotRecordId i row' = slotRecordId i row := rfl
  have hne : row.state ≠ .Closed := ne_closed_of_ft hft
  have hlast : (cs (slotRecordId i row)).getLast? = some inc := by rw [hcs]; simp
  have hact0 : ActiveAt laws cs l i row inc := ⟨hne, hlast, rmi_last_of_slot h hne hlast⟩
  have hinc : ∀ inc0, ActiveAt laws cs l i row' inc0 → inc = inc0 := by
    rintro inc0 ⟨_, hl0, _⟩
    rw [hid, hlast] at hl0
    exact Option.some.inj hl0
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, _, _, hfr⟩ := h.slot_wf
  have hnlt : ¬ row.send.una.val < row.send.max.val := by rw [hmax]; exact Nat.lt_irrefl _
  have hnlt2 : ¬ row.send.una.val < row.send.next.val := by
    obtain ⟨_, _, _, a4, _⟩ := hfr hft
    rw [hmax]; omega
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17,
    a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, _inc0, _, _, hgen⟩ := hfr hft
  exact
    { row_now_le := h.row_now_le
      reports_owed_sound := h.reports_owed_sound
      advice_owed_sound := h.advice_owed_sound
      cold_mask_sound := hsound'
      live_no_reset := h.live_no_reset
      live_no_close_report := h.live_no_close_report
      est_fin_none := h.est_fin_none
      rx_shift_eq := h.rx_shift_eq
      retrans_limits_wf := h.retrans_limits_wf
      syn_una_iss_sync := h.syn_una_iss_sync
      ts_offset_sync := h.ts_offset_sync
      receive_shift_sync := h.receive_shift_sync
      pre_sync_clean := h.pre_sync_clean
      send_max_le_buf := h.send_max_le_buf
      slot_wf := ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13,
        fun hc => absurd hc (ne_closed_of_ft hft), fun hl => absurd hl (ne_listen_of_ft hft),
        fun _ => ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17,
          a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, inc,
          by rw [hid, hlast], hrm, hgen⟩⟩
      reopen_saved_sync := fun inc0 ha htw => by
        obtain rfl := hinc inc0 ha
        exact h.reopen_saved_sync inc hact0 htw
      rto_floor := fun _ _ _ => by
        refine ⟨row.retrans.una_since.val, a22, ?_⟩
        change min (row.retrans.una_since.val + max 1000 row.rtt.rto.val) seq.FAR.val ≤ deadline.val
        rw [hdeadline, Nat.max_eq_right a19]
      persist_floor := fun _ _ => h.persist_floor inc hact0
      persist_at_una := fun _ _ => h.persist_at_una inc hact0
      time_wait_exact := fun inc0 ha => by
        obtain rfl := hinc inc0 ha
        exact h.time_wait_exact inc hact0
      time_wait_only := h.time_wait_only
      user_timeout_valid := h.user_timeout_valid
      idle_positive_and_eligible := h.idle_positive_and_eligible
      idle_deadlines_exact := h.idle_deadlines_exact
      rtt_min_floor := h.rtt_min_floor
      timers_wake_eq := hw'
      owed_conn_replies := fun inc0 ha hne0 => by
        obtain rfl := hinc inc0 ha
        exact hrd (h.owed_conn_replies inc hact0 hne0)
      active_open_syn_due := fun _ _ hs hn => (h.active_open_syn_due inc hact0 hs hn).elim
        (fun r => Or.inl (hrd r)) (fun flight => absurd flight.1 hnlt)
      ack_deadline_armed := fun inc0 idx rx ha hrx hn hno0 => by
        obtain rfl := hinc inc0 ha
        obtain ⟨n1, n2, n3, hd⟩ := h.ack_deadline_armed inc idx rx hact0 hrx hn hno0
        refine ⟨n1, n2, n3, ?_⟩
        rcases hd with hd | ⟨x, y, z⟩ | hd
        · exact Or.inl hd
        · exact Or.inr (Or.inl ⟨x, fun h0 => y (hbit'.symm.trans h0), z⟩)
        · exact Or.inr (Or.inr hd)
      unacked_rto_armed := fun inc0 t0 ha ht0 => by
        obtain rfl := hinc inc0 ha
        exact absurd (h.unacked_rto_armed inc t0 hact0 ht0).1 hnlt
      zwp_armed := fun inc0 b ha hp hpos => by
        obtain rfl := hinc inc0 ha
        obtain ⟨z1, _⟩ := h.zwp_armed inc b hact0 hp hpos
        refine ⟨fun he => ?_, fun hlt => absurd hlt hnlt2⟩
        rcases z1 he with r | p | flight | sat
        · exact Or.inl (hrd r)
        · exact Or.inr (Or.inl p)
        · exact absurd flight.1 hnlt
        · exact Or.inr (Or.inr (Or.inr sat))
      fin_queued_progress := fun _ _ hq => (h.fin_queued_progress inc hact0 hq).imp_left hrd
      fin_queued_ready := fun _ _ hq hm hl => hrd (h.fin_queued_ready inc hact0 hq hm hl)
      unsent_progress := fun _ _ hf hs hp he =>
        (h.unsent_progress inc hact0 hf hs hp he).imp_left hrd
      pending_reset_tracked := h.pending_reset_tracked
      pending_report_pullable := fun inc0 ha hnp => by
        obtain rfl := hinc inc0 ha
        exact absurd hno hnp }

private theorem idleKept_records_fields {B E : Type} {row row' : conn.Conn B E} {now : U64}
    (h : IdleKept row row' now) :
    row'.probes_unanswered = row.probes_unanswered ∧
    row'.challenge = row.challenge ∧
    row'.incarnation.last_send = row.incarnation.last_send := by
  rcases h with rfl | ⟨_, r1, ka, ut, it, wt, hr1, rfl, _⟩
  · exact ⟨rfl, rfl, rfl⟩
  · rcases hr1 with rfl | ⟨_, _, ⟨_, _, rfl⟩ | rfl⟩ <;> exact ⟨rfl, rfl, rfl⟩

/-- **`RowRecords` preservation across the `heldFuture` tick.**
Every field read by `RowRecovery`, `RowReads`, `RowPathCong`, and `RowSackCong` is kept
(or cleared to `timer_hold = false` / `timers.ack = seq.FAR`), and `inc` is unchanged. -/
theorem rowRecords_of_held_future
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwE : PoolProofs.Lawful eR eM}
    {row rowI ready row1 : conn.Conn Bf Rn} {inc : Inc Msg} {now : U64}
    {mask : U8} {deadline : U64} {ack : Bool} {ackAt persist wake : U64}
    (hold : RowRecords lwE row inc)
    (hnow_le : row.now.val ≤ now.val)
    (hk : IdleKept ({ row with now := now, owes := true } : conn.Conn Bf Rn) rowI now)
    (hready : ready = { rowI with
      incarnation.ecn.timer_hold := false,
      incarnation.timers.retransmit := deadline,
      incarnation.cold_mask := mask })
    (hack : (ready.timers.ack.val ≤ now.val ∧ ready.timers.ack.val < seq.FAR.val ∧
        ack = true ∧ ackAt = seq.FAR) ∨
      (ack = ready.ack_owed ∧ ackAt = ready.timers.ack))
    (hrow1 : row1 = { ready with
      incarnation.ack_owed := ack,
      incarnation.timers := { ready.timers with ack := ackAt, persist := persist, wake := wake } }) :
    RowRecords lwE row1 inc ∧ ReopenKept row row1 := by
  obtain ⟨f1, _, f3, _, _, _, f7, _, _, f10, f11, f12, f13, f14, _, f16, _, _, f19, f20, _⟩ :=
    idleKept_fields hk
  obtain ⟨m1, m2, _, m4, m5, m6, _, m8, m9, _, _, m12, _, m14, _⟩ :=
    TcpLayerTopTimersTickRtoShape.idleKept_more hk
  obtain ⟨r1, r2, r3⟩ := idleKept_records_fields hk
  have hstate : row1.state = row.state := by rw [hrow1, hready]; exact f1
  have hsend : row1.send = row.send := by rw [hrow1, hready]; exact f10
  have hcong : row1.congestion = row.congestion := by rw [hrow1, hready]; exact f19
  have hretrans : row1.retrans = row.retrans := by rw [hrow1, hready]; exact f7
  have hsendCold : row1.send_cold = row.send_cold := by rw [hrow1, hready]; exact m4
  have hagreed : row1.agreed = row.agreed := by rw [hrow1, hready]; exact m2
  have hends : row1.ends = row.ends := by rw [hrow1, hready]; exact f3
  have hka : row1.keep_alive_ms = row.keep_alive_ms := by rw [hrow1, hready]; exact m12
  have hprobes : row1.probes_unanswered = row.probes_unanswered := by rw [hrow1, hready]; exact r1
  have hece : row1.ecn.ece_owed = row.ecn.ece_owed := by
    rw [hrow1, hready]
    change rowI.ecn.ece_owed = row.ecn.ece_owed
    rw [f12]
  have hhold_false : row1.ecn.timer_hold = false := by rw [hrow1, hready]
  have hclk : row.now.val ≤ row1.now.val := by
    rw [hrow1, hready]
    change row.now.val ≤ rowI.now.val
    rw [f14]
    exact hnow_le
  have hchal : row1.challenge = row.challenge := by rw [hrow1, hready]; exact r2
  have hlastSend : row1.incarnation.last_send = row.incarnation.last_send := by
    rw [hrow1, hready]; exact r3
  have hsacked : row1.sacked = row.sacked := by rw [hrow1, hready]; exact m5
  have hkarn : row1.karn = row.karn := by rw [hrow1, hready]; exact m6
  have hrtt : row1.rtt = row.rtt := by rw [hrow1, hready]; exact f20
  have hrecv : row1.recv = row.recv := by rw [hrow1, hready]; exact f11
  have hrecvCold : row1.recv_cold = row.recv_cold := by rw [hrow1, hready]; exact m14
  have hreopen : row1.reopen = row.reopen := by rw [hrow1, hready]; exact m9
  have hopened : row1.opened = row.opened := by rw [hrow1, hready]; exact m8
  have hpa : row1.probe_answered = row.probe_answered := by rw [hrow1, hready]; exact m1
  have hack_eq : row1.timers.ack = seq.FAR ∨ row1.timers.ack = row.timers.ack := by
    rw [hrow1]
    rcases hack with ⟨_, _, _, hfar⟩ | ⟨_, hsame⟩
    · exact Or.inl hfar
    · right
      rw [hsame, hready]
      exact f16
  have hsynSent : row1.state = .SynSent → TcpLayerTopRowReads.SynSentFresh row1 inc := by
    intro hst
    have holdSyn := hold.2.1.syn_sent (hstate ▸ hst)
    refine
      { ack_far := ?_
        unacked_zero := by rw [hrecv]; exact holdSyn.unacked_zero
        urgent_clear := by rw [hrecvCold]; exact holdSyn.urgent_clear
        no_kept_fin := by rw [hrecv, hrecvCold]; exact holdSyn.no_kept_fin
        no_owed := holdSyn.no_owed
        ts_bytes_small := by rw [hsendCold]; exact holdSyn.ts_bytes_small
        ts_bytes_at_le := by
          rw [hsendCold]
          exact Nat.le_trans holdSyn.ts_bytes_at_le hclk
        prev_loss_zero := by rw [hsendCold]; exact holdSyn.prev_loss_zero
        ece_clear := by rw [hece]; exact holdSyn.ece_clear
        hold_clear := hhold_false
        early_far := by rw [hrecvCold]; exact holdSyn.early_far
        bytes_zero := holdSyn.bytes_zero
        stamps_off := by rw [hagreed]; exact holdSyn.stamps_off
        probe_far := by rw [hretrans]; exact holdSyn.probe_far
        our_syn := TcpLayerTopRowReads.ourSynIss_of_send holdSyn.our_syn hsend
        ecn_off := by rw [hagreed]; exact holdSyn.ecn_off
        active := by rw [hopened]; exact holdSyn.active
        recover_iss := by rw [hcong, hsend]; exact holdSyn.recover_iss
        handoff_sent := by rw [hsend, hretrans]; exact holdSyn.handoff_sent
        not_fast := by rw [hcong]; exact holdSyn.not_fast
        unsent_ts_offer := by rw [hsend, hsendCold]; exact holdSyn.unsent_ts_offer }
    rcases hack_eq with hfar | hsame
    · exact hfar
    · rw [hsame]; exact holdSyn.ack_far
  have hfinAckOwed (old : TcpLayerTopRowReads.FinAckOwed row) :
      TcpLayerTopRowReads.FinAckOwed row1 := by
    rcases hack with ⟨_, _, htrue, _⟩ | ⟨hsame, hsameTimer⟩
    · apply TcpLayerTopRowReads.finAckOwed_of_owed
      rw [hrow1]
      exact htrue
    · refine TcpLayerTopRowReads.finAckOwed_of_same old hstate (by rw [hrecv]) ?_ ?_
      · rw [hrow1]
        change ackAt = row.timers.ack
        rw [hsameTimer, hready]
        exact f16
      · intro owed
        rw [hrow1]
        change ack = true
        rw [hsame, hready]
        exact f13.trans owed
  have hlastAck : row1.last_ack_sent = row.last_ack_sent := by
    rw [hrow1, hready]
    change rowI.last_ack_sent = row.last_ack_sent
    rcases hk with rfl | ⟨_, r1, ka, ut, it, wt, hr1, rfl, _⟩
    · rfl
    · rcases hr1 with rfl | ⟨_, _, ⟨_, _, rfl⟩ | rfl⟩ <;> rfl
  have hoffer : TcpLayerUser.connSynTimestampOffer row1 = TcpLayerUser.connSynTimestampOffer row := by
    rw [hrow1, hready]
    change TcpLayerUser.connSynTimestampOffer rowI = TcpLayerUser.connSynTimestampOffer row
    unfold TcpLayerUser.connSynTimestampOffer
    rw [m4]
    rcases hk with rfl | ⟨_, r1, ka, ut, it, wt, hr1, rfl, _⟩
    · rfl
    · rcases hr1 with rfl | ⟨_, _, ⟨_, _, rfl⟩ | rfl⟩ <;> rfl
  have hbuf : row1.send_buffer = row.send_buffer := by
    rw [hrow1, hready]
    change rowI.send_buffer = row.send_buffer
    rcases hk with rfl | ⟨_, r1, ka, ut, it, wt, hr1, rfl, _⟩
    · rfl
    · rcases hr1 with rfl | ⟨_, _, ⟨_, _, rfl⟩ | rfl⟩ <;> rfl
  have hrec' : RowRecords lwE row1 inc :=
    rowRecords_of_append_finAckOwed (es := []) hold hstate hsend hcong hretrans
      (SendColdKept.of_eq hsendCold) hagreed hends hka hprobes hece hclk hchal hsynSent
      (by rw [hretrans]) hpa rfl
      (fun old => TcpLayerTopRowReads.crossingTaken_of_same old hstate
        (congrArg conn.SendCold.crossing hsendCold) rfl id)
      (fun old => TcpLayerTopRowReads.crossingAwaited_of_same old hstate
        (congrArg conn.SendCold.crossing hsendCold) rfl id)
      (fun old => by
        unfold TcpLayerTopRowRecovery.KarnBefore at old ⊢
        rw [hstate, hagreed, hkarn, hsend]
        exact old)
      (fun old => TcpLayerTopRowRecovery.rtoEst_of_same old (fun four => hstate ▸ four)
        hrtt rfl)
      (fun old => by
        unfold TcpLayerTopRowRecovery.KarnAfter at old ⊢
        rw [hstate, hagreed, hkarn, hsend]
        exact old)
      hlastSend (by rw [hsacked]) rfl (by simp) (by simp) (by simp) id
      (by rw [hrecv]) (by rw [hrecv]) (by rw [hrecv]) (by rw [hreopen]) hfinAckOwed
      hlastAck hoffer (congrArg conn.SendCold.ts_bytes hsendCold)
      (congrArg conn.SendCold.ts_bytes_at hsendCold)
      (fun old => TcpLayerTopRowReads.closingNoText_of_same old hstate (by rw [hsend])
        (by rw [hsend]) (by rw [hbuf]))
  exact ⟨hrec', ReopenKept.of_same hstate hreopen hclk⟩

end HeldFutureSlotAndRecords

/-! ## Section 4: Core `heldFuture` relation, slot-out, and `RecordsInv` theorems -/

section HeldFutureCore

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-- Step decomposition for `TickEcnRelease` with a retained `first_handoff = .Deferred`
whose restored deadline is not yet reached (`¬ DeferredDeadlineDue`), exposing the
`refresh_cold_mask` call that produces `ready`. -/
theorem tick_ecn_deferred_not_due_step
    (bR : core.convert.AsRef Bf (Slice U8)) (bM : core.convert.AsMut Bf (Slice U8))
    (eR : core.convert.AsRef Rn (Slice assemble.Run)) (eM : core.convert.AsMut Rn (Slice assemble.Run))
    {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {clk : U64} {ro ao : Bool} {i : Usize} {row after : conn.Conn Bf Rn} {now : U64}
    (inv : SlotInv laws config key cs l clk ro ao i row)
    (clock : now = clk) (release : TickEcnRelease row now)
    (pending : row.retrans.first_handoff = .Deferred)
    (notDue : ¬ (row.retrans.una_since.val + row.rtt.rto.val ≤ now.val ∧
      row.retrans.una_since.val + row.rtt.rto.val < seq.FAR.val))
    (run : output.Conn.tick bR bM eR eM row now = ok after) :
    HasFourTuple row.state ∧
    ∃ (idleRow ready : conn.Conn Bf Rn) (deadline : U64)
      (ack : Bool) (ackAt persist wake : U64),
      IdleKept ({ row with now := now, owes := true } : conn.Conn Bf Rn) idleRow now ∧
      deadline.val = min (row.retrans.una_since.val + row.rtt.rto.val) seq.FAR.val ∧
      conn.Conn.refresh_cold_mask bR bM eR eM
        { idleRow with
          incarnation.ecn.timer_hold := false,
          incarnation.timers.retransmit := deadline } = ok ready ∧
      (if ready.timers.ack.val ≤ now.val ∧ ready.timers.ack.val < seq.FAR.val
       then ack = true ∧ ackAt = seq.FAR
       else ack = ready.ack_owed ∧ ackAt = ready.timers.ack) ∧
      (persist = seq.FAR ∨ persist = ready.timers.persist) ∧
      wake.val = min ready.timers.retransmit.val
        (min ackAt.val (min ready.timers.time_wait.val (min persist.val ready.timers.idle.val))) ∧
      after = { ready with
        incarnation.ack_owed := ack,
        incarnation.timers := { ready.timers with ack := ackAt, persist := persist, wake := wake } } := by
  obtain ⟨hft, idleRow, ready, ack, ackAt, persist, wake, kept, released, tail⟩ :=
    tick_ecn_shape_native bR bM eR eM inv clock release run
  obtain ⟨_, _, _, _, _, _, retrans, _, _, _, _, _, _, _, _, _, _, _, _, rtt, _⟩ :=
    idleKept_fields kept
  change idleRow.retrans = row.retrans at retrans
  change idleRow.rtt = row.rtt at rtt
  have pending' : idleRow.retrans.first_handoff = .Deferred := by rw [retrans, pending]
  obtain ⟨_, deadline, exactAt, hmask, observed⟩ :=
    TcpLayerTopTimersTickRto.tickEcnRelease_deferred_step bR bM eR eM idleRow now pending'
  dsimp only at exactAt hmask observed
  rw [retrans, rtt] at exactAt
  have notReached : ¬ (deadline.val ≤ now.val ∧ deadline.val < seq.FAR.val) := by
    rw [exactAt]
    by_cases finite : row.retrans.una_since.val + row.rtt.rto.val < seq.FAR.val
    · rwa [Nat.min_eq_left (Nat.le_of_lt finite)]
    · rw [Nat.min_eq_right (Nat.le_of_not_gt finite)]
      exact fun h => (Nat.lt_irrefl _) h.2
  rw [ite_eq_right notReached, released] at observed
  obtain rfl := ok_inj observed
  exact ⟨hft, idleRow, _, deadline, ack, ackAt, persist, wake, kept, exactAt, hmask, tail⟩

/-- **A `heldFuture` ECN timer-hold release keeps `TcpTopRel` and `RecordsInv` with `es = []`.**
Slot `at_` holds `row` satisfying `TickHeldDeferred row now ∧ ¬ DeferredDeadlineDue row now`
and `HeldFutureResidual row inc now` for its record's last incarnation `inc`.
The arrival tick runs `Conn::tick` at the host clock `now` and writes `row1` back with flags
raised. Because the deferred deadline is not yet due, `es = []` (`cs' = cs`), preserving
`TcpTopRel`, `RowsInv`, `NotBeforeInv`, `DueInv`, and `RecordsInv`. -/
theorem tick_row_held_future_rel_with_last {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
    {h : List LayerEv} {at_ : Usize} {row row1 : conn.Conn Bf Rn} {now : U64}
    {back : Option (conn.Conn Bf Rn) → Rw} {cs : Nat → List (Inc Msg)}
    (hRel : TcpTopRel mem laws config key s l h)
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRows : RowsInv mem laws config key s cs l)
    (oldNotBefore : NotBeforeInv mem laws s cs l) (oldDue : DueInv mem laws s cs l)
    (hnow : s.clock = now)
    (hslot : SlotSome mem s at_ row)
    (hmut : mem.fictionet_corelayerRowsSelf_RowsConnInst.row_mut s.rows at_ = ok (some row, back))
    (held : TickHeldDeferred row now)
    (notDue : ¬ DeferredDeadlineDue row now)
    (hres : ∀ inc, (cs (slotRecordId at_ row)).getLast? = some inc →
      HeldFutureResidual row inc now)
    (hrun : output.Conn.tick mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst
      { row with now := if now > row.now then now else row.now } now = ok row1) :
    let after := raiseFlags row1 { s with rows := back (some row1) }
    TcpTopRel mem laws config key after l h ∧
    RowsInv mem laws config key after cs l ∧
    NotBeforeInv mem laws after cs l ∧
    DueInv mem laws after cs l ∧
    (RecordsInv laws s cs → RecordsInv laws after cs) ∧
    (∃ pre inc, cs (slotRecordId at_ row) = pre ++ [inc]) ∧
    row1.generation = row.generation ∧ row1.ends = row.ends ∧ row1.state = row.state := by
  set bR := mem.coreconvertAsRefSelf_BufferSliceU8Inst
  set bM := mem.coreconvertAsMutSelf_BufferSliceU8Inst
  set eR := mem.coreconvertAsRefSelf_RunsSliceRunInst
  set eM := mem.coreconvertAsMutSelf_RunsSliceRunInst
  set row0 : conn.Conn Bf Rn := { row with now := if now > row.now then now else row.now }
  have hup := slotUpdate_raise (laws := laws) (row1 := row1) hmut
  have hnow_le : row.now.val ≤ now.val := by
    rw [← hnow]
    exact hRel.clock_inv.row_now_le at_ row hslot
  have hle : row.now.val ≤ row0.now.val := by
    change row.now.val ≤ (if now > row.now then now else row.now).val
    split
    · exact hnow_le
    · exact Nat.le_refl _
  have hclk : row0.now.val ≤ s.clock.val := by
    change (if now > row.now then now else row.now).val ≤ s.clock.val
    split
    · rw [hnow]
    · exact hRel.clock_inv.row_now_le at_ row hslot
  have hle0 : row0.now.val ≤ now.val := by rw [← hnow]; exact hclk
  have hnc : now.val ≤ s.clock.val := by rw [hnow]
  have hold0 := slotInv_of_invs hRel.clock_inv hRel.host_queue hRows oldNotBefore oldDue hslot
  have hslot0 : SlotInv laws config key cs l s.clock s.reports_owed s.advice_owed at_ row0 :=
    slotInv_now_bump hold0 hle hclk
  obtain ⟨hft, rowI, r2, deadline, a', at', pt', wt', hk, hdeadline, hr2,
    hack_s, hpers, hwt, hrow1⟩ :=
    tick_ecn_deferred_not_due_step bR bM eR eM hslot0 hnow.symm held.1 held.2 notDue hrun
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, _, _, _, f14, _, _, _, _, _, f20, _⟩ :=
    idleKept_fields hk
  obtain ⟨mask, hm, hbit⟩ := TcpLayerTopTimersTickRow.refresh_cold_mask_spec bR bM eR eM
    { rowI with
      incarnation.ecn.timer_hold := false,
      incarnation.timers.retransmit := deadline }
  have hr2eq : r2 = { rowI with
      incarnation.ecn.timer_hold := false,
      incarnation.timers.retransmit := deadline,
      incarnation.cold_mask := mask } := ok_inj (hr2.symm.trans hm)
  have k1 : r2.state = row.state := by rw [hr2eq]; exact f1
  have k2 : r2.generation = row.generation := by rw [hr2eq]; exact f2
  have k3 : r2.ends = row.ends := by rw [hr2eq]; exact f3
  have k4 : r2.bound = row.bound := by rw [hr2eq]; exact f4
  have k5 : r2.reset = row.reset := by rw [hr2eq]; exact f5
  have k6 : r2.reports = row.reports := by rw [hr2eq]; exact f6
  have k9 : r2.owes = true := by rw [hr2eq]; exact f9
  have kbit : (r2.cold_mask.val &&& conn.COLD_DEFERRED.val) =
      (row.cold_mask.val &&& conn.COLD_DEFERRED.val) := by
    rw [hr2eq]
    exact hbit.trans (show (rowI.cold_mask.val &&& conn.COLD_DEFERRED.val) = _ by rw [f8])
  have g1 : row1.state = row.state := by rw [hrow1]; exact k1
  have g2 : row1.generation = row.generation := by rw [hrow1]; exact k2
  have g3 : row1.ends = row.ends := by rw [hrow1]; exact k3
  have g4 : row1.bound = row.bound := by rw [hrow1]; exact k4
  have g5 : row1.reset = row.reset := by rw [hrow1]; exact k5
  have g6 : row1.reports = row.reports := by rw [hrow1]; exact k6
  have gbit : (row1.cold_mask.val &&& conn.COLD_DEFERRED.val) =
      (row.cold_mask.val &&& conn.COLD_DEFERRED.val) := by rw [hrow1]; exact kbit
  have hftI : HasFourTuple rowI.state := by rw [f1]; exact hft
  have hid : slotRecordId at_ rowI = slotRecordId at_ row := by unfold slotRecordId; rw [f2]
  have hid1 : slotRecordId at_ row1 = slotRecordId at_ row := by unfold slotRecordId; rw [g2]
  have hdeadI : deadline.val =
      min (rowI.retrans.una_since.val + rowI.rtt.rto.val) seq.FAR.val := by
    rw [f7, f20]; exact hdeadline
  set nm := slotRecordId at_ row
  have hrow_of : ∀ (cs0 : Nat → List (Inc Msg)),
      SlotInv laws config key cs0 l s.clock s.reports_owed s.advice_owed at_ row →
      SlotInv laws config key cs0 l s.clock s.reports_owed s.advice_owed at_ rowI ∧
      ∃ pre inc, cs0 nm = pre ++ [inc] ∧
        RowMatchesInc (bufLaw laws) (runsLaw laws) l nm rowI inc ∧
        rowI.send.una = rowI.send.max := by
    intro cs0 hold
    have h1 := slotInv_now_bump (slotInv_now_bump hold hle hclk) hle0 hnc
    have hB := slotInv_idle_kept (slotInv_owes_true h1 hft) hft rfl hk
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hfr⟩ := hold.slot_wf
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, a21, _, _, _, _, _, _,
      _, _, inc, hlast, hm, _⟩ := hfr hft
    obtain ⟨pre, hcs⟩ := List.getLast?_eq_some_iff.mp hlast
    have hmI : RowMatchesInc (bufLaw laws) (runsLaw laws) l nm rowI inc :=
      rmi_idle_kept
        (TcpLayerTopTimersTickRfc.rmi_owes_true
          (TcpLayerTopTimersTickRfc.rmi_now_bump (TcpLayerTopTimersTickRfc.rmi_now_bump hm hle) hle0))
        (Nat.le_refl _) (fun _ => Nat.le_trans a21 (Nat.le_trans hle hle0)) hk
    have huv : row.send.una.val = row.send.max.val := by
      have := held.1.2.2.2.2.1; omega
    refine ⟨hB, pre, inc, hcs, hmI, ?_⟩
    rw [f10]; exact UScalar.eq_of_val_eq huv
  obtain ⟨_, pre0, inc0, hcs0, _, _⟩ := hrow_of cs hold0
  have hframed :=
    TcpLayerTopTimersTickFrameLog.rel_of_slot_update_log
      (s := s) (s' := raiseFlags row1 { s with rows := back (some row1) })
      (l := l) (h := h) (at_ := at_) (row := row) (row' := row1)
      (es := []) (xs := []) (cs := cs) (recordsFit := fun cs' => cs' = cs)
      hRel hslot hup raiseFlags_ro raiseFlags_ao g2 g3 g4 g5
      (ne_closed_of_ft hft) (Or.inl g1)
      (fun _ hb => ⟨ne_closed_of_ft hft, by rw [← gbit]; exact hb⟩)
      rfl NoWireClose.nil
      (fun _ hx => by cases hx)
      (fun _ hx => by cases hx)
      (fun _ he => by cases he)
      (fun _ he => by cases he)
      (fun _ _ he => by cases he)
      (fun prs hprs hnd hmem => by
        refine ⟨prs, ?_, hnd, ?_⟩
        · simpa only [List.append_nil] using hprs
        · intro n r
          have hrp : rowPendingReports row1 = rowPendingReports row := by
            unfold rowPendingReports; rw [g6]
          rw [hrp]
          constructor
          · intro hin
            by_cases hn : n = nm
            · subst hn; exact Or.inr ⟨rfl, (hmem r).1 hin⟩
            · exact Or.inl ⟨hin, hn⟩
          · rintro (⟨hin, _⟩ | ⟨rfl, hr⟩)
            · exact hin
            · exact (hmem r).2 hr)
      (by
        obtain ⟨_, _, _, hp2, _⟩ := hRel.host_queue.pending_reports_match
        have hrp : rowPendingReports row1 = rowPendingReports row := by
          unfold rowPendingReports; rw [g6]
        rw [g6, hrp]
        exact hp2 at_ row hslot)
      hR hRows oldNotBefore oldDue
      (fun hold => by
        obtain ⟨hB, pre, inc, hcs, hmI, hunaI⟩ := hrow_of cs hold
        have hnm : nm ∈ names (toHostLog l) := hmI.in_names
        have hinc_mem : inc ∈ cs nm := by rw [hcs]; simp
        have hlast : (cs nm).getLast? = some inc := by rw [hcs]; simp
        obtain ⟨htw_far, hece⟩ := hres inc hlast held notDue
        have htwI : rowI.state = .TimeWait → deadline = seq.FAR :=
          fun htw => UScalar.eq_of_val_eq (hdeadline.trans (htw_far (f1 ▸ htw)))
        have heceI : rowI.state ≠ .TimeWait → NoUnansweredOneSmssEce inc :=
          fun hntw => hece (f1 ▸ hntw)
        have hrm2 : ∀ mask' : U8,
            r2 = { rowI with
              incarnation.ecn.timer_hold := false,
              incarnation.timers.retransmit := deadline,
              incarnation.cold_mask := mask' } →
            ∀ w : U64, RowMatchesInc (bufLaw laws) (runsLaw laws) l nm
              { r2 with incarnation.timers := { r2.timers with wake := w } } inc := by
          intro mask' heq w
          rw [heq]
          exact rmi_wake_set w (rmi_ecn_release_held_future hmI hunaI htwI heceI)
        obtain ⟨w, _, hw⟩ := TcpLayerTopTimersTickRow.timers_settle_spec r2.timers
        have hC := (slotInv_ecn_release_held_future bR bM eR eM hB hftI hunaI hdeadI hr2 hw
          (by rw [hid]; exact hcs) hmI.no_pending_obl
          (fun mask' heq => by rw [hid]; exact hrm2 mask' heq w)).1
        have hT := slotInv_tick_tail hC (show HasFourTuple r2.state by rw [k1]; exact hft) k9
          (tick_ack_cases hack_s) hpers hwt
        have hT1 : SlotInv laws config key cs (l ++ []) s.clock s.reports_owed s.advice_owed at_ row1 := by
          simpa only [List.append_nil, hrow1] using hT
        refine ⟨cs, inc, by simpa only [List.append_nil] using hR, fun _ _ => rfl, ?_,
          hRows.reopen_no_syn_data nm hnm inc hinc_mem,
          hRows.listen_start_clean nm hnm inc hinc_mem,
          hRows.all_syns_ws nm hnm inc hinc_mem,
          slotInv_host hT1 hup.clock raiseFlags_ro raiseFlags_ao,
          fun hc => absurd (g1.symm.trans hc) (ne_closed_of_ft hft),
          fun _ => ?_, rfl⟩
        · intro c hc
          rw [hcs] at hc
          rw [hcs, List.dropLast_concat]
          rcases List.mem_append.1 hc with hc | hc
          · exact Or.inl hc
          · exact Or.inr (List.mem_singleton.1 hc)
        · have hrmi_row1 : RowMatchesInc (bufLaw laws) (runsLaw laws) l nm row1 inc := by
            rw [hrow1]
            exact rmi_tick_tail_of (row := { r2 with incarnation.timers := { r2.timers with wake := w } })
              (hrm2 r2.cold_mask (by rw [hr2eq]) w) (tick_ack_cases hack_s)
          simpa only [List.append_nil] using hrmi_row1)
  obtain ⟨hRel', cs', _, hRows', hNb', hDue', _, hcs_eq⟩ := hframed
  subst cs'
  simp only [List.append_nil] at hRel' hRows' hNb' hDue'
  have hk_row : IdleKept ({ row with now := now, owes := true } : conn.Conn Bf Rn) rowI now := hk
  have hrowClock : row.now.val ≤ row1.now.val := by
    rw [hrow1, hr2eq]
    change row.now.val ≤ rowI.now.val
    rw [f14]
    exact hnow_le
  have hrec_step : RecordsInv laws s cs →
      RecordsInv laws (raiseFlags row1 { s with rows := back (some row1) }) cs := by
    intro holdRec
    refine recordsInv_step holdRec hup.count hup.other (fun _ _ => rfl) hslot hup.at_row (fun hlastRec => ?_)
    rw [hid1]
    exact hlastRec.of_kept
      (ReopenKept.of_same g1
        (by
          obtain ⟨_, _, _, _, _, _, _, _, m9, _⟩ := TcpLayerTopTimersTickRtoShape.idleKept_more hk
          rw [hrow1, hr2eq]; exact m9)
        hrowClock)
      (fun inc _ hrec0 =>
        (rowRecords_of_held_future hrec0 hnow_le hk_row hr2eq (tick_ack_cases hack_s) hrow1).1)
  exact ⟨hRel', hRows', hNb', hDue', hrec_step, ⟨pre0, inc0, hcs0⟩, g2, g3, g1⟩

/-- The `heldFuture` arrival tick step with exact slot write-back, frame, and `RecordsInv`. -/
theorem tick_row_out_held_future_with_last {s s' : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
    {h : List LayerEv} {at_ : Usize} {row row1 : conn.Conn Bf Rn} {now : U64} {closed : Bool}
    {back : Option (conn.Conn Bf Rn) → Rw} {cs : Nat → List (Inc Msg)}
    (rel : TcpTopRel mem laws config key s l h)
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRows : RowsInv mem laws config key s cs l)
    (oldNotBefore : NotBeforeInv mem laws s cs l) (oldDue : DueInv mem laws s cs l)
    (clock : s.clock = now) (slot : SlotSome mem s at_ row)
    (read : mem.fictionet_corelayerRowsSelf_RowsConnInst.row_mut s.rows at_ = ok (some row, back))
    (held : TickHeldDeferred row now)
    (notDue : ¬ DeferredDeadlineDue row now)
    (hres : ∀ inc, (cs (slotRecordId at_ row)).getLast? = some inc →
      HeldFutureResidual row inc now)
    (run : output.Conn.tick mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst
      { row with now := if now > row.now then now else row.now } now = ok row1)
    (tick : Tcp.tick_row_for_take mem s at_ now = ok (closed, s')) :
    TickRowOut mem laws config key s l h at_ row now closed s' ∧
    TcpTopRel mem laws config key s' l h ∧
    TickFrame mem s s' at_ ∧
    RowsInv mem laws config key s' cs l ∧
    NotBeforeInv mem laws s' cs l ∧
    DueInv mem laws s' cs l ∧
    (RecordsInv laws s cs → RecordsInv laws s' cs) ∧
    row1.generation = row.generation ∧
    row1.state = row.state ∧
    SlotSome mem s' at_ row1 := by
  obtain ⟨kept, rows', nb', due', recStep, _, gen, _, state⟩ :=
    tick_row_held_future_rel_with_last rel hR hRows oldNotBefore oldDue clock slot read
      held notDue hres run
  have step : TickRun mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row now row1 := by
    simpa [TickRun, held.1.2.1] using run
  have atEmpty : (tcpHostForm config.receive_bytes key).At now.val [] :=
    fun _ he => absurd he List.not_mem_nil
  have ownEmpty : ∀ e ∈ ([] : List (CallsEv Msg)), (tcpHostForm config.receive_bytes key).Own e :=
    fun _ he => absurd he List.not_mem_nil
  have result := tick_row_out_of_due slot read (Or.inl held.1.2.1) step (Or.inl state)
    ⟨[], by simpa only [List.append_nil] using kept, atEmpty, ownEmpty⟩ tick
  have direct : backToListen row.state row1.state = false := by rw [state, backToListen_same]
  rw [tick_row_for_take_spec mem s at_ now row row1 back read step, direct] at tick
  simp only [Bool.false_eq_true, ↓reduceIte] at tick
  obtain ⟨_, rfl⟩ := Prod.mk.inj (ok_inj tick)
  have hup := slotUpdate_raise (laws := laws) (row1 := row1) read
  exact ⟨result, kept, tickFrame_of_slotUpdate hup rfl rfl, rows', nb', due', recStep,
    gen, state, (slot_cases hup slot at_ row1).2 (Or.inl ⟨rfl, rfl⟩)⟩

/-- **Single-slot `heldFuture` receipt with `RecordsInv` preservation (`es = []`).** -/
theorem tick_deferred_heldFuture_with_records
    {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {h : List LayerEv} {i : Usize} {r : conn.Conn Bf Rn} {closed : Bool}
    (rel : TcpTopRel mem laws config key s l h)
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (rows : RowsInv mem laws config key s cs l)
    (notBefore : NotBeforeInv mem laws s cs l) (dueBefore : DueInv mem laws s cs l)
    (present : SlotSome mem s i r)
    (guard : TickHeldDeferred r s.clock ∧ ¬ DeferredDeadlineDue r s.clock)
    (residual : ∀ inc, (cs (slotRecordId i r)).getLast? = some inc →
      HeldFutureResidual r inc s.clock)
    (tick : Tcp.tick_row_for_take mem s i s.clock = ok (closed, s')) :
    TickRowOut mem laws config key s l h i r s.clock closed s' ∧
    TickRowRecordsAfter laws config key s' cs l h (slotRecordId i r) s.clock [] ∧
    (RecordsInv laws s cs → RecordsInv laws s' cs) := by
  have inv := slotInv_of_invs rel.clock_inv rel.host_queue rows notBefore dueBefore present
  have four := TcpLayerTopTimersTickRelCalm.hasFourTuple_of_due inv (Or.inl guard.1.1.2.1)
  obtain ⟨_, back, read, readMut⟩ := laws.rows.1 s.rows i
  have mutable : mem.fictionet_corelayerRowsSelf_RowsConnInst.row_mut s.rows i = ok (some r, back) := by
    obtain ⟨_, _, _, slotRead⟩ := present
    rw [read] at slotRead; rw [readMut, ok_inj slotRead]
  obtain ⟨row1, run⟩ := TcpLayerTopTimersTickRelCalm.output_tick_exists
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    s.clock inv four
  have bumped := (TcpLayerTopTimersTickHost.output_tick_bumped
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    r s.clock).trans run
  obtain ⟨out, kept, _, rows', nb', due', recStep, _, _, _⟩ :=
    tick_row_out_held_future_with_last rel reads rows notBefore dueBefore rfl present mutable
      guard.1 guard.2 residual bumped tick
  have atEmpty : (tcpHostForm config.receive_bytes key).At s.clock.val [] :=
    fun _ he => absurd he List.not_mem_nil
  have ownEmpty : ∀ e ∈ ([] : List (CallsEv Msg)), (tcpHostForm config.receive_bytes key).Own e :=
    fun _ he => absurd he List.not_mem_nil
  have onTimeEmpty : OnTime (tcpHostForm config.receive_bytes key) l [] s.clock.val s.clock.val := by
    intro hrec
    simpa only [List.append_nil] using hrec
  have after : TickRowRecordsAfter laws config key s' cs l h (slotRecordId i r) s.clock [] := by
    refine ⟨?_, atEmpty, ownEmpty, cs, ?_, ?_, ?_, ?_, fun _ _ => rfl, onTimeEmpty⟩
    · simpa only [List.append_nil] using kept
    · simpa only [List.append_nil] using reads
    · simpa only [List.append_nil] using rows'
    · simpa only [List.append_nil] using nb'
    · simpa only [List.append_nil] using due'
  exact ⟨out, after, recStep⟩

/-- **Single-slot `heldFuture` receipt matching `SelectedTickReceipt`.** -/
theorem tick_deferred_heldFuture_receipt
    {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {h : List LayerEv} {i : Usize} {r : conn.Conn Bf Rn} {closed : Bool}
    (rel : TcpTopRel mem laws config key s l h)
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (rows : RowsInv mem laws config key s cs l)
    (notBefore : NotBeforeInv mem laws s cs l) (dueBefore : DueInv mem laws s cs l)
    (present : SlotSome mem s i r)
    (guard : TickHeldDeferred r s.clock ∧ ¬ DeferredDeadlineDue r s.clock)
    (residual : ∀ inc, (cs (slotRecordId i r)).getLast? = some inc →
      HeldFutureResidual r inc s.clock)
    (tick : Tcp.tick_row_for_take mem s i s.clock = ok (closed, s')) :
    TickRowOut mem laws config key s l h i r s.clock closed s' ∧
    ∃ es, (∀ nm pair t, closeEv nm pair (.timerExpired t) ∉ es) ∧
      TickRowRecordsAfter laws config key s' cs l h (slotRecordId i r) s.clock es := by
  obtain ⟨out, after, _⟩ :=
    tick_deferred_heldFuture_with_records rel reads rows notBefore dueBefore present guard
      residual tick
  have noTimer : ∀ nm pair t, closeEv nm pair (.timerExpired t) ∉ ([] : List (CallsEv Msg)) :=
    fun _ _ _ h0 => absurd h0 List.not_mem_nil
  exact ⟨out, [], noTimer, after⟩

end HeldFutureCore

/-! ## Section 5: Top-level `timerHeldFuture`, `TickDeferredReceipt`, and `PrepareStep` producers -/

section ExportedAssemblyProducers

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-- Discharges the top-level `timerHeldFuture` binder from `HeldFutureHostResidual`. -/
theorem timerHeldFuture_of_residual
    (residual : ∀ (s : Tcp M Bf Rn Rw Ow) (cs : Nat → List (Inc Msg)) (l : List (CallsEv Msg))
      (h : List LayerEv),
      TcpTopRel mem laws config key s l h →
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs →
      RowsInv mem laws config key s cs l → NotBeforeInv mem laws s cs l → DueInv mem laws s cs l →
      HeldFutureHostResidual mem s cs s.clock) :
    SelectedTickReceipt laws config key
      (fun row now => TickHeldDeferred row now ∧ ¬ DeferredDeadlineDue row now)
      (some fun es => ∀ nm pair t, closeEv nm pair (.timerExpired t) ∉ es) :=
  fun s _s' cs l h i r _closed rel reads rows nb due present guard tick =>
    tick_deferred_heldFuture_receipt rel reads rows nb due present guard
      (residual s cs l h rel reads rows nb due i r present) tick

/-- Discharges the top-level `timerHeldFuture` binder under `RowsInvPlus` (`plusRecords`),
using `RowReads.tw_no_handoff` to eliminate the `TIME-WAIT` condition and requiring only
`NoUnansweredOneSmssEce inc`. -/
theorem timerHeldFuture_of_rowsInvPlus
    (plusRecords : ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
      {cs : Nat → List (Inc Msg)},
      TcpTopRel mem laws config key s l h →
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs →
      RowsInv mem laws config key s cs l →
      RecordsInv laws s cs)
    (noUnansweredEce : ∀ {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
      {l : List (CallsEv Msg)} {h : List LayerEv} {i : Usize} {row : conn.Conn Bf Rn}
      {inc : Inc Msg},
      TcpTopRel mem laws config key s l h →
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs →
      RowsInvPlus mem laws config key s cs l →
      SlotSome mem s i row →
      (cs (slotRecordId i row)).getLast? = some inc →
      TickHeldDeferred row s.clock → ¬ DeferredDeadlineDue row s.clock →
      NoUnansweredOneSmssEce inc) :
    SelectedTickReceipt laws config key
      (fun row now => TickHeldDeferred row now ∧ ¬ DeferredDeadlineDue row now)
      (some fun es => ∀ nm pair t, closeEv nm pair (.timerExpired t) ∉ es) :=
  timerHeldFuture_of_residual fun _s _cs _l _h rel reads rows _nb _due _i _r present _inc last =>
    let rowsPlus : RowsInvPlus mem laws config key _s _cs _l := ⟨rows, plusRecords rel reads rows⟩
    heldFutureResidual_of_rowReads (rowsPlus.reads present last)
      (noUnansweredEce rel reads rowsPlus present last)

/-- Assembles the complete `TickDeferredReceipt` (`unheld`, `heldFuture`, and `heldExpiry`)
from `DeferredHostInputs` and `HeldFutureHostResidual`. -/
theorem tickDeferredReceipt_of_heldFuture_residual
    (inputs : ∀ (s : Tcp M Bf Rn Rw Ow) (cs : Nat → List (Inc Msg)) (l : List (CallsEv Msg))
      (h : List LayerEv),
      TcpTopRel mem laws config key s l h →
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs →
      RowsInv mem laws config key s cs l → NotBeforeInv mem laws s cs l → DueInv mem laws s cs l →
      DeferredHostInputs mem s cs)
    (heldResidual : ∀ (s : Tcp M Bf Rn Rw Ow) (cs : Nat → List (Inc Msg)) (l : List (CallsEv Msg))
      (h : List LayerEv),
      TcpTopRel mem laws config key s l h →
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs →
      RowsInv mem laws config key s cs l → NotBeforeInv mem laws s cs l → DueInv mem laws s cs l →
      HeldFutureHostResidual mem s cs s.clock) :
    TickDeferredReceipt laws config key :=
  tickDeferredReceipt_of_inputs inputs (timerHeldFuture_of_residual heldResidual)

/-- Assembles the complete `TickDeferredReceipt` under `RowsInvPlus` (`plusRecords`),
extracting `RowRecovery` and `RowReads` automatically from `RowsInvPlus` and requiring only
`DeferredOriginFacts` and `NoUnansweredOneSmssEce`. -/
theorem tickDeferredReceipt_of_plus_residual
    (plusRecords : ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
      {cs : Nat → List (Inc Msg)},
      TcpTopRel mem laws config key s l h →
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs →
      RowsInv mem laws config key s cs l →
      RecordsInv laws s cs)
    (deferredOrigin : ∀ {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
      {l : List (CallsEv Msg)} {h : List LayerEv} {i : Usize} {row : conn.Conn Bf Rn}
      {inc : Inc Msg},
      TcpTopRel mem laws config key s l h →
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs →
      RowsInvPlus mem laws config key s cs l →
      SlotSome mem s i row →
      (cs (slotRecordId i row)).getLast? = some inc →
      TcpLayerTopTimersTickDeferredReceipt.DeferredOriginFacts row inc)
    (noUnansweredEce : ∀ {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
      {l : List (CallsEv Msg)} {h : List LayerEv} {i : Usize} {row : conn.Conn Bf Rn}
      {inc : Inc Msg},
      TcpTopRel mem laws config key s l h →
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs →
      RowsInvPlus mem laws config key s cs l →
      SlotSome mem s i row →
      (cs (slotRecordId i row)).getLast? = some inc →
      TickHeldDeferred row s.clock → ¬ DeferredDeadlineDue row s.clock →
      NoUnansweredOneSmssEce inc) :
    TickDeferredReceipt laws config key :=
  tickDeferredReceipt_of_inputs
    (fun _s _cs _l _h rel reads rows _nb _due _i _r present _inc last =>
      let rowsPlus : RowsInvPlus mem laws config key _s _cs _l := ⟨rows, plusRecords rel reads rows⟩
      ⟨rowsPlus.recovery present last, deferredOrigin rel reads rowsPlus present last⟩)
    (timerHeldFuture_of_rowsInvPlus plusRecords noUnansweredEce)

/-- Drop-in replacement for `TcpLayerTopAssemblyDischarges.prepareStep_of_plus_live`
discharging `timerHeldFuture` via `timerHeldFuture_of_rowsInvPlus`. -/
theorem prepareStep_of_plus_heldFuture
    (plusRecords : ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
      {cs : Nat → List (Inc Msg)},
      TcpTopRel mem laws config key s l h →
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs →
      RowsInv mem laws config key s cs l →
      RecordsInv laws s cs)
    (timerTickRecordResidual : ∀ {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
      {l : List (CallsEv Msg)} {h : List LayerEv}
      (now : U64) {i : Usize} {row : conn.Conn Bf Rn},
      TcpTopRel mem laws config key s l h →
      SlotSome mem s i row →
      TcpLayerTopTimersTickRecordInputs.TickRecordResidual laws cs i row
        (TcpLayerTopTimersChosen.effNow s now))
    (deferredOrigin : ∀ {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
      {l : List (CallsEv Msg)} {h : List LayerEv} {i : Usize} {row : conn.Conn Bf Rn}
      {inc : Inc Msg},
      TcpTopRel mem laws config key s l h →
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs →
      RowsInvPlus mem laws config key s cs l →
      SlotSome mem s i row →
      (cs (slotRecordId i row)).getLast? = some inc →
      TcpLayerTopTimersTickDeferredReceipt.DeferredOriginFacts row inc)
    (noUnansweredEce : ∀ {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
      {l : List (CallsEv Msg)} {h : List LayerEv} {i : Usize} {row : conn.Conn Bf Rn}
      {inc : Inc Msg},
      TcpTopRel mem laws config key s l h →
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs →
      RowsInvPlus mem laws config key s cs l →
      SlotSome mem s i row →
      (cs (slotRecordId i row)).getLast? = some inc →
      TickHeldDeferred row s.clock → ¬ DeferredDeadlineDue row s.clock →
      NoUnansweredOneSmssEce inc)
    (timerIdleRestart : TcpLayerTopTimersOfferRow.IdleRestartReceipt mem laws config key)
    (timerOfferRowResidual : ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
      (now : U64) {i : Usize} {row : conn.Conn Bf Rn},
      TcpTopRel mem laws config key s l h →
      SlotSome mem s i row →
      TcpLayerTopTimersOfferRowInputs.OfferRowResidual row (TcpLayerTopTimersChosen.effNow s now))
    (timerRowEmitResidual : TcpLayerTopTimersRowEmitInputs.RowEmitResidual mem laws config key)
    (timerRowUnsent : ∀ {s s' : Tcp M Bf Rn Rw Ow} {l es : List (CallsEv Msg)} {h : List LayerEv}
      (now : U64) (hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 Unit))
      (at_ : Usize),
      let m := tcpTakes mem
      let r := tcpHostForm config.receive_bytes key
      TcpTopRel mem laws config key s l h →
      m.LayerInst.prepare s now = ok (some hd, s') →
      s'.prepared = .Row at_ →
      TcpTopRel mem laws config key s' (l ++ es) h →
      ∀ f : Nr, ∃ s'' es', m.LayerInst.unsent s' now f = ok s'' ∧
        TcpTopRel mem laws config key s'' (l ++ es ++ es')
          (h ++ [.down (.request hd.requested), .unsent f]) ∧
        r.At (r.clock (l ++ es) now) es' ∧
        OnTime r (l ++ es) es' (r.clock (l ++ es) now) (r.clock (l ++ es) now)) :
    TcpLayerTopPhases.PrepareStep mem laws config key :=
  TcpLayerTopTimersPrepareCompose.prepareStep_of_plus_inputs mem plusRecords
    timerTickRecordResidual
    (tickDeferredReceipt_of_plus_residual plusRecords deferredOrigin noUnansweredEce)
    timerIdleRestart timerOfferRowResidual
    (TcpLayerTopTimersRowEmitInputs.rowEmitInputs_of_residual timerRowEmitResidual)
    timerRowUnsent

/-- Unified `Phase4Timers` instance powered by `prepareStep_of_plus_heldFuture`. -/
theorem phaseFourTimers_of_plus_heldFuture
    (plusRecords : ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
      {cs : Nat → List (Inc Msg)},
      TcpTopRel mem laws config key s l h →
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs →
      RowsInv mem laws config key s cs l →
      RecordsInv laws s cs)
    (timerTickRecordResidual : ∀ {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
      {l : List (CallsEv Msg)} {h : List LayerEv}
      (now : U64) {i : Usize} {row : conn.Conn Bf Rn},
      TcpTopRel mem laws config key s l h →
      SlotSome mem s i row →
      TcpLayerTopTimersTickRecordInputs.TickRecordResidual laws cs i row
        (TcpLayerTopTimersChosen.effNow s now))
    (deferredOrigin : ∀ {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
      {l : List (CallsEv Msg)} {h : List LayerEv} {i : Usize} {row : conn.Conn Bf Rn}
      {inc : Inc Msg},
      TcpTopRel mem laws config key s l h →
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs →
      RowsInvPlus mem laws config key s cs l →
      SlotSome mem s i row →
      (cs (slotRecordId i row)).getLast? = some inc →
      TcpLayerTopTimersTickDeferredReceipt.DeferredOriginFacts row inc)
    (noUnansweredEce : ∀ {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
      {l : List (CallsEv Msg)} {h : List LayerEv} {i : Usize} {row : conn.Conn Bf Rn}
      {inc : Inc Msg},
      TcpTopRel mem laws config key s l h →
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs →
      RowsInvPlus mem laws config key s cs l →
      SlotSome mem s i row →
      (cs (slotRecordId i row)).getLast? = some inc →
      TickHeldDeferred row s.clock → ¬ DeferredDeadlineDue row s.clock →
      NoUnansweredOneSmssEce inc)
    (timerIdleRestart : TcpLayerTopTimersOfferRow.IdleRestartReceipt mem laws config key)
    (timerOfferRowResidual : ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
      (now : U64) {i : Usize} {row : conn.Conn Bf Rn},
      TcpTopRel mem laws config key s l h →
      SlotSome mem s i row →
      TcpLayerTopTimersOfferRowInputs.OfferRowResidual row (TcpLayerTopTimersChosen.effNow s now))
    (timerRowEmitResidual : TcpLayerTopTimersRowEmitInputs.RowEmitResidual mem laws config key)
    (timerRowUnsent : ∀ {s s' : Tcp M Bf Rn Rw Ow} {l es : List (CallsEv Msg)} {h : List LayerEv}
      (now : U64) (hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 Unit))
      (at_ : Usize),
      let m := tcpTakes mem
      let r := tcpHostForm config.receive_bytes key
      TcpTopRel mem laws config key s l h →
      m.LayerInst.prepare s now = ok (some hd, s') →
      s'.prepared = .Row at_ →
      TcpTopRel mem laws config key s' (l ++ es) h →
      ∀ f : Nr, ∃ s'' es', m.LayerInst.unsent s' now f = ok s'' ∧
        TcpTopRel mem laws config key s'' (l ++ es ++ es')
          (h ++ [.down (.request hd.requested), .unsent f]) ∧
        r.At (r.clock (l ++ es) now) es' ∧
        OnTime r (l ++ es) es' (r.clock (l ++ es) now) (r.clock (l ++ es) now)) :
    TcpLayerTopAssembly.Phase4Timers mem laws config key :=
  TcpLayerTopPhases.phase_four_timers
    (prepareStep_of_plus_heldFuture plusRecords timerTickRecordResidual deferredOrigin
      noUnansweredEce timerIdleRestart timerOfferRowResidual timerRowEmitResidual timerRowUnsent)

end ExportedAssemblyProducers

#print axioms no_timeWait_of_rowReads_deferred
#print axioms heldFutureResidual_of_rowReads
#print axioms tick_held_future_clears_timer_hold
#print axioms noUnansweredOneSmssEce_of_append_no_timer
#print axioms tick_held_future_unanswered_ece_no_rmi_no_timer_ext
#print axioms tick_held_future_unanswered_ece_no_rmi_same_inc
#print axioms rmi_ecn_release_held_future
#print axioms slotInv_ecn_release_held_future
#print axioms rowRecords_of_held_future
#print axioms tick_ecn_deferred_not_due_step
#print axioms tick_row_held_future_rel_with_last
#print axioms tick_row_out_held_future_with_last
#print axioms tick_deferred_heldFuture_with_records
#print axioms tick_deferred_heldFuture_receipt
#print axioms timerHeldFuture_of_residual
#print axioms timerHeldFuture_of_rowsInvPlus
#print axioms tickDeferredReceipt_of_heldFuture_residual
#print axioms tickDeferredReceipt_of_plus_residual
#print axioms prepareStep_of_plus_heldFuture
#print axioms phaseFourTimers_of_plus_heldFuture

end TcpLayerTopTimersTickHeldFuture
