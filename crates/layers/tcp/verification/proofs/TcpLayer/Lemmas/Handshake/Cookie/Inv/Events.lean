import TcpLayer.Lemmas.Handshake.Cookie.Shape
import TcpLayer.Lemmas.Data.HostBurst.InternalConnEvFlatMapEmpty
import TcpLayer.Lemmas.Data.Kept.OnTimeSnocHostRefused
import TcpLayer.Lemmas.Handshake.TimersKept

/-!
# The calls-log events of a seated cookie confirmation

RFC 4987 §3.6: one `take_general` that seats a cookie connection on a row in
LISTEN and takes its confirming <ACK> logs, for the record `nm` on pair `p`,
the rebuilt <SYN> `r`, the rebuilt <SYN,ACK> `s`, the <ACK> `y`
(`TcpLayerCookieShape.openEvs`) and then the <ACK>'s reaction events `rest`
(`IsInternalConnEv`), all at the call's time `y.t`.

These are the facts the host groups of `TcpTopRel` read from the new events:

* `quiet_open`: every host event is a non-OPEN event of `nm` at `y.t`;
* `time_open`, `at_open`: every event is at `y.t`;
* `open_keeps_none`: no event is a refused segment that is kept;
* `owedState_append_open`: the owed-reply state is unchanged;
* `pendingReports_append_open`, `pendingReports_append_open_reports`: the
  pending reports change only by the reaction's report events;
* `onlyLogged_open`, `noActiveOpen_open`: only entries this host logs, and no
  active OPEN;
* `openInc_eq_procInc`: the record log as those lemmas name it (`procInc`);
* `open_log_eq`: the log as the SYN-RECEIVED go lemmas name it, the rebuilt
  pair first and then the <ACK>'s burst.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv TcpLayerTopDataGeneralProcEvs TcpLayerTopDataHostBurst TcpLayerCookieShape

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerCookieInv

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

section
variable {nm : Nat} {p : Pair Address} {r : Rx} {rm : RecvMore} {s : Tx} {sm : SendMore}
  {y : Rx} {ym : RecvMore} {rest : List (CallsEv Msg)}

/-- The log after the events, as the SYN-RECEIVED go lemmas name it: the
listener's log with the rebuilt pair, then the <ACK>'s burst. -/
theorem open_log_eq (l : List (CallsEv Msg)) :
    l ++ (openEvs nm p r rm s sm y ym ++ rest) =
      (l ++ [rebuiltRxEv nm p r rm, rebuiltTxEv nm p s sm]) ++ procEv nm p y ym :: rest := by
  simp [openEvs]

/-- The record's log after the events, as the SYN-RECEIVED go lemmas name it:
`procInc` of the seated log (the listener's log on pair `p` with agreement
`a` and the rebuilt pair) with the <ACK> and its reaction entries. -/
theorem openInc_eq_procInc (inc : Inc Msg) (a : Agreed) (es : List (Entry Msg)) :
    openInc inc p a r rm s sm y ym es =
      TcpLayerTopDataGeneralGoLog.procInc
        { inc with
          pair := p
          agreed := a
          own := inc.own ++ [.rebuilt (.received r rm), .rebuilt (.sent s sm)] }
        (.received y ym :: es) := rfl

/-- The host events of the events split at the rebuilt pair. -/
theorem toHostLog_open :
    toHostLog (openEvs nm p r rm s sm y ym ++ rest) =
      ([HostEv.conn nm ⟨some p, none, .rebuilt (.received r rm)⟩] ++
        [HostEv.conn nm ⟨some p, none, .rebuilt (.sent s sm)⟩]) ++
        toHostLog (procEv nm p y ym :: rest) := rfl

/-- Every host event of the events is a non-OPEN event of `nm` at `y.t`. -/
theorem quiet_open (synAt : r.t = y.t) (synAckAt : s.t = y.t)
    (hrest : ∀ e ∈ rest, IsInternalConnEv nm y.t e) :
    ∀ h0 ∈ toHostLog (openEvs nm p r rm s sm y ym ++ rest), QuietOf nm y.t h0 := by
  intro h0 member
  rw [toHostLog_open] at member
  simp only [List.mem_append, List.mem_singleton] at member
  rcases member with (rfl | rfl) | burst
  · exact ⟨_, rfl, rfl, by simp [Ev.time, Entry.time, synAt]⟩
  · exact ⟨_, rfl, rfl, by simp [Ev.time, Entry.time, synAckAt]⟩
  · exact quietOf_burst hrest h0 burst

/-- Every event is at `y.t`. -/
theorem time_open (synAt : r.t = y.t) (synAckAt : s.t = y.t)
    (hrest : ∀ e ∈ rest, IsInternalConnEv nm y.t e) :
    ∀ e ∈ openEvs nm p r rm s sm y ym ++ rest, e.time = some y.t := by
  intro e member
  have shape : openEvs nm p r rm s sm y ym ++ rest =
      rebuiltRxEv nm p r rm :: rebuiltTxEv nm p s sm :: procEv nm p y ym :: rest := rfl
  rw [shape] at member
  rcases List.mem_cons.mp member with rfl | member
  · simp [rebuiltRxEv, CallsEv.time, HostEv.time, Ev.time, Entry.time, synAt]
  rcases List.mem_cons.mp member with rfl | member
  · simp [rebuiltTxEv, CallsEv.time, HostEv.time, Ev.time, Entry.time, synAckAt]
  exact time_burst hrest e member

/-- The events are at the call's time `t`. -/
theorem at_open {receiveBytes : Nat → Usize} {key : Std.Array U8 32#usize} {t : Nat}
    (hxt : y.t = t) (synAt : r.t = y.t) (synAckAt : s.t = y.t)
    (hrest : ∀ e ∈ rest, IsInternalConnEv nm y.t e) :
    (tcpHostForm receiveBytes deviceMtu key (tcpCookieTags cookieKey)).At t
      (openEvs nm p r rm s sm y ym ++ rest) := by
  intro e member te time
  simp only [tcpHostForm, HostCalls.form] at time
  rw [time_open synAt synAckAt hrest e member, Option.some.injEq] at time
  rw [← time, hxt]

/-- No event is a refused segment that is kept. -/
theorem open_keeps_none (hrest : ∀ e ∈ rest, IsInternalConnEv nm y.t e) (nm' : Nat) (pair : Pair Address) (tx : Tx)
    (more : SendMore) (reason : IpRefusal) :
    .unsentSeg nm' pair tx more reason false ∉ openEvs nm p r rm s sm y ym ++ rest := fun member =>
  internal_keeps_none hrest _ _ _ _ _ (by simpa [openEvs, rebuiltRxEv, rebuiltTxEv, procEv] using member)

/-- The rebuilt pair leaves the owed-reply state as it was. -/
theorem owedState_append_rebuilt (l : List (CallsEv Msg)) :
    owedState (l ++ [rebuiltRxEv nm p r rm, rebuiltTxEv nm p s sm]) = owedState l := by
  rw [owedState_append]
  cases owedState l <;> rfl

/-- The events leave the owed-reply state as it was. -/
theorem owedState_append_open (hrest : ∀ e ∈ rest, IsInternalConnEv nm y.t e)
    (l : List (CallsEv Msg)) :
    owedState (l ++ (openEvs nm p r rm s sm y ym ++ rest)) = owedState l := by
  rw [open_log_eq, owedState_append_burst hrest, owedState_append_rebuilt]

/-- The rebuilt pair leaves the pending reports as they were. -/
theorem pendingReports_append_rebuilt (l : List (CallsEv Msg)) :
    pendingReports (l ++ [rebuiltRxEv nm p r rm, rebuiltTxEv nm p s sm]) = pendingReports l := by
  unfold pendingReports
  rw [pendingReportsFrom_append]
  cases pendingReportsFrom [] l <;> rfl

/-- The pending reports after the events: those before, then the reaction's
report events. -/
theorem pendingReports_append_open_reports (hrest : ∀ e ∈ rest, IsInternalConnEv nm y.t e)
    {l : List (CallsEv Msg)} {prs : List (Nat × Report)} (hL : pendingReports l = some prs) :
    pendingReports (l ++ (openEvs nm p r rm s sm y ym ++ rest)) =
      pendingReportsFrom prs
        (rest.filter fun e => match e with | .queueReport .. => true | _ => false) := by
  rw [open_log_eq]
  exact pendingReports_append_burst_reports hrest
    (by rw [pendingReports_append_rebuilt]; exact hL)

/-- Without a report event the events leave the pending reports as they were. -/
theorem pendingReports_append_open (hrest : ∀ e ∈ rest, IsInternalConnEv nm y.t e)
    (hno : ∀ e ∈ rest, ∀ r, e ≠ .queueReport nm y.t r)
    {l : List (CallsEv Msg)} {prs : List (Nat × Report)} (hL : pendingReports l = some prs) :
    pendingReports (l ++ (openEvs nm p r rm s sm y ym ++ rest)) = some prs := by
  rw [open_log_eq]
  exact pendingReports_append_burst hrest hno
    (by rw [pendingReports_append_rebuilt]; exact hL)

/-- The events are entries this host logs: the <ACK> does not reopen the connection. -/
theorem onlyLogged_open (stays : y.d.action ≠ .reopen) (hrest : ∀ e ∈ rest, IsInternalConnEv nm y.t e) :
    OnlyLogged (toHostLog (openEvs nm p r rm s sm y ym ++ rest)) := by
  rw [toHostLog_open]
  refine OnlyLogged.append (OnlyLogged.append ?_ ?_) ?_
  · exact OnlyLogged.conn fun _ equal => by cases equal
  · exact OnlyLogged.conn fun _ equal => by cases equal
  · exact (OnlyLogged.conn (nm := nm) (tag := ⟨some p, none, .entry (.received y ym)⟩)
      (fun _ equal => by cases equal; exact neverLogged_received stays)).append (internalConnEvs_only_logged hrest)

/-- The events hold no active OPEN. -/
theorem noActiveOpen_open (hrest : ∀ e ∈ rest, IsInternalConnEv nm y.t e) :
    NoOpenOrTimer (toHostLog (openEvs nm p r rm s sm y ym ++ rest)) := by
  rw [toHostLog_open]
  refine NoOpenOrTimer.append (NoOpenOrTimer.append ?_ ?_) ?_
  · exact NoOpenOrTimer.conn (fun _ _ _ _ equal => by cases equal)
  · exact NoOpenOrTimer.conn (fun _ _ _ _ equal => by cases equal)
  · exact (NoOpenOrTimer.conn (nm := nm) (tag := ⟨some p, none, .entry (.received y ym)⟩)
      (fun _ _ _ _ equal => by cases equal)).append (internalConnEvs_no_active_open hrest)

end

end TcpLayerCookieInv
