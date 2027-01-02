import TcpLayer.Step.Close.Abort.Records.CallAbortPlus
import TcpLayer.Step.Close.Call.Records.CallClosePlus
import TcpLayer.Step.Data.Send.CallSendPlus
import TcpLayer.Lemmas.RowsInvPlus.Host.PullUp
import TcpLayer.Step.RowsInvPlus.Host.Active
import TcpLayer.Step.RowsInvPlus.Host.Passive
import TcpLayer.Step.RowsInvPlus.Host.Set
import TcpLayer.Step.RowsInvPlus.Host.Status
import TcpLayer.Top.Calls.Relation
import TcpLayer.Top.Calls.Settle
import TcpLayer.Top.Join.InPlace.Step
import TcpLayer.Top.Join.ReceiveStep

/-! # What a call puts in the log, named from the run

A caller that has run a call knows the host before it, the time, the question and the answer. These
decide the steps of the log. Their time is the clock of the host after the call (`effNow`), which is
the time the form gives the call, so no step reads the log before it. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostCalls TcpLayerTopInv TcpLayerTopJoin
open TcpLayerTopRowsInvPlus TcpLayerTopRowsInvPlusHost
open TcpLayerStepClock (effNow effNow_val)
open fictionet_interface_streams.tcp (TcpName TcpSetting TcpBound)

set_option autoImplicit false

namespace TcpTop

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {memoryOf : RowPlaces → Option (memory.RowMemory Bf Rn)} {laws : TcpStorageLaws mem}
  {config : TcpHostConfig} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey} {deviceMtu : U32}
  {s s' : Tcp M Bf Rn Rw Ow} {l : List TcpSettleEv} {h : List LayerEvSettle} {a : TcpSettleAnswer}
  {now : U64} {data : Slice U8}

/-- The steps of a call of the application at the time `t` of the host's clock, from its answer. -/
def callSteps (mem : memory.Memory M Bf Rn Rw Ow) (s : Tcp M Bf Rn Rw Ow) : HostQ → Nat → HostA → List (CallsEv Msg)
  | (.OpenActive at_ la lp ra rp, data) => openActiveSteps mem s at_ la lp ra rp data
  | (.OpenPassive at_ port bound, data) => openPassiveSteps mem s at_ port bound data
  | (.SendWritten nm count urgent, data) => sendSteps mem s nm count urgent data
  | (.ReceiveRead nm count, data) => receiveSteps mem s nm (.ReceiveRead nm count, data)
  | (.Close nm, data) => closeSteps mem s nm data
  | (.Release nm, data) => releaseSteps mem s nm data
  | (.Abort nm, data) => abortSteps mem s nm data
  | (.Status nm, data) => statusSteps nm data
  | (.Set nm setting, data) => setSteps nm setting data

theorem callSteps_onlyAborts (q : HostQ) (t : Nat) (x : HostA) : OnlyAborts (callSteps mem s q t x) := by
  obtain ⟨c, data⟩ := q
  cases c with
  | OpenActive at_ la lp ra rp =>
    change OnlyAborts (openActiveSteps mem s at_ la lp ra rp data t x)
    unfold openActiveSteps; only_aborts; exact .resetsFirst _ _
  | OpenPassive at_ port bound =>
    change OnlyAborts (openPassiveSteps mem s at_ port bound data t x)
    unfold openPassiveSteps; only_aborts; exact .reset _
  | SendWritten => exact .send _ _ _ _ _
  | ReceiveRead => exact .receive _ _ _
  | Close => exact .close _ _ _
  | Release => exact .release _ _ _
  | Abort => exact .abort _ _ _
  | Status nm => change OnlyAborts (statusSteps nm data t x); unfold statusSteps; only_aborts
  | Set nm setting => change OnlyAborts (setSteps nm setting data t x); unfold setSteps; only_aborts

/-- The step of a settlement: whether it was done, and whether the row was in TIME-WAIT or owed a reset. -/
def settleSteps (mem : memory.Memory M Bf Rn Rw Ow) (s : Tcp M Bf Rn Rw Ow) (at_ : Usize)
    (sizes : Option RowPlaces) : Bool → List TcpSettleEv
  | false => [.settleNoop at_.val sizes]
  | true => match rowAt mem s at_ with
    | none => []
    | some row => match row.state, row.reset with
      | .TimeWait, _ => sizes.toList.map (.settleWaits at_.val)
      | _, .None => [.settleClean at_.val sizes]
      | _, .Owed .. => [.settleFlush at_.val s.clock.val (tcpNameId { row := at_, generation := row.generation }) sizes]

theorem settleSteps_of {at_ : Usize} {sizes : Option RowPlaces} {did : Bool} {e : TcpSettleEv}
    (event : SettleEvent mem s at_ sizes did e) : settleSteps mem s at_ sizes did = [e] := by
  cases event with
  | noop => rfl
  | clean read shut free => simp only [settleSteps, rowAt_of_read read, shut, free]
  | @flush row read shut owes =>
    cases is : row.reset with
    | None => exact (owes is).elim
    | Owed => simp only [settleSteps, rowAt_of_read read, shut, is]
  | waits rests given =>
    obtain ⟨_, read, -, waits⟩ := rests
    subst given
    simp only [settleSteps, rowAt_of_read read, conn.Conn.state, waits, Option.toList_some, List.map_cons, List.map_nil]

/-- **The steps that a call puts in TCP's log**, from the host before it, the time, the question and
the answer. The log before the call is not read. An answer that is none to the question has no steps.

A call the host refuses by itself (the name has no connection) is one `hostRefused`. Else:
- OPEN: `flushAbort` if the row still owes the reset of its last connection, then the first entry of the
  new connection. An active OPEN has a `flushAbort` too for each other row that owes a reset between the same two
  sockets.
- SEND, RECEIVE, STATUS, SET: the call as one entry of the record, or the call and why the connection
  refused it. A setting of this host alone is a `localSetting`.
- CLOSE: the call; in LISTEN and SYN-SENT the end of the connection too, and the report of lost octets.
- RELEASE: `release`. In LISTEN and SYN-SENT the end of the connection and that report follow it, and a
  `clockTick` comes before it if the call moved the clock.
- ABORT: `abortOwe` with the reset the row owes the peer, or the call and the end of the connection where
  no reset is due. A TIME-WAIT that is over ends first, with its report, and the call is refused.
- a settlement: one event (`settleSteps`).
- a pull: `pullReport`; the report handed up; or a `clockTick` if there was none but a row had the mark, or if a
  segment is put off and the call moved the clock. -/
def hostSteps (mem : memory.Memory M Bf Rn Rw Ow) (s : Tcp M Bf Rn Rw Ow) (now : U64) :
    TcpSettleCall → TcpSettleAnswer → List TcpSettleEv
  | .inl q, .inl x => (callSteps mem s q (effNow s now).val x).map .base
  | .inr (.inl (at_, sizes)), .inr (.inl did) => settleSteps mem s at_ sizes did
  | .inr (.inr ()), .inr (.inr report) => addressedReportEvents report (pullSteps s (effNow s now).val report)
  | _, _ => []

/-- A call of the host sends nothing but the reset of an ABORT. -/
theorem hostSteps_onlyAborts (q : TcpSettleCall) (a : TcpSettleAnswer) :
    OnlyAborts (project (hostSteps mem s now q a)) := by
  rcases q with q | ⟨at_, sizes⟩ | ⟨⟨⟩⟩ <;> rcases a with x | did | report
  · simpa only [hostSteps, project_map_base] using callSteps_onlyAborts q _ x
  · exact .nil
  · exact .nil
  · exact .nil
  · change OnlyAborts (project (settleSteps mem s at_ sizes did))
    unfold settleSteps
    repeat' split
    all_goals first | exact .nil | exact OnlyAborts.one (e := .flushAbort _ _) rfl | (cases sizes <;> exact .nil)
  · exact .nil
  · exact .nil
  · exact .nil
  · simpa only [hostSteps, project_addressedReportEvents] using OnlyAborts.pull report

/-- A call whose steps are named over the invariant of the host and its names has them over `TcpRel`. -/
theorem TcpRel.of_named (rel : TcpRel mem laws config key cookieKey deviceMtu s l h) {q : HostQ}
    {steps : Nat → HostA → List (CallsEv Msg)}
    (step : ∀ {config settled l h}, WithNames mem settled (TcpTopInvPlus mem laws config key cookieKey deviceMtu) s l h →
      let r := tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)
      let t := r.clock l now
      ∃ x s', inPlaceCall mem s now q = ok (x, s') ∧
        TcpTopInvPlus mem laws config key cookieKey deviceMtu s' (l ++ steps t x)
          (h ++ [.above (.call q), .up (.answer x)]) ∧
        r.At t (steps t x) ∧ OnTime r l (steps t x) t t ∧
        ∀ nm count, q.1 = .ReceiveRead nm count → ∀ e ∈ steps t x, e.receiveQuiet = false →
          steps t x = [e] ∧ ∀ row,
            mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows nm.row = ok (some row) →
            TcpEffect.ownsName row nm.generation → tcpNameId nm ∉ HostForm.names (toHostLog l))
    (run : (tcpHostApiWithSettleOn mem memoryOf deviceMtu).call s now (.inl q) = ok (a, s')) :
    let r := tcpForm config key cookieKey deviceMtu
    ∃ x, a = .inl x ∧ ∃ es, es = (steps (effNow s now).val x).map .base ∧
      TcpRel mem laws config key cookieKey deviceMtu s' (l ++ es) (h ++ [.above (.call (.inl q)), .up (.answer a)]) ∧
      r.At (r.clock l now) es ∧ OnTime r l es (r.clock l now) (r.clock l now) := by
  obtain ⟨kept, hBase, base⟩ := rel
  obtain ⟨x, next, made, after, timed, onTime, receive⟩ := step base.named
  dsimp only [tcpHostApiWithSettleOn] at run
  rw [made, bind_ok] at run
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
  have clock : (tcpHostForm (config.after l).receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock (project l) now =
      (effNow s now).val := by
    rw [effNow_val, base.1.clock_inv.clock_eq]
    rfl
  obtain ⟨_, -, inv, -⟩ := base.1.witness
  obtain ⟨rows, markers⟩ := callRows_in_place_with_markers laws (inv.1.count_ok.imp fun _ found => found.1) made
  have names := base.2.1.of_call (lasting_settledBefore l) base.1.toRel after.toRel rows receive
    (base.2.1.opened.of_call base.1.toRel after.toRel made timed)
  have both := base.of_ordinary after names rfl (·.of_waiterKept (.of_callRows rows))
    (·.of_callRows · inv.1.gen_mono rows markers) (.of_crossed rfl base.1.kept after.kept (by simp))
    (base.skips_of_silent after) (base.leads_of_silent after (base.leads.free.of_callRows base.pairsOnce rows)
      (base.leads.waits.of_call base.1 made after rows) (base.leads.known.of_call base.1 made after))
  exact ⟨x, rfl, _, by rw [clock], step_on_clock kept base both timed onTime⟩

/-- `TcpRel.of_named` for a call that is no RECEIVE, whose steps read no names. -/
theorem TcpRel.of_call (rel : TcpRel mem laws config key cookieKey deviceMtu s l h) {q : HostQ}
    {steps : Nat → HostA → List (CallsEv Msg)} (other : ∀ nm count, q.1 ≠ .ReceiveRead nm count)
    (step : ∀ {config l h}, TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h →
      CallSteps mem laws config key cookieKey deviceMtu s l h now q steps)
    (run : (tcpHostApiWithSettleOn mem memoryOf deviceMtu).call s now (.inl q) = ok (a, s')) :
    let r := tcpForm config key cookieKey deviceMtu
    ∃ x, a = .inl x ∧ ∃ es, es = (steps (effNow s now).val x).map .base ∧
      TcpRel mem laws config key cookieKey deviceMtu s' (l ++ es) (h ++ [.above (.call (.inl q)), .up (.answer a)]) ∧
      r.At (r.clock l now) es ∧ OnTime r l es (r.clock l now) (r.clock l now) :=
  rel.of_named (fun before =>
    let ⟨x, next, made, after, timed, onTime⟩ := step before.1
    ⟨x, next, made, after, timed, onTime, fun nm count is => (other nm count is).elim⟩) run

/-- **The run decides the steps of the log.** After a call that the host admits, the relation holds for
the log with `hostSteps` added, and the call and its answer added to the history; the steps are on time. -/
theorem TcpRel.host_steps (rel : TcpRel mem laws config key cookieKey deviceMtu s l h) {q : TcpSettleCall}
    (admitted : (tcpHostApiWithSettleOn mem memoryOf deviceMtu).admits s q)
    (run : (tcpHostApiWithSettleOn mem memoryOf deviceMtu).call s now q = ok (a, s')) :
    let r := tcpForm config key cookieKey deviceMtu
    TcpRel mem laws config key cookieKey deviceMtu s' (l ++ hostSteps mem s now q a)
        (h ++ [.above (.call q), .up (.answer a)]) ∧
      r.At (r.clock l now) (hostSteps mem s now q a) ∧
      OnTime r l (hostSteps mem s now q a) (r.clock l now) (r.clock l now) := by
  rcases q with ⟨c, data⟩ | ⟨at_, sizes⟩ | ⟨⟨⟩⟩
  · have named : let r := tcpForm config key cookieKey deviceMtu
        ∃ x, a = .inl x ∧ ∃ es, es = (callSteps mem s (c, data) (effNow s now).val x).map .base ∧
          TcpRel mem laws config key cookieKey deviceMtu s' (l ++ es)
            (h ++ [.above (.call (.inl (c, data))), .up (.answer a)]) ∧
          r.At (r.clock l now) es ∧ OnTime r l es (r.clock l now) (r.clock l now) := by
      cases c with
      | OpenActive at_ la lp ra rp => exact rel.of_call nofun (call_open_active_plus now at_ la lp ra rp data admitted) run
      | OpenPassive at_ port bound => exact rel.of_call nofun (call_open_passive_plus now at_ port bound data) run
      | SendWritten nm count urgent => exact rel.of_call nofun (TcpLayerTopDataSend.call_send_plus now nm count urgent data) run
      | ReceiveRead nm count =>
        exact rel.of_named (fun before => by
          obtain ⟨x, next, _, rfl, made, after, timed, onTime, alone⟩ := receive_meets now nm count data before
          refine ⟨x, next, made, after, timed, onTime, fun _ _ is => ?_⟩
          cases is
          exact alone) run
      | Close nm => exact rel.of_call nofun (TcpLayerTopCloseCall.call_close_plus now nm data) run
      | Release nm => exact rel.of_call nofun (TcpLayerTopCloseCall.call_release_plus now nm data) run
      | Abort nm => exact rel.of_call nofun (TcpLayerTopCloseAbort.call_abort_plus now nm data) run
      | Status nm => exact rel.of_call nofun (call_status_plus now nm data) run
      | Set nm setting => exact rel.of_call nofun (call_set_plus now nm setting data) run
    obtain ⟨x, rfl, _, rfl, after⟩ := named
    exact after
  · obtain ⟨did, next, e, made, event, after⟩ := tcp_settle_keeps_open_resolution now at_ admitted rel
    dsimp only [tcpHostApiWithSettleOn] at run
    rw [made, bind_ok] at run
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
    rw [show hostSteps mem s now (.inr (.inl (at_, sizes))) (.inr (.inl did)) = [e] from settleSteps_of event]
    exact after
  · obtain ⟨kept, hBase, base⟩ := rel
    obtain ⟨p, next, made, after, timed, onTime⟩ := pull_core_plus now base.1
    have clock : (tcpHostForm (config.after l).receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock (project l) now =
        (effNow s now).val := by
      rw [effNow_val, base.1.clock_inv.clock_eq]
      rfl
    have rows := (RowsKept.refl s).of_pull laws made
    obtain ⟨_, _, inv, _⟩ := base.1.witness
    obtain ⟨_, counted, _⟩ := inv.1.count_ok
    have quiet : ∀ asked ∈ tookAbove tcpReading hBase (pulled p), asked = .call 0 .abort := by
      cases p <;> simp [tookAbove, pulled]
    have names := base.2.1.of_quiet (lasting_settledBefore l) base.1.toRel.kept after.toRel.kept
      after.toRel.only_logged quiet rows.holders
      (base.2.1.opened.of_quiet base.1.toRel.kept after.toRel quiet timed)
    have stable := (RowsRel.of_pull laws made).mono
      (S := fun _ old row => row.incarnation.wait_v6 = old.incarnation.wait_v6)
      (fun _ _ _ ⟨_, same⟩ => by subst same; rfl)
    have host := TcpLayerNoHangs.pull_kept (scope := .still) laws counted (.refl _) made
    have both := base.of_rowsKept after names (by cases p <;> rfl) rows
      (.stays (host.stays id)) (NumbersKept.of_kept host).settled (.of_stable stable)
      (by cases p <;> simp [pulled]) (by cases p <;> rfl) (by cases p <;> simp [pulled, MayOpen])
    dsimp only [tcpTakes] at made
    dsimp only [tcpHostApiWithSettleOn] at run
    rw [made, bind_ok] at run
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
    dsimp only [hostSteps, tcpForm]
    rw [settle_clock_host kept.allowed.2, ← clock]
    exact ⟨⟨kept_append_addressed_pull kept (open_resolution_kept base) (open_resolution_kept both), hBase ++ pulled p, by
        simpa only [project_append, project_addressedReportEvents, settledBefore_append_report, after_append_report] using both⟩,
      settle_at_report (config' := config.after l) (settled := SettledBefore l) p timed,
      settle_onTime_report kept.allowed.2 p (both.onTime (onTime_strict both.2.1.refused onTime))⟩

end TcpTop

#print axioms TcpTop.TcpRel.host_steps
