import TcpLayer.Lemmas.Close.Stale
import TcpLayer.Lemmas.Data.Send.RefusedUnrecorded
import TcpLayer.Top.Calls.LogSteps
import TcpLayer.Top.Join.QuietStep
import TcpLayer.Top.Join.ResolutionSettleMeets
import TcpLayer.Top.Join.StrictMeets

/-! # A host has more than one log

`TcpRel` relates a host to its log and its history, but they do not fix the log. Three theorems say how
far, each with the two logs.

* `TcpRel.add_tick`: at the present time a `clockTick` can be added as often as one likes. Nothing reads
  it (`tick_reads_the_same`).
* `TcpRel.add_deferral`: so can a `deferred` for any name, which no run made. The log is read for it: it
  lifts the bound on the delay of an ACK (`AckDeferredBelow`).
* `send_refused_two_logs`: a SEND that a live connection refuses fits the log as an entry of the
  record, and as a call that the host refused by itself.

So the log after a call is not unique, and not unique up to ticks either. `TcpRel.host_steps` names one
log, from the run. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopJoin TcpLayerTopRowsInvPlus TcpLayerTopRowsInvPlusHost
open TcpLayerTopCloseLog (Neutral)
open TcpLayerStepClock (effNow effNow_val)
open fictionet_interface_streams.tcp (TcpError TcpName)

set_option autoImplicit false

namespace TcpTop

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {memoryOf : RowPlaces → Option (memory.RowMemory Bf Rn)} {laws : TcpStorageLaws mem}
  {config : TcpHostConfig} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey} {deviceMtu : U32}
  {s s' : Tcp M Bf Rn Rw Ow} {l : List TcpSettleEv} {h : List LayerEvSettle}

/-- The events at `t` that say nothing of a record, of what is owed, or of the neighbors. -/
inductive Aside (t : Nat) : CallsEv Msg → Prop
  | tick : Aside t (.clockTick t)
  | deferral (nm : Nat) : Aside t (.deferred t nm)

theorem Aside.neutral {t : Nat} {e : CallsEv Msg} (aside : Aside t e) : Neutral e := by
  cases aside <;> exact ⟨rfl, fun _ => rfl, fun _ => rfl, nofun, rfl⟩

private theorem TcpRel.add_aside (rel : TcpRel mem laws config key cookieKey deviceMtu s l h) {e : CallsEv Msg}
    (aside : Aside s.clock.val e) :
    TcpRel mem laws config key cookieKey deviceMtu s (l ++ [.base e]) h := by
  obtain ⟨kept, hBase, base⟩ := rel
  have inv := base.1
  obtain ⟨cs, reads, rows, notBefore, due, records⟩ := inv.witness_records
  have clock := inv.clock_inv.clock_eq
  have neutral := aside.neutral
  have time : e.time = some s.clock.val := by cases aside <;> rfl
  have allowed := TcpLayerTopCloseLog.allowed_neutral_of_last (config.after l).receive_bytes key neutral time clock.ge
    inv.kept.allowed (lastRulesOk_append inv.kept.allowed.2.2.2.2.2.2
      (fun x member => by rw [List.mem_singleton.mp member]; cases aside <;> rfl)
      (fun x member => by rw [List.mem_singleton.mp member]; cases aside <;> rfl))
  have keeps : Kept (tcpHostForm (config.after l).receive_bytes deviceMtu key (tcpCookieTags cookieKey)) tcpReading
      (project l ++ [e]) hBase := by
    obtain ⟨-, below, above, up, down⟩ := inv.kept
    refine ⟨allowed, ?_, ?_, ?_, ?_⟩
    · cases aside <;> (rw [List.flatMap_append, below]; exact List.append_nil _)
    · cases aside <;> (rw [List.flatMap_append, above]; exact List.append_nil _)
    · cases aside <;> (rw [Rfc.madeUp, List.flatMap_append]; exact (List.append_nil _).symm ▸ up)
    · cases aside <;> (rw [Rfc.madeDown, List.flatMap_append]; exact (List.append_nil _).symm ▸ down)
  have sameHost := TcpLayerTopCloseLog.toHostLog_neutral neutral (project l) []
  have sameOwed := TcpLayerTopCloseLog.owedState_neutral neutral (project l) []
  have sameReports := TcpLayerTopCloseLog.pendingReports_neutral neutral (project l) []
  simp only [List.append_nil] at sameHost sameOwed sameReports
  have still : TcpLayerTopCloseFrame.Step mem s s := TcpLayerTopCloseStale.step_same inv.clock_inv rows (Nat.le_refl _)
  obtain ⟨rel', reads', rows', notBefore', due'⟩ := TcpLayerTopCloseFrame.frame_with laws _ inv.toRel.hostInv reads
    rows notBefore due still
    ⟨sameHost, sameOwed, sameReports, fun _ _ member => List.mem_append_left _ member, allowed.2.2.2.1,
      by cases aside <;> log_owes_kept, fun _ kept => kept.append (by cases aside <;> simp)⟩
    (by
      rw [TcpLayerTopCloseLog.latest_append, TcpLayerTopCloseLog.latest_single, time, ← clock]
      exact (Nat.max_self _).symm)
    (Nat.lt_of_le_of_lt (Nat.le_max_left _ _) (inv.clock_inv.max_call_lt_far 0#u64)) keeps
  have after : TcpTopInvPlus mem laws (config.after l) key cookieKey deviceMtu s (project l ++ [e]) (hBase ++ []) := by
    rw [List.append_nil]
    exact .of_step rel' ⟨cs, reads', rows', notBefore', due',
      fun recs => TcpLayerTopRowsInvPlusSteps.recordsInv_of_closeStep recs still⟩ records
  have quiet : ∀ asked ∈ tookAbove tcpReading hBase ([] : List LayerEv), asked = .call 0 .abort := by
    simp [tookAbove]
  have timed : (tcpHostForm (config.after l).receive_bytes deviceMtu key (tcpCookieTags cookieKey)).At
      ((tcpHostForm (config.after l).receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock (project l) 0#u64) [e] := by
    intro x member t is
    rw [List.mem_singleton.mp member] at is
    have same : t = s.clock.val := Option.some.inj (is.symm.trans time)
    rw [same, clock]
    show _ = max (callTime 0#u64) _
    simp [callTime]
  have named := base.named.of_quiet (·.toRel) (lasting_settledBefore l) after quiet
    (RowsKept.refl (opens := fun _ => False) s).holders base.leads.free timed
  have done := step_base kept base (base.of_rowsKept named.1 named.2.1 (by cases aside <;> rfl) (.refl s)
    (.stays (.of_same rfl rfl rfl)) (.of_rows rfl) (.of_rows rfl))
  simp only [List.map_cons, List.map_nil, List.append_nil] at done
  exact done

/-- A tick of the clock can be added at the present time. -/
theorem TcpRel.add_tick (rel : TcpRel mem laws config key cookieKey deviceMtu s l h) :
    TcpRel mem laws config key cookieKey deviceMtu s (l ++ [.base (.clockTick s.clock.val)]) h :=
  rel.add_aside .tick

/-- **Two logs that read differently: a deferral that no run made.** For any name `nm` that the log has
no deferral of, a `deferred` at the present time can be added. An ACK that is due later than now, for a
segment `x` to `nm`, may then come after its 500 ms. -/
theorem TcpRel.add_deferral (rel : TcpRel mem laws config key cookieKey deviceMtu s l h) {nm : Nat}
    (undeferred : ∀ t, CallsEv.deferred t nm ∉ project l) :
    TcpRel mem laws config key cookieKey deviceMtu s (l ++ [.base (.deferred s.clock.val nm)]) h ∧
      ∀ x : Rx, x.t ≤ s.clock.val → s.clock.val < x.t + ackDelayMs →
        ¬ AckDeferredBelow (project l) nm x ∧
          AckDeferredBelow (project (l ++ [.base (.deferred s.clock.val nm)])) nm x := by
  refine ⟨rel.add_aside (.deferral nm), fun x arrived soon => ⟨fun ⟨t, member, _⟩ => undeferred t member,
    s.clock.val, ?_, arrived, soon⟩⟩
  rw [project_append]
  exact List.mem_append_right _ (List.mem_singleton.mpr rfl)

/-- **The log of a host is not one**: every log has another beside it, for the same host and history. -/
theorem TcpRel.not_one_log (rel : TcpRel mem laws config key cookieKey deviceMtu s l h) :
    ∃ l', l' ≠ l ∧ TcpRel mem laws config key cookieKey deviceMtu s l' h :=
  ⟨l ++ [.base (.clockTick s.clock.val)], by simp, rel.add_tick⟩

/-- **Nothing reads a tick of the clock.** Whatever comes after it, the log with it gives the same records
of the connections, resets owed, reports owed, deferrals, waits for a resolution, settled names, and
traffic with both neighbors. The host's time is the same, and so is what RFC 9293 still asks for
(`Finished`), if what comes after it is no earlier. -/
theorem tick_reads_the_same (rel : TcpRel mem laws config key cookieKey deviceMtu s l h) (m : List TcpSettleEv) :
    let r := tcpForm config key cookieKey deviceMtu
    let calls := tcpHostForm (config.after (l ++ m)).receive_bytes deviceMtu key (tcpCookieTags cookieKey)
    let tick : TcpSettleEv := .base (.clockTick s.clock.val)
    let with_ := l ++ [tick] ++ m
    toHostLog (project with_) = toHostLog (project (l ++ m)) ∧
      owedState (project with_) = owedState (project (l ++ m)) ∧
      pendingReports (project with_) = pendingReports (project (l ++ m)) ∧
      (∀ t nm, .deferred t nm ∈ project with_ ↔ .deferred t nm ∈ project (l ++ m)) ∧
      resolutions (project with_) = resolutions (project (l ++ m)) ∧
      SettledBefore (l ++ [tick]) = SettledBefore l ∧
      with_.flatMap r.below = (l ++ m).flatMap r.below ∧ with_.flatMap r.above = (l ++ m).flatMap r.above ∧
      r.madeUp with_ = r.madeUp (l ++ m) ∧ r.madeDown with_ = r.madeDown (l ++ m) ∧
      calls.latest (project with_) = calls.latest (project (l ++ m)) ∧
      ((∀ x ∈ project m, ∀ t, x.time = some t → s.clock.val ≤ t) →
        (calls.Finished (project with_) ↔ calls.Finished (project (l ++ m)))) := by
  obtain ⟨-, _, base⟩ := rel
  have neutral := (Aside.tick (t := s.clock.val)).neutral
  have clock : s.clock.val = (tcpHostForm (config.after (l ++ m)).receive_bytes deviceMtu key
      (tcpCookieTags cookieKey)).latest (project l) := base.1.clock_inv.clock_eq.trans (TcpLayerSettle.latest_resized _)
  have split : project (l ++ [.base (.clockTick s.clock.val)] ++ m) =
      project l ++ [.clockTick s.clock.val] ++ project m := by
    simp only [project_append]
    rfl
  dsimp only
  rw [split, project_append]
  refine ⟨TcpLayerTopCloseLog.toHostLog_neutral neutral _ _, TcpLayerTopCloseLog.owedState_neutral neutral _ _,
    TcpLayerTopCloseLog.pendingReports_neutral neutral _ _, by simp, by simp [resolutions], ?_, ?_, ?_, ?_, ?_, ?_,
    fun later => ?_⟩
  · exact settledBefore_append_quiet l fun x member => by
      rw [List.mem_singleton.mp member]
      rfl
  · simp only [List.flatMap_append, List.append_assoc]; rfl
  · simp only [List.flatMap_append, List.append_assoc]; rfl
  · simp only [Rfc.madeUp, List.flatMap_append, List.append_assoc]; rfl
  · simp only [Rfc.madeDown, List.flatMap_append, List.append_assoc]; rfl
  · rw [TcpLayerTopCloseLog.latest_append, TcpLayerTopCloseLog.latest_append,
      TcpLayerTopCloseLog.latest_append, TcpLayerTopCloseLog.latest_single]
    show max (max _ s.clock.val) _ = _
    rw [← clock, Nat.max_self]
  · exact ⟨TcpLayerTopCloseLog.finished_drop_neutral (config.after (l ++ m)).receive_bytes key neutral nofun,
      fun finished => TcpLayerTopCloseLog.finished_neutral (config.after (l ++ m)).receive_bytes key neutral rfl clock.ge later
        finished rfl⟩

/-- **Two logs that read differently: a refused SEND.** A SEND that a connection refuses while it is not CLOSED fits the
log as an entry of its record, and as a call that the host refused by itself. Only the first is seen in
the record. The relation takes both; `hostSteps` names the first. -/
theorem send_refused_two_logs (rel : TcpRel mem laws config key cookieKey deviceMtu s l h) {now : U64}
    {nm : TcpName} {count : Usize} {urgent : Bool} {data : Slice U8} {te : TcpError} {why : CallError}
    {out : List U8} (live : (liveRow mem s nm).isSome) (is : tcpErrorMatches te why)
    (run : (tcpHostApiWithSettleOn mem memoryOf deviceMtu).call s now (.inl (.SendWritten nm count urgent, data)) =
      ok (.inl (.Refused te, out), s')) :
    let t := (effNow s now).val
    let call : UserCall := .send (tcpOcts data.val) urgent false
    let recorded := l ++ [.base (onRecord nm (.refused t call why))]
    let unrecorded := l ++ [.base (.hostRefused t (.call (tcpNameId nm) (.send (tcpOcts data.val) urgent false)) why)]
    let h' := h ++ [.above (.call (.inl (.SendWritten nm count urgent, data))), .up (.answer (.inl (.Refused te, out)))]
    TcpRel mem laws config key cookieKey deviceMtu s' recorded h' ∧
      TcpRel mem laws config key cookieKey deviceMtu s' unrecorded h' ∧
      toHostLog (project recorded) ≠ toHostLog (project unrecorded) := by
  intro t call recorded unrecorded h'
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨row, isRow⟩ := Option.isSome_iff_exists.mp live
    have named := (rel.host_steps trivial run).1
    simpa only [hostSteps, callSteps, sendSteps, isRow, recordRefused_of is, List.map_cons, List.map_nil] using named
  · have made : inPlaceCall mem s now (.SendWritten nm count urgent, data) = ok ((.Refused te, out), s') := by
      dsimp only [tcpHostApiWithSettleOn] at run
      obtain ⟨⟨x, next⟩, made, answer⟩ := Library.bind_ok_inv run
      obtain ⟨same, rfl⟩ := Library.ok_pair_inj answer
      cases same
      exact made
    have named := rel.of_named (steps := fun t _ => [.hostRefused t (.call (tcpNameId nm) (.send (tcpOcts data.val) urgent false)) why])
      (fun before => ⟨_, _, made, TcpLayerTopDataSend.send_refused_unrecorded now nm count urgent data is before.1 made,
        fun e member time stamp => by
          rw [List.mem_singleton] at member
          subst member
          cases stamp
          rfl,
        TcpLayerTopCloseLog.onTime_neutral _ _ (TcpLayerTopCloseLog.neutral_hostRefused _ _ _) rfl (Nat.le_max_right _ _),
        fun _ _ same => nomatch same⟩) run
    obtain ⟨_, -, _, rfl, after, -⟩ := named
    exact after
  · intro same
    have lengths := congrArg List.length same
    simp only [recorded, unrecorded, project_append, toHostLog_append, List.length_append, Nat.add_left_cancel_iff] at lengths
    cases lengths

end TcpTop

#print axioms TcpTop.TcpRel.add_tick
#print axioms TcpTop.tick_reads_the_same
#print axioms TcpTop.TcpRel.not_one_log
#print axioms TcpTop.TcpRel.add_deferral
#print axioms TcpTop.send_refused_two_logs
