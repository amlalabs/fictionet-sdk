import TcpLayer.Effect.Alive.PutOff
import TcpLayer.Inv.TopInv.HoldLater
import TcpLayer.Inv.TopInv.RowDefs.WindowWaitsQuiet
import TcpLayer.Lemmas.Late.Window.Started
import TcpLayer.Lemmas.Late.Window.WaitedFrom
import TcpLayer.Lemmas.Timers.Chosen
import TcpLayer.Lemmas.Timers.Waited

/-! # What waits for the window when the layer below puts a row off

A row that is put off has its mark, so it is asked for again. When the segment put off is the first one, its text
counts from now on: the persist timer had not run out, so that is no later than the override timeout after the text
began to wait. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerTopTimersChosen

variable {M B E : Type} {row armed : conn.Conn B E} {plan : output.Plan} {now : U64}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

private theorem marked (c : conn.Conn B E) : RowReadyOrDeferred (deferRow c) := .inr (TcpEffect.cold_mark c.cold_mask)

private theorem persist_le (c : conn.Conn B E) : (deferRow c).timers.persist.val ≤ c.timers.persist.val :=
  (PersistWaited.of_waited c).elim (fun kept => (congrArg UScalar.val kept).le) (·.1.le)

private theorem persist_of_deferred {c : conn.Conn B E} (first : c.retrans.first_handoff = .Deferred) :
    (deferRow c).timers.persist = c.timers.persist :=
  show (TcpEffect.waitTimers c).persist = _ from congrArg conn.Timers.persist (TcpEffect.waitTimers_deferred first)

/-- The text of a row that is put off waits from the time it waited from. In TIME-WAIT the row reads no window. -/
theorem deferRow_textWaitsFrom {since : Nat}
    (arm : output.Conn.arm_deferred_first iR iM eR eM row plan now = ok armed) (later : row.now.val ≤ now.val)
    (opened : row.state ≠ .TimeWait → row.send.window ≠ 0#u64) (from_ : TextWaitsFrom row since) :
    TextWaitsFrom (deferRow armed) since := by
  rcases TcpEffect.arm_deferred_first_shape _ _ _ _ arm with kept | ⟨why, rfl⟩
  · rw [kept]
    exact from_.of_frame (fun _ => marked _) (persist := persist_le _)
  have open_ := opened why.live.2.2
  have first : row.incarnation.retrans.first_handoff = .None := by
    cases handoff : row.incarnation.retrans.first_handoff with
    | None => rfl
    | Deferred => exact absurd (TcpEffect.window_of_zeroWindow (why.again handoff).1) open_
  have ends := armDeferredDeadline_first now first
  unfold TextWaitsFrom PersistHeld
  rw [persist_of_deferred rfl]
  change (TcpEffect.armDeferredPersist row now).val ≤ max row.now.val _ ∨
    (_ ∧ (TcpEffect.armDeferredPersist row now).val ≤ (TcpEffect.armDeferredDeadline row now).val) ∨ _
  rcases from_ with due | held | put_off
  · refine (TcpEffect.armDeferredPersist_open now open_).elim (fun same => .inl (by rw [same]; exact due)) fun ⟨_, runs⟩ =>
      .inr (.inr ⟨rfl, ?_, .inl (marked _)⟩)
    unfold TcpEffect.armDeferredRow TcpEffect.armDeferredRetrans
    rw [first]
    change now.val ≤ _
    change row.timers.persist.val ≤ max row.now.val _ at due
    change now.val < row.timers.persist.val at runs
    omega
  · refine .inr (.inl ⟨held.1, (le_far _).trans ?_⟩)
    rw [ite_eq_left held.1, (why.first first).1] at ends
    exact ends.ge
  · exact nomatch first.symm.trans put_off.1

/-- `start_wait` keeps the clause on what waits. -/
private theorem waited_windowWaits {deviceMtu : U32} {Mem Rw Ow : Type} {mem : memory.Memory Mem B E Rw Ow}
    {laws : TcpStorageLaws mem} {P : Prop} {l : List (CallsEv Msg)} {nm : Nat} {inc : Inc Msg}
    (matched : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l nm row inc)
    (wf : HasFourTuple row.state → ConnectedRowWfWith laws P row)
    (syn : row.state = .SynSent → row.send.una = row.send.iss)
    (went : HasFourTuple row.state → ∀ at_ : U64, row.send.fin = .Sent at_ → at_.val < row.send.max.val)
    (waits : WindowWaits row inc.agreed (entries inc.log)) :
    WindowWaits (TcpEffect.waitedRow row) inc.agreed (entries inc.log) := by
  unfold TcpEffect.waitedRow TcpEffect.waitTimers
  split
  · exact waits.waitedFrom matched wf syn went fun _ _ => le_rfl
  · exact waits

/-- The count begins as what waits is put off. -/
private theorem uncounted : ¬ CountsPutOff (deferRow (TcpEffect.armDeferredRow row now)) :=
  fun counts => absurd counts.2.2 (Nat.lt_irrefl 0)

/-- What waits behind a closed window waits as before the first probe when its segment or its probe is put off anew: the
persist timer stops, and the retransmission timer starts, or the hold of an ECN-Echo stays. A probe that is put off after
others have gone waits from the last of them. When it was put off before, the retransmission timer goes on. -/
private theorem putOff_probesTimed {a : Agreed} {log : List (Entry M)}
    (timed : ProbesTimed row a log) (why : TcpEffect.ArmsDeferred row plan) (shut : TcpLayerRetransmitTimeout.zeroWindow row = true)
    (unprobed : row.retrans.first_handoff = .Deferred → row.retrans.probe_ms = 0#u64)
    (went : ∀ t ∈ probesSince a log, t ≤ row.now.val) (since : row.retrans.una_since.val ≤ row.now.val) :
    ProbesTimed (deferRow (TcpEffect.armDeferredRow row row.now)) a log := by
  have stopped : (deferRow (TcpEffect.armDeferredRow row row.now)).timers.persist = seq.FAR :=
    (persist_of_deferred rfl).trans (TcpEffect.armDeferredPersist_shut row.now shut)
  have ms : (deferRow (TcpEffect.armDeferredRow row row.now)).retrans.probe_ms = 0#u64 :=
    TcpEffect.armDeferredRetrans_unprobed row.now unprobed
  cases handoff : row.incarnation.retrans.first_handoff with
  | Deferred =>
    have still : row.timers.retransmit = TcpEffect.armDeferredDeadline row row.now := by
      unfold TcpEffect.armDeferredDeadline; rw [handoff]
    exact timed.frame rfl
      { ready := fun _ => marked _, ms := ms.trans (unprobed handoff).symm
        hold := .inl ⟨fun on => ⟨on, (congrArg UScalar.val still).le⟩, .inl (congrArg UScalar.val still).le⟩
        put_off := (absurd · uncounted)
        persist := .inr ⟨unprobed handoff, .inl stopped, .inr (.inl (marked _))⟩
        stopped := fun _ => .inr (marked _) }
  | None =>
  have deadline := armDeferredDeadline_first row.now handoff
  have held (on : row.incarnation.ecn.timer_hold = true) :
      TcpEffect.armDeferredDeadline row row.now = row.incarnation.timers.retransmit := by
    rw [ite_eq_left on] at deadline
    exact UScalar.eq_of_val_eq deadline
  have fresh : WholeRtoAt (deferRow (TcpEffect.armDeferredRow row row.now)) row.now.val
      (TcpEffect.armDeferredDeadline row row.now) := by
    by_cases on : row.incarnation.ecn.timer_hold = true
    · exact .inl ((held on).trans (why.first handoff).1)
    · unfold TcpEffect.armDeferredDeadline
      rw [handoff, ite_eq_right on]
      exact .of_since le_rfl le_rfl
  by_cases unprobed : row.retrans.probe_ms = 0#u64
  · exact timed.frame rfl
      { ready := fun _ => marked _, ms := ms.trans unprobed.symm
        hold := .inl ⟨fun on => ⟨on, (congrArg UScalar.val (held on)).ge⟩, .inr ⟨since, fresh⟩⟩
        put_off := (absurd · uncounted)
        persist := .inr ⟨unprobed, .inl stopped, .inr (.inl (marked _))⟩
        stopped := fun _ => .inr (marked _) }
  have owes := ((why.first handoff).2.resolve_left unprobed).1
  obtain ⟨last, earlier, all, waits⟩ := timed.next unprobed
  have gone := went last (all ▸ List.mem_cons_self)
  refine ⟨fun _ => all ▸ ⟨?_, .inl (marked _), ?_, .inr (.inr (fresh.sooner gone)), fun no => nomatch no.symm.trans owes⟩,
    fun probed => absurd ms probed, fun probed => absurd ms probed, (absurd · uncounted)⟩
  · rintro _ ⟨⟩
    exact ⟨owes, gone, waits.later⟩
  · change _ ≤ 2 * (_ - last) ∨ _
    have least := waits.least
    have capped := waits.capped
    by_cases ends : last + row.retrans.probe_ms.val < seq.FAR.val
    · have over := (waits.over ends).resolve_right fun no => nomatch no.1.symm.trans owes
      exact .inl (least.trans (Nat.mul_le_mul_left 2 (Nat.le_sub_of_add_le' over)))
    · exact .inr (.inr ⟨List.cons_ne_nil _ _, by change _ ≤ row.now.val + _; omega⟩)

theorem deferRow_windowWaits {deviceMtu : U32} {Mem Rw Ow : Type} {mem : memory.Memory Mem B E Rw Ow}
    {laws : TcpStorageLaws mem} {P : Prop} {l : List (CallsEv Msg)} {nm : Nat} {inc : Inc Msg}
    (arm : output.Conn.arm_deferred_first iR iM eR eM row plan now = ok armed) (later : row.now.val ≤ now.val)
    (prepared : now.val ≤ row.now.val)
    (matched : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l nm row inc)
    (wf : HasFourTuple row.state → ConnectedRowWfWith laws P row)
    (syn : row.state = .SynSent → row.send.una = row.send.iss)
    (went : HasFourTuple row.state → ∀ at_ : U64, row.send.fin = .Sent at_ → at_.val < row.send.max.val)
    (times : ∀ e ∈ entries inc.log, e.time ≤ row.now.val) (waits : WindowWaits row inc.agreed (entries inc.log)) :
    WindowWaits (deferRow armed) inc.agreed (entries inc.log) := by
  have opened (rested : RestedWith false inc.agreed (entries inc.log)) (live : row.state ≠ .TimeWait) :=
    rested.window matched (rested.four matched) (wf (rested.four matched)) live
  have text := fun k x m (stood : StoodFrom (TextWaits inc.agreed) (entries inc.log) (k + 1)) at_ =>
    have ⟨⟨stands, idle, _⟩, _, open_⟩ := StoodFrom.now stood
    deferRow_textWaitsFrom arm later (opened ⟨⟨stands, idle⟩, open_⟩) (waits.text k x m stood at_)
  have kept (same : armed = row) : WindowWaits (deferRow armed) inc.agreed (entries inc.log) := by
    subst same
    have waited := waited_windowWaits matched wf syn went waits
    have retransmit := congrArg UScalar.val (TimersWaited.of_waited armed).retransmit
    refine ⟨waits.since, waits.counted,
      fun live waiting => (waited.closed live waiting).frame rfl
        { ready := fun _ => marked _, hold := .inl ⟨fun on => ⟨on, retransmit.le⟩, .inl retransmit.le⟩
          put_off := .of_same rfl rfl retransmit.ge }, waits.asked,
      fun live rested none_ =>
        have calm := waited.calm live rested none_
        ⟨calm.persist, calm.owed, calm.ms, calm.uncounted⟩,
      text, waits.retried, fun live text put => .of_ready (marked _) put (waits.retried live ⟨text.1.1, text.1.2.1⟩ put),
      fun live rested none_ => ?_, waited.opening⟩
    rcases waits.timed live rested none_ with ⟨far, -⟩ | from_
    · have four := rested.four matched
      by_cases some_ : TcpLayerTopTimersWaits.Waits armed
      · obtain ⟨acked, idle, -⟩ :=
          TcpLayerNothingLeft.row_acked matched four (wf four) (Bool.and_eq_true_iff.mp rested.1.1).2 rested.1.2
        have open_ := opened rested live
        have ⟨unprobed, unowed⟩ := no_probe fun probes => open_ (TcpEffect.probing_iff.mp
          ((matched.window_probe_sync.asks four live).probing probes)).1
        exact .inr (.inl ((Started.of_waited armed none_ unprobed unowed idle.symm acked some_).trans ((Nat.add_le_add_left
          (TcpEffect.persistMsOf_open open_ _) _).trans (le_max_right _ _))))
      · refine .inl ⟨?_, fun text => absurd text.1 (TcpLayerNothingLeft.not_dataWaits matched four (wf four) (.inl some_))⟩
        exact (congrArg (·.incarnation.timers.persist) (waitedRow_unwaited some_) :).trans far
    · exact .inr (deferRow_textWaitsFrom arm later (opened rested) from_)
  rcases TcpEffect.arm_deferred_first_shape _ _ _ _ arm with same | ⟨why, rfl⟩
  · exact kept same
  obtain rfl : row.now = now := UScalar.eq_of_val_eq (le_antisymm later prepared)
  have still (far : row.timers.persist = seq.FAR) : TcpEffect.armDeferredPersist row row.now = seq.FAR :=
    (TcpEffect.armDeferredPersist_or row row.now).elim (·.trans far) id
  have unprobed (four : HasFourTuple row.state) (live : row.state ≠ .TimeWait)
      (again : row.retrans.first_handoff = .Deferred) : row.retrans.probe_ms = 0#u64 := not_not.mp fun probed =>
    nomatch again.symm.trans ((matched.window_probe_sync.asks four live).handoff probed)
  have retried (rested : Rested inc.agreed (entries inc.log)) :=
    TcpEffect.armDeferredRetrans_since_le (le_refl row.now.val) (wf (RestedWith.four ⟨rested, rfl⟩ matched)).retry_since
  exact ⟨waits.since, waits.counted,
    fun live waiting =>
      have rested : RestedWith true inc.agreed (entries inc.log) := ⟨⟨waiting.1.1, waiting.1.2.1⟩, waiting.2⟩
      have four := rested.four matched
      have ⟨_, all, _⟩ := waits.asked live rested
      putOff_probesTimed (waits.closed live waiting) why (rested.zeroWindow matched four (wf four) live)
        (unprobed four live) (fun t went => probesOf_le times t (all ▸ List.mem_append_left _ went)) (wf four).una_since,
    waits.asked,
    fun live rested none_ =>
      have calm := waits.calm live rested none_
      ⟨(persist_of_deferred rfl).trans (still calm.persist), calm.owed,
        TcpEffect.armDeferredRetrans_unprobed row.now fun _ => calm.ms, uncounted⟩,
    text, fun _ rested _ => retried rested, fun _ text put => .of_ready (marked _) put (retried ⟨text.1.1, text.1.2.1⟩),
    fun _ _ => nofun, fun opens => (persist_of_deferred rfl).trans (still (waits.opening opens))⟩

end TcpLayerTopTimersChosen
