import TcpLayer.Effect.Arrive.TimerStep
import TcpLayer.Inv.TopInv.RowDefs.WindowProbeSync
import TcpLayer.Inv.TopInv.RowDefs.WindowWaitsQuiet
import TcpLayer.Lemmas.Data.General.Go.Ack.Obs
import TcpLayer.Lemmas.Late.Window.Agreed
import TcpLayer.Lemmas.Late.Window.Answered
import TcpLayer.Lemmas.Late.Window.Open
import TcpLayer.Lemmas.Late.Window.Started
import TcpLayer.Lemmas.Timers.Tick.Row.WindowWaitsOfProbing

/-! # What waits for the window after an arrival

An arriving segment sends nothing (`TcpEffect.TimerStep`), and then the row starts to wait (`Started`). An
acknowledgment that moves SND.UNA ends the flight, so every wait begins with it; so does one that closes the window.
Else a wait goes on with its old timers, or the row owes what waits. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpEffect (TimerStep TimerView rtoMs persistMsOf)
open TcpLayerTopDataGeneralGoAckObs (ReactEntry)

set_option autoImplicit false

namespace TcpLayerTopInv

variable {Bf Rn : Type} {row next : conn.Conn Bf Rn}

/-- A timeout of a probe that was put off still counts after the arrival only when the arrival moved neither SND.UNA nor
SND.WND. -/
def CountKept (row next : conn.Conn Bf Rn) : Prop :=
  CountsPutOff next → next.send.una = row.send.una ∧ next.send.window = row.send.window ∧ PutOffKept row next

private theorem ready_kept (kept : (TcpEffect.timerView next).WaitKept (TcpEffect.timerView { row with now := next.now }))
    (ready : RowReadyOrDeferred row) : RowReadyOrDeferred next :=
  ready.imp kept.owes kept.mark.trans_ne

/-- Behind a window that stays closed the row reads the clock of the probes as before, or starts to wait for the first. -/
private theorem probeClock_kept (step : TimerStep next { row with now := next.now }) (stay : next.send.una = row.send.una)
    (kept : (TcpEffect.timerView next).WaitKept (TcpEffect.timerView { row with now := next.now }))
    (persists : (TcpEffect.timerView next).Persists (TcpEffect.timerView { row with now := next.now }))
    (acked : row.send.iss.val < row.send.una.val) (shut : next.send.window = 0#u64)
    (later : row.now.val ≤ next.now.val) (since : row.retrans.una_since.val ≤ row.now.val)
    (una_since : next.retrans.una_since = row.retrans.una_since)
    (stopped : ProbeStopped row row.now → ProbeStopped next row.now ∨ RowReadyOrDeferred next)
    (put_off : PutOffKept row next) : ProbeClockKept row next where
  ready := ready_kept kept
  now := later
  una_since := una_since
  rto := kept.rto
  hold := .inl ⟨kept.hold, (step.timer (.inr stay)).symm.imp (fun same => (congrArg UScalar.val same.1).ge)
    (⟨since, .of_since later ·⟩)⟩
  persist := (persists.starts acked shut).imp_right fun ⟨_, unprobed, at_⟩ => ⟨unprobed, .inr (by
    rw [show TcpEffect.rtoMs next = TcpEffect.rtoMs row from kept.rto, show next.timers.persist = _ from at_,
      core.num.U64.saturating_add_val_eq]
    exact Nat.min_le_right _ _), .inl persists.le⟩
  ms := persists.probe
  owed := iff_of_eq (congrArg (· = .No) persists.owed)
  stopped := stopped
  put_off := put_off

theorem TextWaitsFrom.kept {since : Nat} (from_ : TextWaitsFrom row since)
    (kept : (TcpEffect.timerView next).WaitKept (TcpEffect.timerView { row with now := next.now }))
    (persists : (TcpEffect.timerView next).Persists (TcpEffect.timerView { row with now := next.now }))
    (later : row.now.val ≤ next.now.val) (retry : next.retrans.retry_since = row.retrans.retry_since) :
    TextWaitsFrom next since := by
  have first : next.retrans.first_handoff = row.retrans.first_handoff := kept.handoff
  refine from_.imp (fun due => persists.le.trans (due.trans (max_le_max_right _ later))) (.imp (fun held => ?_) fun put_off => ?_)
  · exact ⟨(kept.hold held.1).1, persists.le.trans (held.2.trans (kept.hold held.1).2)⟩
  · rw [first, retry]
    exact ⟨put_off.1, put_off.2.1, put_off.2.2.imp (ready_kept kept)
      (.imp (fun on => (kept.hold on).1) persists.le.trans)⟩

private theorem quiet_of_react {es : List (Entry Msg)} (react : ∀ e ∈ es, ReactEntry e) : ∀ e ∈ es, WaitQuiet e :=
  fun e inside => by
    rcases react e inside with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, rfl⟩ <;> trivial

/-- An arrival sends nothing, takes no text from the user and hears no CLOSE. -/
private theorem waits_arrived {a : Agreed} {log es : List (Entry Msg)} {x : Rx} {m : RecvMore}
    (react : ∀ e ∈ es, ReactEntry e) (old : Rested a log) (rested : Rested a (log ++ .received x m :: es)) :
    (DataWaits a (log ++ .received x m :: es) ↔ DataWaits a log) ∧ queued a (log ++ .received x m :: es) = queued a log := by
  have same := SameWait.of_quiet a (log ++ [.received x m]) (quiet_of_react react)
  rw [List.append_assoc, List.singleton_append] at same
  have text : queued a (log ++ [.received x m]) = queued a log := by
    unfold queued written sendStream
    rw [SendStream.sentNew_snoc]
    simp
  have close : (log ++ [Entry.received x m]).any Entry.closeCall = log.any Entry.closeCall := by simp [Entry.closeCall]
  have fin : ourFinSeq (proj (log ++ [.received x m])) = ourFinSeq (proj log) := by
    simp [ourFinSeq, txs, proj, Entry.event?, Event.tx?]
  unfold DataWaits
  rw [same.text, text, same.close, close, same.fin, fin]
  exact ⟨⟨fun waits => ⟨old.1, old.2, waits.2.2⟩, fun waits => ⟨rested.1, rested.2, waits.2.2⟩⟩, rfl⟩

/-- An arrival is no probe. -/
private theorem probes_arrived {a : Agreed} {log es : List (Entry Msg)} {x : Rx} {m : RecvMore}
    (react : ∀ e ∈ es, ReactEntry e) : probesOf a (log ++ .received x m :: es) = probesOf a log ∧
      probesSince a (log ++ .received x m :: es) =
        if windowWaits a (log ++ .received x m :: es) then probesSince a log else [] := by
  have segments := fun e inside => (quiet_of_react react e inside).noSegment
  have same := SameWait.of_quiet a (log ++ [.received x m]) (quiet_of_react react)
  have waits : windowWaits a (log ++ [.received x m] ++ es) = windowWaits a (log ++ [.received x m]) := by
    simp only [windowWaits, zeroWindowRegime, adoptedZero, effectiveWindow, earliestOutstanding, same.snd, same.text, same.close, same.fin]
  rw [List.append_cons, waits]
  exact ⟨(probesOf_append segments).trans (probesOf_snoc ..), (probesSince_append segments).trans (probesSince_snoc ..)⟩

variable {deviceMtu : U32} {M Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {P P' : Prop} {l l' : List (CallsEv Msg)} {nm nm' : Nat} {inc inc' : Inc Msg} {x : Rx} {m : RecvMore}
  {es : List (Entry Msg)}

/-- **An arrival keeps the clause.** `opening` and `first` are of the row before, `empty` of the row after. -/
theorem WindowWaits.of_arrival (kept : WindowWaits row inc.agreed (entries inc.log))
    (matched : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l nm row inc)
    (matched' : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l' nm' next inc')
    (four : HasFourTuple row.state) (four' : HasFourTuple next.state)
    (wf : ConnectedRowWfWith laws P row) (wf' : ConnectedRowWfWith laws P' next)
    (step : TimerStep next { row with now := next.now }) (started : Started next) (wake : PersistWake next.now next)
    (opening : row.state = .SynSent ∨ row.state = .SynReceived → row.send.una = row.send.iss)
    (over : row.state = .TimeWait → next.state = .TimeWait) (syn : next.state = .SynSent → next.send.una = next.send.iss)
    (went : ∀ at_ : U64, next.send.fin = .Sent at_ → at_.val < next.send.max.val)
    (past : ∀ e ∈ entries inc.log, e.time ≤ next.now.val)
    (first : DeferredFirst row.retrans.first_handoff row.send.una row.send.max)
    (stamps : row.send_cold.ts_bytes_at.val ≤ row.now.val) (later : row.now.val ≤ next.now.val)
    (empty : next.state = .TimeWait → next.send_buffer.len = 0#usize)
    (log : entries inc'.log = entries inc.log ++ .received x m :: es) (react : ∀ e ∈ es, ReactEntry e)
    (time : next.now.val ≤ x.t) (dated : ∀ e ∈ es, e.time = x.t)
    (agreed : (peerSyn inc.proto).isSome = true →
      TcpLayerTopAgreedSameBase.Same inc.agreed inc'.agreed inc.proto)
    (counted : next.state ≠ .TimeWait → RestedWith true inc'.agreed (entries inc'.log) → CountKept row next) :
    WindowWaits next inc'.agreed (entries inc'.log) := by
  have una : row.send.una.val ≤ next.send.una.val := step.una
  have max : next.send.max = row.send.max := step.max
  have iss : next.send.iss = row.send.iss := step.iss
  have within := wf'.una_le_next.trans wf'.next_le_max
  have since : next.retrans.una_since.val ≤ next.now.val := wf'.una_since
  have counted_ : next.send_cold.ts_bytes_at.val ≤ next.now.val :=
    (congrArg UScalar.val (step.stamps : next.send_cold.ts_bytes_at = _)).trans_le (stamps.trans later)
  have override := output.SWS_OVERRIDE_MS_val
  have waiting (waits : DataWaits inc'.agreed (entries inc'.log)) :
      next.state ≠ .TimeWait ∧ TcpLayerTopTimersWaits.Waits next :=
    ⟨fun over => TcpLayerNothingLeft.not_dataWaits_timeWait matched' four' wf' over (empty over) waits,
      Classical.not_not.mp fun none_ => TcpLayerNothingLeft.not_dataWaits matched' four' wf' (.inl none_) waits⟩
  have idle (rested : Rested inc'.agreed (entries inc'.log)) :=
    TcpLayerNothingLeft.row_acked matched' four' wf' (Bool.and_eq_true_iff.mp rested.1).2 rested.2
  have window (grown : Rested inc'.agreed (entries inc'.log)) (open_ : next.state ≠ .TimeWait) :=
    regime matched' four' wf' open_ (idle grown).1
  have shutNow (grown : RestedWith true inc'.agreed (entries inc'.log)) (open_ : next.state ≠ .TimeWait) :
      next.send.window = 0#u64 :=
    of_decide_eq_true ((window grown.1 open_).symm.trans grown.2)
  have openRow (waits : TextWaits inc'.agreed (entries inc'.log)) : next.send.window ≠ 0#u64 :=
    of_decide_eq_false ((window ⟨waits.1.1, waits.1.2.1⟩ (waiting waits.1).1).symm.trans waits.2.2)
  have quiet (open_ : next.state ≠ .TimeWait) (window : next.send.window ≠ 0#u64) :
      next.retrans.probe_ms = 0#u64 ∧ next.retrans.probe_owed = .No :=
    no_probe fun probes =>
      window (TcpEffect.probing_iff_waits.mp ((matched'.window_probe_sync.asks four' open_).probing probes)).1
  have soon (waits : DataWaits inc'.agreed (entries inc'.log)) (none_ : next.retrans.first_handoff = .None)
      (quiet : next.retrans.probe_ms = 0#u64 ∧ next.retrans.probe_owed = .No) :=
    started none_ quiet.1 quiet.2 (idle ⟨waits.1, waits.2.1⟩).2.1.symm (idle ⟨waits.1, waits.2.1⟩).1 (waiting waits).2
  have soonText (waits : TextWaits inc'.agreed (entries inc'.log)) (none_ : next.retrans.first_handoff = .None) :
      TextWaitsFrom next next.now.val := by
    exact .inl ((soon waits.1 none_ (quiet (waiting waits.1).1 (openRow waits))).trans ((Nat.add_le_add_left (TcpEffect.persistMsOf_open (openRow waits) _) _).trans
      (le_max_right _ _)))
  have timed (open_ : next.state ≠ .TimeWait) (rested : RestedWith false inc'.agreed (entries inc'.log))
      (none_ : next.retrans.first_handoff = .None) : WaitTimed next inc'.agreed (entries inc'.log) := by
    have idle := idle rested.1
    by_cases waits : TcpLayerTopTimersWaits.Waits next
    · have window := rested.window matched' four' wf' open_
      exact .inr (.inl ((started none_ (quiet open_ window).1 (quiet open_ window).2 idle.2.1.symm idle.1 waits).trans ((Nat.add_le_add_left
        (TcpEffect.persistMsOf_open window _) _).trans (le_max_right _ _))))
    · by_cases far : next.timers.persist = seq.FAR
      · exact .inl ⟨far, fun text => absurd (waiting text.1).2 waits⟩
      · have := (wake far).resolve_left fun rest => waits rest.2
        exact .inr (.inl (by omega))
  have kept' : WindowWaits row inc'.agreed (entries inc.log) := by
    cases syn : (peerSyn inc.proto).isSome
    · refine .of_idle (fun rested => ?_) kept.opening
      have := (Bool.and_eq_true_iff.mp rested.1).1
      exact Bool.false_ne_true (syn.symm.trans this)
    · exact kept.agreed (agreed syn)
  have fresh (e : Entry Msg) (inside : e ∈ .received x m :: es) : next.now.val ≤ e.time :=
    time.trans_eq ((List.mem_cons.mp inside).elim (fun same => same ▸ rfl) (dated e)).symm
  have live (open_ : next.state ≠ .TimeWait) : TcpEffect.Live next.state :=
    ⟨fun state => by rw [state] at four'; exact four', fun state => by rw [state] at four'; exact four', open_⟩
  have synced := peerSyn_of_acked matched four opening
  have persistsOpening (opens : next.state = .SynSent) : next.timers.persist = seq.FAR := by
    have := congrArg UScalar.val (syn opens); have := congrArg UScalar.val iss; have := wf.iss_le_una
    have flat : row.send.una = row.send.iss := UScalar.eq_of_val_eq (by omega)
    obtain ⟨before, same⟩ := step.opens ((syn opens).trans (iss.trans flat.symm)) flat opens
    exact same.elim (·.trans (kept.opening before)) id
  -- With nothing in flight the window has closed: a new wait starts.
  have begun (open_ : next.state ≠ .TimeWait) (grown : RestedWith true inc'.agreed (entries inc'.log))
      (new : row.send.una.val < next.send.una.val ∨ row.send.window ≠ 0#u64)
      (ready : DataWaits inc'.agreed (entries inc'.log) → next.retrans.first_handoff = .None ∨ next.owes = true) :
      (DataWaits inc'.agreed (entries inc'.log) → ProbesTimed next inc'.agreed (entries inc'.log)) ∧
        EarlierProbes next inc'.agreed (entries inc'.log) ∧ (¬ DataWaits inc'.agreed (entries inc'.log) → Calm next) := by
    obtain ⟨acked, all, -⟩ := idle grown.1
    have := congrArg UScalar.val all; have := congrArg UScalar.val max; have := congrArg UScalar.val iss
    have quiet : TcpEffect.probing row = false := Bool.eq_false_iff.mpr fun on => by
      obtain ⟨shut, flat, -⟩ := TcpEffect.probing_iff_waits.mp on
      have := congrArg UScalar.val flat
      exact new.elim (fun moved => by simp only [conn.Conn.send] at *; omega) (· shut)
    have none_ : windowWaits inc'.agreed (entries inc.log) = false := by
      by_cases early : row.send.iss.val < row.send.una.val
      · rw [← windowWaits_agreed (agreed (synced early))]
        by_cases flat : row.send.max = row.send.una
        · exact TcpLayerTopTimersTickRow.windowWaits_false_of_not_probing matched four (open_ ∘ over) wf.iss_le_una flat
            (UScalar.eq_of_val_eq (Nat.le_antisymm (wf.next_le_max.trans_eq (congrArg UScalar.val flat)) wf.una_le_next)) quiet
        · have flight := TcpLayerTopTimersTickRow.earliestOutstanding_of_row matched four wf.iss_le_una
            (wf.una_le_next.trans wf.next_le_max) (by have := wf.send_room.1; dsimp only [conn.Conn.send] at *; omega)
          rw [ite_eq_left (Nat.lt_of_le_of_ne (wf.una_le_next.trans wf.next_le_max) fun same => flat (UScalar.eq_of_val_eq same.symm))] at flight
          simp [windowWaits, show proj (entries inc.log) = inc.proto from rfl, flight]
      · have young := (matched.snd_sync four (by omega)).2.2.2.1.trans (decide_eq_false early)
        rw [(TcpLayerTopDataAgreedIndep.sndState_core_agreed_indep inc.agreed inc'.agreed inc.proto).2.2.2] at young
        simp [windowWaits, zeroWindowRegime, show proj (entries inc.log) = inc.proto from rfl, young]
    have closes := step.closes (live open_) acked all.symm (shutNow grown open_) new fun _ opens => kept.opening opens
    have ⟨unprobed, unowed⟩ := no_probe fun probes =>
      Bool.false_ne_true (quiet.symm.trans ((matched.window_probe_sync.asks four (open_ ∘ over)).probing probes))
    have ms : next.retrans.probe_ms = 0#u64 := closes.probe.trans unprobed
    have owed : next.retrans.probe_owed = .No := closes.owed.trans unowed
    have now : next.retrans.una_since = next.now := closes.since
    have uncounted : ¬ CountsPutOff next := fun counts =>
      have ⟨still, window, _⟩ := counted open_ grown counts
      new.elim (·.ne' (congrArg UScalar.val still)) (· (window.symm.trans (shutNow grown open_)))
    have count : probesSince inc'.agreed (entries inc'.log) = [] := by
      rw [log, (probes_arrived react).2, probesSince_eq_nil none_, ite_self]
    refine ⟨fun waits => .of_start count ms owed (closes.starts.imp_right fun starts => by
        rw [show next.timers.persist = _ from starts.2.2, core.num.U64.saturating_add_val_eq]; exact Nat.min_le_right _ _) ?_ uncounted, fun _ => ⟨_, by rw [count, List.nil_append], fun t went => ?_⟩,
      fun none_ => ⟨closes.starts.resolve_right fun starts => none_ ?_, owed, ms, uncounted⟩⟩
    · rcases ready waits with none_ | owes
      · have due := soon waits none_ ⟨ms, owed⟩
        rw [show persistMsOf next (rtoMs next) = rtoMs next by simp [persistMsOf, shutNow grown open_]] at due
        exact .inr (.inr (.inl (now ▸ due)))
      · exact .inl (.inl owes)
    · rw [log, (probes_arrived react).1] at went
      exact now ▸ probesOf_le past t went
    · exact TcpLayerNothingLeft.dataWaits_of_waits matched' four' wf' grown.1 went
        ((TcpLayerTopTimersWaits.waitsWith_iff (TcpEffect.unsent_val next)).mp starts.1)
  by_cases stay : next.send.una = row.send.una
  case neg =>
    -- The flight that this acknowledgment ends: no wait stood before it.
    have moved : row.send.una.val < next.send.una.val := Nat.lt_of_le_of_ne una fun same => stay (UScalar.eq_of_val_eq same.symm)
    have none_ : next.retrans.first_handoff = .None := by
      cases put : next.retrans.first_handoff
      · rfl
      · have := congrArg UScalar.val (first (step.handoff put)); have := congrArg UScalar.val max; omega
    have busy : ¬ Rested inc'.agreed (entries inc.log) := fun rested => by
      have syn := (Bool.and_eq_true_iff.mp rested.1).1
      have rested := (Rested.agreed (agreed syn)).mpr rested
      have := congrArg UScalar.val (TcpLayerNothingLeft.row_acked matched four wf (Bool.and_eq_true_iff.mp rested.1).2 rested.2).2.1
      have := congrArg UScalar.val max
      omega
    have now : next.retrans.una_since = next.now := step.moved moved
    have begun (open_ : next.state ≠ .TimeWait) (grown) := begun open_ grown (.inl moved) fun _ => .inl none_
    rw [log] at soonText begun timed ⊢
    exact kept'.append (fun _ _ before _ => absurd before.1 busy) (fun _ _ => by rw [now]; exact counted_)
      (fun open_ waits => (begun open_ ⟨⟨waits.1.1, waits.1.2.1⟩, waits.2⟩).1 waits.1)
      (fun open_ grown => (begun open_ grown).2.1 grown) (fun open_ grown => (begun open_ grown).2.2)
      (fun before => absurd ⟨before.1.1, before.1.2.1⟩ busy)
      (fun _ _ e at_ _ => since.trans (fresh e (List.mem_of_getElem? at_)))
      (fun _ _ _ at_ stood => (soonText stood.now none_).later (fresh _ (List.mem_of_getElem? at_)))
      (fun _ _ put => absurd (none_.symm.trans put) nofun) (fun _ _ put => absurd (none_.symm.trans put) nofun) timed persistsOpening
  have past (grown : Rested inc'.agreed (entries inc'.log)) : row.send.iss.val < row.send.una.val ∧ row.send.una = row.send.max :=
    ⟨by have := (idle grown).1; rwa [iss, stay] at this, stay.symm.trans ((idle grown).2.1.trans max)⟩
  have before (grown : Rested inc'.agreed (entries inc'.log)) : Rested inc'.agreed (entries inc.log) := by
    obtain ⟨past, all⟩ := past grown
    obtain ⟨-, una_, nxt, acked, -⟩ := matched.snd_sync four (all ▸ past)
    have syn := synced past
    exact (Rested.agreed (agreed syn)).mp ⟨Bool.and_eq_true_iff.mpr ⟨syn, acked.trans (decide_eq_true past)⟩,
      una_.trans ((congrArg (UInt32.ofNat ·.val) all).trans nxt.symm)⟩
  have origin (grown : Rested inc'.agreed (entries inc'.log)) := step.origins stay (past grown).1 (past grown).2
  have keeps (grown : Rested inc'.agreed (entries inc'.log)) (open_ : next.state ≠ .TimeWait) :=
    step.kept stay (past grown).1 (live open_)
  have persists (grown : Rested inc'.agreed (entries inc'.log)) (open_ : next.state ≠ .TimeWait) :=
    step.persists stay (past grown).1 (live open_)
  have retried (open_ : next.state ≠ .TimeWait) (grown : Rested inc'.agreed (entries inc'.log)) (put : next.retrans.first_handoff = .Deferred) :
      next.retrans.retry_since.val ≤ next.now.val :=
    (step.retry stay (past grown).1).elim (fun same => (congrArg UScalar.val same).trans_le
      ((kept'.retried (keeps grown open_).live.2.2 (before grown) (step.handoff put)).trans later)) fun now => (congrArg UScalar.val now).le
  have was (grown : Rested inc'.agreed (entries inc'.log)) (open_ : next.state ≠ .TimeWait) :
      zeroWindowRegime inc'.agreed (proj (entries inc.log)) = decide (row.send.window = 0#u64) := by
    have same := agreed (Bool.and_eq_true_iff.mp (before grown).1).1
    exact ((RestedWith.agreed same).mp ⟨(Rested.agreed same).mpr (before grown),
      regime matched four wf (keeps grown open_).live.2.2 (past grown).1⟩).2
  have owed (waits : DataWaits inc'.agreed (entries inc'.log)) :
      ((TcpEffect.timerView next).Still (TcpEffect.timerView { row with now := next.now }) ∧
        ∀ clock, ProbeStopped row clock → ProbeStopped next clock) ∨ next.owes = true :=
    (step.owed stay (past ⟨waits.1, waits.2.1⟩).1 (live (waiting waits).1)).imp_right fun owes =>
      owes ((TcpLayerTopTimersWaits.waitsWith_iff (TcpEffect.unsent_val next)).mpr (waiting waits).2)
  have textNow (waits : TextWaits inc'.agreed (entries inc'.log)) : TextWaitsFrom next next.now.val := by
    have grown : Rested inc'.agreed (entries inc'.log) := ⟨waits.1.1, waits.1.2.1⟩
    have open_ := (waiting waits.1).1
    cases put : next.retrans.first_handoff
    · exact soonText waits put
    rcases owed waits.1 with ⟨⟨same, -, retry⟩, -⟩ | owes
    · have ⟨both, text⟩ := waits_arrived react (before grown) (log ▸ grown)
      have same : next.send.window = row.send.window := same
      have shut := openRow waits
      rw [same] at shut
      exact ((kept'.put_off (keeps grown open_).live.2.2 ⟨both.mp (log ▸ waits.1), by rw [← text, ← log]; exact waits.2.1, (was grown open_).trans (decide_eq_false shut)⟩
        (step.handoff put)).kept (keeps grown open_) (persists grown open_ (by dsimp only; rw [same])) later retry).later later
    · exact .of_ready (.inl owes) put (retried open_ grown put)
  have probes (open_ : next.state ≠ .TimeWait) (grown : RestedWith true inc'.agreed (entries inc'.log)) :
      (DataWaits inc'.agreed (entries inc'.log) → ProbesTimed next inc'.agreed (entries inc'.log)) ∧
        EarlierProbes next inc'.agreed (entries inc'.log) ∧ (¬ DataWaits inc'.agreed (entries inc'.log) → Calm next) := by
    have zero := shutNow grown open_
    by_cases shut : row.send.window = 0#u64
    case neg =>
      exact begun open_ grown (.inr shut) fun waits => .inr ((owed waits).resolve_left fun still => shut (still.1.1.symm.trans zero))
    have rested := before grown.1
    have old : RestedWith true inc'.agreed (entries inc.log) := ⟨rested, (was grown.1 open_).trans (decide_eq_true shut)⟩
    have both := (waits_arrived react rested (log ▸ grown.1)).1
    rw [← log] at both
    have acked := (past grown.1).1
    have kept_ := keeps grown.1 open_
    have persists := persists grown.1 open_ (iff_of_true zero shut)
    have same : next.retrans.una_since = row.retrans.una_since := (origin grown.1).1 (iff_of_true zero shut)
    have put_off : PutOffKept row next := fun counts => (counted open_ grown counts).2.2 counts
    have count : probesSince inc'.agreed (entries inc'.log) = probesSince inc'.agreed (entries inc.log) := by
      rw [log, (probes_arrived react).2, ← log]
      split
      · rfl
      · next none_ => exact (probesSince_eq_nil (Bool.eq_false_iff.mpr fun waits =>
          none_ (grown.1.windowWaits.mpr ⟨both.mpr (rested.windowWaits.mp waits).1, grown.2⟩))).symm
    refine ⟨fun waits => (kept'.closed (open_ ∘ over) ⟨both.mp waits, old.2⟩).frame count
        (probeClock_kept step stay kept_ persists acked zero later wf.una_since same
          (fun stops => (owed waits).imp (·.2 _ stops) .inl) put_off) (by rw [log]; exact (·.append _)), fun _ => ?_, fun none_ => ?_⟩
    · rw [count, same, log, (probes_arrived react).1]
      exact kept'.asked (open_ ∘ over) old
    · have calm := kept'.calm (open_ ∘ over) old (none_ ∘ both.mpr)
      exact ⟨(persists.starts acked zero).elim (Eq.trans · calm.persist) fun starts => absurd
        (TcpLayerNothingLeft.dataWaits_of_waits matched' four' wf' grown.1 went
          ((TcpLayerTopTimersWaits.waitsWith_iff (TcpEffect.unsent_val next)).mp (kept_.rests (past grown.1).2.symm starts.1))) none_,
        persists.owed.trans calm.owed, persists.probe.trans calm.ms, fun counts => calm.uncounted (put_off counts).1⟩
  rw [log] at window waiting before keeps persists was origin textNow retried openRow timed probes ⊢
  refine kept'.append (fun open_ shut old now => ⟨open_ ∘ over, ?_⟩) (fun open_ grown => ?_)
    (fun open_ waits => (probes open_ ⟨⟨waits.1.1, waits.1.2.1⟩, waits.2⟩).1 waits.1)
    (fun open_ grown => (probes open_ grown).2.1 grown) (fun open_ grown => (probes open_ grown).2.2)
    (fun old waits since from_ => ?_) (fun _ _ e at_ _ => since.trans (fresh e (List.mem_of_getElem? at_)))
    (fun _ _ _ at_ stood => (textNow stood.now).later (fresh _ (List.mem_of_getElem? at_))) retried (fun _ waits _ => textNow waits) timed
    persistsOpening
  · have same := (window now.1 open_).symm.trans (now.2.trans (old.2.symm.trans (was now.1 open_)))
    exact (congrArg UScalar.val ((origin now.1).1 (decide_eq_decide.mp same))).le
  · refine step.since.elim (fun same => ?_) fun now => by rw [show next.retrans.una_since = _ from now]; exact counted_
    rw [show next.retrans.una_since = _ from same, show next.send_cold.ts_bytes_at = _ from step.stamps]
    exact kept'.counted (open_ ∘ over) (before grown)
  · have grown : Rested inc'.agreed _ := ⟨waits.1.1, waits.1.2.1⟩
    have open_ := (waiting waits.1).1
    have wasOpen := of_decide_eq_false ((was grown open_).symm.trans old.2.2)
    exact from_.kept (keeps grown open_) (persists grown open_ (iff_of_false (openRow waits) wasOpen)) later
      ((origin grown).2 wasOpen (openRow waits))

end TcpLayerTopInv
