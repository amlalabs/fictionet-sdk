import TcpLayer.Effect.Arrive.TimerStep
import TcpLayer.Inv.TopInv.RowDefs.WindowWaitsQuiet
import TcpLayer.Lemmas.Data.General.Go.Ack.Obs
import TcpLayer.Lemmas.Handshake.SynRecv.EndNext.Resumed
import TcpLayer.Lemmas.Late.Window.Agreed
import TcpLayer.Lemmas.NothingLeft.RowAcked
import TcpLayer.Lemmas.Row.Reads.ZeroWindow

/-! # What waits for the window after an arrival

An arriving segment sends nothing (`TcpEffect.TimerStep`), and then the row starts to wait (`Started`). An
acknowledgment that moves SND.UNA ends the flight, so every wait begins with it. With SND.UNA where it was, a wait goes
on with its old timers, or the row owes what waits. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpEffect (TimerStep TimerView rtoMs persistMsOf)
open TcpLayerTopDataGeneralGoAckObs (ReactEntry)

set_option autoImplicit false

namespace TcpLayerTopInv

variable {Bf Rn : Type} {row next : conn.Conn Bf Rn}

/-- With its SYN acknowledged and nothing in flight, what waits goes one persist timeout from now at the latest, unless
a first segment was put off. -/
def Started (row : conn.Conn Bf Rn) : Prop :=
  row.retrans.first_handoff = .None → row.send.max = row.send.una → row.send.iss.val < row.send.una.val →
    TcpLayerTopTimersWaits.Waits row → row.timers.persist.val ≤ row.now.val + (persistMsOf row (rtoMs row)).val

theorem Started.of_waited (row : conn.Conn Bf Rn) : Started (TcpEffect.waitedRow row) := fun first idle acked waits => by
  have waits : TcpEffect.waitsWith row (TcpEffect.unsentOf row) = true :=
    (TcpLayerTopTimersWaits.waitsWith_iff (TcpEffect.unsent_val row)).mpr waits
  have from_ : (TcpEffect.persistFrom row row.now).val ≤ row.now.val + (persistMsOf row (rtoMs row)).val :=
    (Library.u64_saturating_add_val _ _).trans_le (Nat.min_le_right _ _)
  have first : row.incarnation.retrans.first_handoff = .None := first
  change (TcpEffect.waitTimers row).persist.val ≤ row.now.val + (persistMsOf row (rtoMs row)).val
  unfold TcpEffect.waitTimers TcpEffect.waitTimersFrom
  rw [first]
  dsimp only
  split
  · exact from_
  · rename_i still
    exact (Nat.le_of_not_lt fun later => still ⟨idle, acked, waits, later⟩).trans from_

private theorem ready_kept (kept : (TcpEffect.timerView next).WaitKept (TcpEffect.timerView { row with now := next.now }))
    (cold : next.cold_mask.val &&& conn.COLD_DEFERRED.val = row.cold_mask.val &&& conn.COLD_DEFERRED.val)
    (ready : RowReadyOrDeferred row) : RowReadyOrDeferred next :=
  ready.imp kept.owes fun off => by rw [cold]; exact off

private theorem ClosedDue.kept (due : ClosedDue row)
    (kept : (TcpEffect.timerView next).WaitKept (TcpEffect.timerView { row with now := next.now }))
    (cold : next.cold_mask.val &&& conn.COLD_DEFERRED.val = row.cold_mask.val &&& conn.COLD_DEFERRED.val)
    (since : next.retrans.una_since = row.retrans.una_since) : ClosedDue next := by
  have rto : rtoMs next = rtoMs row := kept.rto
  refine due.imp (ready_kept kept cold) (.imp (fun held => ?_) fun due => ?_)
  · exact ⟨(kept.hold held.1).1, kept.persist.trans (held.2.trans (kept.hold held.1).2)⟩
  · rw [since, rto]
    exact kept.persist.trans due

private theorem TextWaitsFrom.kept {since : Nat} (from_ : TextWaitsFrom row since)
    (kept : (TcpEffect.timerView next).WaitKept (TcpEffect.timerView { row with now := next.now }))
    (cold : next.cold_mask.val &&& conn.COLD_DEFERRED.val = row.cold_mask.val &&& conn.COLD_DEFERRED.val)
    (later : row.now.val ≤ next.now.val) (retry : next.retrans.retry_since = row.retrans.retry_since) :
    TextWaitsFrom next since := by
  have first : next.retrans.first_handoff = row.retrans.first_handoff := kept.handoff
  refine from_.imp (fun due => kept.persist.trans (due.trans (max_le_max_right _ later))) (.imp (fun held => ?_) fun put_off => ?_)
  · exact ⟨(kept.hold held.1).1, kept.persist.trans (held.2.trans (kept.hold held.1).2)⟩
  · rw [first, retry]
    exact ⟨put_off.1, put_off.2.1, put_off.2.2.imp (ready_kept kept cold)
      (.imp (fun on => (kept.hold on).1) kept.persist.trans)⟩

/-- An arrival sends nothing, takes no text from the user and hears no CLOSE. -/
private theorem dataWaits_before {a : Agreed} {log es : List (Entry Msg)} {x : Rx} {m : RecvMore}
    (react : ∀ e ∈ es, ReactEntry e) (rested : Rested a log) (waits : DataWaits a (log ++ .received x m :: es)) :
    DataWaits a log ∧ queued a (log ++ .received x m :: es) = queued a log := by
  have quiet : ∀ e ∈ es, WaitQuiet e := fun e inside => by
    rcases react e inside with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, rfl⟩ <;> trivial
  have same := SameWait.of_quiet a (log ++ [.received x m]) quiet
  rw [List.append_assoc, List.singleton_append] at same
  have text : queued a (log ++ [.received x m]) = queued a log := by
    unfold queued written sendStream
    rw [SendStream.sentNew_snoc]
    simp
  have close : (log ++ [Entry.received x m]).any Entry.closeCall = log.any Entry.closeCall := by simp [Entry.closeCall]
  have fin : ourFinSeq (proj (log ++ [.received x m])) = ourFinSeq (proj log) := by
    simp [ourFinSeq, txs, proj, Entry.event?, Event.tx?]
  obtain ⟨-, -, what⟩ := waits
  rw [same.text, text, same.close, close, same.fin, fin] at what
  exact ⟨⟨rested.1, rested.2, what⟩, same.text.trans text⟩

variable {deviceMtu : U32} {M Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {P P' : Prop} {l l' : List (CallsEv Msg)} {nm nm' : Nat} {inc inc' : Inc Msg} {x : Rx} {m : RecvMore}
  {es : List (Entry Msg)}

private theorem regime (matched : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l nm row inc)
    (four : HasFourTuple row.state) (wf : ConnectedRowWfWith laws P row) (live : row.state ≠ .TimeWait)
    (acked : row.send.iss.val < row.send.una.val) :
    zeroWindowRegime inc.agreed (proj (entries inc.log)) = decide (row.send.window = 0#u64) :=
  TcpLayerTopDataArriveQuietResidual.zeroWindowRegime_of_row_snd_sync (deviceMtu := deviceMtu) (l := l) (nm := nm)
    (lwB := bufLaw laws) (lwE := runsLaw laws) matched.snd_sync four live acked (wf.una_le_next.trans wf.next_le_max)

/-- **An arrival keeps the clause.** `opening` and `first` are of the row before, `empty` of the row after. -/
theorem WindowWaits.of_arrival (kept : WindowWaits row inc.agreed (entries inc.log))
    (matched : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l nm row inc)
    (matched' : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l' nm' next inc')
    (four : HasFourTuple row.state) (four' : HasFourTuple next.state)
    (wf : ConnectedRowWfWith laws P row) (wf' : ConnectedRowWfWith laws P' next)
    (step : TimerStep next { row with now := next.now }) (started : Started next)
    (cold : next.cold_mask.val &&& conn.COLD_DEFERRED.val = row.cold_mask.val &&& conn.COLD_DEFERRED.val)
    (opening : row.state = .SynSent ∨ row.state = .SynReceived → row.send.una = row.send.iss)
    (first : DeferredFirst row.retrans.first_handoff row.send.una row.send.max)
    (stamps : row.send_cold.ts_bytes_at.val ≤ row.now.val) (later : row.now.val ≤ next.now.val)
    (empty : next.state = .TimeWait → next.send_buffer.len = 0#usize)
    (log : entries inc'.log = entries inc.log ++ .received x m :: es) (react : ∀ e ∈ es, ReactEntry e)
    (time : next.now.val ≤ x.t) (dated : ∀ e ∈ es, e.time = x.t)
    (agreed : (peerSyn inc.proto).isSome = true →
      TcpLayerTopAgreedSameBase.Same inc.agreed inc'.agreed inc.proto) :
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
  have shutRow (waits : WaitsClosed inc'.agreed (entries inc'.log)) : next.send.window = 0#u64 :=
    of_decide_eq_true ((window ⟨waits.1.1, waits.1.2.1⟩ (waiting waits.1).1).symm.trans waits.2)
  have openRow (waits : TextWaits inc'.agreed (entries inc'.log)) : next.send.window ≠ 0#u64 :=
    of_decide_eq_false ((window ⟨waits.1.1, waits.1.2.1⟩ (waiting waits.1).1).symm.trans waits.2.2)
  have soon (waits : DataWaits inc'.agreed (entries inc'.log)) (none_ : next.retrans.first_handoff = .None) :=
    started none_ (idle ⟨waits.1, waits.2.1⟩).2.1.symm (idle ⟨waits.1, waits.2.1⟩).1 (waiting waits).2
  have soonText (waits : TextWaits inc'.agreed (entries inc'.log)) (none_ : next.retrans.first_handoff = .None) :
      TextWaitsFrom next next.now.val := by
    refine .inl ((soon waits.1 none_).trans ((Nat.add_le_add_left ?_ _).trans (le_max_right _ _)))
    unfold persistMsOf
    split
    · exact le_rfl
    · rename_i short
      simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq, not_and] at short
      exact Nat.le_of_not_lt (short (openRow waits))
  have kept' : WindowWaits row inc'.agreed (entries inc.log) := by
    cases syn : (peerSyn inc.proto).isSome
    · refine .of_idle fun rested => ?_
      have := (Bool.and_eq_true_iff.mp rested.1).1
      exact Bool.false_ne_true (syn.symm.trans this)
    · exact kept.agreed (agreed syn)
  have fresh (e : Entry Msg) (inside : e ∈ .received x m :: es) : next.now.val ≤ e.time :=
    time.trans_eq ((List.mem_cons.mp inside).elim (fun same => same ▸ rfl) (dated e)).symm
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
    rw [log] at idle waiting soon soonText shutRow ⊢
    exact kept'.append (fun _ _ before _ => absurd before.1 busy) (fun _ _ => by rw [now]; exact counted_)
      (fun waits => .inr (.inr (by
        rw [now]
        have due := soon waits.1 none_
        rwa [show persistMsOf next (rtoMs next) = rtoMs next by simp [persistMsOf, shutRow waits]] at due)))
      (fun before => absurd ⟨before.1.1, before.1.2.1⟩ busy)
      (fun _ _ e at_ _ => since.trans (fresh e (List.mem_of_getElem? at_)))
      (fun _ _ _ at_ stood => (soonText stood.now none_).later (fresh _ (List.mem_of_getElem? at_)))
      (fun _ _ put => absurd (none_.symm.trans put) nofun) fun _ _ put => absurd (none_.symm.trans put) nofun
  have past (grown : Rested inc'.agreed (entries inc'.log)) : row.send.iss.val < row.send.una.val ∧ row.send.una = row.send.max :=
    ⟨by have := (idle grown).1; rwa [iss, stay] at this, stay.symm.trans ((idle grown).2.1.trans max)⟩
  have before (grown : Rested inc'.agreed (entries inc'.log)) : Rested inc'.agreed (entries inc.log) := by
    obtain ⟨past, all⟩ := past grown
    obtain ⟨-, una_, nxt, acked, -⟩ := matched.snd_sync four (all ▸ past)
    have syn : (peerSyn inc.proto).isSome = true := by
      refine TcpLayerTopHandshakeSynRecvEndNextResumed.peerSyn_isSome_of_synchronized inc.agreed _ (matched.phase_eq.trans ?_)
      have closed (state : row.state = .SynSent ∨ row.state = .SynReceived) : False :=
        absurd (congrArg UScalar.val (opening state)) past.ne'
      unfold rowPhase
      cases state : row.state <;> first | rfl | exact (closed (.inl state)).elim | exact (closed (.inr state)).elim | (rw [state] at four; exact four.elim)
    exact (Rested.agreed (agreed syn)).mp ⟨Bool.and_eq_true_iff.mpr ⟨syn, acked.trans (decide_eq_true past)⟩,
      una_.trans ((congrArg (UInt32.ofNat ·.val) all).trans nxt.symm)⟩
  have origin (grown : Rested inc'.agreed (entries inc'.log)) := step.origins stay (past grown).1 (past grown).2
  have live (open_ : next.state ≠ .TimeWait) : TcpEffect.Live next.state :=
    ⟨fun state => by rw [state] at four'; exact four', fun state => by rw [state] at four'; exact four', open_⟩
  have keeps (grown : Rested inc'.agreed (entries inc'.log)) (open_ : next.state ≠ .TimeWait) :=
    step.kept stay (past grown).1 (live open_)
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
      (TcpEffect.timerView next).Still (TcpEffect.timerView { row with now := next.now }) ∨ next.owes = true :=
    (step.owed stay (past ⟨waits.1, waits.2.1⟩).1 (live (waiting waits).1)).imp_right fun owes =>
      owes ((TcpLayerTopTimersWaits.waitsWith_iff (TcpEffect.unsent_val next)).mpr (waiting waits).2)
  have textNow (waits : TextWaits inc'.agreed (entries inc'.log)) : TextWaitsFrom next next.now.val := by
    have grown : Rested inc'.agreed (entries inc'.log) := ⟨waits.1.1, waits.1.2.1⟩
    have open_ := (waiting waits.1).1
    cases put : next.retrans.first_handoff
    · exact soonText waits put
    rcases owed waits.1 with ⟨same, -, retry⟩ | owes
    · have ⟨old, text⟩ := dataWaits_before react (before grown) (log ▸ waits.1)
      have shut := openRow waits
      rw [show next.send.window = row.send.window from same] at shut
      exact ((kept'.put_off (keeps grown open_).live.2.2 ⟨old, by rw [← text, ← log]; exact waits.2.1, (was grown open_).trans (decide_eq_false shut)⟩
        (step.handoff put)).kept (keeps grown open_) cold later retry).later later
    · exact .of_ready (.inl owes) put (retried open_ grown put)
  rw [log] at window waiting shutRow before keeps was owed origin textNow retried openRow ⊢
  refine kept'.append (fun open_ shut old now => ⟨(keeps now.1 open_).live.2.2, ?_⟩) (fun open_ grown => ?_) (fun waits => ?_)
    (fun old waits since from_ => ?_) (fun _ _ e at_ _ => since.trans (fresh e (List.mem_of_getElem? at_)))
    (fun _ _ _ at_ stood => (textNow stood.now).later (fresh _ (List.mem_of_getElem? at_))) retried fun _ waits _ => textNow waits
  · have same := (window now.1 open_).symm.trans (now.2.trans (old.2.symm.trans (was now.1 open_)))
    exact (congrArg UScalar.val ((origin now.1).1 (decide_eq_decide.mp same))).le
  · refine step.since.elim (fun same => ?_) fun now => by rw [show next.retrans.una_since = _ from now]; exact counted_
    rw [show next.retrans.una_since = _ from same, show next.send_cold.ts_bytes_at = _ from step.stamps]
    exact kept'.counted (keeps grown open_).live.2.2 (before grown)
  · have grown : Rested inc'.agreed _ := ⟨waits.1.1, waits.1.2.1⟩
    have open_ := (waiting waits.1).1
    rcases owed waits.1 with ⟨same, unaSince, -⟩ | owes
    · exact (kept'.closed ⟨(dataWaits_before react (before grown) waits.1).1, (was grown open_).trans
        (decide_eq_true (same.symm.trans (shutRow waits)))⟩).kept (keeps grown open_) cold unaSince
    · exact .inl (.inl owes)
  · have grown : Rested inc'.agreed _ := ⟨waits.1.1, waits.1.2.1⟩
    have open_ := (waiting waits.1).1
    exact from_.kept (keeps grown open_) cold later
      ((origin grown).2 (of_decide_eq_false ((was grown open_).symm.trans old.2.2)) (openRow waits))

end TcpLayerTopInv
