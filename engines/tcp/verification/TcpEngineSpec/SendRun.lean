import TcpEngineSpec.SendStep

/-!
# The send-side invariant in every reachable state

`Side S Y Q` holds of the TCB, and of the saved TIME-WAIT TCB `enqueue` may
restore, in every state of every `Run` whose arrivals are decoded segments
(`Run.Decoded`, the interface the codec gives TCP, `Segment.FromWire`): `S`
is the run's send buffer, `Q` its `ipCapacity`, and `Y = 65515 + 40`, the
largest decoded payload plus option cells (`fromWire_storage`,
`Scoreboard.fromWire_optionCells`). Deferred segments stay within `Q`
because every taken event and timer service leaves the engine within its
capacities (`Engine.Fits`).

This is check 1 for the send storage (`run_send`): the unsent text and the
retransmission queue fit the send buffer, the queue covers the octets in
flight exactly, the timestamp send history and the SACK scoreboard hold at
most one entry per octet in flight and the flight is at most the send
buffer plus two, whatever the peer, the application and the clock do.
-/

namespace TcpSpec.SendReach

set_option autoImplicit false
set_option pp.structureInstances false

open TcpSpec.ReceiveReach (savedOf restoredOf enqueue_shape)
open TcpSpec.Scoreboard (optionCells)

/-- The largest decoded arrival: payload octets plus option cells. -/
def wireSize : Nat := 65515 + 40

theorem fromWire_size {p : Segment} (wire : p.FromWire) : p.data.length + optionCells p ≤ wireSize := by
  have d := (fromWire_storage wire).1
  have o := Scoreboard.fromWire_optionCells wire
  unfold wireSize
  omega

/-- The arrivals of a run are decoded segments. -/
def _root_.TcpSpec.Run.Decoded {src : IssSource} (r : Run src) : Prop :=
  (∀ n a iss, r.input n = .event (.segment a iss) → a.segment.FromWire) ∧
    (∀ n syn wait, r.input n = .event (.request syn wait) → syn.segment.FromWire)

/-- The send-side invariant of an engine: its TCB and its saved TIME-WAIT TCB. -/
def EngineSide (S Y Q : Nat) (e : Engine) : Prop :=
  Side S Y Q e.tcb ∧ ∀ old, e.previousTimeWait = some old → Side S Y Q old ∧ old.state = .timeWait

/-- A saved TCB restored at any clock with nothing deferred (`enqueue`,
RFC 9293 section 3.6) keeps the send-side invariant. -/
theorem Side.restore {S Y Q : Nat} {old : Tcb} (h : Side S Y Q old) (now : Tick) :
    Side S Y Q { old with now, deferredSegments := [] } := by
  unfold Side at h ⊢
  exact { h with deferred := fun p m => by simp [view] at m, deferredLen := by simp [view] }

theorem savedOf_side {S Y Q : Nat} (before : Engine) (result : Tcb × List Effect)
    (ok : EngineSide S Y Q before) :
    ∀ old, savedOf before result = some old → Side S Y Q old ∧ old.state = .timeWait := by
  intro old h
  unfold savedOf at h
  split at h
  · rename_i c
    cases h
    exact ⟨ok.1, c.1⟩
  · exact ok.2 old h

theorem enqueue_side {S Y Q D : Nat} (before : Engine) (result : Tcb × List Effect)
    (ok : EngineSide S Y Q before) (side : Side S Y D result.1)
    (fits : (enqueue before result).Fits) (cap : (enqueue before result).ipCapacity ≤ Q) :
    EngineSide S Y Q (enqueue before result) := by
  have saved := savedOf_side before result ok
  obtain ⟨tcbEq, prevEq⟩ := enqueue_shape before result
  have restored : Side S Y D (restoredOf before result).1 ∨ Side S Y Q (restoredOf before result).1 := by
    unfold restoredOf
    split
    · cases hs : savedOf before result with
      | none => exact Or.inl side
      | some old =>
        obtain ⟨so, st⟩ := saved old hs
        exact Or.inr (enterTimeWait_side _ (by rw [st]; rfl) (so.restore result.1.now))
    · exact Or.inl side
  have len : (enqueue before result).tcb.deferredSegments.length ≤ Q := by
    have := fits.1
    omega
  refine ⟨?_, ?_⟩
  · rw [tcbEq] at len ⊢
    rcases restored with r | r
    · exact r.widen len
    · exact r.widen len
  · intro old h
    rw [prevEq] at h
    split at h
    · exact saved old h
    · cases h

theorem timerAdvance_side {S Y Q : Nat} {s next : Engine} {target : Tick}
    (run : TimerAdvance s target next) (ok : EngineSide S Y Q s) (cap : s.ipCapacity ≤ Q) :
    EngineSide S Y Q next := by
  cases run with
  | done _ _ _ => exact ⟨ok.1.of_view rfl, ok.2⟩
  | blocked _ _ _ _ _ => exact ⟨ok.1.of_view rfl, ok.2⟩
  | service s next _ c _ _ _ result room =>
    subst result
    refine enqueue_side s _ ok (step_side s.tcb c target .poll ok.1 trivial).1 room ?_
    rw [(enqueue_capacity s _).1]
    exact cap

theorem engineStep_side {src : IssSource} {S Y Q : Nat} {s next : Engine} {input : Input}
    {observation : Observation} (step : EngineStep src s input observation next)
    (ok : EngineSide S Y Q s) (cap : s.ipCapacity ≤ Q)
    (fitsIn : ∀ e, input = .event e → EventFits Y e) : EngineSide S Y Q next := by
  cases step with
  | event e c _ _ _ room =>
    refine enqueue_side s _ ok (step_side s.tcb c _ e ok.1 (fitsIn e rfl)).1 room ?_
    rw [(enqueue_capacity s _).1]
    exact cap
  | tick _ _ _ timers => exact timerAdvance_side timers ok cap
  | drainIp => exact ok
  | drainUser => exact ok

theorem initial_side {S Y Q : Nat} (config : Tcb) (recovery : Bool)
    (cap : config.sendCapacity = S) : Side S Y Q (TcpSpec.initial config recovery) := by
  refine Side.make cap (by simp [TcpSpec.initial, dataCells]) (fun e => by
      simp [TcpSpec.initial, holdsSequence] at e)
    (fun _ => rfl) (by simp [TcpSpec.initial, synCount]) (by simp [TcpSpec.initial, finCount])
    (fun _ => by simp [TcpSpec.initial, finCount]) (fun e => by simp [TcpSpec.initial] at e)
    (by simp [TcpSpec.initial]) (by simp [TcpSpec.initial]) (by simp [TcpSpec.initial])
    (by simp [TcpSpec.initial]) (by simp [TcpSpec.initial]) (by simp [TcpSpec.initial])
    (by simp [TcpSpec.initial]) (by simp [TcpSpec.initial]) (by simp [TcpSpec.initial])
    (by simp [TcpSpec.initial])

/-- The run's send buffer, the parameter of `Side`. -/
def _root_.TcpSpec.Run.sendBuffer {src : IssSource} (r : Run src) : Nat := (r.state 0).tcb.sendCapacity

/-- The run's IP queue capacity. -/
def _root_.TcpSpec.Run.ipCap {src : IssSource} (r : Run src) : Nat := (r.state 0).ipCapacity

theorem decoded_fits {src : IssSource} {r : Run src} (decoded : r.Decoded) (n : Nat) :
    ∀ e, r.input n = .event e → EventFits wireSize e := by
  intro e h
  cases e with
  | segment a iss => exact fromWire_size (decoded.1 n a iss h)
  | request syn wait => exact fromWire_size (decoded.2 n syn wait h)
  | _ => trivial

/-- Check 1 for send storage, every reachable state of a run with decoded
    arrivals: the send-side invariant with the run's send buffer, its IP
    queue capacity and the decoded arrival size. -/
theorem run_side {src : IssSource} (r : Run src) (decoded : r.Decoded) (n : Nat) :
    EngineSide r.sendBuffer wireSize r.ipCap (r.state n) := by
  induction n with
  | zero =>
    obtain ⟨⟨config, recovery, fresh⟩, _, _, _, previous⟩ := r.initial
    refine ⟨?_, fun old h => by rw [previous] at h; cases h⟩
    rw [fresh]
    refine initial_side config recovery ?_
    have := congrArg Tcb.sendCapacity fresh
    unfold Run.sendBuffer
    rw [this]
    rfl
  | succ n ih =>
    refine engineStep_side (r.follows n) ih ?_ (decoded_fits decoded n)
    unfold Run.ipCap
    rw [(run_capacity r n).1]

/-- In every reachable state: the unsent text and the text of the
    retransmission queue fit the send buffer `S`; at most `S + 2` octets are
    in flight; the timestamp send history and the SACK scoreboard hold at
    most `S + 2` entries; at most four reported blocks are remembered; and
    the queue has at most `S + 2` entries. -/
theorem run_send {src : IssSource} (r : Run src) (decoded : r.Decoded) (n : Nat) :
    (r.state n).tcb.unsent.length + dataCells (r.state n).tcb.outstanding ≤ r.sendBuffer ∧
      ((r.state n).tcb.sndNext - (r.state n).tcb.sndUna).toNat ≤ r.sendBuffer + 2 ∧
      (r.state n).tcb.tsHistory.length ≤ r.sendBuffer + 2 ∧
      (r.state n).tcb.sackHistory.length ≤ 4 := by
  have h := (run_side r decoded n).1
  exact ⟨h.room, h.flight, h.tsLen, h.sackHist⟩

#print axioms run_side
#print axioms run_send

end TcpSpec.SendReach
