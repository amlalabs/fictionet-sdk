import QuicStreamsProgress
import QuicStreamsConnInterface

namespace QuicStreamSpec

open scoped Classical
noncomputable section

/-- Scalar wire fields retained between transmissions. The byte and offset
bounds are supplied independently by `StreamBounded`. -/
structure WireFields (s : Stream) : Prop where
  finalSize : ∀ size, s.sendFinal = some size → size < bound
  sendError : s.sendError < bound
  receiveError : s.receiveError < bound
  resetRequested : ∀ code, s.resetRequested = some code → code < bound

def WireFieldsHeld (m : Machine) : Prop :=
  ∀ id s, m.streams id = some s → WireFields s

theorem wireFields_initial (m : Machine) (id : Nat) : WireFields (initial m id) := by
  constructor <;> simp [initial, bound]

theorem wireFields_resetSend {s : Stream} (w : WireFields s) (emittedBound : s.emitted < bound)
    {error : Nat} (code : error < bound) : WireFields (resetSend s error) := by
  refine ⟨?_, code, w.receiveError, ?_⟩
  · intro size h
    simp only [resetSend, Option.some.injEq] at h
    subst size
    split
    · cases known : s.sendFinal with
      | none => exact emittedBound
      | some value => exact w.finalSize value known
    · exact emittedBound
  · intro value impossible
    cases impossible

theorem wireFields_streamStep {s t : Stream} {a : Action} {out : List Effect}
    (step : StreamStep s a out t) (w : WireFields s) (b : StreamBounded s) : WireFields t := by
  cases step <;> try exact ⟨w.finalSize, w.sendError, w.receiveError, w.resetRequested⟩
  case finish =>
    refine ⟨?_, w.sendError, w.receiveError, w.resetRequested⟩
    intro size h
    simp only [Option.some.injEq] at h
    have := b.sendBound.2
    have := b.peerLimitBound
    omega
  case reset =>
    apply wireFields_resetSend w
    · have := b.emittedBelow; have := b.sendBound.2; have := b.peerLimitBound; omega
    · assumption
  case stop => exact ⟨w.finalSize, w.sendError, by assumption, w.resetRequested⟩
  case discard => exact ⟨w.finalSize, w.sendError, by assumption, w.resetRequested⟩

theorem wireFields_of_same {m n : Machine} (w : WireFieldsHeld m)
    (same : n.streams = m.streams) : WireFieldsHeld n := by
  intro id s member
  rw [same] at member
  exact w id s member

theorem wireFields_replace {m : Machine} {id : Nat} {s : Stream}
    (w : WireFieldsHeld m) (new : WireFields s) : WireFieldsHeld (replace m id s) := by
  intro j t member
  by_cases same : j = id
  · subst j
    simp only [replace, Function.update_self] at member
    cases member
    exact new
  · simp only [replace, Function.update_of_ne same] at member
    exact w j t member

theorem wireFields_openThrough {m : Machine} (w : WireFieldsHeld m) (id : Nat) :
    WireFieldsHeld (openThrough m id) := by
  intro j s member
  unfold openThrough at member
  cases old : m.streams j with
  | some previous =>
    simp only [old, Option.some.injEq] at member
    subst s
    exact w j previous old
  | none =>
    simp only [old] at member
    split at member
    · cases member
      exact wireFields_initial m j
    · cases member

theorem wireFields_prepare {m p : Machine} {id : Nat} {sending : Bool} {s : Stream}
    {out : List Effect} (w : WireFieldsHeld m)
    (h : prepare m id sending = .ok (p, s, out)) : WireFieldsHeld p := by
  unfold prepare at h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · simp only [Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -, -⟩ := h
    exact w
  · split at h
    · cases h
    split at h
    · cases h
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -, -⟩ := h
    exact wireFields_openThrough w id

theorem wireFields_receiveData {c : Choice} {s t : Stream} {offset : Nat}
    {bytes : List UInt8} {fin : Bool} (w : WireFields s)
    (h : receiveData c s offset bytes fin = .ok t) : WireFields t := by
  unfold receiveData at h
  split_ifs at h
  cases h
  exact ⟨w.finalSize, w.sendError, w.receiveError, w.resetRequested⟩

theorem wireFields_receiveReset {c : Choice} {s t : Stream} {error size : Nat}
    (w : WireFields s) (h : receiveReset c s error size = .ok t) : WireFields t := by
  unfold receiveReset at h
  split_ifs at h with invalid
  cases h
  refine ⟨w.finalSize, w.sendError, ?_, w.resetRequested⟩
  simp only [resetStream]
  split
  · omega
  · exact w.receiveError

theorem wireFields_commit {p m : Machine} {id : Nat} {out events : List Effect}
    {result : Except Error Stream} (w : WireFieldsHeld p)
    (good : ∀ t, result = .ok t → WireFields t)
    (h : commit p id events result = .ok (m, out)) : WireFieldsHeld m := by
  cases result with
  | error error => cases h
  | ok t =>
    simp only [commit] at h
    split at h
    · simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, -⟩ := h
      exact wireFields_replace w (good t rfl)
    · cases h

theorem wireFields_receiveFrame {c : Choice} {m n : Machine} {f : Frame}
    {out : List Effect} (w : WireFieldsHeld m) (b : Bounded m) (valid : c.Valid)
    (h : receiveFrame c m f = .ok (n, out)) : WireFieldsHeld n := by
  cases f with
  | stream id offset bytes fin =>
    by_cases retired : RetiredName m id false
    · simp only [receiveFrame, ite_eq_left retired] at h
      split_ifs at h
      cases h
      exact w
    by_cases invalid : offset + bytes.length ≥ bound
    · simp [receiveFrame, invalid] at h
    simp only [receiveFrame, ite_eq_right retired, ite_eq_right invalid] at h
    split at h
    · cases h
    · rename_i p s events prepared
      have pw := wireFields_prepare w prepared
      have member := (prepare_bounded b retired prepared).2.1
      exact wireFields_commit pw (fun t ht => wireFields_receiveData (pw id s member) ht) h
  | resetStream id error size =>
    by_cases retired : RetiredName m id false
    · simp only [receiveFrame, ite_eq_left retired] at h
      split_ifs at h <;> cases h <;> exact w
    by_cases invalid : error ≥ bound ∨ size ≥ bound
    · simp [receiveFrame, invalid] at h
    simp only [receiveFrame, ite_eq_right retired, ite_eq_right invalid] at h
    split at h
    · cases h
      exact w
    · split at h
      · cases h
      · rename_i p s events prepared
        have pw := wireFields_prepare w prepared
        have member := (prepare_bounded b retired prepared).2.1
        exact wireFields_commit pw (fun t ht => wireFields_receiveReset (pw id s member) ht) h
  | stopSending id error =>
    by_cases retired : RetiredName m id true
    · simp only [receiveFrame, ite_eq_left retired] at h
      split_ifs at h
      cases h
      exact w
    simp only [receiveFrame, ite_eq_right retired] at h
    split at h
    · cases h
    · rename_i small
      have code : c.resetCode.getD error < bound := by
        cases chosen : c.resetCode with
        | none => simpa [chosen] using Nat.lt_of_not_ge small
        | some value => exact valid value chosen
      split at h
      · cases h
      · rename_i p s events prepared
        obtain ⟨pb, member, -⟩ := prepare_bounded b retired prepared
        have pw := wireFields_prepare w prepared
        have sw := pw id s member
        have emittedBound : s.emitted < bound := by
          have sb := pb.streams id s member
          have := sb.emittedBelow; have := sb.sendBound.2; have := sb.peerLimitBound; omega
        split at h
        · simp only [Except.ok.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, -⟩ := h
          exact wireFields_replace pw (wireFields_resetSend (s := { s with peerStop := s.peerStop.or (some error) })
            ⟨sw.finalSize, sw.sendError, sw.receiveError, sw.resetRequested⟩
            emittedBound code)
        · split at h
          · simp only [Except.ok.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, -⟩ := h
            exact wireFields_replace pw
              (s := { s with peerStop := s.peerStop.or (some error), resetRequested := some (c.resetCode.getD error) })
              ⟨sw.finalSize, sw.sendError, sw.receiveError, fun value eq => by cases eq; exact code⟩
          · simp only [Except.ok.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, -⟩ := h
            exact wireFields_replace pw
              (s := { s with peerStop := s.peerStop.or (some error) })
              ⟨sw.finalSize, sw.sendError, sw.receiveError, sw.resetRequested⟩
  | maxStreamData id maximum =>
    by_cases retired : RetiredName m id true
    · simp only [receiveFrame, ite_eq_left retired] at h
      split_ifs at h
      cases h
      exact w
    simp only [receiveFrame, ite_eq_right retired] at h
    split at h
    · cases h
    · split at h
      · cases h
      · rename_i p s events prepared
        have pw := wireFields_prepare w prepared
        have member := (prepare_bounded b retired prepared).2.1
        have sw := pw id s member
        cases h
        exact wireFields_replace pw
          ⟨sw.finalSize, sw.sendError, sw.receiveError, sw.resetRequested⟩
  | streamDataBlocked id maximum =>
    by_cases retired : RetiredName m id false
    · simp only [receiveFrame, ite_eq_left retired] at h
      split_ifs at h <;> cases h <;> exact w
    simp only [receiveFrame, ite_eq_right retired] at h
    split at h
    · cases h
    · split at h
      · cases h
        exact w
      · split at h
        · cases h
        · rename_i p s events prepared
          cases h
          exact wireFields_prepare w prepared
  | maxData maximum =>
    simp only [receiveFrame] at h
    split at h
    · cases h
    · cases h
      exact w
  | maxStreams dir maximum =>
    simp only [receiveFrame] at h
    split at h
    · cases h
    · cases h
      exact w
  | dataBlocked maximum =>
    simp only [receiveFrame] at h
    split at h
    · cases h
    · cases h
      exact w
  | streamsBlocked dir maximum =>
    simp only [receiveFrame] at h
    split at h
    · cases h
    · cases h
      exact w

theorem wireFields_input {m : Machine} (w : WireFieldsHeld m) (b : Bounded m)
    (c : Choice) (valid : c.Valid) (f : Frame) : WireFieldsHeld (input c m f).1 := by
  unfold input
  split
  · exact w
  · split
    · rename_i result ok
      exact wireFields_receiveFrame w b valid
        (show receiveFrame c m f = .ok (result.1, result.2) from ok)
    · split <;> exact w

theorem wireFields_acknowledge {m : Machine} (w : WireFieldsHeld m) (f : Frame) :
    WireFieldsHeld (acknowledge m f) := by
  unfold acknowledge
  split
  · exact w
  · cases f with
    | stream id offset bytes fin =>
      simp only
      cases member : m.streams id with
      | none => exact w
      | some s =>
        simp only
        have sw := w id s member
        apply wireFields_replace w
        unfold acknowledgeStream
        split <;> exact ⟨sw.finalSize, sw.sendError, sw.receiveError, sw.resetRequested⟩
    | resetStream id error size =>
      simp only
      cases member : m.streams id with
      | none => exact w
      | some s =>
        simp only
        have sw := w id s member
        split
        · exact wireFields_replace w ⟨sw.finalSize, sw.sendError, sw.receiveError, sw.resetRequested⟩
        · exact w
    | stopSending id error =>
      simp only
      cases member : m.streams id with
      | none => exact w
      | some s =>
        simp only
        have sw := w id s member
        split
        · exact wireFields_replace w ⟨sw.finalSize, sw.sendError, sw.receiveError, sw.resetRequested⟩
        · exact w
    | maxStreamData id maximum =>
      simp only
      cases member : m.streams id with
      | none => exact w
      | some s =>
        simp only
        have sw := w id s member
        exact wireFields_replace w ⟨sw.finalSize, sw.sendError, sw.receiveError, sw.resetRequested⟩
    | maxData maximum => exact w
    | maxStreams dir maximum => exact w
    | dataBlocked maximum => exact w
    | streamDataBlocked id maximum => exact w
    | streamsBlocked dir maximum => exact w

theorem wireFields_lose {m : Machine} (w : WireFieldsHeld m) (b : Bounded m) (f : Frame) :
    WireFieldsHeld (lose m f).1 := by
  unfold lose
  split
  · exact w
  · cases f with
    | stream id offset bytes fin =>
      simp only
      cases member : m.streams id with
      | none => exact w
      | some s =>
        simp only
        have sw := w id s member
        have sb := b.streams id s member
        split
        · apply wireFields_replace w
          apply wireFields_resetSend
          · exact ⟨sw.finalSize, sw.sendError, sw.receiveError, sw.resetRequested⟩
          · have := sb.emittedBelow; have := sb.sendBound.2; have := sb.peerLimitBound
            dsimp only
            omega
          · cases chosen : s.resetRequested with
            | none => simp [bound]
            | some code => exact sw.resetRequested code chosen
        · exact wireFields_replace w
            ⟨sw.finalSize, sw.sendError, sw.receiveError, sw.resetRequested⟩
    | resetStream id error size => exact w
    | stopSending id error => exact w
    | maxStreamData id maximum => exact w
    | maxData maximum => exact w
    | maxStreams dir maximum => exact w
    | dataBlocked maximum => exact w
    | streamDataBlocked id maximum => exact w
    | streamsBlocked dir maximum => exact w

theorem wireFields_step {m n : Machine} {a : Action} {out : List Effect}
    (w : WireFieldsHeld m) (b : Bounded m) (step : MachineStep m a out n) : WireFieldsHeld n := by
  cases step with
  | receive valid => exact wireFields_input w b _ valid _
  | stream live member step priority credit reserved =>
    exact wireFields_replace w (wireFields_streamStep step (w _ _ member) (b.streams _ _ member))
  | «open» => exact wireFields_of_same (wireFields_openThrough w _) rfl
  | blocked => exact w
  | cancelOpen => exact w
  | notifyWriteBlocked live member waiting blocked first =>
    have sw := w _ _ member
    exact wireFields_replace w ⟨sw.finalSize, sw.sendError, sw.receiveError, sw.resetRequested⟩
  | accept => exact w
  | maxData => exact w
  | maxStreams => exact w
  | dataBlocked => exact w
  | streamsBlocked => exact w
  | retire live member send receive =>
    intro j u hu
    simp only [Function.update_apply] at hu
    split_ifs at hu
    exact w j u hu
  | closed => exact w
  | acknowledge => exact wireFields_acknowledge w _
  | lost => exact wireFields_lose w b _
  | tick => exact w

theorem reachable_wireFields {m : Machine} (r : Reachable m) : WireFieldsHeld m := by
  induction r with
  | start initial =>
    obtain ⟨server, lp, pp, period, window, cw, sl, lv, pv, positive, -, rfl⟩ := initial
    intro id s impossible
    cases impossible
  | step r step ih => exact wireFields_step ih (reachable_bounded r) step

#print axioms reachable_wireFields

theorem prepare_peerMaxData {m p : Machine} {id : Nat} {sending : Bool} {s : Stream}
    {out : List Effect} (h : prepare m id sending = .ok (p, s, out)) :
    p.peerMaxData = m.peerMaxData := by
  unfold prepare at h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · simp only [Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -, -⟩ := h
    rfl
  · split at h
    · cases h
    split at h
    · cases h
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -, -⟩ := h
    rfl

theorem commit_peerMaxData {m p : Machine} {id : Nat} {events out : List Effect}
    {result : Except Error Stream} (h : commit p id events result = .ok (m, out)) :
    m.peerMaxData = p.peerMaxData := by
  cases result with
  | error error => cases h
  | ok t =>
    simp only [commit] at h
    split at h
    · simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, -⟩ := h
      rfl
    · cases h

theorem receiveFrame_peerMaxData {c : Choice} {m n : Machine} {f : Frame}
    {out : List Effect} (before : m.peerMaxData < bound)
    (h : receiveFrame c m f = .ok (n, out)) : n.peerMaxData < bound := by
  cases f with
  | stream id offset bytes fin =>
    by_cases retired : RetiredName m id false
    · simp only [receiveFrame, ite_eq_left retired] at h
      split_ifs at h
      cases h
      exact before
    by_cases invalid : offset + bytes.length ≥ bound
    · simp [receiveFrame, invalid] at h
    simp only [receiveFrame, ite_eq_right retired, ite_eq_right invalid] at h
    split at h
    · cases h
    · rename_i p s events prepared
      rw [commit_peerMaxData h, prepare_peerMaxData prepared]
      exact before
  | resetStream id error size =>
    by_cases retired : RetiredName m id false
    · simp only [receiveFrame, ite_eq_left retired] at h
      split_ifs at h <;> cases h <;> exact before
    by_cases invalid : error ≥ bound ∨ size ≥ bound
    · simp [receiveFrame, invalid] at h
    simp only [receiveFrame, ite_eq_right retired, ite_eq_right invalid] at h
    split at h
    · cases h; exact before
    · split at h
      · cases h
      · rename_i p s events prepared
        rw [commit_peerMaxData h, prepare_peerMaxData prepared]
        exact before
  | stopSending id error =>
    by_cases retired : RetiredName m id true
    · simp only [receiveFrame, ite_eq_left retired] at h
      split_ifs at h
      cases h
      exact before
    simp only [receiveFrame, ite_eq_right retired] at h
    split at h
    · cases h
    · split at h
      · cases h
      · rename_i p s events prepared
        have same := prepare_peerMaxData prepared
        split at h
        · simp only [Except.ok.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, -⟩ := h
          simpa only [replace, same] using before
        · split at h <;> simp only [Except.ok.injEq, Prod.mk.injEq] at h <;>
            obtain ⟨rfl, -⟩ := h <;> simpa only [replace, same] using before
  | maxStreamData id maximum =>
    by_cases retired : RetiredName m id true
    · simp only [receiveFrame, ite_eq_left retired] at h
      split_ifs at h
      cases h
      exact before
    simp only [receiveFrame, ite_eq_right retired] at h
    split at h
    · cases h
    · split at h
      · cases h
      · rename_i p s events prepared
        have same := prepare_peerMaxData prepared
        cases h
        simpa only [replace, same] using before
  | streamDataBlocked id maximum =>
    by_cases retired : RetiredName m id false
    · simp only [receiveFrame, ite_eq_left retired] at h
      split_ifs at h <;> cases h <;> exact before
    simp only [receiveFrame, ite_eq_right retired] at h
    split at h
    · cases h
    · split at h
      · cases h; exact before
      · split at h
        · cases h
        · rename_i p s events prepared
          cases h
          rw [prepare_peerMaxData prepared]
          exact before
  | maxData maximum =>
    simp only [receiveFrame] at h
    split at h
    · cases h
    · cases h
      dsimp only
      omega
  | maxStreams dir maximum =>
    simp only [receiveFrame] at h
    split at h
    · cases h
    · cases h; exact before
  | dataBlocked maximum =>
    simp only [receiveFrame] at h
    split at h
    · cases h
    · cases h; exact before
  | streamsBlocked dir maximum =>
    simp only [receiveFrame] at h
    split at h
    · cases h
    · cases h; exact before

theorem input_peerMaxData {m : Machine} (before : m.peerMaxData < bound)
    (c : Choice) (f : Frame) : (input c m f).1.peerMaxData < bound := by
  unfold input
  split
  · exact before
  · split
    · rename_i result ok
      exact receiveFrame_peerMaxData before
        (show receiveFrame c m f = .ok (result.1, result.2) from ok)
    · split <;> exact before

theorem acknowledge_peerMaxData (m : Machine) (f : Frame) :
    (acknowledge m f).peerMaxData = m.peerMaxData := by
  unfold acknowledge
  split
  · rfl
  · cases f <;> simp only <;> split <;> try rfl
    all_goals split <;> rfl

theorem lose_peerMaxData (m : Machine) (f : Frame) :
    (lose m f).1.peerMaxData = m.peerMaxData := by
  unfold lose
  split
  · rfl
  · cases f <;> simp only
    split
    · split <;> rfl
    · rfl

theorem step_peerMaxData {m n : Machine} {a : Action} {out : List Effect}
    (before : m.peerMaxData < bound) (step : MachineStep m a out n) : n.peerMaxData < bound := by
  cases step <;> try exact before
  case receive => exact input_peerMaxData before _ _
  case acknowledge => rwa [acknowledge_peerMaxData]
  case lost => rwa [lose_peerMaxData]

theorem reachable_peerMaxData {m : Machine} (r : Reachable m) : m.peerMaxData < bound := by
  induction r with
  | start initial =>
    obtain ⟨server, lp, pp, period, window, cw, sl, lv, pv, positive, -, rfl⟩ := initial
    exact pv.maxData
  | step r step ih => exact step_peerMaxData ih step

#print axioms reachable_peerMaxData

def NoWire (out : List Effect) : Prop := ∀ f, Effect.wire f ∉ out

theorem opened_noWire (m : Machine) (id : Nat) : NoWire (opened m id) := by
  intro f member
  simp only [opened, List.mem_map] at member
  obtain ⟨_, _, impossible⟩ := member
  cases impossible

theorem prepare_noWire {m p : Machine} {id : Nat} {sending : Bool} {s : Stream}
    {out : List Effect} (h : prepare m id sending = .ok (p, s, out)) : NoWire out := by
  unfold prepare at h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · cases h
    exact fun f => by simp
  · split at h
    · cases h
    split at h
    · cases h
    cases h
    exact opened_noWire m id

theorem commit_noWire {m p : Machine} {id : Nat} {events out : List Effect}
    {result : Except Error Stream} (clean : NoWire events)
    (h : commit p id events result = .ok (m, out)) : NoWire out := by
  cases result with
  | error error => cases h
  | ok t =>
    simp only [commit] at h
    split at h
    · cases h
      exact clean
    · cases h

theorem receiveFrame_wire_shape {c : Choice} {m n : Machine} {f g : Frame}
    {out : List Effect} (h : receiveFrame c m f = .ok (n, out))
    (wire : Effect.wire g ∈ out) :
    ∃ id s, n.streams id = some s ∧ g = resetFrame s := by
  cases f with
  | stream id offset bytes fin =>
    by_cases retired : RetiredName m id false
    · simp only [receiveFrame, ite_eq_left retired] at h
      split_ifs at h
      cases h
      simp at wire
    by_cases invalid : offset + bytes.length ≥ bound
    · simp [receiveFrame, invalid] at h
    simp only [receiveFrame, ite_eq_right retired, ite_eq_right invalid] at h
    split at h
    · cases h
    · rename_i p s events prepared
      exact False.elim (commit_noWire (prepare_noWire prepared) h g wire)
  | resetStream id error size =>
    by_cases retired : RetiredName m id false
    · simp only [receiveFrame, ite_eq_left retired] at h
      split_ifs at h <;> cases h <;> simp at wire
    by_cases invalid : error ≥ bound ∨ size ≥ bound
    · simp [receiveFrame, invalid] at h
    simp only [receiveFrame, ite_eq_right retired, ite_eq_right invalid] at h
    split at h
    · cases h; simp at wire
    · split at h
      · cases h
      · rename_i p s events prepared
        exact False.elim (commit_noWire (prepare_noWire prepared) h g wire)
  | stopSending id error =>
    by_cases retired : RetiredName m id true
    · simp only [receiveFrame, ite_eq_left retired] at h
      split_ifs at h
      cases h
      simp at wire
    simp only [receiveFrame, ite_eq_right retired] at h
    split at h
    · cases h
    · split at h
      · cases h
      · rename_i p s events prepared
        have clean := prepare_noWire prepared
        split at h
        · simp only [Except.ok.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil,
            Effect.wire.injEq, reduceCtorEq, or_false] at wire
          rcases wire with (old | impossible) | same
          · exact False.elim (clean g old)
          · split at impossible <;> simp_all
          · subst g
            exact ⟨id, _, by simp [replace], rfl⟩
        · split at h <;> simp only [Except.ok.injEq, Prod.mk.injEq] at h <;>
            obtain ⟨rfl, rfl⟩ := h <;>
            simp only [List.mem_append] at wire <;>
            rcases wire with old | impossible
          all_goals first | exact False.elim (clean g old) | simp_all
  | maxStreamData id maximum =>
    by_cases retired : RetiredName m id true
    · simp only [receiveFrame, ite_eq_left retired] at h
      split_ifs at h
      cases h
      simp at wire
    simp only [receiveFrame, ite_eq_right retired] at h
    split at h
    · cases h
    · split at h
      · cases h
      · rename_i p s events prepared
        cases h
        exact False.elim (prepare_noWire prepared g wire)
  | streamDataBlocked id maximum =>
    by_cases retired : RetiredName m id false
    · simp only [receiveFrame, ite_eq_left retired] at h
      split_ifs at h <;> cases h <;> simp at wire
    simp only [receiveFrame, ite_eq_right retired] at h
    split at h
    · cases h
    · split at h
      · cases h; simp at wire
      · split at h
        · cases h
        · rename_i p s events prepared
          cases h
          exact False.elim (prepare_noWire prepared g wire)
  | maxData maximum =>
    simp only [receiveFrame] at h
    split at h <;> cases h; simp at wire
  | maxStreams dir maximum =>
    simp only [receiveFrame] at h
    split at h <;> cases h; simp at wire
  | dataBlocked maximum =>
    simp only [receiveFrame] at h
    split at h <;> cases h; simp at wire
  | streamsBlocked dir maximum =>
    simp only [receiveFrame] at h
    split at h <;> cases h; simp at wire

theorem input_wire_shape (c : Choice) (m : Machine) (f g : Frame)
    (wire : Effect.wire g ∈ (input c m f).2) :
    ∃ id s, (input c m f).1.streams id = some s ∧ g = resetFrame s := by
  unfold input at *
  split at wire
  · simp at wire
  · rename_i live
    simp only [ite_eq_right live]
    split at wire
    · rename_i result ok
      simpa only [ok] using receiveFrame_wire_shape
        (show receiveFrame c m f = .ok (result.1, result.2) from ok) wire
    · split at wire <;> simp [closeWith] at wire

theorem lose_wire_shape (m : Machine) (f g : Frame)
    (wire : Effect.wire g ∈ (lose m f).2) :
    ∃ id s, (lose m f).1.streams id = some s ∧ g = resetFrame s := by
  unfold lose at *
  split at wire
  · simp at wire
  · rename_i live
    simp only [ite_eq_right live]
    cases f <;> simp only at wire
    all_goals try simp at wire
    rename_i id offset bytes fin
    cases member : m.streams id with
    | none => simp [member] at wire
    | some s =>
      simp only [member] at wire ⊢
      split at wire
      · rename_i resetting
        simp only [ite_eq_left resetting]
        simp only [List.mem_cons, List.not_mem_nil, Effect.wire.injEq,
          reduceCtorEq, or_false] at wire
        subst g
        refine ⟨id, _, ?_, rfl⟩
        simp_all [replace]
      · simp at wire

theorem stream_emitted_bound {s : Stream} (b : StreamBounded s) : s.emitted < bound := by
  have := b.emittedBelow; have := b.sendBound.2; have := b.peerLimitBound
  omega

theorem resetFrame_wellFormed {s : Stream} (w : WireFields s) (emittedBound : s.emitted < bound)
    (name : s.id < bound) : QuicConnSpec.WellFormedFrame (QuicStreamConn.toConnection (resetFrame s)) := by
  refine ⟨name, w.sendError, ?_⟩
  cases known : s.sendFinal with
  | none =>
    exact emittedBound
  | some size => exact w.finalSize size known

theorem streamStep_wire_wellFormed {s t : Stream} {a : Action} {out : List Effect}
    (step : StreamStep s a out t) (w : WireFields s) (b : StreamBounded s)
    (name : s.id < bound) (f : Frame) (wire : Effect.wire f ∈ out) :
    QuicConnSpec.WellFormedFrame (QuicStreamConn.toConnection f) := by
  cases step <;> simp only [List.mem_cons, List.not_mem_nil,
    or_false, Effect.wire.injEq, reduceCtorEq] at wire
  all_goals subst f
  case transmit =>
    constructor
    · exact name
    · exact (by assumption : _ ∧ _).2
  case blocked => exact ⟨name, b.peerLimitBound⟩
  case reset =>
    apply resetFrame_wellFormed
    · apply wireFields_resetSend w
      · have := b.emittedBelow; have := b.sendBound.2; have := b.peerLimitBound; omega
      · assumption
    · change s.emitted < bound
      exact stream_emitted_bound (s := s) b
    · exact name
  case retransmitReset => exact resetFrame_wellFormed w (stream_emitted_bound b) name
  case stop => exact ⟨name, by assumption⟩
  case retransmitStop => exact ⟨name, w.receiveError⟩
  case advertiseStreamData => exact ⟨name, by assumption⟩

/-- Every actual wire output from every reachable streams state fits the
connection's decoded frame domain. This includes resets produced by received
STOP_SENDING or delayed recovery, not only explicit transmit actions. -/
theorem reachable_wire_wellFormed {m n : Machine} {a : Action} {out : List Effect}
    (r : Reachable m) (step : MachineStep m a out n) (f : Frame)
    (wire : Effect.wire f ∈ out) :
    QuicConnSpec.WellFormedFrame (QuicStreamConn.toConnection f) := by
  have b := reachable_bounded r
  have w := reachable_wireFields r
  cases step with
  | receive valid =>
    rename_i inputFrame choice
    obtain ⟨id, s, member, rfl⟩ := input_wire_shape _ _ _ _ wire
    have rn := Reachable.step r (.receive (f := inputFrame) valid)
    have bn := reachable_bounded rn
    exact resetFrame_wellFormed (reachable_wireFields rn id s member)
      (stream_emitted_bound (bn.streams id s member))
      (by have := (bn.names.keyed id s member).2.1; simpa [(bn.names.keyed id s member).1])
  | stream live member st priority credit reserved =>
    exact streamStep_wire_wellFormed st (w _ _ member) (b.streams _ _ member)
      ((b.names.keyed _ _ member).2.1) f wire
  | «open» => simp at wire
  | blocked live kind limit =>
    rename_i k dir
    simp only [List.mem_cons, List.not_mem_nil, Effect.wire.injEq, reduceCtorEq, or_false] at wire
    subst f
    have hk : k < 4 := by rw [kind]; split <;> split <;> omega
    have small := (b.names.limits k hk).2
    change m.nameLimit k < 2 ^ 62
    norm_num [streamBound] at small ⊢
    omega
  | cancelOpen => simp at wire
  | notifyWriteBlocked => simp at wire
  | accept => simp at wire
  | maxData live range =>
    simp only [List.mem_singleton, Effect.wire.injEq] at wire
    subst f
    exact range
  | maxStreams live kind range accepted room =>
    simp only [List.mem_singleton, Effect.wire.injEq] at wire
    subst f
    change _ < 2 ^ 62
    norm_num [streamBound] at range ⊢
    omega
  | dataBlocked live atLimit waiting =>
    simp only [List.mem_singleton, Effect.wire.injEq] at wire
    subst f
    exact reachable_peerMaxData r
  | streamsBlocked live kind atLimit waiting =>
    rename_i k dir
    simp only [List.mem_singleton, Effect.wire.injEq] at wire
    subst f
    have hk : k < 4 := by rw [kind]; split <;> split <;> omega
    have small := (b.names.limits k hk).2
    change m.nameLimit k < 2 ^ 62
    norm_num [streamBound] at small ⊢
    omega
  | retire => simp at wire
  | closed => split at wire <;> simp at wire
  | acknowledge => simp at wire
  | lost =>
    rename_i sentAt lostFrame
    obtain ⟨id, s, member, rfl⟩ := lose_wire_shape _ _ _ wire
    have rn := Reachable.step r (.lost (sentAt := sentAt) (f := lostFrame))
    have bn := reachable_bounded rn
    exact resetFrame_wellFormed (reachable_wireFields rn id s member)
      (stream_emitted_bound (bn.streams id s member))
      (by have := (bn.names.keyed id s member).2.1; simpa [(bn.names.keyed id s member).1])
  | tick => simp at wire

#print axioms reachable_wire_wellFormed

/-- A real streams output is accepted by the live connection and satisfies
the connection's send conditions after the handoff. -/
theorem reachable_connection_handoff {m n : Machine} {a : Action} {out : List Effect}
    (r : Reachable m) (step : MachineStep m a out n) (f : Frame)
    (wire : Effect.wire f ∈ out) (connection : QuicConnSpec.Machine)
    (address : QuicConnSpec.Address) (live : QuicConnSpec.Live connection.phase)
    (ready : connection.phase ≠ .handshaking ∨ connection.role = .server) :
    let next := { connection with streamQueue := connection.streamQueue ++ [QuicStreamConn.toConnection f] }
    QuicConnSpec.Step connection (.streamReady [QuicStreamConn.toConnection f]) [] next ∧
      QuicConnSpec.WellFormedFrame (QuicStreamConn.toConnection f) ∧
      QuicConnSpec.SendFrame next .application address (QuicStreamConn.toConnection f) := by
  dsimp only
  have fields := reachable_wire_wellFormed r step f wire
  refine ⟨QuicStreamConn.wire_ready_accepted connection live [f], fields, ?_⟩
  exact (QuicStreamConn.wire_sendable
    { connection with streamQueue := connection.streamQueue ++ [QuicStreamConn.toConnection f] }
    f address live ready (by simp) fields).2

#print axioms reachable_connection_handoff

end
end QuicStreamSpec
