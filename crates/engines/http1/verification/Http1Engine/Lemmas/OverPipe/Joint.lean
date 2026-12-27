module
public import Http1Engine.Lemmas.OverPipe.Runs
public import StreamsProofs.Top.Pipe
@[expose] public section

/-! # A joint run of two engines over the pipe

Two HTTP/1 engines, one at each end of the in-memory pipe
(`crates/interfaces/streams/src/pipe.rs`), each moved over the stream by its own
`Over` (`crates/interfaces/streams/src/over.rs`), with their applications'
commands and pulls in between, in any order (`JStep`).

`joint_inv`: in every state of such a run, the pipe is reached
(`Streams.Reached`) with some log of its two ends' calls, and each engine
has a run of its own steps from its start (`RS`) through every state the
joint run gave it, in which
* the octets of the `Data` events it took are what its end RECEIVEd;
* what its end SENT is a prefix of the octets of the `Write`s it gave:
  while no SEND was refused, through the adapter's `SendInv`; after one,
  because the pipe refuses a SEND only after its end's CLOSE or an ABORT
  (`Streams.Pipe.refused_stopped`), after which the end sends nothing more
  (`Streams.Pipe.stopped_sent`).

`over_pipe`: each engine's theorem over the stream promise
(`Machines.Streams.MeetsOver`: what it took is what its end RECEIVEd, a
prefix of what the other end SENT) and the pipe's (`pipe_keeps`) are joined
by `Machines.Streams.over_both`: the octets each engine took from below are a
prefix of the octets the other engine gave down in its `Write`s. -/

open Aeneas Aeneas.Std Result fictionet_engine_http1 fictionet_interface_streams
open Machines.Streams

namespace Http1EngineOverPipe

open Http1EngineLengthBody

variable {B H K C M : Type} {HEAD LINES PENDING USER WIRE N : Usize}

/-! ## Facts about logs -/

/-- An end is stopped: it gave CLOSE, or some end gave ABORT. -/
def Stopped (e : pipe.End) (log : List (Side × Op)) : Prop :=
  Closed (atEnd (Streams.Pipe.side e) log) ∨ ∃ y, (y, Op.abort) ∈ log

theorem Stopped.mono {e : pipe.End} {L L' : List (Side × Op)} (h : Stopped e L) (hp : L <+: L') :
    Stopped e L' := by
  obtain ⟨t, rfl⟩ := hp
  rcases h with h | ⟨y, hy⟩
  · left
    simp only [Closed, atEnd_append, List.mem_append]
    exact Or.inl h
  · exact Or.inr ⟨y, List.mem_append_left _ hy⟩

/-- A log all of whose calls are at end `e` is those calls, tagged. -/
theorem tagged_atEnd {Δ : List (Side × Op)} {e : Side} (h : ∀ x ∈ Δ, x.1 = e) :
    Streams.Over.tagged e (atEnd e Δ) = Δ := by
  induction Δ with
  | nil => rfl
  | cons x Δ ih =>
    obtain ⟨d, op⟩ := x
    have hd : d = e := h (d, op) (by simp)
    subst hd
    have ih := ih fun y hy => h y (by simp [hy])
    simp only [atEnd, List.filterMap_cons, ↓reduceIte] at ih ⊢
    simp [Streams.Over.tagged] at ih ⊢
    exact ih

theorem atEnd_other {Δ : List (Side × Op)} {e e' : Side} (h : ∀ x ∈ Δ, x.1 = e) (hne : e' ≠ e) :
    atEnd e' Δ = [] := by
  simp only [atEnd, List.filterMap_eq_nil_iff]
  intro x hx
  simp [h x hx, Ne.symm hne]

theorem side_ne {e e' : pipe.End} (h : e' ≠ e) : Streams.Pipe.side e' ≠ Streams.Pipe.side e :=
  fun h' => h (Streams.Pipe.side_inj h')

/-! ## Runs that pass every joint state -/

theorem stOf_append {S X : Type} (s : S) :
    ∀ (l l' : List (Nat × X × S)) (n : Nat), n ≤ l.length → stOf s (l ++ l') n = stOf s l n
  | l, l', 0, _ => by cases l <;> cases l' <;> rfl
  | [], _, _ + 1, h => by simp at h
  | x :: l, l', n + 1, h => by
    simp only [List.cons_append, stOf]
    exact stOf_append x.2.2 l l' n (by simpa using h)

theorem run_stOf_length {S X : Type} {R : S → Nat → X → S → Prop} {s s' : S}
    {l : List (Nat × X × S)} (h : Run R s l s') : stOf s l l.length = s' := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simpa [stOf] using ih

/-- A run of an engine's own steps from its start that passes, at `at k`,
the state the joint run gave it at step `k`, for every `k ≤ i`. -/
structure Aligned {S X : Type} (R : S → Nat → X → S → Prop) (st : Nat → S) (i : Nat)
    (l : List (Nat × X × S)) (ix : Nat → Nat) : Prop where
  run : Run R (st 0) l (st i)
  at0 : ix 0 = 0
  atI : ix i = l.length
  mono : ∀ k < i, ix k ≤ ix (k + 1)
  pass : ∀ k ≤ i, stOf (st 0) l (ix k) = st k

theorem Aligned.le {S X : Type} {R : S → Nat → X → S → Prop} {st : Nat → S} {i : Nat}
    {l : List (Nat × X × S)} {ix : Nat → Nat} (h : Aligned R st i l ix) :
    ∀ k ≤ i, ix k ≤ l.length := by
  intro k hk
  induction hk using Nat.decreasingInduction with
  | self => exact h.atI.le
  | of_succ k hk ih => exact (h.mono k hk).trans ih

theorem Aligned.start {S X : Type} (R : S → Nat → X → S → Prop) (st : Nat → S) :
    Aligned R st 0 ([] : List (Nat × X × S)) (fun _ => 0) where
  run := .nil _
  at0 := rfl
  atI := rfl
  mono := fun k hk => absurd hk (Nat.not_lt_zero _)
  pass := fun k hk => by
    have : k = 0 := by omega
    subst this
    rfl

theorem Aligned.extend {S X : Type} {R : S → Nat → X → S → Prop} {st : Nat → S} {i : Nat}
    {l : List (Nat × X × S)} {ix : Nat → Nat} (h : Aligned R st i l ix) {seg : List (Nat × X × S)}
    (hs : Run R (st i) seg (st (i + 1))) :
    Aligned R st (i + 1) (l ++ seg) (fun k => if k ≤ i then ix k else (l ++ seg).length) where
  run := h.run.append hs
  at0 := by simp [h.at0]
  atI := by simp
  mono := by
    intro k hk
    by_cases hki : k + 1 ≤ i
    · simp only [show k ≤ i by omega, hki, ↓reduceIte]
      exact h.mono k (by omega)
    · have : k = i := by omega
      subst this
      simp only [le_refl, ↓reduceIte, show ¬ k + 1 ≤ k by omega, List.length_append]
      rw [h.atI]
      omega
  pass := by
    intro k hk
    by_cases hki : k ≤ i
    · simp only [hki, ↓reduceIte]
      rw [stOf_append _ _ _ _ (h.le k hki)]
      exact h.pass k hki
    · have : k = i + 1 := by omega
      subst this
      simp only [hki, ↓reduceIte]
      exact run_stOf_length (h.run.append hs)

theorem upOf_quiet {aR : core.convert.AsRef B (Slice U8)}
    {l : List (Step B H K C HEAD LINES PENDING USER WIRE)} (h : ∀ y ∈ l, y.1 ≠ 1 ∧ y.1 ≠ 5) :
    upOf aR l = [] := by
  simp only [upOf, List.flatMap_eq_nil_iff]
  intro y hy
  simp [(h y hy).1]

theorem wsOf_quiet {aR : core.convert.AsRef B (Slice U8)}
    {l : List (Step B H K C HEAD LINES PENDING USER WIRE)} (h : ∀ y ∈ l, y.1 ≠ 1 ∧ y.1 ≠ 5) :
    wsOf aR l = [] := by
  simp only [wsOf, List.filterMap_eq_nil_iff]
  intro y hy
  simp [(h y hy).2]

/-! ## The joint run -/

section Joint

variable (aR : core.convert.AsRef B (Slice U8)) (aM : core.convert.AsMut B (Slice U8))
  (cB : core.clone.Clone B) (hH : fields.Head H)
  (kK : fictionet_proto_http1.http1.send.Knowledge K) (cC : Clock C)
  (mk : over.Make M B)
  (pp : Nat → pipe.Pipe N) (ov : Nat → pipe.End → over.Over pipe.End B)
  (eng : Nat → pipe.End → Http1 B H K C HEAD LINES PENDING USER WIRE) (mw : Nat → M)
  (who : Nat → pipe.End) (act : Nat → Nat) (now : Nat → fictionet_core.Time)
  (fed : Nat → Option (fictionet_interface_byte_stream.Event B))
  (command : Nat → Command B H) (did : Nat → Bool) (up : Nat → Option (Event B))

/-- One directed call at the selected end. Provider reads feed their
optional event once, and provider writes read the engine's command closure. -/
def JStep (i : Nat) : Prop :=
  (∀ e, e ≠ who i → ov (i + 1) e = ov i e ∧ eng (i + 1) e = eng i e) ∧
  match act i with
  | 0 => over.Over.up aR cB (Streams.Pipe.inPlace N) (Streams.Pipe.calls N)
      pipe.Status.Insts.Fictionet_interface_streamsOverEnding mk
      (ov i (who i)) (pp i) (mw i) (now i) =
        ok (fed i, ov (i + 1) (who i), pp (i + 1), mw (i + 1)) ∧
      Feed aR aM cB hH kK cC (eng i (who i)) (eng (i + 1) (who i)) (now i) (fed i)
  | 1 => over.Over.down aR cB (Streams.Pipe.inPlace N) (Streams.Pipe.calls N)
        (streamCommands aR aM cB hH kK cC) (ov i (who i)) (pp i) (now i) (eng i (who i)) =
          ok (ov (i + 1) (who i), pp (i + 1), eng (i + 1) (who i)) ∧ mw (i + 1) = mw i
  | 2 => (Http1.take_command aR aM cB hH kK cC (eng i (who i)) (now i) (command i) =
        ok (eng (i + 1) (who i)) ∧
      rules.Http1.room_above aR aM cB hH kK cC (eng i (who i)) = ok true) ∧
      ov (i + 1) (who i) = ov i (who i) ∧ pp (i + 1) = pp i ∧ mw (i + 1) = mw i
  | 3 => Http1.step aR aM cB hH kK cC (eng i (who i)) (now i) =
        ok (did i, eng (i + 1) (who i)) ∧
      ov (i + 1) (who i) = ov i (who i) ∧ pp (i + 1) = pp i ∧ mw (i + 1) = mw i
  | _ => Http1.event aR aM cB hH kK cC (eng i (who i)) =
        ok (up i, eng (i + 1) (who i)) ∧
      ov (i + 1) (who i) = ov i (who i) ∧ pp (i + 1) = pp i ∧ mw (i + 1) = mw i

/-- What end `e` has done by joint step `i`, over the pipe's log `log`: a run
`l` of its engine's own steps through every state the joint run gave it,
whose `Data` octets are what the end RECEIVEd and whose `Write`s the end
SENT a prefix of. -/
structure EndInv (i : Nat) (e : pipe.End) (log : List (Side × Op))
    (l : List (Step B H K C HEAD LINES PENDING USER WIRE)) (ix : Nat → Nat) : Prop where
  aligned : Aligned (RS aR aM cB hH kK cC) (fun k => eng k e) i l ix
  dreads : DataReads aR l
  wreads : WriteReads aR l
  slot : (ov i e).slot = e
  up : upOf aR l = received (atEnd (Streams.Pipe.side e) log)
  send : ∃ d, Streams.Over.SendInv aR (ov i e) (sent (atEnd (Streams.Pipe.side e) log)) (wsOf aR l) d ∧
    (d = true → Stopped e log ∧ sent (atEnd (Streams.Pipe.side e) log) <+: (wsOf aR l).flatten)

/-- The joint run's state at step `i`: the pipe reached with a log, and each
end's run over it. -/
def JInv (i : Nat) : Prop :=
  ∃ log, Streams.Reached (Streams.Pipe.inPlace N) (Streams.Pipe.calls N) Streams.Pipe.side Streams.Pipe.Ends
      (pp 0) (pp i) log ∧
    ∀ e, ∃ l ix, EndInv aR aM cB hH kK cC ov eng i e log l ix

variable {aR aM cB hH kK cC ov eng}

/-- An end whose engine took no event and gave nothing down, and whose end
of the pipe made no call. -/
theorem EndInv.quiet {i : Nat} {e : pipe.End} {log : List (Side × Op)}
    {l : List (Step B H K C HEAD LINES PENDING USER WIRE)} {ix : Nat → Nat}
    (h : EndInv aR aM cB hH kK cC ov eng i e log l ix) (ho : ov (i + 1) e = ov i e)
    {seg : List (Step B H K C HEAD LINES PENDING USER WIRE)}
    (hs : Run (RS aR aM cB hH kK cC) (eng i e) seg (eng (i + 1) e)) (hq : ∀ y ∈ seg, y.1 ≠ 1 ∧ y.1 ≠ 5)
    {Δ : List (Side × Op)} (hΔ : atEnd (Streams.Pipe.side e) Δ = []) :
    EndInv aR aM cB hH kK cC ov eng (i + 1) e (log ++ Δ) (l ++ seg)
      (fun k => if k ≤ i then ix k else (l ++ seg).length) where
  aligned := h.aligned.extend hs
  dreads := h.dreads.append fun y hy hy1 => absurd hy1 (hq y hy).1
  wreads := h.wreads.append fun y hy hy5 => absurd hy5 (hq y hy).2
  slot := by rw [ho]; exact h.slot
  up := by rw [upOf_append, upOf_quiet hq, atEnd_append, hΔ, h.up]; simp
  send := by
    obtain ⟨d, hinv, hd⟩ := h.send
    refine ⟨d, ?_, fun hd' => ?_⟩
    · rw [ho, wsOf_append, wsOf_quiet hq, atEnd_append, hΔ]
      simpa using hinv
    · obtain ⟨hst, hpre⟩ := hd hd'
      refine ⟨hst.mono (List.prefix_append _ _), ?_⟩
      rw [wsOf_append, wsOf_quiet hq, atEnd_append, hΔ]
      simpa using hpre

/-- What an end SENT is a prefix of what its engine gave down. -/
theorem EndInv.sent_prefix {i : Nat} {e : pipe.End} {log : List (Side × Op)}
    {l : List (Step B H K C HEAD LINES PENDING USER WIRE)} {ix : Nat → Nat}
    (h : EndInv aR aM cB hH kK cC ov eng i e log l ix) :
    sent (atEnd (Streams.Pipe.side e) log) <+: downOf aR l := by
  rw [← wsOf_flatten]
  obtain ⟨d, hinv, hd⟩ := h.send
  cases d with
  | false => exact sendInv_prefix aR hinv
  | true => exact (hd rfl).2

variable {mk pp}

/-- The exact log and engine steps of one directed adapter call. -/
structure PipeStepPost
    (aR : core.convert.AsRef B (Slice U8)) (aM : core.convert.AsMut B (Slice U8))
    (cB : core.clone.Clone B) (hH : fields.Head H)
    (kK : fictionet_proto_http1.http1.send.Knowledge K) (cC : Clock C)
    (pp : Nat → pipe.Pipe N) (ov : Nat → pipe.End → over.Over pipe.End B)
    (eng : Nat → pipe.End → Http1 B H K C HEAD LINES PENDING USER WIRE)
    (i : Nat) (e : pipe.End) (log : List (Side × Op))
    (l : List (Step B H K C HEAD LINES PENDING USER WIRE)) (ix : Nat → Nat)
    (Δ : List (Side × Op)) (seg : List (Step B H K C HEAD LINES PENDING USER WIRE)) : Prop where
  reached : Streams.Reached (Streams.Pipe.inPlace N) (Streams.Pipe.calls N) Streams.Pipe.side
    Streams.Pipe.Ends (pp 0) (pp (i + 1)) (log ++ Δ)
  side : ∀ x ∈ Δ, x.1 = Streams.Pipe.side e
  inv : EndInv aR aM cB hH kK cC ov eng (i + 1) e (log ++ Δ) (l ++ seg)
    (fun k => if k ≤ i then ix k else (l ++ seg).length)

/-- A provider read extends the receive log and the engine's event run,
while preserving the send account at that end. -/
theorem EndInv.feed (hmk : Streams.Over.MakeLaw aR mk)
    {i : Nat} {e : pipe.End} {log : List (Side × Op)}
    {l : List (Step B H K C HEAD LINES PENDING USER WIRE)} {ix : Nat → Nat}
    (h : EndInv aR aM cB hH kK cC ov eng i e log l ix)
    (hr : Streams.Reached (Streams.Pipe.inPlace N) (Streams.Pipe.calls N) Streams.Pipe.side
      Streams.Pipe.Ends (pp 0) (pp i) log)
    {ev : Option (fictionet_interface_byte_stream.Event B)}
    {m m' : M} {t : fictionet_core.Time}
    (hp : over.Over.up aR cB (Streams.Pipe.inPlace N) (Streams.Pipe.calls N)
      pipe.Status.Insts.Fictionet_interface_streamsOverEnding mk (ov i e) (pp i) m t =
      ok (ev, ov (i + 1) e, pp (i + 1), m'))
    (hf : Feed aR aM cB hH kK cC (eng i e) (eng (i + 1) e) t ev) :
    ∃ Δ seg, PipeStepPost aR aM cB hH kK cC pp ov eng i e log l ix Δ seg := by
  obtain ⟨Δ, summary⟩ := up_summary aR cB hmk hr hp
  have tagged := summary.side
  have data := summary.data
  have noSend := summary.noSend
  rw [h.slot] at tagged data noSend
  obtain ⟨seg, step⟩ := feed_run aR aM cB hH kK cC hf data
  refine ⟨Δ, seg, {
    reached := summary.reached
    side := tagged
    inv := {
      aligned := h.aligned.extend step.run
      dreads := h.dreads.append step.reads
      wreads := h.wreads.append step.writeReads
      slot := summary.slot.trans h.slot
      up := by rw [upOf_append, step.observed, h.up, atEnd_append, received_append]
      send := ?_
    }
  }⟩
  obtain ⟨d, held, stopped⟩ := h.send
  refine ⟨d, ?_, fun dropped => ?_⟩
  · simpa only [wsOf_append, step.noWrites, List.append_nil, atEnd_append, sent_append, noSend] using
      Streams.Over.SendInv.congr summary.out summary.done summary.control held
  · obtain ⟨wasStopped, sentPrefix⟩ := stopped dropped
    refine ⟨wasStopped.mono (List.prefix_append _ _), ?_⟩
    simpa only [wsOf_append, step.noWrites, List.append_nil, atEnd_append, sent_append, noSend] using sentPrefix

/-- A provider write extends the send log by the actual command closure
run, while preserving what the engine took from below. -/
theorem EndInv.down (h₀ : pipe.Pipe.new N = ok (pp 0))
    {i : Nat} {e : pipe.End} {log : List (Side × Op)}
    {l : List (Step B H K C HEAD LINES PENDING USER WIRE)} {ix : Nat → Nat}
    (h : EndInv aR aM cB hH kK cC ov eng i e log l ix)
    (hr : Streams.Reached (Streams.Pipe.inPlace N) (Streams.Pipe.calls N) Streams.Pipe.side
      Streams.Pipe.Ends (pp 0) (pp i) log)
    {t : fictionet_core.Time}
    (hp : over.Over.down aR cB (Streams.Pipe.inPlace N) (Streams.Pipe.calls N)
      (streamCommands aR aM cB hH kK cC) (ov i e) (pp i) t (eng i e) =
      ok (ov (i + 1) e, pp (i + 1), eng (i + 1) e)) :
    ∃ Δ seg, PipeStepPost aR aM cB hH kK cC pp ov eng i e log l ix Δ seg := by
  obtain ⟨Δ, acts, ws', summary⟩ := down_summary aR cB hr hp
  have hΔ := summary.side
  have noReceive := summary.noReceive
  have hsend := summary.send
  rw [h.slot] at hΔ noReceive hsend
  obtain ⟨seg, step⟩ := gives_run aR aM cB hH kK cC summary.gives
  obtain ⟨hws, hwr⟩ := step.writes _ summary.writes
  refine ⟨Δ, seg, {
    reached := summary.reached
    side := hΔ
    inv := {
      aligned := h.aligned.extend step.run
      dreads := h.dreads.append step.reads
      wreads := h.wreads.append hwr
      slot := summary.slot.trans h.slot
      up := by rw [upOf_append, step.noUp, h.up, atEnd_append, received_append, noReceive, List.append_nil]
      send := ?_
    }
  }⟩
  obtain ⟨d, hinv, hd⟩ := h.send
  obtain ⟨d', hinv', hd'⟩ := hsend (wsOf aR l) d hinv
  rw [wsOf_append, hws]
  cases d with
  | false =>
    refine ⟨d', by simpa using hinv', fun hd1 => ?_⟩
    obtain ⟨href, hpre⟩ := hd' (by simpa using hd1)
    refine ⟨?_, hpre rfl⟩
    -- The SEND refused, or answered gone, came after a CLOSE or an ABORT.
    obtain ⟨pre, hpre', hst⟩ := refused_stopped_prefix h₀ href
    refine Stopped.mono hst ?_
    rw [← tagged_atEnd hΔ]
    refine (List.prefix_append_right_inj log).mpr ?_
    simp only [Streams.Over.tagged]
    exact hpre'.map _
  | true =>
    refine ⟨true, by simpa using hinv', fun _ => ?_⟩
    obtain ⟨hst, hpre⟩ := hd rfl
    have hz := Streams.Pipe.stopped_sent h₀ summary.reached hst
    refine ⟨hst.mono (List.prefix_append _ _), ?_⟩
    rw [atEnd_append, sent_append, hz, List.append_nil, List.flatten_append]
    exact hpre.trans (List.prefix_append _ _)

variable (aR aM cB hH kK cC mk pp ov eng)

/-- **The joint run, step by step.** -/
theorem joint_inv (h₀ : pipe.Pipe.new N = ok (pp 0)) (hmk : Streams.Over.MakeLaw aR mk)
    (ho : ∀ e, (ov 0 e).slot = e ∧ (ov 0 e).out = none) {T : Nat}
    (hrun : ∀ i < T, JStep aR aM cB hH kK cC mk pp ov eng mw who act now fed command did up i) :
    ∀ i ≤ T, JInv aR aM cB hH kK cC pp ov eng i := by
  intro i hi
  induction i with
  | zero =>
    refine ⟨[], .start, fun e => ⟨[], fun _ => 0, {
      aligned := Aligned.start _ _
      dreads := by simp [DataReads]
      wreads := by simp [WriteReads]
      slot := (ho e).1
      up := by simp
      send := ⟨false, by simpa using Streams.Over.SendInv.start (asRef := aR) (ov 0 e) (ho e).2,
        by simp⟩
    }⟩⟩
  | succ i ih =>
    obtain ⟨log, hr, hends⟩ := ih (by omega)
    obtain ⟨hother, hact⟩ := hrun i (by omega)
    -- The end that did not act.
    have still : ∀ (Δ : List (Side × Op)) (e : pipe.End), e ≠ who i →
        atEnd (Streams.Pipe.side e) Δ = [] →
        ∃ l ix, EndInv aR aM cB hH kK cC ov eng (i + 1) e (log ++ Δ) l ix := by
      intro Δ e he hΔ
      obtain ⟨l, ix, hinv⟩ := hends e
      obtain ⟨ho', heng⟩ := hother e he
      exact ⟨_, _, hinv.quiet ho' (by rw [heng]; exact .nil _) (by simp) hΔ⟩
    have quiet : ∀ {seg : List (Step B H K C HEAD LINES PENDING USER WIRE)},
        pp (i + 1) = pp i → ov (i + 1) (who i) = ov i (who i) →
        Run (RS aR aM cB hH kK cC) (eng i (who i)) seg (eng (i + 1) (who i)) →
        (∀ y ∈ seg, y.1 ≠ 1 ∧ y.1 ≠ 5) → JInv aR aM cB hH kK cC pp ov eng (i + 1) := by
      intro seg hpp ho' run quietSteps
      refine ⟨log ++ [], by rw [hpp, List.append_nil]; exact hr, fun e => ?_⟩
      by_cases he : e = who i
      · subst he
        obtain ⟨l, ix, hinv⟩ := hends (who i)
        exact ⟨_, _, hinv.quiet ho' run quietSteps rfl⟩
      · exact still [] e he rfl
    split at hact
    · obtain ⟨read, feed⟩ := hact
      obtain ⟨l, ix, hinv⟩ := hends (who i)
      obtain ⟨Δ, seg, post⟩ := hinv.feed hmk hr read feed
      refine ⟨log ++ Δ, post.reached, fun e => ?_⟩
      by_cases he : e = who i
      · subst he; exact ⟨_, _, post.inv⟩
      · exact still Δ e he (atEnd_other post.side (side_ne he))
    · obtain ⟨write, _⟩ := hact
      obtain ⟨l, ix, hinv⟩ := hends (who i)
      obtain ⟨Δ, seg, post⟩ := hinv.down h₀ hr write
      refine ⟨log ++ Δ, post.reached, fun e => ?_⟩
      by_cases he : e = who i
      · subst he; exact ⟨_, _, post.inv⟩
      · exact still Δ e he (atEnd_other post.side (side_ne he))
    · obtain ⟨commandRun, ho', hpp, _⟩ := hact
      obtain ⟨seg, run, noIo⟩ := above_run aR aM cB hH kK cC _ _ _ _
        (fun u timed => (Http1EngineRuns.http1_time_room_above aR aM cB hH kK cC
          (eng i (who i)) u (now i) timed).trans commandRun.2) commandRun.1
      exact quiet hpp ho' run noIo
    · obtain ⟨step, ho', hpp, _⟩ := hact
      obtain ⟨seg, run, noIo⟩ := step_run aR aM cB hH kK cC _ _ _ _ step
      exact quiet hpp ho' run noIo
    · obtain ⟨pull, ho', hpp, _⟩ := hact
      exact quiet hpp ho' (pull_run aR aM cB hH kK cC _ _ _ pull) (by simp)

/-- Witness runs of the two engines and pipe log at the end of a joint run. -/
structure PipeRuns (B H K C : Type) (HEAD LINES PENDING USER WIRE : Usize) where
  log : List (Side × Op)
  lA : List (Step B H K C HEAD LINES PENDING USER WIRE)
  lB : List (Step B H K C HEAD LINES PENDING USER WIRE)
  ixA : Nat → Nat
  ixB : Nat → Nat

/-- Postcondition of `over_pipe` on the two ends' runs. -/
structure OverPipePost (T : Nat)
    (r : PipeRuns B H K C HEAD LINES PENDING USER WIRE) : Prop where
  invA : EndInv aR aM cB hH kK cC ov eng T .A r.log r.lA r.ixA
  invB : EndInv aR aM cB hH kK cC ov eng T .B r.log r.lB r.ixB
  ab : upOf aR r.lA <+: downOf aR r.lB
  ba : upOf aR r.lB <+: downOf aR r.lA

/-- What one engine meets over a pipe log's calls at its end. -/
structure ReachedEnd (aR : core.convert.AsRef B (Slice U8))
    (l : List (Step B H K C HEAD LINES PENDING USER WIRE)) (ops : List Op) : Prop where
  up : upOf aR l = received ops
  down : sent ops <+: downOf aR l

/-- What one engine keeps against the other end of a pipe log. -/
structure OkEnd (aR : core.convert.AsRef B (Slice U8)) (e : Side)
    (l : List (Step B H K C HEAD LINES PENDING USER WIRE)) (lg : List (Side × Op)) : Prop where
  recv_prefix : upOf aR l <+: sent (atEnd e.other lg)
  sent_prefix : sent (atEnd e lg) <+: downOf aR l

/-- Witness that both engines' runs sit over a reached pipe log at step `j.1`. -/
structure JointRunOk
    (aR : core.convert.AsRef B (Slice U8)) (aM : core.convert.AsMut B (Slice U8))
    (cB : core.clone.Clone B) (hH : fields.Head H)
    (kK : fictionet_proto_http1.http1.send.Knowledge K) (cC : Clock C)
    (pp : Nat → pipe.Pipe N) (ov : Nat → pipe.End → over.Over pipe.End B)
    (eng : Nat → pipe.End → Http1 B H K C HEAD LINES PENDING USER WIRE)
    (j : Nat × List (Step B H K C HEAD LINES PENDING USER WIRE) ×
      List (Step B H K C HEAD LINES PENDING USER WIRE))
    (log : List (Side × Op)) (ixA ixB : Nat → Nat) : Prop where
  reached : Streams.Reached (Streams.Pipe.inPlace N) (Streams.Pipe.calls N)
    Streams.Pipe.side Streams.Pipe.Ends (pp 0) (pp j.1) log
  invA : EndInv aR aM cB hH kK cC ov eng j.1 .A log j.2.1 ixA
  invB : EndInv aR aM cB hH kK cC ov eng j.1 .B log j.2.2 ixB

/-- **The two engines over the pipe.** In the joint run's last state, each
end's engine has a run of its own steps through every state the joint run
gave it, and the octets each took from below are a prefix of the octets the
other gave down: the engine's theorem over the stream promise, at each end,
joined with the pipe's by `Machines.Streams.over_both`. -/
theorem over_pipe (h₀ : pipe.Pipe.new N = ok (pp 0)) (hmk : Streams.Over.MakeLaw aR mk)
    (ho : ∀ e, (ov 0 e).slot = e ∧ (ov 0 e).out = none) {T : Nat}
    (hrun : ∀ i < T, JStep aR aM cB hH kK cC mk pp ov eng mw who act now fed command did up i) :
    ∃ r : PipeRuns B H K C HEAD LINES PENDING USER WIRE,
      OverPipePost aR aM cB hH kK cC ov eng T r := by
  have meets : ∀ e : Side,
      MeetsOver (E := List (Step B H K C HEAD LINES PENDING USER WIRE)) e
        (ReachedEnd aR) (OkEnd aR e) := by
    intro e l ops hR lg hops hd₁ _
    subst hops
    exact { recv_prefix := hR.up ▸ hd₁.received_prefix, sent_prefix := hR.down }
  let RunJ : Nat × List (Step B H K C HEAD LINES PENDING USER WIRE) ×
      List (Step B H K C HEAD LINES PENDING USER WIRE) → Prop :=
    fun j => ∃ log ixA ixB, JointRunOk aR aM cB hH kK cC pp ov eng j log ixA ixB
  have joined : ∀ j, RunJ j → ∃ log, Streams.Reached (Streams.Pipe.inPlace N) (Streams.Pipe.calls N)
      Streams.Pipe.side Streams.Pipe.Ends (pp 0) (pp j.1) log ∧
      ReachedEnd aR j.2.1 (atEnd .a log) ∧ ReachedEnd aR j.2.2 (atEnd .b log) := by
    rintro j ⟨log, ixA, ixB, hj⟩
    exact ⟨log, hj.reached, { up := hj.invA.up, down := hj.invA.sent_prefix },
      { up := hj.invB.up, down := hj.invB.sent_prefix }⟩
  have both := over_both (prov := fun j => pp j.1) (eng₁ := fun j => j.2.1) (eng₂ := fun j => j.2.2)
    (RunJ := RunJ) (meets .a) (meets .b) (Streams.Pipe.pipe_keeps N (pp 0) h₀) joined
  obtain ⟨log, hr, hends⟩ := joint_inv aR aM cB hH kK cC mk pp ov eng mw who act now fed command did up h₀ hmk ho hrun T le_rfl
  obtain ⟨lA, ixA, hA⟩ := hends .A
  obtain ⟨lB, ixB, hB⟩ := hends .B
  have hb := both (T, lA, lB) ⟨log, ixA, ixB, { reached := hr, invA := hA, invB := hB }⟩
  revert hb
  simp only [forall_exists_index, and_imp]
  intro _ _ hokA hokB _ _
  exact ⟨{ log := log, lA := lA, lB := lB, ixA := ixA, ixB := ixB }, {
    invA := hA
    invB := hB
    ab := hokA.recv_prefix.trans hokB.sent_prefix
    ba := hokB.recv_prefix.trans hokA.sent_prefix
  }⟩

end Joint

end Http1EngineOverPipe
