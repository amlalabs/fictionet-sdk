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
* the octets it took, followed by the pending event, are what its end RECEIVEd;
* on refusal the engine stays at its last step index;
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
structure Aligned {S X : Type} (R : S → Nat → X → S → Prop) (st : Nat → S)
    (skipped : Nat → Prop) (i : Nat)
    (l : List (Nat × X × S)) (ix : Nat → Nat) : Prop where
  run : Run R (st 0) l (st i)
  at0 : ix 0 = 0
  atI : ix i = l.length
  mono : ∀ k < i, ix k ≤ ix (k + 1)
  pass : ∀ k ≤ i, stOf (st 0) l (ix k) = st k
  stays : ∀ k < i, skipped k → ix (k + 1) = ix k

theorem Aligned.le {S X : Type} {R : S → Nat → X → S → Prop} {st : Nat → S} {skipped : Nat → Prop} {i : Nat}
    {l : List (Nat × X × S)} {ix : Nat → Nat} (h : Aligned R st skipped i l ix) :
    ∀ k ≤ i, ix k ≤ l.length := by
  intro k hk
  induction hk using Nat.decreasingInduction with
  | self => exact h.atI.le
  | of_succ k hk ih => exact (h.mono k hk).trans ih

theorem Aligned.start {S X : Type} (R : S → Nat → X → S → Prop) (st : Nat → S)
    (skipped : Nat → Prop) :
    Aligned R st skipped 0 ([] : List (Nat × X × S)) (fun _ => 0) where
  run := .nil _
  at0 := rfl
  atI := rfl
  mono := fun k hk => absurd hk (Nat.not_lt_zero _)
  stays := fun k hk => absurd hk (Nat.not_lt_zero _)
  pass := fun k hk => by
    have : k = 0 := by omega
    subst this
    rfl

theorem Aligned.extend {S X : Type} {R : S → Nat → X → S → Prop} {st : Nat → S} {skipped : Nat → Prop} {i : Nat}
    {l : List (Nat × X × S)} {ix : Nat → Nat} (h : Aligned R st skipped i l ix) {seg : List (Nat × X × S)}
    (hs : Run R (st i) seg (st (i + 1))) (hskip : skipped i → seg = []) :
    Aligned R st skipped (i + 1) (l ++ seg) (fun k => if k ≤ i then ix k else (l ++ seg).length) where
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

  stays := by
    intro k hk pause
    by_cases before : k + 1 ≤ i
    · simp only [show k ≤ i by omega, before, ↓reduceIte]
      exact h.stays k (by omega) pause
    · have equal : k = i := by omega
      subst k
      simp [h.atI, hskip pause]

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

variable (retry : Nat → Bool)
  (pending : Nat → pipe.End → Option (fictionet_interface_byte_stream.Event B))

/-- A refused public intake at this end contributes no engine step. -/
def Refused (i : Nat) (e : pipe.End) : Prop :=
  who i = e ∧
    (((retry i = true ∨ act i = 0) ∧ ∃ ev, fed i = some ev ∧
        Http1.take_below aR aM cB hH kK cC (eng i e) (now i) ev = ok (.Err ev, eng i e)) ∨
      (retry i = false ∧ act i = 2 ∧ ∃ rejected,
        Http1.take_above aR aM cB hH kK cC (eng i e) (now i) (command i) =
          ok (.Err rejected, eng i e)))

/-- A directed call at one end, keeping a refused event ahead of later reads. -/
def JStep (i : Nat) : Prop :=
  let e := who i
  let before := eng i e
  let after := eng (i + 1) e
  (∀ other, other ≠ e → ov (i + 1) other = ov i other ∧
    eng (i + 1) other = eng i other ∧ pending (i + 1) other = pending i other) ∧
  if retry i then
    (∃ ev, pending i e = some ev ∧ fed i = some ev ∧
      Delivery aR aM cB hH kK cC before after (now i) ev (pending (i + 1) e)) ∧
      ov (i + 1) e = ov i e ∧ pp (i + 1) = pp i ∧ mw (i + 1) = mw i
  else match act i with
  | 0 => pending i e = none ∧
      over.Over.up aR cB (Streams.Pipe.inPlace N) (Streams.Pipe.calls N)
        pipe.Status.Insts.Fictionet_interface_streamsOverEnding mk
        (ov i e) (pp i) (mw i) (now i) =
          ok (fed i, ov (i + 1) e, pp (i + 1), mw (i + 1)) ∧
      Feed aR aM cB hH kK cC before after (now i) (fed i) (pending (i + 1) e)
  | 1 => over.Over.down aR cB (Streams.Pipe.inPlace N) (Streams.Pipe.calls N)
      (streamCommands aR aM cB hH kK cC) (ov i e) (pp i) (now i) before =
        ok (ov (i + 1) e, pp (i + 1), after) ∧ mw (i + 1) = mw i ∧
      pending (i + 1) e = pending i e
  | 2 => (Http1.take_above aR aM cB hH kK cC before (now i) (command i) = ok (.Ok (), after) ∨
      after = before ∧ ∃ rejected,
        Http1.take_above aR aM cB hH kK cC before (now i) (command i) = ok (.Err rejected, before)) ∧
      ov (i + 1) e = ov i e ∧ pp (i + 1) = pp i ∧ mw (i + 1) = mw i ∧
      pending (i + 1) e = pending i e
  | 3 => Http1.step aR aM cB hH kK cC before (now i) = ok (did i, after) ∧
      ov (i + 1) e = ov i e ∧ pp (i + 1) = pp i ∧ mw (i + 1) = mw i ∧
      pending (i + 1) e = pending i e
  | _ => Http1.give_above aR aM cB hH kK cC before = ok (up i, after) ∧
      ov (i + 1) e = ov i e ∧ pp (i + 1) = pp i ∧ mw (i + 1) = mw i ∧
      pending (i + 1) e = pending i e

variable (skip : Nat → pipe.End → Prop)

/-- What end `e` has done by joint step `i`, over the pipe's log `log`: a run
`l` of its engine's own steps through every state the joint run gave it,
whose taken and pending octets account for what the end RECEIVEd, and
whose `Write`s the end SENT a prefix of. -/
structure EndInv (i : Nat) (e : pipe.End) (log : List (Side × Op))
    (l : List (Step B H K C HEAD LINES PENDING USER WIRE)) (ix : Nat → Nat) : Prop where
  aligned : Aligned (RS aR aM cB hH kK cC) (fun k => eng k e) (fun k => skip k e) i l ix
  dreads : DataReads aR l
  wreads : WriteReads aR l
  slot : (ov i e).slot = e
  up : upOf aR l ++ pendingOct aR (pending i e) = received (atEnd (Streams.Pipe.side e) log)
  pendingReads : PendingReads aR (pending i e)
  send : ∃ d, Streams.Over.SendInv aR (ov i e) (sent (atEnd (Streams.Pipe.side e) log)) (wsOf aR l) d ∧
    (d = true → Stopped e log ∧ sent (atEnd (Streams.Pipe.side e) log) <+: (wsOf aR l).flatten)

/-- The joint run's state at step `i`: the pipe reached with a log, and each
end's run over it. -/
def JInv (i : Nat) : Prop :=
  ∃ log, Streams.Reached (Streams.Pipe.inPlace N) (Streams.Pipe.calls N) Streams.Pipe.side Streams.Pipe.Ends
      (pp 0) (pp i) log ∧
    ∀ e, ∃ l ix, EndInv aR aM cB hH kK cC ov eng pending skip i e log l ix

variable {aR aM cB hH kK cC ov eng pending skip}

/-- An end whose engine took no event and gave nothing down, and whose end
of the pipe made no call. -/
theorem EndInv.quiet {i : Nat} {e : pipe.End} {log : List (Side × Op)}
    {l : List (Step B H K C HEAD LINES PENDING USER WIRE)} {ix : Nat → Nat}
    (h : EndInv aR aM cB hH kK cC ov eng pending skip i e log l ix) (ho : ov (i + 1) e = ov i e)
    {seg : List (Step B H K C HEAD LINES PENDING USER WIRE)}
    (hs : Run (RS aR aM cB hH kK cC) (eng i e) seg (eng (i + 1) e)) (hq : ∀ y ∈ seg, y.1 ≠ 1 ∧ y.1 ≠ 5)
    (samePending : pending (i + 1) e = pending i e) (hskip : skip i e → seg = [])
    {Δ : List (Side × Op)} (hΔ : atEnd (Streams.Pipe.side e) Δ = []) :
    EndInv aR aM cB hH kK cC ov eng pending skip (i + 1) e (log ++ Δ) (l ++ seg)
      (fun k => if k ≤ i then ix k else (l ++ seg).length) where
  aligned := h.aligned.extend hs hskip
  dreads := h.dreads.append fun y hy hy1 => absurd hy1 (hq y hy).1
  wreads := h.wreads.append fun y hy hy5 => absurd hy5 (hq y hy).2
  slot := by rw [ho]; exact h.slot
  up := by simpa [upOf_append, upOf_quiet hq, atEnd_append, hΔ, samePending] using h.up
  pendingReads := samePending.symm ▸ h.pendingReads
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
    (h : EndInv aR aM cB hH kK cC ov eng pending skip i e log l ix) :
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
    (pending : Nat → pipe.End → Option (fictionet_interface_byte_stream.Event B))
    (skip : Nat → pipe.End → Prop)
    (i : Nat) (e : pipe.End) (log : List (Side × Op))
    (l : List (Step B H K C HEAD LINES PENDING USER WIRE)) (ix : Nat → Nat)
    (Δ : List (Side × Op)) (seg : List (Step B H K C HEAD LINES PENDING USER WIRE)) : Prop where
  reached : Streams.Reached (Streams.Pipe.inPlace N) (Streams.Pipe.calls N) Streams.Pipe.side
    Streams.Pipe.Ends (pp 0) (pp (i + 1)) (log ++ Δ)
  side : ∀ x ∈ Δ, x.1 = Streams.Pipe.side e
  inv : EndInv aR aM cB hH kK cC ov eng pending skip (i + 1) e (log ++ Δ) (l ++ seg)
    (fun k => if k ≤ i then ix k else (l ++ seg).length)

/-- A provider read extends the receive log and the engine's event run,
while preserving the send account at that end. -/
theorem EndInv.feed (hmk : Streams.Over.MakeLaw aR mk)
    {i : Nat} {e : pipe.End} {log : List (Side × Op)}
    {l : List (Step B H K C HEAD LINES PENDING USER WIRE)} {ix : Nat → Nat}
    (h : EndInv aR aM cB hH kK cC ov eng pending skip i e log l ix)
    (hr : Streams.Reached (Streams.Pipe.inPlace N) (Streams.Pipe.calls N) Streams.Pipe.side
      Streams.Pipe.Ends (pp 0) (pp i) log)
    {ev : Option (fictionet_interface_byte_stream.Event B)}
    {m m' : M} {t : fictionet_core.Time}
    (hp : over.Over.up aR cB (Streams.Pipe.inPlace N) (Streams.Pipe.calls N)
      pipe.Status.Insts.Fictionet_interface_streamsOverEnding mk (ov i e) (pp i) m t =
      ok (ev, ov (i + 1) e, pp (i + 1), m'))
    (empty : pending i e = none)
    (hf : Feed aR aM cB hH kK cC (eng i e) (eng (i + 1) e) t ev (pending (i + 1) e))
    (hskip : skip i e → ∃ x, ev = some x ∧
      Http1.take_below aR aM cB hH kK cC (eng i e) t x = ok (.Err x, eng i e)) :
    ∃ Δ seg, PipeStepPost aR aM cB hH kK cC pp ov eng pending skip i e log l ix Δ seg := by
  obtain ⟨Δ, summary⟩ := up_summary aR cB hmk hr hp
  have tagged := summary.side
  have data := summary.data
  have noSend := summary.noSend
  rw [h.slot] at tagged data noSend
  obtain ⟨octets, read⟩ := offered_octets aR data
  obtain ⟨seg, step⟩ := feed_run aR aM cB hH kK cC hf read
  have previous : upOf aR l = received (atEnd (Streams.Pipe.side e) log) := by
    simpa [empty, pendingOct] using h.up
  refine ⟨Δ, seg, {
    reached := summary.reached
    side := tagged
    inv := {
      aligned := h.aligned.extend step.run (fun paused => by
        obtain ⟨x, offered, rejected⟩ := hskip paused
        exact step.skips x offered rejected)
      dreads := h.dreads.append step.reads
      wreads := h.wreads.append step.writeReads
      slot := summary.slot.trans h.slot
      up := by rw [upOf_append, List.append_assoc, step.observed, octets, previous, atEnd_append, received_append]
      pendingReads := step.pendingReads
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

/-- Retrying a held event leaves the provider log in place. -/
theorem EndInv.retryHeld {i : Nat} {e : pipe.End} {log : List (Side × Op)}
    {l : List (Step B H K C HEAD LINES PENDING USER WIRE)} {ix : Nat → Nat}
    (h : EndInv aR aM cB hH kK cC ov eng pending skip i e log l ix)
    (ho : ov (i + 1) e = ov i e) {t : fictionet_core.Time}
    (hf : Feed aR aM cB hH kK cC (eng i e) (eng (i + 1) e) t (pending i e) (pending (i + 1) e))
    (hskip : skip i e → ∃ x, pending i e = some x ∧
      Http1.take_below aR aM cB hH kK cC (eng i e) t x = ok (.Err x, eng i e)) :
    ∃ seg, EndInv aR aM cB hH kK cC ov eng pending skip (i + 1) e log (l ++ seg)
      (fun k => if k ≤ i then ix k else (l ++ seg).length) := by
  obtain ⟨seg, step⟩ := feed_run aR aM cB hH kK cC hf h.pendingReads
  refine ⟨seg, {
    aligned := h.aligned.extend step.run (fun paused => by
      obtain ⟨x, offered, rejected⟩ := hskip paused
      exact step.skips x offered rejected)
    dreads := h.dreads.append step.reads
    wreads := h.wreads.append step.writeReads
    slot := ho.symm ▸ h.slot
    up := by rw [upOf_append, List.append_assoc, step.observed, h.up]
    pendingReads := step.pendingReads
    send := by simpa only [ho, wsOf_append, step.noWrites, List.append_nil] using h.send
  }⟩

/-- A provider write extends the send log by the actual command closure
run, while preserving what the engine took from below. -/
theorem EndInv.down (h₀ : pipe.Pipe.new N = ok (pp 0))
    {i : Nat} {e : pipe.End} {log : List (Side × Op)}
    {l : List (Step B H K C HEAD LINES PENDING USER WIRE)} {ix : Nat → Nat}
    (h : EndInv aR aM cB hH kK cC ov eng pending skip i e log l ix)
    (hr : Streams.Reached (Streams.Pipe.inPlace N) (Streams.Pipe.calls N) Streams.Pipe.side
      Streams.Pipe.Ends (pp 0) (pp i) log)
    {t : fictionet_core.Time}
    (hp : over.Over.down aR cB (Streams.Pipe.inPlace N) (Streams.Pipe.calls N)
      (streamCommands aR aM cB hH kK cC) (ov i e) (pp i) t (eng i e) =
      ok (ov (i + 1) e, pp (i + 1), eng (i + 1) e))
    (samePending : pending (i + 1) e = pending i e) (noSkip : ¬ skip i e) :
    ∃ Δ seg, PipeStepPost aR aM cB hH kK cC pp ov eng pending skip i e log l ix Δ seg := by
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
      aligned := h.aligned.extend step.run (fun paused => False.elim (noSkip paused))
      dreads := h.dreads.append step.reads
      wreads := h.wreads.append hwr
      slot := summary.slot.trans h.slot
      up := by simpa [upOf_append, step.noUp, samePending, atEnd_append, received_append, noReceive] using h.up
      pendingReads := samePending.symm ▸ h.pendingReads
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

variable (aR aM cB hH kK cC mk pp ov eng pending)

local notation "refusals" => Refused aR aM cB hH kK cC eng who act now fed command retry

/-- The joint run, step by step. -/
theorem joint_inv (h₀ : pipe.Pipe.new N = ok (pp 0)) (hmk : Streams.Over.MakeLaw aR mk)
    (ho : ∀ e, (ov 0 e).slot = e ∧ (ov 0 e).out = none) (hstart : ∀ e, pending 0 e = none) {T : Nat}
    (hrun : ∀ i < T, JStep aR aM cB hH kK cC mk pp ov eng mw who act now fed command did up retry pending i) :
    ∀ i ≤ T, JInv aR aM cB hH kK cC pp ov eng pending refusals i := by
  intro i hi
  induction i with
  | zero =>
    refine ⟨[], .start, fun e => ⟨[], fun _ => 0, {
      aligned := Aligned.start _ _ _
      dreads := by simp [DataReads]
      wreads := by simp [WriteReads]
      slot := (ho e).1
      up := by simp [hstart, pendingOct]
      pendingReads := by simp [hstart, PendingReads]
      send := ⟨false, by simpa using Streams.Over.SendInv.start (asRef := aR) (ov 0 e) (ho e).2,
        by simp⟩
    }⟩⟩
  | succ i ih =>
    obtain ⟨log, hr, hends⟩ := ih (by omega)
    obtain ⟨hother, hact⟩ := hrun i (by omega)
    have joined (Δ : List (Side × Op))
        (hreach : Streams.Reached (Streams.Pipe.inPlace N) (Streams.Pipe.calls N)
          Streams.Pipe.side Streams.Pipe.Ends (pp 0) (pp (i + 1)) (log ++ Δ))
        (side : ∀ x ∈ Δ, x.1 = Streams.Pipe.side (who i))
        (here : ∃ l ix, EndInv aR aM cB hH kK cC ov eng pending refusals
          (i + 1) (who i) (log ++ Δ) l ix) :
        JInv aR aM cB hH kK cC pp ov eng pending refusals (i + 1) := by
      refine ⟨log ++ Δ, hreach, fun e => ?_⟩
      by_cases he : e = who i
      · subst e
        exact here
      · obtain ⟨l, ix, hinv⟩ := hends e
        obtain ⟨ho', heng, held⟩ := hother e he
        exact ⟨_, _, hinv.quiet ho' (by rw [heng]; exact .nil _) (by simp) held
          (fun _ => rfl) (atEnd_other side (side_ne he))⟩
    have fixedPipe (hpp : pp (i + 1) = pp i) :
        Streams.Reached (Streams.Pipe.inPlace N) (Streams.Pipe.calls N)
          Streams.Pipe.side Streams.Pipe.Ends (pp 0) (pp (i + 1)) (log ++ []) := by
      simpa [hpp] using hr
    have quiet {seg : List (Step B H K C HEAD LINES PENDING USER WIRE)}
        (hpp : pp (i + 1) = pp i) (ho' : ov (i + 1) (who i) = ov i (who i))
        (held : pending (i + 1) (who i) = pending i (who i))
        (run : Run (RS aR aM cB hH kK cC) (eng i (who i)) seg (eng (i + 1) (who i)))
        (noIo : ∀ y ∈ seg, y.1 ≠ 1 ∧ y.1 ≠ 5) (pause : refusals i (who i) → seg = []) :
        JInv aR aM cB hH kK cC pp ov eng pending refusals (i + 1) := by
      obtain ⟨l, ix, hinv⟩ := hends (who i)
      exact joined [] (fixedPipe hpp) (by simp) ⟨_, _, hinv.quiet ho' run noIo held pause rfl⟩
    have lowerSkip (notUpper : retry i = true ∨ act i ≠ 2) (paused : refusals i (who i)) :
        ∃ x, fed i = some x ∧
          Http1.take_below aR aM cB hH kK cC (eng i (who i)) (now i) x =
            ok (.Err x, eng i (who i)) := by
      rcases paused.2 with ⟨_, lower⟩ | ⟨fresh, upper, _⟩
      · exact lower
      · rcases notUpper with again | inactive
        · simp [fresh] at again
        · exact (inactive upper).elim
    by_cases again : retry i = true
    · rw [ite_eq_left again] at hact
      obtain ⟨delivery, ho', hpp, _⟩ := hact
      obtain ⟨ev, held, offered, feed⟩ := delivery
      obtain ⟨l, ix, hinv⟩ := hends (who i)
      have retryFeed : Feed aR aM cB hH kK cC (eng i (who i)) (eng (i + 1) (who i))
          (now i) (pending i (who i)) (pending (i + 1) (who i)) := by
        rw [held]
        exact feed
      obtain ⟨seg, post⟩ := hinv.retryHeld ho' retryFeed (fun paused => by
        obtain ⟨x, fedX, rejected⟩ := lowerSkip (Or.inl again) paused
        exact ⟨x, held.trans (offered.symm.trans fedX), rejected⟩)
      exact joined [] (fixedPipe hpp) (by simp) ⟨_, _, by simpa using post⟩
    · rw [ite_eq_right again] at hact
      have fresh := Bool.eq_false_of_not_eq_true again
      split at hact
      · rename_i selected
        obtain ⟨empty, read, feed⟩ := hact
        obtain ⟨l, ix, hinv⟩ := hends (who i)
        obtain ⟨Δ, seg, post⟩ := hinv.feed hmk hr read empty feed
          (lowerSkip (Or.inr (by simp [selected])))
        exact joined Δ post.reached post.side ⟨_, _, post.inv⟩
      · rename_i selected
        obtain ⟨write, _, held⟩ := hact
        obtain ⟨l, ix, hinv⟩ := hends (who i)
        have notPaused : ¬ refusals i (who i) := by simp [Refused, fresh, selected]
        obtain ⟨Δ, seg, post⟩ := hinv.down h₀ hr write held notPaused
        exact joined Δ post.reached post.side ⟨_, _, post.inv⟩
      · rename_i selected
        obtain ⟨commandRun, ho', hpp, rest⟩ := hact
        rcases commandRun with taken | ⟨still, _⟩
        · obtain ⟨seg, run, noIo⟩ := above_run aR aM cB hH kK cC _ _ _ _ taken
          refine quiet hpp ho' rest.2 run noIo fun paused => ?_
          have refused : ∃ rejected,
              Http1.take_above aR aM cB hH kK cC (eng i (who i)) (now i) (command i) =
                ok (.Err rejected, eng i (who i)) := by
            simpa [Refused, fresh, selected] using paused
          obtain ⟨_, rejected⟩ := refused
          rw [taken] at rejected
          simp at rejected
        · exact quiet hpp ho' rest.2 (by rw [still]; exact .nil _) (by simp) (by simp)
      · rename_i selected
        obtain ⟨step, ho', hpp, rest⟩ := hact
        obtain ⟨seg, run, noIo⟩ := step_run aR aM cB hH kK cC _ _ _ _ step
        exact quiet hpp ho' rest.2 run noIo (by simp [Refused, fresh, selected])
      · obtain ⟨pull, ho', hpp, rest⟩ := hact
        refine quiet hpp ho' rest.2 (pull_run aR aM cB hH kK cC _ _ _ pull) (by simp) ?_
        intro paused
        simp [Refused, fresh] at paused
        rcases paused with ⟨atZero, _⟩ | ⟨atTwo, _⟩ <;> contradiction

/-- Witness runs of the two engines and pipe log at the end of a joint run. -/
structure PipeRuns (B H K C : Type) (HEAD LINES PENDING USER WIRE : Usize) where
  log : List (Side × Op)
  lA : List (Step B H K C HEAD LINES PENDING USER WIRE)
  lB : List (Step B H K C HEAD LINES PENDING USER WIRE)
  ixA : Nat → Nat
  ixB : Nat → Nat

/-- Postcondition of `over_pipe` on the two ends' runs. -/
structure OverPipePost (skip : Nat → pipe.End → Prop) (T : Nat)
    (r : PipeRuns B H K C HEAD LINES PENDING USER WIRE) : Prop where
  invA : EndInv aR aM cB hH kK cC ov eng pending skip T .A r.log r.lA r.ixA
  invB : EndInv aR aM cB hH kK cC ov eng pending skip T .B r.log r.lB r.ixB
  ab : upOf aR r.lA <+: downOf aR r.lB
  ba : upOf aR r.lB <+: downOf aR r.lA

/-- Taken octets are a prefix of the peer's writes, even with a pending event. -/
theorem over_pipe (h₀ : pipe.Pipe.new N = ok (pp 0)) (hmk : Streams.Over.MakeLaw aR mk)
    (ho : ∀ e, (ov 0 e).slot = e ∧ (ov 0 e).out = none) (hstart : ∀ e, pending 0 e = none)
    {T : Nat}
    (hrun : ∀ i < T, JStep aR aM cB hH kK cC mk pp ov eng mw who act now fed command did up retry pending i) :
    ∃ r : PipeRuns B H K C HEAD LINES PENDING USER WIRE,
      OverPipePost aR aM cB hH kK cC ov eng pending refusals T r := by
  obtain ⟨log, hr, hends⟩ := joint_inv aR aM cB hH kK cC mk pp ov eng mw who act now fed command did up retry pending
    h₀ hmk ho hstart hrun T le_rfl
  obtain ⟨lA, ixA, hA⟩ := hends .A
  obtain ⟨lB, ixB, hB⟩ := hends .B
  obtain ⟨ab, ba⟩ := Streams.Pipe.pipe_keeps N (pp 0) h₀ (pp T) log hr
  have a : upOf aR lA <+: received (atEnd .a log) := hA.up ▸ List.prefix_append _ _
  have b : upOf aR lB <+: received (atEnd .b log) := hB.up ▸ List.prefix_append _ _
  exact ⟨{ log := log, lA := lA, lB := lB, ixA := ixA, ixB := ixB }, {
    invA := hA
    invB := hB
    ab := a.trans (ba.received_prefix.trans hB.sent_prefix)
    ba := b.trans (ab.received_prefix.trans hA.sent_prefix)
  }⟩

end Joint

end Http1EngineOverPipe
