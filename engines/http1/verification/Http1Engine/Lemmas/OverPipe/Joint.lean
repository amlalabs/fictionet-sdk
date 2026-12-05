module
public import Http1Engine.Lemmas.OverPipe.Runs
public import StreamsProofs.Top.Pipe
@[expose] public section

/-! # A joint run of two engines over the pipe

Two HTTP/1 engines, one at each end of the in-memory pipe
(`interfaces/streams/src/pipe.rs`), each moved over the stream by its own
`Over` (`interfaces/streams/src/over.rs`), with their applications'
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

/-- `Over`'s reading of STATUS's end is the pipe's. -/
theorem ends_eq : Streams.Over.Ends pipe.Status.Insts.Fictionet_interface_streamsOverEnding =
    Streams.Pipe.Ends := by
  funext info
  apply propext
  unfold Streams.Over.Ends Streams.Pipe.Ends
  show pipe.Status.Insts.Fictionet_interface_streamsOverEnding.ended info = ok true ↔ _
  unfold pipe.Status.Insts.Fictionet_interface_streamsOverEnding.ended
  cases info.ending <;> simp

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

/-- What the adapter SENT, while no write was dropped, is a prefix of what
was written. -/
theorem sendInv_prefix {aR : core.convert.AsRef B (Slice U8)} {o : over.Over pipe.End B}
    {sent : List U8} {ws : List (List U8)} (h : Streams.Over.SendInv aR o sent ws false) :
    sent <+: ws.flatten := by
  unfold Streams.Over.SendInv at h
  split at h
  · rw [h.2 rfl]
  · obtain ⟨-, ws₀, s₀, w, -, rfl, -, -, rfl, h₀⟩ := h
    rw [h₀ rfl]
    simp only [List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil]
    exact (List.prefix_append_right_inj _).mpr (List.take_prefix _ _)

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
  (mk : over.Make M B) {J : Type}
  (inst : fictionet_codec.machine.Source J (fictionet_codec.machine.Down (Command B H)))
  (pp : Nat → pipe.Pipe N) (ov : Nat → pipe.End → over.Over pipe.End B)
  (eng : Nat → pipe.End → Http1 B H K C HEAD LINES PENDING USER WIRE) (mw : Nat → M)
  (who : Nat → pipe.End) (act : Nat → Nat) (now : Nat → fictionet_core.Time) (taken : Nat → U64)
  (asrc asrc' : Nat → J) (wake : Nat → Option fictionet_core.Time) (up : Nat → Option (Event B))

/-- One step of the joint run, at end `who i`: a poll of its `Over` with its
engine (kind 0), a step of its engine from above with its application's
commands (kind 1), or an event its application pulled up (any other kind).
The other end is left as it was. -/
def JStep (i : Nat) : Prop :=
  (∀ e, e ≠ who i → ov (i + 1) e = ov i e ∧ eng (i + 1) e = eng i e) ∧
  match act i with
  | 0 => over.Over.poll aR cB
      (Http1.Insts.Fictionet_codecMachineSMUpEvent HEAD LINES PENDING USER WIRE aR aM cB hH kK cC)
      (Http1.Insts.Fictionet_codecMachineRoomUpEvent HEAD LINES PENDING USER WIRE aR aM cB hH kK cC)
      (Http1.Insts.Fictionet_codecMachineSourceDownCommand HEAD LINES PENDING USER WIRE aR aM cB hH kK
        cC)
      (pipe.Pipe.Insts.Fictionet_interface_streamsInPlaceEndStatus N)
      (pipe.Pipe.Insts.Fictionet_interface_streamsCallsEndTupleTupleStatusError N)
      pipe.Status.Insts.Fictionet_interface_streamsOverEnding mk
      (ov i (who i)) (eng i (who i)) (pp i) (mw i) (now i) =
        ok (taken i, ov (i + 1) (who i), eng (i + 1) (who i), pp (i + 1), mw (i + 1))
  | 1 => Http1.Insts.Fictionet_codecMachineSMDownCommand.step aR aM cB hH kK cC inst (eng i (who i))
        (now i) (asrc i) = ok (wake i, eng (i + 1) (who i), asrc' i) ∧
      ov (i + 1) (who i) = ov i (who i) ∧ pp (i + 1) = pp i ∧ mw (i + 1) = mw i
  | _ => Http1.Insts.Fictionet_codecMachineSourceUpEvent.next aR aM cB hH kK cC (eng i (who i)) =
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
  | false => exact sendInv_prefix hinv
  | true => exact (hd rfl).2

variable {mk pp}

/-- The end that polls: its engine's run grows by the events and commands
the poll moved, and its end of the pipe by the poll's calls. -/
theorem EndInv.poll (h₀ : pipe.Pipe.new N = ok (pp 0)) (hmk : Streams.Over.MakeLaw aR mk)
    {i : Nat} {e : pipe.End} {log : List (Side × Op)}
    {l : List (Step B H K C HEAD LINES PENDING USER WIRE)} {ix : Nat → Nat}
    (h : EndInv aR aM cB hH kK cC ov eng i e log l ix)
    (hr : Streams.Reached (Streams.Pipe.inPlace N) (Streams.Pipe.calls N) Streams.Pipe.side
      Streams.Pipe.Ends (pp 0) (pp i) log)
    {tk : U64} {m m' : M} {t : fictionet_core.Time}
    (hp : over.Over.poll aR cB
      (Http1.Insts.Fictionet_codecMachineSMUpEvent HEAD LINES PENDING USER WIRE aR aM cB hH kK cC)
      (Http1.Insts.Fictionet_codecMachineRoomUpEvent HEAD LINES PENDING USER WIRE aR aM cB hH kK cC)
      (Http1.Insts.Fictionet_codecMachineSourceDownCommand HEAD LINES PENDING USER WIRE aR aM cB hH kK
        cC)
      (pipe.Pipe.Insts.Fictionet_interface_streamsInPlaceEndStatus N)
      (pipe.Pipe.Insts.Fictionet_interface_streamsCallsEndTupleTupleStatusError N)
      pipe.Status.Insts.Fictionet_interface_streamsOverEnding mk
      (ov i e) (eng i e) (pp i) m t = ok (tk, ov (i + 1) e, eng (i + 1) e, pp (i + 1), m')) :
    ∃ Δ seg, Streams.Reached (Streams.Pipe.inPlace N) (Streams.Pipe.calls N) Streams.Pipe.side
        Streams.Pipe.Ends (pp 0) (pp (i + 1)) (log ++ Δ) ∧
      (∀ x ∈ Δ, x.1 = Streams.Pipe.side e) ∧
      EndInv aR aM cB hH kK cC ov eng (i + 1) e (log ++ Δ) (l ++ seg)
        (fun k => if k ≤ i then ix k else (l ++ seg).length) := by
  have hr' : Streams.Reached (Streams.Pipe.inPlace N) (Streams.Pipe.calls N) Streams.Pipe.side
      (Streams.Over.Ends pipe.Status.Insts.Fictionet_interface_streamsOverEnding) (pp 0) (pp i) log := by
    rw [ends_eq]; exact hr
  obtain ⟨hslot, Δ, acts, hrΔ, hΔ, hacts, hdata, -, -, -, -, ⟨ws', hws'⟩, hsend⟩ :=
    Streams.Over.poll_run (room_law aR aM cB hH kK cC) hmk hr' hp
  rw [ends_eq] at hrΔ
  rw [h.slot] at hΔ hdata hsend
  obtain ⟨seg, hseg, hD, hW⟩ := acts_run aR aM cB hH kK cC hacts
  obtain ⟨hup, hdr⟩ := hD _ hdata
  obtain ⟨hws, hwr⟩ := hW _ hws'
  refine ⟨Δ, seg, hrΔ, hΔ, ⟨h.aligned.extend hseg, h.dreads.append hdr, h.wreads.append hwr,
    by rw [hslot]; exact h.slot, ?_, ?_⟩⟩
  · rw [upOf_append, hup, h.up, atEnd_append, received_append]
  · obtain ⟨d, hinv, hd⟩ := h.send
    obtain ⟨d', hinv', hd'⟩ := hsend (wsOf aR l) d hinv ws' hws'
    rw [wsOf_append, hws]
    cases d with
    | false =>
      refine ⟨d', by simpa using hinv', fun hd1 => ?_⟩
      obtain ⟨href, hpre⟩ := hd' (by simpa using hd1)
      refine ⟨?_, hpre rfl⟩
      -- The SEND refused, or answered gone, came after a CLOSE or an ABORT.
      obtain ⟨q₀, q, pre, t', n, x, c, q', fr, fr', back, hpre', hq₀, hw, hl, hn, rfl, hc, hne⟩ := href
      rw [ends_eq] at hq₀
      have hst : Stopped e (log ++ Streams.Over.tagged (Streams.Pipe.side e) pre) :=
        Streams.Pipe.refused_stopped h₀ hq₀ hw hl hn hc hne
      refine hst.mono ?_
      rw [← tagged_atEnd hΔ]
      refine (List.prefix_append_right_inj log).mpr ?_
      simp only [Streams.Over.tagged]
      exact hpre'.map _
    | true =>
      refine ⟨true, by simpa using hinv', fun _ => ?_⟩
      obtain ⟨hst, hpre⟩ := hd rfl
      have hz := Streams.Pipe.stopped_sent h₀ hrΔ hst
      refine ⟨hst.mono (List.prefix_append _ _), ?_⟩
      rw [atEnd_append, sent_append, hz, List.append_nil, List.flatten_append]
      exact hpre.trans (List.prefix_append _ _)

variable (aR aM cB hH kK cC mk pp ov eng)

/-- **The joint run, step by step.** -/
theorem joint_inv (h₀ : pipe.Pipe.new N = ok (pp 0)) (hmk : Streams.Over.MakeLaw aR mk)
    (ho : ∀ e, (ov 0 e).slot = e ∧ (ov 0 e).out = none) {T : Nat}
    (hrun : ∀ i < T, JStep aR aM cB hH kK cC mk inst pp ov eng mw who act now taken asrc asrc' wake up i) :
    ∀ i ≤ T, JInv aR aM cB hH kK cC pp ov eng i := by
  intro i hi
  induction i with
  | zero =>
    refine ⟨[], .start, fun e => ⟨[], fun _ => 0, ⟨Aligned.start _ _, by simp [DataReads],
      by simp [WriteReads], (ho e).1, by simp, ⟨false, ?_, by simp⟩⟩⟩⟩
    simpa using Streams.Over.SendInv.start (asRef := aR) (ov 0 e) (ho e).2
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
    split at hact
    · -- A poll at `who i`.
      obtain ⟨l, ix, hinv⟩ := hends (who i)
      obtain ⟨Δ, seg, hrΔ, hΔ, hinv'⟩ := hinv.poll h₀ hmk hr hact
      refine ⟨log ++ Δ, hrΔ, fun e => ?_⟩
      by_cases he : e = who i
      · subst he; exact ⟨_, _, hinv'⟩
      · exact still Δ e he (atEnd_other hΔ (side_ne he))
    · -- A step from above at `who i`.
      obtain ⟨hstep, ho', hpp, -⟩ := hact
      refine ⟨log ++ [], by rw [hpp, List.append_nil]; exact hr, fun e => ?_⟩
      by_cases he : e = who i
      · subst he
        obtain ⟨l, ix, hinv⟩ := hends (who i)
        obtain ⟨seg, hseg, hq⟩ := above_run aR aM cB hH kK cC inst _ _ _ _ _ _ hstep
        exact ⟨_, _, hinv.quiet ho' hseg hq rfl⟩
      · exact still [] e he rfl
    · -- An event pulled up at `who i`.
      obtain ⟨hnext, ho', hpp, -⟩ := hact
      refine ⟨log ++ [], by rw [hpp, List.append_nil]; exact hr, fun e => ?_⟩
      by_cases he : e = who i
      · subst he
        obtain ⟨l, ix, hinv⟩ := hends (who i)
        exact ⟨_, _, hinv.quiet ho' (pull_run aR aM cB hH kK cC _ _ _ hnext) (by simp) rfl⟩
      · exact still [] e he rfl

/-- **The two engines over the pipe.** In the joint run's last state, each
end's engine has a run of its own steps through every state the joint run
gave it, and the octets each took from below are a prefix of the octets the
other gave down: the engine's theorem over the stream promise, at each end,
joined with the pipe's by `Machines.Streams.over_both`. -/
theorem over_pipe (h₀ : pipe.Pipe.new N = ok (pp 0)) (hmk : Streams.Over.MakeLaw aR mk)
    (ho : ∀ e, (ov 0 e).slot = e ∧ (ov 0 e).out = none) {T : Nat}
    (hrun : ∀ i < T, JStep aR aM cB hH kK cC mk inst pp ov eng mw who act now taken asrc asrc' wake up i) :
    ∃ (log : List (Side × Op)) (lA lB : List (Step B H K C HEAD LINES PENDING USER WIRE))
      (ixA ixB : Nat → Nat),
      EndInv aR aM cB hH kK cC ov eng T .A log lA ixA ∧ EndInv aR aM cB hH kK cC ov eng T .B log lB ixB ∧
      upOf aR lA <+: downOf aR lB ∧ upOf aR lB <+: downOf aR lA := by
  -- What each engine meets over any stream that keeps the promise.
  let ReachedE : List (Step B H K C HEAD LINES PENDING USER WIRE) → List Op → Prop :=
    fun l ops => upOf aR l = received ops ∧ sent ops <+: downOf aR l
  let OkE (e : Side) : List (Step B H K C HEAD LINES PENDING USER WIRE) → List (Side × Op) → Prop :=
    fun l lg => upOf aR l <+: sent (atEnd e.other lg) ∧ sent (atEnd e lg) <+: downOf aR l
  have meets : ∀ e : Side, MeetsOver e ReachedE (OkE e) := by
    intro e l ops hR lg hops hd₁ _
    subst hops
    exact ⟨hR.1 ▸ hd₁.received_prefix, hR.2⟩
  -- The joint states: a step with both engines' runs, over a log the pipe reached.
  let RunJ : Nat × List (Step B H K C HEAD LINES PENDING USER WIRE) ×
      List (Step B H K C HEAD LINES PENDING USER WIRE) → Prop :=
    fun j => ∃ log ixA ixB, Streams.Reached (Streams.Pipe.inPlace N) (Streams.Pipe.calls N)
      Streams.Pipe.side Streams.Pipe.Ends (pp 0) (pp j.1) log ∧
      EndInv aR aM cB hH kK cC ov eng j.1 .A log j.2.1 ixA ∧
      EndInv aR aM cB hH kK cC ov eng j.1 .B log j.2.2 ixB
  have joined : ∀ j, RunJ j → ∃ log, Streams.Reached (Streams.Pipe.inPlace N) (Streams.Pipe.calls N)
      Streams.Pipe.side Streams.Pipe.Ends (pp 0) (pp j.1) log ∧
      ReachedE j.2.1 (atEnd .a log) ∧ ReachedE j.2.2 (atEnd .b log) := by
    rintro j ⟨log, ixA, ixB, hr, hA, hB⟩
    exact ⟨log, hr, ⟨hA.up, hA.sent_prefix⟩, ⟨hB.up, hB.sent_prefix⟩⟩
  have both := over_both (prov := fun j => pp j.1) (eng₁ := fun j => j.2.1) (eng₂ := fun j => j.2.2)
    (RunJ := RunJ) (meets .a) (meets .b) (Streams.Pipe.pipe_keeps N (pp 0) h₀) joined
  obtain ⟨log, hr, hends⟩ := joint_inv aR aM cB hH kK cC mk inst pp ov eng mw who act now taken asrc
    asrc' wake up h₀ hmk ho hrun T le_rfl
  obtain ⟨lA, ixA, hA⟩ := hends .A
  obtain ⟨lB, ixB, hB⟩ := hends .B
  obtain ⟨log', -, ⟨hA₁, hA₂⟩, ⟨hB₁, hB₂⟩, -, -⟩ := both (T, lA, lB) ⟨log, ixA, ixB, hr, hA, hB⟩
  exact ⟨log, lA, lB, ixA, ixB, hA, hB, hA₁.trans hB₂, hB₁.trans hA₂⟩

end Joint

end Http1EngineOverPipe
