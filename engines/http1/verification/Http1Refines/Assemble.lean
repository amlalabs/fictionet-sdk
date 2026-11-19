import Http1Refines.Contracts

/-!
# The assembly: from the contracts to `Machines.Refines` and `Starts`

`http1_refines_of` and `http1_starts_of`: the translated engine refines the
HTTP/1.1 machine over its own items, and starts in it, given the contracts of
`Http1Refines.Contracts`. Each contract is a hypothesis here. The theorems
are counted when every one is discharged.

`settle_of`: `Contract.Settle` from `Contract.Advance` and `Contract.Ends`.
`advance_of`: `Contract.Advance` from the contracts of its four branches and
`Contract.Room`.
-/

namespace Http1Machine

open Machines Aeneas Aeneas.Std Result
open fictionet_engine_http1

set_option autoImplicit false

variable {B H K C ε : Type} {HEAD LINES PENDING USER WIRE : Usize}

/-! ## The clock within a step -/

theorem timed_le {a : Conn ε} {now : U64} (h : now.val ≤ a.core.now) : timed a now = a := by
  unfold timed
  rw [Nat.max_eq_left h]

theorem le_timed (a : Conn ε) (now : U64) : now.val ≤ (timed a now).core.now :=
  Nat.le_max_right _ _

theorem timed_timed (a : Conn ε) (now : U64) : timed (timed a now) now = timed a now :=
  timed_le (le_timed a now)

theorem Run.clock (ck : Contract.Clock ε) {P : Setup ε} {a a' : Conn ε} (h : Run P a a') :
    a.core.now ≤ a'.core.now := by
  induction h with
  | rest => exact Nat.le_refl _
  | step first _ ih => exact Nat.le_trans (ck.1 _ _ _ first) ih

/-- The relation does not read the trace. -/
theorem Rel.retrace {W : World B H K C} {X : Codec K C ε HEAD LINES}
    {s : Engine B H K C HEAD LINES PENDING USER WIRE} {a : Conn ε} (h : Rel W X s a)
    (t : Trace StreamEvent Up Cmd StreamCommand) : Rel W X s { a with trace := t } :=
  ⟨h.setup, h.fit, h.sound, h.core, h.ups, h.downs, h.userOctets, h.wireOctets, h.parked,
    h.held, h.carry, h.carried, h.below, h.settled, h.again, h.started, h.reading, h.writing⟩

/-- A step's inputs from below, by the machine's moves. -/
abbrev TakesBelow (now : U64) : Conn ε → List StreamEvent → Bool → Conn ε → Prop :=
  Spec.Takes (fun a : Conn ε => Moves a.setup a) In.below RoomBelow
    (fun a : Conn ε => Tick a.setup a) now

/-- A step's inputs from above. -/
abbrev TakesAbove (now : U64) : Conn ε → List Cmd → Bool → Conn ε → Prop :=
  Spec.Takes (fun a : Conn ε => Moves a.setup a) In.above
    (fun a : Conn ε => TakesCommand a.setup a) (fun a : Conn ε => Tick a.setup a) now

/-- A step from a state whose clock was moved first is the step. -/
theorem TakesBelow.untimed {now : U64} {a a' : Conn ε} {xs : List StreamEvent} {did : Bool}
    (h : TakesBelow now (timed a now) xs did a') : TakesBelow now a xs did a' := by
  cases h with
  | done tick =>
    refine .done ?_
    have e : Tick a.setup a now did a' = Tick (timed a now).setup (timed a now) now did a' := by
      unfold Tick
      rw [timed_timed]
      rfl
    rw [e]
    exact tick
  | take room move rest =>
    refine .take room ?_ rest
    obtain ⟨a₁, settles, e⟩ := move
    rw [timed_timed] at settles
    exact ⟨a₁, settles, e⟩

theorem TakesAbove.untimed {now : U64} {a a' : Conn ε} {cs : List Cmd} {did : Bool}
    (h : TakesAbove now (timed a now) cs did a') : TakesAbove now a cs did a' := by
  cases h with
  | done tick =>
    refine .done ?_
    have e : Tick a.setup a now did a' = Tick (timed a now).setup (timed a now) now did a' := by
      unfold Tick
      rw [timed_timed]
      rfl
    rw [e]
    exact tick
  | take room move rest =>
    refine .take room ?_ rest
    obtain ⟨a₁, commands, e⟩ := move
    rw [timed_timed] at commands
    exact ⟨a₁, commands, e⟩

/-! ## Settling -/

section Settle

variable (W : World B H K C) (X : Codec K C ε HEAD LINES)

theorem settle_loop_of (adv : Contract.Advance W X PENDING USER WIRE) (a : Conn ε)
    (acc : Acc (fun a' a : Conn ε => Fits a.setup a ∧ Step a.setup a a') a) :
    ∀ (s : Engine B H K C HEAD LINES PENDING USER WIRE) (did : Bool), Rel W X s a →
      Fits a.setup a →
      ∃ took s' a', Http1.settle_loop W.asRef W.asMut W.clone W.head W.knowledge W.clock s did =
          ok (did || took, s') ∧ Rel W X s' a' ∧ Run a.setup a a' ∧
        ¬ Enabled a.setup a' ∧ (took = true → Enabled a.setup a) ∧ (took = false → a' = a) := by
  induction acc with
  | intro a _ ih =>
  intro s did rel fits
  obtain ⟨b, s₁, hadv, alt⟩ := adv s a rel fits
  rcases alt with ⟨rfl, a₁, step, rel₁⟩ | ⟨rfl, idle, rel₁⟩
  · have kept : a₁.setup = a.setup := by
      obtain ⟨w, -, does, -⟩ := step
      exact does.kept.2
    have fits₁ : Fits a₁.setup a₁ := by
      obtain ⟨w, -, -, fits'⟩ := step
      rw [kept]
      exact fits'
    obtain ⟨took, s', a', hloop, rel', run, rests, -, -⟩ := ih a₁ ⟨fits, step⟩ s₁ true rel₁ fits₁
    rw [kept] at run rests
    refine ⟨true, s', a', ?_, rel', .step step run, rests, fun _ => ?_, fun h => by cases h⟩
    · rw [Http1.settle_loop]
      simp only [hadv, bind_ok, Bool.or_true]
      simpa using hloop
    · obtain ⟨w, guard, -, -⟩ := step
      exact ⟨w, guard⟩
  · refine ⟨false, s₁, a, ?_, rel₁, .rest a, idle, (fun h => by cases h), fun _ => rfl⟩
    rw [Http1.settle_loop]
    simp [hadv]

/-- `Http1::settle` meets its contract when `advance` meets its own and
enabled work runs out. -/
theorem settle_of (adv : Contract.Advance W X PENDING USER WIRE) (ends : Contract.Ends ε) :
    Contract.Settle W X PENDING USER WIRE := by
  intro s a rel fits
  obtain ⟨took, s', a', hloop, rel', run, rests, enabled, same⟩ :=
    settle_loop_of W X adv a (ends a) s false rel fits
  refine ⟨took, s', a', by simpa [Http1.settle] using hloop, rel', ?_⟩
  cases took with
  | true => exact Or.inl ⟨rfl, enabled rfl, run, rests⟩
  | false =>
    obtain rfl := same rfl
    exact Or.inr ⟨rfl, rests, rfl⟩

end Settle

/-! ## One piece of work -/

section Advance

variable (W : World B H K C) (X : Codec K C ε HEAD LINES)

/-- On a connection that is no longer HTTP, only giving the segment back is
left. -/
theorem enabled_dead {P : Setup ε} {a : Conn ε} (dead : a.core.live = false)
    (h : Enabled P a) : a.core.handoff = none ∧ Releasable a := by
  obtain ⟨w, guard⟩ := h
  cases w with
  | release => exact guard.2
  | failed => exact absurd guard.1 (by rw [dead]; decide)
  | tick => exact absurd guard.1.1 (by rw [dead]; decide)
  | drive => exact absurd guard.1.1 (by rw [dead]; decide)
  | read => exact absurd guard.1 (by rw [dead]; decide)

/-- On a live connection whose stream failed, only the rule for the failure
is left. -/
theorem enabled_failed {P : Setup ε} {a : Conn ε} (live : a.core.live = true)
    (failed : a.reader.below = .failed) (h : Enabled P a) : Room P a 3 0 := by
  obtain ⟨w, guard⟩ := h
  cases w with
  | release => exact absurd guard.1 (by rw [live]; decide)
  | failed => exact guard.2.2
  | tick => exact absurd failed guard.1.2.1
  | drive => exact absurd failed guard.1.2.1
  | read => exact absurd failed guard.2.1

/-- On a live connection whose stream has not failed, the work is the
engine's own or reading. -/
theorem enabled_open {P : Setup ε} {a : Conn ε} (live : a.core.live = true)
    (open_ : a.reader.below ≠ .failed) (h : Enabled P a) :
    Guard P a .tick ∨ Guard P a .drive ∨ Readable P a := by
  obtain ⟨w, guard⟩ := h
  cases w with
  | release => exact absurd guard.1 (by rw [live]; decide)
  | failed => exact absurd guard.2.1 open_
  | tick => exact Or.inl guard
  | drive => exact Or.inr (Or.inl guard)
  | read => exact Or.inr (Or.inr guard.2.2)

theorem advance_open (drive : Contract.Drive W X PENDING USER WIRE)
    (receive : Contract.Receive W X PENDING USER WIRE)
    {s : Engine B H K C HEAD LINES PENDING USER WIRE} {a : Conn ε} (rel : Rel W X s a)
    (fits : Fits a.setup a) (live : a.core.live = true) (open_ : a.reader.below ≠ .failed) :
    ∃ did s', (do
        let (b, s₁) ← rules.Http1.drive W.asRef W.asMut W.clone W.head W.knowledge W.clock s
        if b then ok (true, s₁)
        else rules.Http1.receive W.asRef W.asMut W.clone W.head W.knowledge W.clock s₁) =
          ok (did, s') ∧
      ((did = true ∧ ∃ a', Step a.setup a a' ∧ Rel W X s' a') ∨
       (did = false ∧ ¬ Enabled a.setup a ∧ Rel W X s' a)) := by
  obtain ⟨d, s₁, hdrive, alt⟩ := drive s a rel fits live open_
  rcases alt with ⟨rfl, w, a', -, guard, does, fits', rel'⟩ | ⟨rfl, noTick, noDrive, rel₁⟩
  · exact ⟨true, s₁, by simp [hdrive], Or.inl ⟨rfl, a', ⟨w, guard, does, fits'⟩, rel'⟩⟩
  · obtain ⟨r, s₂, hreceive, alt⟩ := receive s₁ a rel₁ fits live open_
    rcases alt with ⟨rfl, a', readable, reads, fits', rel'⟩ | ⟨rfl, unreadable, rel₂⟩
    · exact ⟨true, s₂, by simp [hdrive, hreceive],
        Or.inl ⟨rfl, a', ⟨.read, ⟨live, open_, readable⟩, reads, fits'⟩, rel'⟩⟩
    · refine ⟨false, s₂, by simp [hdrive, hreceive], Or.inr ⟨rfl, fun h => ?_, rel₂⟩⟩
      rcases enabled_open live open_ h with g | g | g
      · exact noTick g
      · exact noDrive g
      · exact unreadable g

/-- `rules::Http1::advance` meets its contract when its four branches meet
theirs. -/
theorem advance_of (room : Contract.Room W X PENDING USER WIRE)
    (release : Contract.Release W X PENDING USER WIRE)
    (failed : Contract.TransportFailed W X PENDING USER WIRE)
    (drive : Contract.Drive W X PENDING USER WIRE)
    (receive : Contract.Receive W X PENDING USER WIRE) :
    Contract.Advance W X PENDING USER WIRE := by
  intro s a rel fits
  have live : a.core.live = s.connection.live := rel.core.live
  have below : a.reader.below = belowOf s.below := rel.below
  cases hl : s.connection.live with
  | false =>
    rw [hl] at live
    cases hh : s.handed with
    | true =>
      refine ⟨false, s, by unfold rules.Http1.advance; simp [hl, hh], Or.inr ⟨rfl, fun h => ?_, rel⟩⟩
      have none := (enabled_dead live h).1
      have some := rel.core.handoff
      rw [none, hh] at some
      cases some
    | false =>
      have none : a.core.handoff = none := by
        have some := rel.core.handoff
        rw [hh] at some
        cases q : a.core.handoff with
        | none => rfl
        | some g => rw [q] at some; cases some
      obtain ⟨did, s', hrelease, alt⟩ := release s a rel live none
      have eq : rules.Http1.advance W.asRef W.asMut W.clone W.head W.knowledge W.clock s =
          ok (did, s') := by
        unfold rules.Http1.advance
        simp [hl, hh, hrelease]
      rcases alt with ⟨rfl, releasable, rel'⟩ | ⟨rfl, held, rel'⟩
      · exact ⟨true, s', eq, Or.inl ⟨rfl, released a,
          ⟨.release, ⟨live, none, releasable⟩, rfl, Fits.congr rfl rfl rfl fits⟩, rel'⟩⟩
      · exact ⟨false, s', eq, Or.inr ⟨rfl, fun h => held (enabled_dead live h).2, rel'⟩⟩
  | true =>
    rw [hl] at live
    cases hb : s.below with
    | Failed =>
      have down : a.reader.below = .failed := by rw [below, hb]; rfl
      have same : ({ s with below := fictionet_engine_http1.Below.Failed } :
          Engine B H K C HEAD LINES PENDING USER WIRE) = s := by rw [← hb]
      obtain ⟨r, hroom, has⟩ := room s a rules.RULE_EVENTS 0#usize rel
      have three : rules.RULE_EVENTS.val = 3 := by unfold rules.RULE_EVENTS; rfl
      rw [three] at has
      cases r with
      | true =>
        obtain ⟨s', a', hfailed, does, fits', rel'⟩ :=
          failed s a rel fits ⟨live, down, has.mp rfl⟩
        refine ⟨true, s', ?_, Or.inl ⟨rfl, a', ⟨.failed, ⟨live, down, has.mp rfl⟩, does, fits'⟩,
          rel'⟩⟩
        unfold rules.Http1.advance
        simp [hl, hb, same, hroom, hfailed]
      | false =>
        refine ⟨false, s, ?_, Or.inr ⟨rfl, fun h => ?_, rel⟩⟩
        · unfold rules.Http1.advance
          simp [hl, hb, same, hroom]
        · cases has.mpr (enabled_failed live down h)
    | Open =>
      have open_ : a.reader.below ≠ .failed := by
        have e : a.reader.below = .open := by rw [below, hb]; rfl
        rw [e]
        intro h
        cases h
      have same : ({ s with below := fictionet_engine_http1.Below.Open } :
          Engine B H K C HEAD LINES PENDING USER WIRE) = s := by rw [← hb]
      obtain ⟨did, s', eq, alt⟩ := advance_open W X drive receive rel fits live open_
      refine ⟨did, s', ?_, alt⟩
      unfold rules.Http1.advance
      simpa [hl, hb, same] using eq
    | Ended why =>
      have open_ : a.reader.below ≠ .failed := by
        have e : a.reader.below = .ended (endOf why) := by rw [below, hb]; rfl
        rw [e]
        intro h
        cases h
      have same : ({ s with below := fictionet_engine_http1.Below.Ended why } :
          Engine B H K C HEAD LINES PENDING USER WIRE) = s := by rw [← hb]
      obtain ⟨did, s', eq, alt⟩ := advance_open W X drive receive rel fits live open_
      refine ⟨did, s', ?_, alt⟩
      unfold rules.Http1.advance
      simpa [hl, hb, same] using eq

end Advance

/-! ## A settle after an input -/

section Steps

variable (W : World B H K C) (X : Codec K C ε HEAD LINES)

/-- What a settle from `t` leaves, when `t` has the setup of `a`. -/
theorem settled_of (settle : Contract.Settle W X PENDING USER WIRE) (ck : Contract.Clock ε)
    {s : Engine B H K C HEAD LINES PENDING USER WIRE} {a t : Conn ε} (rel : Rel W X s t)
    (setup : t.setup = a.setup) (fits : Fits a.setup t) :
    ∃ did s' a', Http1.settle W.asRef W.asMut W.clone W.head W.knowledge W.clock s =
        ok (did, s') ∧ Rel W X s' a' ∧ Settles a.setup t a' ∧ a'.setup = a.setup ∧
      Fits a.setup a' ∧ t.core.now ≤ a'.core.now ∧
      (did = true → Enabled a.setup t) ∧ (did = false → ¬ Enabled a.setup t ∧ a' = t) := by
  obtain ⟨did, s', a', hsettle, rel', alt⟩ := settle s t rel (by rw [setup]; exact fits)
  rw [setup] at alt
  have settles : Settles a.setup t a' := by
    rcases alt with ⟨-, -, st⟩ | ⟨-, idle, rfl⟩
    · exact st
    · exact ⟨.rest _, idle⟩
  refine ⟨did, s', a', hsettle, rel', settles, settles.1.keeps.1.2.trans setup,
    settles.1.keeps.2 fits, settles.1.clock ck, ?_, ?_⟩
  · rintro rfl
    rcases alt with ⟨-, enabled, -⟩ | ⟨h, -, -⟩
    · exact enabled
    · cases h
  · rintro rfl
    rcases alt with ⟨h, -, -⟩ | ⟨-, idle, e⟩
    · cases h
    · exact ⟨idle, e⟩

/-! ## The two steps around their loops -/

theorem below_step_eq {I : Type}
    (src : fictionet_core.Source I (fictionet_core.byte_stream.service.Event B))
    {s s₁ s₂ s₃ : Engine B H K C HEAD LINES PENDING USER WIRE} {now : fictionet_core.Time}
    {i i' : I} {f d : Bool} {w : Option fictionet_core.Time}
    (htime : rules.Http1.time W.asRef W.asMut W.clone W.head W.knowledge W.clock s now = ok s₁)
    (hloop : Http1.Insts.Fictionet_coreSMUpEvent.step_loop W.asRef W.asMut W.clone W.head
      W.knowledge W.clock src s₁ i false = ok (s₂, i', f))
    (hsettle : Http1.settle W.asRef W.asMut W.clone W.head W.knowledge W.clock s₂ = ok (d, s₃))
    (hwake : rules.Http1.wake W.asRef W.asMut W.clone W.head W.knowledge W.clock s₃ = ok w) :
    Http1.Insts.Fictionet_coreSMUpEvent.step W.asRef W.asMut W.clone W.head W.knowledge W.clock
      src s now i = ok (if (f || d) = true then some now else w, s₃, i') := by
  unfold Http1.Insts.Fictionet_coreSMUpEvent.step
  cases f <;> cases d <;> simp [htime, hloop, hsettle, hwake]

theorem above_loop_stop {I : Type}
    (src : fictionet_core.Source I (fictionet_engine_http1.Command B H))
    (s : Engine B H K C HEAD LINES PENDING USER WIRE) (i : I) (did : Bool) :
    Http1.Insts.Fictionet_coreSMDownCommand.step_loop W.asRef W.asMut W.clone W.head W.knowledge
      W.clock src s i did false = ok (s, i, did) := by
  rw [Http1.Insts.Fictionet_coreSMDownCommand.step_loop]
  simp

theorem above_step_eq {I : Type}
    (src : fictionet_core.Source I (fictionet_engine_http1.Command B H))
    {s s₁ s₂ s₃ : Engine B H K C HEAD LINES PENDING USER WIRE} {now : fictionet_core.Time}
    {i i' : I} {going f d : Bool} {w : Option fictionet_core.Time}
    (htime : rules.Http1.time W.asRef W.asMut W.clone W.head W.knowledge W.clock s now = ok s₁)
    (hgoing : rules.Http1.takes_command W.asRef W.asMut W.clone W.head W.knowledge W.clock s₁ =
      ok going)
    (hloop : Http1.Insts.Fictionet_coreSMDownCommand.step_loop W.asRef W.asMut W.clone W.head
      W.knowledge W.clock src s₁ i false going = ok (s₂, i', f))
    (hsettle : Http1.settle W.asRef W.asMut W.clone W.head W.knowledge W.clock s₂ = ok (d, s₃))
    (hwake : rules.Http1.wake W.asRef W.asMut W.clone W.head W.knowledge W.clock s₃ = ok w) :
    Http1.Insts.Fictionet_coreSMDownCommand.step W.asRef W.asMut W.clone W.head W.knowledge
      W.clock src s now i = ok (if (f || d) = true then some now else w, s₃, i') := by
  unfold Http1.Insts.Fictionet_coreSMDownCommand.step
  cases f <;> cases d <;> simp [htime, hgoing, hloop, hsettle, hwake]

/-! ## From below -/

theorem below_loop_of (roomBelow : Contract.RoomBelow W X PENDING USER WIRE)
    (takeBelow : Contract.TakeBelow W X PENDING USER WIRE)
    (settle : Contract.Settle W X PENDING USER WIRE) (ck : Contract.Clock ε) (now : U64)
    {I Bo : Type} (src : fictionet_core.Source I (fictionet_core.byte_stream.service.Event B))
    (O : Outlet Bo (fictionet_core.byte_stream.service.Event B)) (Rs : I → Bo → Prop)
    (hs : SourceRefines src O Rs) :
    ∀ (b : Bo) (i : I) (s : Engine B H K C HEAD LINES PENDING USER WIRE) (a : Conn ε)
      (did : Bool), Rel W X s a → Fits a.setup a → now.val ≤ a.core.now → Rs i b →
      ∃ s' i' xs b' a', Http1.Insts.Fictionet_coreSMUpEvent.step_loop W.asRef W.asMut W.clone
          W.head W.knowledge W.clock src s i did = ok (s', i', did || !xs.isEmpty) ∧
        Gives O.give b xs b' ∧ Rs i' b' ∧ Rel W X s' a' ∧ a'.setup = a.setup ∧
        Fits a.setup a' ∧ now.val ≤ a'.core.now ∧
        (∀ td a'', Tick a.setup a' now td a'' →
          TakesBelow now a (xs.map (eventOf W)) (!xs.isEmpty || td) a'') ∧
        (RoomBelow a → O.holds b → xs ≠ []) := by
  intro b
  induction ((InvImage.wf O.measure O.rank.wf).apply b) with
  | intro b _ ih =>
  intro i s a did rel fits clock rs
  obtain ⟨r, hroom, room⟩ := roomBelow s a rel
  cases r with
  | false =>
    have none : ¬ RoomBelow a := fun h => by cases room.mpr h
    refine ⟨s, i, [], b, a, ?_, .nil b, rs, rel, rfl, fits, clock, fun td a'' tick => ?_,
      fun h => absurd h none⟩
    · rw [Http1.Insts.Fictionet_coreSMUpEvent.step_loop]
      simp [hroom]
    · exact Spec.Takes.done tick
  | true =>
    have open_ : RoomBelow a := room.mp rfl
    obtain ⟨o, i₁, b₁, hnext, give, rs₁⟩ := hs.next i b rs
    cases o with
    | none =>
      have nh := O.none_same give
      refine ⟨s, i₁, [], b₁, a, ?_, .none give (.nil b₁), rs₁, rel, rfl, fits, clock,
        fun td a'' tick => ?_, fun _ h => absurd h nh.1⟩
      · rw [Http1.Insts.Fictionet_coreSMUpEvent.step_loop]
        simp [hroom, hnext]
      · exact Spec.Takes.done tick
    | some x =>
      obtain ⟨s₁, htake, rel₁⟩ := takeBelow s a x rel open_
      have frame := Take.frame a.setup a (eventOf W x)
      have fits₁ : Fits a.setup (Take a.setup a (eventOf W x)) :=
        Fits.congr frame.2.1 frame.2.2.1 (congrArg HttpSpec.State.pending frame.1) fits
      obtain ⟨d, s₂, a₂, hsettle, rel₂, settles, setup₂, fits₂, clock₂, -, -⟩ :=
        settled_of W X settle ck rel₁ frame.2.2.2.2 fits₁
      let a₃ : Conn ε :=
        { a₂ with trace := { a₂.trace with below := a₂.trace.below ++ [eventOf W x] } }
      have move : Moves a.setup a (.below now (eventOf W x)) [] a₃ :=
        ⟨a₂, by rw [timed_le clock]; exact settles, rfl⟩
      have clock₃ : now.val ≤ a₃.core.now := by
        have e : (Take a.setup a (eventOf W x)).core.now = a.core.now := by rw [frame.1]
        exact Nat.le_trans clock (e ▸ clock₂)
      have fits₃ : Fits a₃.setup a₃ := by
        show Fits a₂.setup a₃
        rw [setup₂]
        exact Fits.congr rfl rfl rfl fits₂
      obtain ⟨s', i', xs, b', a', hloop, gives, rs', rel', setup', fits', clock', takes, -⟩ :=
        ih b₁ (O.some_lt give) i₁ s₂ a₃ true (rel₂.retrace _) fits₃ clock₃ rs₁
      have setup₃ : a₃.setup = a.setup := setup₂
      rw [setup₃] at setup' fits' takes
      refine ⟨s', i', x :: xs, b', a', ?_, .some give gives, rs', rel', setup', fits', clock',
        fun td a'' tick => ?_, fun _ _ => by simp⟩
      · rw [Http1.Insts.Fictionet_coreSMUpEvent.step_loop]
        simp [hroom, hnext, htake, hsettle, hloop]
      · have rest := takes td a'' tick
        exact Spec.Takes.take open_ move rest

/-- The translated step from below is the machine's. -/
theorem below_of (time : Contract.Time W X PENDING USER WIRE)
    (roomBelow : Contract.RoomBelow W X PENDING USER WIRE)
    (takeBelow : Contract.TakeBelow W X PENDING USER WIRE)
    (settle : Contract.Settle W X PENDING USER WIRE)
    (wake : Contract.Wake W X PENDING USER WIRE) (later : Contract.WakeLater ε)
    (ck : Contract.Clock ε) (P : Setup ε) :
    StepRefines (layer W HEAD LINES PENDING USER WIRE).below (machine W P).takeBelow
      (machine W P).roomBelow (machine W P).wake (machine W P).Inv (RelOver W X) := by
  intro I Bo src O Rs hs now s a i b rel inv rs
  obtain ⟨setup, fits, -, -⟩ := inv.1
  obtain ⟨s₁, htime, rel₁⟩ := time s a.1 now rel
  have fits₀ : Fits (timed a.1 now).setup (timed a.1 now) := by
    show Fits a.1.setup (timed a.1 now)
    rw [setup]
    exact Fits.congr rfl rfl rfl fits
  obtain ⟨s₂, i', xs, b', a₁, hloop, gives, rs', rel₂, setup₁, fits₁, clock₁, takes, holds⟩ :=
    below_loop_of W X roomBelow takeBelow settle ck now src O Rs hs b i s₁ (timed a.1 now)
      false rel₁ fits₀ (le_timed a.1 now) rs
  obtain ⟨d, s₃, a₂, hsettle, rel₃, settles, setup₂, fits₂, -, busy, idle⟩ :=
    settled_of W X settle ck (a := timed a.1 now) rel₂ setup₁ fits₁
  have tick : Tick (timed a.1 now).setup a₁ now d a₂ := by
    unfold Tick
    rw [timed_le clock₁]
    cases d with
    | true => exact Or.inl ⟨rfl, busy rfl, settles⟩
    | false => exact Or.inr ⟨rfl, (idle rfl).1, (idle rfl).2⟩
  have steps : (spec P).takeBelow a.1 now (xs.map (eventOf W)) (!xs.isEmpty || d) a₂ :=
    TakesBelow.untimed (takes d a₂ tick)
  have step := below_step_eq W src htime hloop hsettle (wake s₃ a₂ rel₃)
  simp only [Bool.false_or] at step
  let a' : Over B H ε := (a₂, { a.2 with below := a.2.below ++ xs })
  have room : (machine W P).roomBelow a → O.holds b → xs ≠ [] := fun r h => holds r h
  cases flag : (!xs.isEmpty || d) with
  | true =>
    rw [flag] at step steps
    refine ⟨some now, s₃, i', xs, a', b', step, gives, rs', ⟨by simpa using steps, rfl⟩, rel₃,
      room, fun ne => absurd rfl ne⟩
  | false =>
    rw [flag] at step steps
    have quiet : d = false := by
      cases d
      · rfl
      · simp at flag
    have ne : Http1Machine.wake a₂.setup a₂ ≠ some now := by
      intro e
      have rests : ¬ Enabled a₂.setup a₂ := by
        obtain ⟨idle₁, e₂⟩ := idle quiet
        rw [e₂, setup₁]
        exact idle₁
      have lt := later a₂ now (by rw [setup₂]; exact fits₂) rests e
      have le : now.val ≤ a₂.core.now := by
        rw [(idle quiet).2]
        exact clock₁
      omega
    refine ⟨Http1Machine.wake a₂.setup a₂, s₃, i', xs, a', b', step, gives, rs',
      ⟨by simpa [ne] using steps, rfl⟩, rel₃, room, fun _ => rfl⟩

/-! ## From above -/

theorem above_loop_of (takesCommand : Contract.TakesCommand W X PENDING USER WIRE)
    (command : Contract.Command W X PENDING USER WIRE) (ck : Contract.Clock ε) (now : U64)
    {I Bo : Type} (src : fictionet_core.Source I (fictionet_engine_http1.Command B H))
    (O : Outlet Bo (fictionet_engine_http1.Command B H)) (Rs : I → Bo → Prop)
    (hs : SourceRefines src O Rs) :
    ∀ (b : Bo) (i : I) (s : Engine B H K C HEAD LINES PENDING USER WIRE) (a : Conn ε)
      (did going : Bool), Rel W X s a → Fits a.setup a → now.val ≤ a.core.now → Rs i b →
      (going = true ↔ TakesCommand a.setup a) →
      ∃ s' i' xs b' a', Http1.Insts.Fictionet_coreSMDownCommand.step_loop W.asRef W.asMut
          W.clone W.head W.knowledge W.clock src s i did going =
            ok (s', i', did || !xs.isEmpty) ∧
        Gives O.give b xs b' ∧ Rs i' b' ∧ Rel W X s' a' ∧ a'.setup = a.setup ∧
        Fits a.setup a' ∧ now.val ≤ a'.core.now ∧
        (∀ td a'', Tick a.setup a' now td a'' →
          TakesAbove now a (xs.map (cmdOf W)) (!xs.isEmpty || td) a'') ∧
        (TakesCommand a.setup a → O.holds b → xs ≠ []) := by
  intro b
  induction ((InvImage.wf O.measure O.rank.wf).apply b) with
  | intro b _ ih =>
  intro i s a did going rel fits clock rs room
  cases going with
  | false =>
    have none : ¬ TakesCommand a.setup a := fun h => by cases room.mpr h
    refine ⟨s, i, [], b, a, ?_, .nil b, rs, rel, rfl, fits, clock, fun td a'' tick => ?_,
      fun h => absurd h none⟩
    · rw [Http1.Insts.Fictionet_coreSMDownCommand.step_loop]
      simp
    · exact Spec.Takes.done tick
  | true =>
    have open_ : TakesCommand a.setup a := room.mp rfl
    obtain ⟨o, i₁, b₁, hnext, give, rs₁⟩ := hs.next i b rs
    cases o with
    | none =>
      have nh := O.none_same give
      refine ⟨s, i₁, [], b₁, a, ?_, .none give (.nil b₁), rs₁, rel, rfl, fits, clock,
        fun td a'' tick => ?_, fun _ h => absurd h nh.1⟩
      · rw [Http1.Insts.Fictionet_coreSMDownCommand.step_loop]
        simp [hnext, above_loop_stop]
      · exact Spec.Takes.done tick
    | some x =>
      obtain ⟨s₁, a₁, hcommand, commands, rel₁⟩ := command s a x rel fits open_
      have setup₁ : a₁.setup = a.setup := commands.kept.2
      let a₂ : Conn ε :=
        { a₁ with trace := { a₁.trace with above := a₁.trace.above ++ [cmdOf W x] } }
      have move : Moves a.setup a (.above now (cmdOf W x)) [] a₂ :=
        ⟨a₁, by rw [timed_le clock]; exact commands, rfl⟩
      have clock₂ : now.val ≤ a₂.core.now := Nat.le_trans clock
        (ck.2 _ _ _ _ commands : a.core.now ≤ a₁.core.now)
      have fits₂ : Fits a₂.setup a₂ := by
        show Fits a₁.setup a₂
        rw [setup₁]
        exact Fits.congr rfl rfl rfl commands.1
      obtain ⟨going₁, hgoing, room₁⟩ := takesCommand s₁ a₁ rel₁
      obtain ⟨s', i', xs, b', a', hloop, gives, rs', rel', setup', fits', clock', takes, -⟩ :=
        ih b₁ (O.some_lt give) i₁ s₁ a₂ true going₁ (rel₁.retrace _) fits₂ clock₂ rs₁ room₁
      have setup₂ : a₂.setup = a.setup := setup₁
      rw [setup₂] at setup' fits' takes
      refine ⟨s', i', x :: xs, b', a', ?_, .some give gives, rs', rel', setup', fits', clock',
        fun td a'' tick => ?_, fun _ _ => by simp⟩
      · rw [Http1.Insts.Fictionet_coreSMDownCommand.step_loop]
        simp [hnext, hcommand, hgoing, hloop]
      · have rest := takes td a'' tick
        exact Spec.Takes.take open_ move rest

/-- The translated step from above is the machine's. -/
theorem above_of (time : Contract.Time W X PENDING USER WIRE)
    (takesCommand : Contract.TakesCommand W X PENDING USER WIRE)
    (command : Contract.Command W X PENDING USER WIRE)
    (settle : Contract.Settle W X PENDING USER WIRE)
    (wake : Contract.Wake W X PENDING USER WIRE) (later : Contract.WakeLater ε)
    (ck : Contract.Clock ε) (P : Setup ε) :
    StepRefines (layer W HEAD LINES PENDING USER WIRE).above (machine W P).takeAbove
      (machine W P).roomAbove (machine W P).wake (machine W P).Inv (RelOver W X) := by
  intro I Bo src O Rs hs now s a i b rel inv rs
  obtain ⟨setup, fits, -, -⟩ := inv.1
  obtain ⟨s₁, htime, rel₁⟩ := time s a.1 now rel
  have fits₀ : Fits (timed a.1 now).setup (timed a.1 now) := by
    show Fits a.1.setup (timed a.1 now)
    rw [setup]
    exact Fits.congr rfl rfl rfl fits
  obtain ⟨going, hgoing, room₀⟩ := takesCommand s₁ (timed a.1 now) rel₁
  obtain ⟨s₂, i', xs, b', a₁, hloop, gives, rs', rel₂, setup₁, fits₁, clock₁, takes, holds⟩ :=
    above_loop_of W X takesCommand command ck now src O Rs hs b i s₁ (timed a.1 now)
      false going rel₁ fits₀ (le_timed a.1 now) rs room₀
  obtain ⟨d, s₃, a₂, hsettle, rel₃, settles, setup₂, fits₂, -, busy, idle⟩ :=
    settled_of W X settle ck (a := timed a.1 now) rel₂ setup₁ fits₁
  have tick : Tick (timed a.1 now).setup a₁ now d a₂ := by
    unfold Tick
    rw [timed_le clock₁]
    cases d with
    | true => exact Or.inl ⟨rfl, busy rfl, settles⟩
    | false => exact Or.inr ⟨rfl, (idle rfl).1, (idle rfl).2⟩
  have steps : (spec P).takeAbove a.1 now (xs.map (cmdOf W)) (!xs.isEmpty || d) a₂ :=
    TakesAbove.untimed (takes d a₂ tick)
  have step := above_step_eq W src htime hgoing hloop hsettle (wake s₃ a₂ rel₃)
  simp only [Bool.false_or] at step
  let a' : Over B H ε := (a₂, { a.2 with above := a.2.above ++ xs })
  have room : (machine W P).roomAbove a → O.holds b → xs ≠ [] := fun r h => holds r h
  cases flag : (!xs.isEmpty || d) with
  | true =>
    rw [flag] at step steps
    refine ⟨some now, s₃, i', xs, a', b', step, gives, rs', ⟨by simpa using steps, rfl⟩, rel₃,
      room, fun ne => absurd rfl ne⟩
  | false =>
    rw [flag] at step steps
    have quiet : d = false := by
      cases d
      · rfl
      · simp at flag
    have ne : Http1Machine.wake a₂.setup a₂ ≠ some now := by
      intro e
      have rests : ¬ Enabled a₂.setup a₂ := by
        obtain ⟨idle₁, e₂⟩ := idle quiet
        rw [e₂, setup₁]
        exact idle₁
      have lt := later a₂ now (by rw [setup₂]; exact fits₂) rests e
      have le : now.val ≤ a₂.core.now := by
        rw [(idle quiet).2]
        exact clock₁
      omega
    refine ⟨Http1Machine.wake a₂.setup a₂, s₃, i', xs, a', b', step, gives, rs',
      ⟨by simpa [ne] using steps, rfl⟩, rel₃, room, fun _ => rfl⟩

/-! ## The two outputs -/

theorem up_of (giveUp : Contract.GiveUp W X PENDING USER WIRE) (P : Setup ε) :
    SourceRefines (layer W HEAD LINES PENDING USER WIRE).up (machine W P).up (RelOver W X) := by
  refine ⟨?_, ready_default rfl rfl⟩
  intro s a rel
  obtain ⟨o, s', a', hnext, give, rel'⟩ := giveUp s a.1 rel
  exact ⟨o, s', (a', { a.2 with up := a.2.up ++ o.toList }), hnext, ⟨give, rfl⟩, rel'⟩

theorem down_of (giveDown : Contract.GiveDown W X PENDING USER WIRE) (P : Setup ε) :
    SourceRefines (layer W HEAD LINES PENDING USER WIRE).down (machine W P).down
      (RelOver W X) := by
  refine ⟨?_, ready_default rfl rfl⟩
  intro s a rel
  obtain ⟨o, s', a', hnext, give, rel'⟩ := giveDown s a.1 rel
  refine ⟨o, s', (a', { a.2 with down := a.2.down ++ o.toList }), ?_, ⟨give, rfl⟩, rel'⟩
  show Http1.Insts.Fictionet_coreSourceDownCommand.next W.asRef W.asMut W.clone W.head
    W.knowledge W.clock s = _
  unfold Http1.Insts.Fictionet_coreSourceDownCommand.next
  simpa using hnext

/-! ## The whole -/

/-- The translated engine refines the HTTP/1.1 machine set up with any `P`,
over its own items, given the contracts. -/
theorem http1_refines_of (time : Contract.Time W X PENDING USER WIRE)
    (roomBelow : Contract.RoomBelow W X PENDING USER WIRE)
    (takeBelow : Contract.TakeBelow W X PENDING USER WIRE)
    (settle : Contract.Settle W X PENDING USER WIRE)
    (takesCommand : Contract.TakesCommand W X PENDING USER WIRE)
    (roomAbove : Contract.RoomAbove W X PENDING USER WIRE)
    (command : Contract.Command W X PENDING USER WIRE)
    (wake : Contract.Wake W X PENDING USER WIRE)
    (holdsUp : Contract.HoldsUp W X PENDING USER WIRE)
    (holdsDown : Contract.HoldsDown W X PENDING USER WIRE)
    (giveUp : Contract.GiveUp W X PENDING USER WIRE)
    (giveDown : Contract.GiveDown W X PENDING USER WIRE)
    (later : Contract.WakeLater ε) (ck : Contract.Clock ε) (P : Setup ε) :
    Machines.Refines (layer W HEAD LINES PENDING USER WIRE) (machine W P) (RelOver W X) where
  below := below_of W X time roomBelow takeBelow settle wake later ck P
  above := above_of W X time takesCommand command settle wake later ck P
  up := up_of W X giveUp P
  down := down_of W X giveDown P
  roomBelow := by
    intro s a rel
    obtain ⟨r, hroom, room⟩ := roomBelow s a.1 rel
    refine ⟨r, ?_, room⟩
    show Http1.Insts.Fictionet_coreRoomUpEvent.room W.asRef W.asMut W.clone W.head W.knowledge
      W.clock s = _
    unfold Http1.Insts.Fictionet_coreRoomUpEvent.room
    simpa using hroom
  roomAbove := by
    intro s a rel
    obtain ⟨r, hroom, room⟩ := roomAbove s a.1 rel
    refine ⟨r, ?_, room⟩
    show Http1.Insts.Fictionet_coreRoomDownCommand.room W.asRef W.asMut W.clone W.head
      W.knowledge W.clock s = _
    unfold Http1.Insts.Fictionet_coreRoomDownCommand.room
    simpa using hroom
  holdsUp := by
    intro s a rel
    obtain ⟨r, hholds, holds⟩ := holdsUp s a.1 rel
    refine ⟨r, ?_, holds⟩
    show Http1.Insts.Fictionet_coreHoldsUpEvent.holds W.asRef W.asMut W.clone W.head W.knowledge
      W.clock s = _
    unfold Http1.Insts.Fictionet_coreHoldsUpEvent.holds
    simpa using hholds
  holdsDown := by
    intro s a rel
    obtain ⟨r, hholds, holds⟩ := holdsDown s a.1 rel
    refine ⟨r, ?_, holds⟩
    show Http1.Insts.Fictionet_coreHoldsDownCommand.holds W.asRef W.asMut W.clone W.head
      W.knowledge W.clock s = _
    unfold Http1.Insts.Fictionet_coreHoldsDownCommand.holds
    simpa using hholds
  wake := by
    intro s a rel
    show Http1.Insts.Fictionet_coreWake.wake W.asRef W.asMut W.clone W.head W.knowledge
      W.clock s = _
    unfold Http1.Insts.Fictionet_coreWake.wake
    exact wake s a.1 rel

/-- `Http1::new` on what it is given. -/
def new (W : World B H K C) (HEAD LINES PENDING USER WIRE : Usize) (g : Given K C) :
    Result (Option (Engine B H K C HEAD LINES PENDING USER WIRE)) :=
  Http1.new HEAD LINES PENDING USER WIRE W.asRef W.asMut W.clone W.head W.knowledge W.clock
    g.1 g.2.1 g.2.2.1 g.2.2.2

/-- Construction returns for every configuration, starts in the machine set
up for it, and refuses only a configuration that is not valid. -/
theorem http1_starts_of (new_ : Contract.New W X PENDING USER WIRE) :
    Machines.Starts (new W HEAD LINES PENDING USER WIRE)
      (fun g => machine W (setupOf X PENDING USER WIRE g)) (RelOver W X)
      (Valid X PENDING USER WIRE) := by
  intro g
  obtain ⟨r, hnew, start⟩ := new_ g
  refine ⟨r, hnew, ?_⟩
  cases r with
  | none => exact start
  | some s => exact ⟨(_, ⟨[], [], [], []⟩), ⟨rfl, rfl⟩, start⟩

end Steps

#print axioms settle_of
#print axioms advance_of
#print axioms http1_refines_of
#print axioms http1_starts_of

end Http1Machine
