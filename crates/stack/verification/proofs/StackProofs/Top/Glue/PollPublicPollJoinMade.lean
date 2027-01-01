import StackProofs.Top.Glue.PollPublicPollJoinUnits
import StackProofs.Top.Glue.PollNetTraceIpBook
import StackProofs.Top.Glue.PollNetTraceIpEgressRan

/-! # Steps of a poll, with the calls of IP they made

A run of native steps moves the model, and it made one list of calls of IP. Here both go
together: the calls of that very list ran, the messages IP's log sent in the run are those these
calls sent, in order, and the units and the datagrams that ended as sent are those of its steps. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile}

/-- Native steps from `a` to `b` at the model `m`, as `PublicPollRan` says. They made the list of
steps of IP that `made` describes, and the model went along it, with one row for each step. -/
def PublicPollMade (p : PublicProfile) (a b : p.State) (m : PublicModel p)
    (device : List (PublicDeviceEvent p.D) → Prop) (made : List (IpStepMade p.ip p.TransportTurn) → Prop)
    (extra : PublicModel p → Prop) (T : PollClock := pollClock a)
    (told : Prop := SocketsMarked b.sockets) : Prop :=
  ∃ rows : List (PublicStepRow p), ∃ next seen, made (rows.map (·.step)) ∧
    PublicPollSeen p a b m device next seen T told ∧
    extra next ∧ PublicStepsMade p rows m seen next

/-- No step that can call IP. -/
abbrev PublicNoSteps (p : PublicProfile) (steps : List (IpStepMade p.ip p.TransportTurn)) : Prop := steps = []

variable {a b c : p.State} {m : PublicModel p} {d d₁ d₂ : List (PublicDeviceEvent p.D) → Prop}
  {made made₁ made₂ : List (IpStepMade p.ip p.TransportTurn) → Prop} {e e₁ e₂ : PublicModel p → Prop} {T : PollClock}
    {told told₁ : Prop}

theorem PublicPollMade.then (first : PublicPollMade (T := T) (told := told₁) p a b m d₁ made₁ e₁)
    (next : ∀ m', m'.base = m.base → PublicPollAt p b m' → e₁ m' →
      PublicPollMade (told := told) p b c m' d₂ made₂ e₂)
    (device : ∀ x y, d₁ x → d₂ y → d (x ++ y)) (steps : ∀ x y, made₁ x → made₂ y → made (x ++ y))
    (carry : told₁ → SocketsMarked b.sockets ∨ told := by exact .inl) :
    PublicPollMade (T := T) (told := told) p a c m d made e₂ := by
  obtain ⟨x, mid, _, madeX, seenX, here, stepsX⟩ := first
  obtain ⟨y, last, _, madeY, seenY, there, stepsY⟩ := next mid seenX.follows.base seenX.there here
  exact ⟨x ++ y, last, _, by rw [List.map_append]; exact steps _ _ madeX madeY, seenX.trans seenY device carry, there,
    stepsX.trans stepsY⟩

theorem PublicPollMade.weaken (ran : PublicPollMade (T := T) (told := told) p a b m d₁ made e₁)
    (device : ∀ x, d₁ x → d x)
    (extra : ∀ next, next.base = m.base → PublicPollAt p b next → e₁ next → e next) :
    PublicPollMade (T := T) (told := told) p a b m d made e :=
  let ⟨rows, next, seen, listed, saw, here, steps⟩ := ran
  ⟨rows, next, seen, listed, { saw with device := device _ saw.device },
    extra next saw.follows.base saw.there here, steps⟩

/-- The clock a run was at is the stack's where it returned. -/
theorem PublicPollMade.atEnd (ran : PublicPollMade (T := T) (told := told) p a b m d made e) :
    PublicPollMade (T := pollClock b) (told := told) p a b m d made e :=
  let ⟨rows, next, seen, listed, saw, here, steps⟩ := ran
  ⟨rows, next, seen, listed, ⟨saw.follows, saw.device, saw.frames, saw.bypass, saw.read, saw.overLimit, saw.limit,
    saw.quiet,
    saw.timed.atEnd, saw.there⟩, here, steps⟩

theorem PublicPollMade.map (ran : PublicPollMade (T := T) (told := told) p a b m d made₁ e)
    (steps : ∀ x, made₁ x → made x) :
    PublicPollMade (T := T) (told := told) p a b m d made e :=
  let ⟨rows, next, seen, listed, more⟩ := ran
  ⟨rows, next, seen, steps _ listed, more⟩

theorem PublicPollMade.tells {told' : Prop} (ran : PublicPollMade (T := T) (told := told) p a b m d made e)
    (tells : told → told') : PublicPollMade (T := T) (told := told') p a b m d made e :=
  let ⟨rows, next, seen, listed, saw, more⟩ := ran
  ⟨rows, next, seen, listed, { saw with quiet := saw.quiet.tells tells }, more⟩

/-- **A step that ran the calls of its list.** The model takes the IP layer those calls leave. `w` is what
the law says of the units and the ends, and `rows` makes the rows of it, at the model with that layer. -/
theorem PublicPollRan.booked {steps : List (IpStepMade p.ip p.TransportTurn)} {w : PublicModel p → Prop} (at_ :
    PublicPollAt p a m)
    (ran : PublicPollRan (T := T) (told := told) p a b m d fun next => e next ∧ PublicSentBy m next steps ∧ w next)
    (chain : IpCallsRan (ipCallsOf steps) a.ifaceState.stack.ip b.ifaceState.stack.ip)
    (listed : made steps)
    (keep : ∀ (next : PublicModel p) owed, e next ∧ w next → e { next with owed := owed } ∧ w { next with owed
    := owed })
    (rows : ∀ {next seen}, PublicPollSeen p a b m d next seen T told → w next → PublicSentBy m next steps →
      ∃ rows : List (PublicStepRow p), rows.map (·.step) = steps ∧ PublicStepRows p rows m seen next ∧
        PublicEndsMade p rows m next) : PublicPollMade (T := T) (told := told) p a b m d made e := by
  obtain ⟨next, seen, follows, dev, frames, bypass, read, over, limit, quiet, timed, there, here, sent, units⟩ := ran
  have layer := at_.lower.owed.layer
  let owed : IpOwedPoint p.ip := ⟨b.ifaceState.stack.ip⟩
  have ranBy : IpStepsRan steps m.owed owed := ⟨by rwa [layer]⟩
  have lower : PublicLowerReached p b.ifaceState { next with owed := owed } := { there.lower with
    owed := ⟨rfl⟩ }
  have reached : PublicPollAt p b { next with owed := owed } :=
    there.of_same_link rfl rfl rfl lower there.tcp { there.udp with } { there.crossed with } there.synced
  have follows' : m.Follows seen { next with owed := owed } := { follows with }
  obtain ⟨extra, kept⟩ := keep next owed ⟨here, units⟩
  have saw : PublicPollSeen p a b m d { next with owed := owed } seen T told :=
    ⟨follows', dev, frames, bypass, read, over, limit, quiet, timed.owed owed, reached⟩
  obtain ⟨rows, same, models, ends⟩ := rows saw kept sent
  exact ⟨rows, _, seen, by rw [same]; exact listed, saw, extra,
    by rw [same]; exact ranBy, models, ends⟩

/-- A step whose calls send nothing and give IP no unit. `rows` makes the rows of it. -/
theorem PublicPollRan.idle_ {steps : List (IpStepMade p.ip p.TransportTurn)} (at_ : PublicPollAt p a m)
    (ran : PublicPollRan (T := T) (told := told) p a b m d fun next => e next ∧ PublicNoneSent m next)
    (chain : IpCallsRan (ipCallsOf steps) a.ifaceState.stack.ip b.ifaceState.stack.ip)
    (idle : ∀ call ∈ ipCallsOf steps, call.Idle) (listed : made steps)
    (keep : ∀ (next : PublicModel p) owed, e next → e { next with owed := owed })
    (rows : ∀ {next seen}, PublicPollSeen p a b m d next seen T told → e next → PublicUnasked m next →
      next.transportUnits = m.transportUnits ++ ipCallsUnits (ipCallsOf steps) → PublicSentBy m next steps →
      (∀ {k id wire}, ¬ PublicSentSince m next k id wire) →
      ∃ rows : List (PublicStepRow p), rows.map (·.step) = steps ∧ PublicStepRows p rows m seen next ∧
        PublicEndsMade p rows m next) :
    PublicPollMade (T := T) (told := told) p a b m d made e :=
  PublicPollRan.booked (w := fun next => e next ∧ PublicUnasked m next) at_
    (ran.weaken (fun _ h => h) fun _ _ _ h => ⟨h.1, h.2.sent.by_ fun call here => (idle call here).1, h.1, h.2.unasked⟩) chain
    listed (fun next owed h => ⟨keep next owed h.1, keep next owed h.1, h.2.2⟩)
    fun saw ⟨here, unasked⟩ sent => rows saw here unasked (by
      rw [unasked.units, ipCallsUnits_none fun call here => (idle call here).2, List.append_nil]) sent
      (at_.none_sent saw.there saw.follows unasked.units)

/-- A plain step, whose calls send nothing and give IP no unit. -/
theorem PublicPollRan.still_ {steps : List (IpStepMade p.ip p.TransportTurn)} (at_ : PublicPollAt p a m)
    (ran : PublicPollRan (T := T) (told := told) p a b m d fun next => e next ∧ PublicReceived m next)
    (chain : IpCallsRan (ipCallsOf steps) a.ifaceState.stack.ip b.ifaceState.stack.ip)
    (idle : ∀ call ∈ ipCallsOf steps, call.Idle) (listed : made steps)
    (keep : ∀ (next : PublicModel p) owed, e next → e { next with owed := owed })
    (others : ∀ step ∈ steps, step.kind.plain = true := by simp) (came : NoFrameCame d := by exact NoFrameCame.noDevice) :
    PublicPollMade (T := T) (told := told) p a b m d made e :=
  PublicPollMade.weaken (PublicPollRan.idle_ (e := fun next => e next ∧ LinkPlaced m next.linkLog) at_
    (ran.weaken (fun _ h => h) fun _ _ _ h => ⟨⟨h.1, h.2.placed⟩, h.2.toPublicNoneSent⟩) chain idle listed
    (fun next owed h => ⟨keep next owed h.1, h.2⟩) fun saw here unasked units sent unsent =>
      PublicEndsMade.of_plain at_ saw.there saw.follows units unsent others sent (fun call here => (idle call here).1)
        (came.unread saw.device saw.frames) here.2 unasked)
    (fun _ h => h) fun _ _ _ h => h.1

/-- **A step that took a frame.** -/
theorem PublicPollRan.frame_ {frame : Slice U8} {calls : List (IpCallAt p.ip)} (at_ : PublicPollAt p a m)
    (synced : PublicSynced p a m)
    (ran : PublicPollRan (T := T) (told := told) p a b m (· = [.received frame])
      fun next => PublicSynced p b next ∧ PublicReceived m next)
    (chain : IpCallsRan calls a.ifaceState.stack.ip b.ifaceState.stack.ip) (idle : ∀ call ∈ calls, call.Idle) :
    PublicPollMade (T := T) (told := told) p a b m (· = [.received frame])
      (· = [⟨.frame frame ⟨a.ifaceState, a.sockets, b.ifaceState, b.sockets⟩, calls⟩]) (PublicSynced p b) := by
  refine PublicPollMade.weaken (PublicPollRan.idle_ (e := fun next => PublicSynced p b next ∧ LinkPlaced m next.linkLog) at_
    (ran.weaken (fun _ h => h) fun _ _ _ h => ⟨⟨h.1, h.2.placed⟩, h.2.toPublicNoneSent⟩) (by rwa [ipCallsOf_one])
    (by rwa [ipCallsOf_one]) rfl (fun _ _ h => h) fun saw here unasked units sent unsent => ⟨_, rfl, .one saw.follows
      { starts := fun _ is_ => by cases is_
        transport := fun _ is_ => by cases is_
        alone := fun _ is_ => by cases is_
        inside := fun _ is_ => by cases is_
        gave := fun _ is_ => by cases is_
        tcp := fun _ is_ => by cases is_
        settled := fun _ is_ => by cases is_
        sent
        took := ?_
        still := fun plain => by cases plain
        unasked := fun _ => unasked }
      (.inr ⟨⟨_, _, rfl⟩, (arrivals_le_brought saw).trans (by rw [saw.device]; exact Nat.le_refl _)⟩),
      .none units (by rw [saw.follows.ended]; exact List.prefix_append ..) (at_.accepted_grows saw.there saw.follows) unsent
        (by simp)⟩) (fun _ h => h) fun _ _ _ h => h.1
  rintro _ _ ⟨⟩
  exact ⟨⟨a.dev, at_, synced⟩, ⟨b.dev, saw.there, here.1⟩, here.2⟩

/-- A run that leaves IP where it was calls it not at all. -/
theorem PublicPollRan.madeNone (at_ : PublicPollAt p a m)
    (ran : PublicPollRan (T := T) (told := told) p a b m d fun next => e next ∧ PublicBookStill m next)
    (came : NoFrameCame d := by first | exact NoFrameCame.noDevice | exact NoFrameCame.nothing) :
    PublicPollMade (T := T) (told := told) p a b m d (PublicNoSteps p) e := by
  obtain ⟨next, seen, follows, dev, frames, bypass, read, over, limit, quiet, timed, there, here, still⟩ := ran
  exact ⟨[], next, seen, rfl, ⟨follows, dev, frames, bypass, read, over, limit, quiet, timed, there⟩, here,
    by rw [still.owed]; exact .none _, .done follows (came.unread dev frames) still.placed still.sent.sent still.unasked,
    .none (by rw [still.unasked.units]; exact (List.append_nil _).symm) (by rw [follows.ended]; exact List.prefix_append ..)
      (at_.accepted_grows there follows) (at_.none_sent there follows still.unasked.units) (by simp)⟩

theorem PublicPollMade.still (at_ : PublicPollAt p a m) (extra : e m) :
    PublicPollMade p a a m (PublicNoDevice a a) (PublicNoSteps p) e :=
  PublicPollRan.madeNone at_ (.still at_ ⟨extra, .same⟩)

/-! Steps that take no device, and steps that write frames at one clock of the poll. -/

abbrev PublicQuiet (p : PublicProfile) (a b : p.State) (m : PublicModel p)
    (made : List (IpStepMade p.ip p.TransportTurn) → Prop)
    (extra : PublicModel p → Prop) (T : PollClock := pollClock a)
    (told : Prop := SocketsMarked b.sockets) : Prop :=
  PublicPollMade p a b m (PublicNoDevice a b) made extra T told

abbrev PublicSent (p : PublicProfile) (now : fictionet_core.Time) (a b : p.State) (m : PublicModel p)
    (made : List (IpStepMade p.ip p.TransportTurn) → Prop) (extra : PublicModel p → Prop)
    (T : PollClock := pollClock a) (told : Prop := SocketsMarked b.sockets) : Prop :=
  PublicPollMade p a b m (PublicDeviceSent p now a b) made extra T told

theorem PublicQuiet.then (first : PublicQuiet (T := T) (told := told₁) p a b m made₁ e₁)
    (next : ∀ m', m'.base = m.base → PublicPollAt p b m' → e₁ m' →
      PublicQuiet (told := told) p b c m' made₂ e₂)
    (steps : ∀ x y, made₁ x → made₂ y → made (x ++ y))
    (carry : told₁ → SocketsMarked b.sockets ∨ told := by exact .inl) :
    PublicQuiet (T := T) (told := told) p a c m made e₂ :=
  PublicPollMade.then first next (fun _ _ ⟨x, dev⟩ ⟨y, dev'⟩ => ⟨by rw [x, y]; rfl, dev'.trans dev⟩) steps carry

/-- First or last, a run without calls of IP leaves the list. -/
theorem PublicQuiet.thenNone (first : PublicQuiet (T := T) (told := told₁) p a b m made e₁)
    (next : ∀ m', m'.base = m.base → PublicPollAt p b m' → e₁ m' →
      PublicQuiet (told := told) p b c m' (PublicNoSteps p) e₂)
    (carry : told₁ → SocketsMarked b.sockets ∨ told := by exact .inl) :
    PublicQuiet (T := T) (told := told) p a c m made e₂ :=
  PublicQuiet.then first next (fun _ _ h none_ => by rw [show _ = [] from none_, List.append_nil]; exact h) carry

theorem PublicQuiet.noneThen (first : PublicQuiet (T := T) (told := told₁) p a b m (PublicNoSteps p) e₁)
    (next : ∀ m', m'.base = m.base → PublicPollAt p b m' → e₁ m' →
      PublicQuiet (told := told) p b c m' made e₂)
    (carry : told₁ → SocketsMarked b.sockets ∨ told := by exact .inl) :
    PublicQuiet (T := T) (told := told) p a c m made e₂ :=
  PublicQuiet.then first next (fun _ _ none_ h => by rw [show _ = [] from none_]; exact h) carry

variable {now : fictionet_core.Time}

theorem PublicNoDevice.sent {events : List (PublicDeviceEvent p.D)} (none_ : PublicNoDevice a b events) :
    PublicDeviceSent p now a b events := ⟨[], by rw [none_.2]; exact .nil _, none_.1⟩

theorem PublicSent.then (first : PublicSent (T := T) (told := told₁) p now a b m made₁ e₁)
    (next : ∀ m', m'.base = m.base → PublicPollAt p b m' → e₁ m' →
      PublicSent (told := told) p now b c m' made₂ e₂)
    (steps : ∀ x y, made₁ x → made₂ y → made (x ++ y))
    (carry : told₁ → SocketsMarked b.sockets ∨ told := by exact .inl) :
    PublicSent (T := T) (told := told) p now a c m made e₂ := by
  refine PublicPollMade.then first next ?_ steps carry
  rintro x y ⟨w₁, t₁, rfl⟩ ⟨w₂, t₂, rfl⟩
  exact ⟨w₁ ++ w₂, by rw [List.map_append]; exact t₁.append t₂, by rw [List.map_append]⟩

theorem PublicSent.quiet (ran : PublicQuiet (T := T) (told := told) p a b m made e) :
    PublicSent (T := T) (told := told) p now a b m made e :=
  PublicPollMade.weaken ran (fun _ h => h.sent) fun _ _ _ h => h

theorem PublicSent.still (at_ : PublicPollAt p a m) (extra : e m) : PublicSent p now a a m (PublicNoSteps p) e :=
  .quiet (.still at_ extra)

theorem PublicSent.thenNone (first : PublicSent (T := T) (told := told₁) p now a b m made e₁)
    (next : ∀ m', m'.base = m.base → PublicPollAt p b m' → e₁ m' →
      PublicSent (told := told) p now b c m' (PublicNoSteps p) e₂)
    (carry : told₁ → SocketsMarked b.sockets ∨ told := by exact .inl) :
    PublicSent (T := T) (told := told) p now a c m made e₂ :=
  PublicSent.then first next (fun _ _ h none_ => by rw [show _ = [] from none_, List.append_nil]; exact h) carry

theorem PublicSent.noneThen (first : PublicSent (T := T) (told := told₁) p now a b m (PublicNoSteps p) e₁)
    (next : ∀ m', m'.base = m.base → PublicPollAt p b m' → e₁ m' →
      PublicSent (told := told) p now b c m' made e₂)
    (carry : told₁ → SocketsMarked b.sockets ∨ told := by exact .inl) :
    PublicSent (T := T) (told := told) p now a c m made e₂ :=
  PublicSent.then first next (fun _ _ none_ h => by rw [show _ = [] from none_]; exact h) carry

end StackGlue.Poll
