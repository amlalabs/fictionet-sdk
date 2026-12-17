import StackProofs.Top.Glue.PollPublicPollJoinUnits
import StackProofs.Top.Glue.PollNetTraceIpBook
import StackProofs.Top.Glue.PollNetTraceIpEgressRan

/-! # Steps of a poll, with the calls of IP they made

A run of native steps moves the model, and it made one list of calls of IP. Here both go
together: the book of the owed messages goes on by the calls of that very list, the messages
IP's log sent in the run are those these calls sent, in order, and the units and the datagrams that
ended as sent are those of its steps. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile}

/-- IP's log went on, and the owed messages it sent since are those of the calls of `steps`. -/
def PublicSentBy (m next : PublicModel p) (steps : List (IpStepMade p.R p.MB p.UdpTurn)) : Prop :=
  ipOwedOutputs next.ipLog = ipOwedOutputs m.ipLog ++ ipCallsSent (ipCallsOf steps)

/-- Native steps from `a` to `b` at the model `m`, as `PublicPollRan` says. They made the list of
steps of IP that `made` describes, and the model went along it, with one row for each step. -/
def PublicPollMade (p : PublicProfile) (a b : p.State) (m : PublicModel p)
    (device : List (PublicDeviceEvent p.D) → Prop) (made : List (IpStepMade p.R p.MB p.UdpTurn) → Prop)
    (extra : PublicModel p → Prop) : Prop :=
  ∃ rows : List (PublicStepRow p), ∃ next seen, made (rows.map (·.step)) ∧ PublicPollSeen p a b m device next seen ∧
    extra next ∧ PublicStepsMade p rows m seen next

/-- No step that can call IP. -/
abbrev PublicNoSteps (p : PublicProfile) (steps : List (IpStepMade p.R p.MB p.UdpTurn)) : Prop := steps = []

variable {a b c : p.State} {m : PublicModel p} {d d₁ d₂ : List (PublicDeviceEvent p.D) → Prop}
  {made made₁ made₂ : List (IpStepMade p.R p.MB p.UdpTurn) → Prop} {e e₁ e₂ : PublicModel p → Prop}

theorem PublicPollMade.then (first : PublicPollMade p a b m d₁ made₁ e₁)
    (next : ∀ m', m'.base = m.base → PublicPollAt p b m' → e₁ m' → PublicPollMade p b c m' d₂ made₂ e₂)
    (device : ∀ x y, d₁ x → d₂ y → d (x ++ y)) (steps : ∀ x y, made₁ x → made₂ y → made (x ++ y)) :
    PublicPollMade p a c m d made e₂ := by
  obtain ⟨x, mid, _, madeX, seenX, here, stepsX⟩ := first
  obtain ⟨y, last, _, madeY, seenY, there, stepsY⟩ := next mid seenX.follows.base seenX.there here
  exact ⟨x ++ y, last, _, by rw [List.map_append]; exact steps _ _ madeX madeY, seenX.trans seenY device, there,
    stepsX.trans stepsY⟩

theorem PublicPollMade.weaken (ran : PublicPollMade p a b m d₁ made e₁) (device : ∀ x, d₁ x → d x)
    (extra : ∀ next, next.base = m.base → PublicPollAt p b next → e₁ next → e next) :
    PublicPollMade p a b m d made e :=
  let ⟨rows, next, seen, listed, saw, here, steps⟩ := ran
  ⟨rows, next, seen, listed, { saw with device := device _ saw.device }, extra next saw.follows.base saw.there here, steps⟩

theorem PublicPollMade.map (ran : PublicPollMade p a b m d made₁ e) (steps : ∀ x, made₁ x → made x) :
    PublicPollMade p a b m d made e :=
  let ⟨rows, next, seen, listed, more⟩ := ran
  ⟨rows, next, seen, steps _ listed, more⟩

/-- **A step that ran the calls of its list.** The model takes the book those calls leave. `w` is what
the law says of the units and the ends, and `rows` makes the rows of it, at the model with that book. -/
theorem PublicPollRan.booked {steps : List (IpStepMade p.R p.MB p.UdpTurn)} {w : PublicModel p → Prop} (at_ : PublicPollAt p a m)
    (ran : PublicPollRan p a b m d fun next => e next ∧ PublicSentBy m next steps ∧ w next)
    (chain : IpCallsRan (ipCallsOf steps) a.ifaceState.stack.ip b.ifaceState.stack.ip)
    (fits : ∀ call ∈ ipCallsOf steps, call.Fits) (listed : made steps)
    (keep : ∀ (next : PublicModel p) owed, e next ∧ w next → e { next with owed := owed } ∧ w { next with owed := owed })
    (rows : ∀ {next seen}, PublicPollAt p b next → m.Follows seen next → w next →
      ∃ rows : List (PublicStepRow p), rows.map (·.step) = steps ∧ PublicStepRows p rows m seen next ∧
        PublicEndsMade p rows m next) : PublicPollMade p a b m d made e := by
  obtain ⟨next, seen, follows, dev, frames, bypass, read, over, limit, there, here, sent, units⟩ := ran
  have layer := at_.lower.owed.layer
  obtain ⟨book, calls, last, sent'⟩ := chain.book fits at_.lower.owed.here
  let owed : IpOwedPoint p.R p.MB := ⟨b.ifaceState.stack.ip, book⟩
  have ranBy : IpStepsRan steps m.owed owed := by
    refine ⟨?_, ?_, sent'⟩ <;> rwa [layer]
  have lower : PublicLowerReached p b.ifaceState { next with owed := owed } := { there.lower with
    owed := ⟨rfl, last, sent'.trans ((congrArg (· ++ _) at_.lower.owed.sent).trans sent.symm)⟩ }
  have reached : PublicPollAt p b { next with owed := owed } :=
    ⟨lower, there.tcp, { there.udp with }, { there.crossed with }, there.synced⟩
  have follows' : m.Follows seen { next with owed := owed } := { follows with owed := ⟨_, ranBy.book⟩ }
  obtain ⟨extra, kept⟩ := keep next owed ⟨here, units⟩
  obtain ⟨rows, same, models, ends⟩ := rows reached follows' kept
  exact ⟨rows, _, seen, by rw [same]; exact listed, ⟨follows', dev, frames, bypass, read, over, limit, reached⟩, extra,
    by rw [same]; exact ranBy, models, ends⟩

/-- A step whose calls send nothing and give IP no unit. It is not UDP's. -/
theorem PublicPollRan.still_ {steps : List (IpStepMade p.R p.MB p.UdpTurn)} (at_ : PublicPollAt p a m)
    (ran : PublicPollRan p a b m d fun next => e next ∧ PublicNoneSent m next)
    (chain : IpCallsRan (ipCallsOf steps) a.ifaceState.stack.ip b.ifaceState.stack.ip)
    (idle : ∀ call ∈ ipCallsOf steps, call.Idle) (listed : made steps)
    (keep : ∀ (next : PublicModel p) owed, e next → e { next with owed := owed })
    (others : ∀ step ∈ steps, ∀ turn, step.kind ≠ .udp turn := by simp) : PublicPollMade p a b m d made e :=
  PublicPollRan.booked (w := fun next => next.transportUnits = m.transportUnits) at_
    (ran.weaken (fun _ h => h) fun _ _ _ h => ⟨h.1, by
      unfold PublicSentBy; rw [ipCallsSent_still fun call here => (idle call here).1, List.append_nil]; exact h.2.sent,
      h.2.units⟩) chain (fun call here => (idle call here).1.1) listed (fun next owed h => ⟨keep next owed h.1, h.2⟩)
    fun there follows units => PublicEndsMade.of_plain at_ there follows (by
      rw [units, ipCallsUnits_none fun call here => (idle call here).2, List.append_nil])
      (at_.none_sent there follows units) others

/-- A run that keeps the book calls IP not at all. -/
theorem PublicPollRan.madeNone (at_ : PublicPollAt p a m)
    (ran : PublicPollRan p a b m d fun next => e next ∧ PublicBookStill m next) :
    PublicPollMade p a b m d (PublicNoSteps p) e := by
  obtain ⟨next, seen, follows, dev, frames, bypass, read, over, limit, there, here, still⟩ := ran
  exact ⟨[], next, seen, rfl, ⟨follows, dev, frames, bypass, read, over, limit, there⟩, here,
    by rw [still.owed]; exact .none _, .done follows,
    .none (by rw [still.units]; exact (List.append_nil _).symm) (by rw [follows.ended]; exact List.prefix_append ..)
      (at_.accepted_grows there follows) (at_.none_sent there follows still.units) (by simp)⟩

theorem PublicPollMade.still (at_ : PublicPollAt p a m) (extra : e m) :
    PublicPollMade p a a m (PublicNoDevice a a) (PublicNoSteps p) e :=
  PublicPollRan.madeNone at_ (.still at_ ⟨extra, rfl, rfl⟩)

/-! Steps that take no device, and steps that write frames at one clock of the poll. -/

abbrev PublicQuiet (p : PublicProfile) (a b : p.State) (m : PublicModel p) (made : List (IpStepMade p.R p.MB p.UdpTurn) → Prop)
    (extra : PublicModel p → Prop) : Prop := PublicPollMade p a b m (PublicNoDevice a b) made extra

abbrev PublicSent (p : PublicProfile) (now : time.Instant) (a b : p.State) (m : PublicModel p)
    (made : List (IpStepMade p.R p.MB p.UdpTurn) → Prop) (extra : PublicModel p → Prop) : Prop :=
  PublicPollMade p a b m (PublicDeviceSent p now a b) made extra

theorem PublicQuiet.then (first : PublicQuiet p a b m made₁ e₁)
    (next : ∀ m', m'.base = m.base → PublicPollAt p b m' → e₁ m' → PublicQuiet p b c m' made₂ e₂)
    (steps : ∀ x y, made₁ x → made₂ y → made (x ++ y)) : PublicQuiet p a c m made e₂ :=
  PublicPollMade.then first next (fun _ _ ⟨x, dev⟩ ⟨y, dev'⟩ => ⟨by rw [x, y]; rfl, dev'.trans dev⟩) steps

/-- First or last, a run without calls of IP leaves the list. -/
theorem PublicQuiet.thenNone (first : PublicQuiet p a b m made e₁)
    (next : ∀ m', m'.base = m.base → PublicPollAt p b m' → e₁ m' → PublicQuiet p b c m' (PublicNoSteps p) e₂) :
    PublicQuiet p a c m made e₂ :=
  PublicQuiet.then first next fun _ _ h none_ => by rw [show _ = [] from none_, List.append_nil]; exact h

theorem PublicQuiet.noneThen (first : PublicQuiet p a b m (PublicNoSteps p) e₁)
    (next : ∀ m', m'.base = m.base → PublicPollAt p b m' → e₁ m' → PublicQuiet p b c m' made e₂) :
    PublicQuiet p a c m made e₂ :=
  PublicQuiet.then first next fun _ _ none_ h => by rw [show _ = [] from none_]; exact h

variable {now : time.Instant}

theorem PublicNoDevice.sent {events : List (PublicDeviceEvent p.D)} (none_ : PublicNoDevice a b events) :
    PublicDeviceSent p now a b events := ⟨[], by rw [none_.2]; exact .nil _, none_.1⟩

theorem PublicSent.then (first : PublicSent p now a b m made₁ e₁)
    (next : ∀ m', m'.base = m.base → PublicPollAt p b m' → e₁ m' → PublicSent p now b c m' made₂ e₂)
    (steps : ∀ x y, made₁ x → made₂ y → made (x ++ y)) : PublicSent p now a c m made e₂ := by
  refine PublicPollMade.then first next ?_ steps
  rintro x y ⟨w₁, t₁, rfl⟩ ⟨w₂, t₂, rfl⟩
  exact ⟨w₁ ++ w₂, by rw [List.map_append]; exact t₁.append t₂, by rw [List.map_append]⟩

theorem PublicSent.quiet (ran : PublicQuiet p a b m made e) : PublicSent p now a b m made e :=
  PublicPollMade.weaken ran (fun _ h => h.sent) fun _ _ _ h => h

theorem PublicSent.still (at_ : PublicPollAt p a m) (extra : e m) : PublicSent p now a a m (PublicNoSteps p) e :=
  .quiet (.still at_ extra)

theorem PublicSent.thenNone (first : PublicSent p now a b m made e₁)
    (next : ∀ m', m'.base = m.base → PublicPollAt p b m' → e₁ m' → PublicSent p now b c m' (PublicNoSteps p) e₂) :
    PublicSent p now a c m made e₂ :=
  PublicSent.then first next fun _ _ h none_ => by rw [show _ = [] from none_, List.append_nil]; exact h

theorem PublicSent.noneThen (first : PublicSent p now a b m (PublicNoSteps p) e₁)
    (next : ∀ m', m'.base = m.base → PublicPollAt p b m' → e₁ m' → PublicSent p now b c m' made e₂) :
    PublicSent p now a c m made e₂ :=
  PublicSent.then first next fun _ _ none_ h => by rw [show _ = [] from none_]; exact h

end StackGlue.Poll
