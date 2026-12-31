import IpLayer.Lemmas.Id4.CountedDraws
import IpLayer.Lemmas.SpecFields.StepAnyIds4
import RfcFormIpHostDraws4Places

/-! # What a step of the host does to its counters of IPv4 Identifications

`Ids4` is what the host keeps about them: its counters, the time that holds them all, and its clock. `Ids4.Step` says
what an event does to it: a datagram sent draws and leaves, a message that becomes owed draws and waits, one that `out`
gives to the link is held to the end of its lifetime, and every other event keeps the counters. With it, a step keeps
what the counters owe to the datagrams drawn (`Ids4.Counted.step`), which is read over the record of draws of the
rules (`Draws4`). -/

set_option autoImplicit false

namespace FictionetSpec.Ip.Host.Whole

/-- The counters of a host, each the time it is held until and its next Identification, the time `left` that holds them
all, and the host's clock. -/
structure Ids4 where
  counters : Nat → Nat × Nat
  left : Nat
  now : Nat

/-- The frames `owe` became owed: none of them draws from a counter, or the first alone does: the others are the rest of
its fragments. `waits` is that others waited then. -/
def Ids4.Owes (cap : Nat) (counter : BitVec 32 → BitVec 32 → Nat → Nat) (ch : Choices) (waits : Prop) (i i' : Ids4)
    (owe : List StackBoundary.Frame) : Prop :=
  (i'.counters = i.counters ∧ ∀ f ∈ owe, ∀ d, owedDatagram4 ch f = some d → Ipv4Atomic d) ∨
    i'.now < cap ∧ ∃ f more d, owe = f :: more ∧ owedDatagram4 ch f = some d ∧
      (∀ g ∈ more, ∀ e, owedDatagram4 ch g = some e → Ipv4Atomic e) ∧
          Ipv4IdDrawn counter i'.now i.left waits i.counters i'.counters d

/-- What the event `e`, which put `added` on the list of IPv4 datagrams sent, does to the counters. `waits` is that
messages were owed before it. -/
def Ids4.Step (cap : Nat) (counter : BitVec 32 → BitVec 32 → Nat → Nat) (ch : Choices) (waits : Prop)
    (added : List (Nat × Nat × Ipv4Datagram)) (e : Ev) (i i' : Ids4) : Prop :=
  i.now ≤ i'.now ∧
    match e with
    | .send4 .. => i'.left = i.left ∧ ((added = [] ∧ i'.counters = i.counters) ∨
        ∃ life d, added = [(i'.now, life, d)] ∧ 0 < life ∧ (¬ Ipv4Atomic d → i'.now < cap) ∧
          Ipv4IdDrawn counter i'.now i.left waits i.counters i'.counters d ∧
          (¬ Ipv4Atomic d → min (i'.now + life) cap ≤ (i'.counters (ipv4IdCounterOf counter d)).1))
    | .out .. => i'.counters = i.counters ∧ i.left ≤ i'.left ∧
        ∀ t life d, (t, life, d) ∈ added → t = i'.now ∧ 0 < life ∧ min (t + life) cap ≤ i'.left
    | e => i'.left = i.left ∧ i.Owes cap counter ch waits i' e.owes

/-- The counters stay, and the clock does not go back. -/
structure Ids4.Idle (i i' : Ids4) : Prop where
  now : i.now ≤ i'.now
  counters : i'.counters = i.counters
  left : i'.left = i.left

theorem Ids4.Idle.refl (i : Ids4) : i.Idle i := ⟨le_rfl, rfl, rfl⟩

theorem Ids4.Idle.trans {i₁ i₂ i₃ : Ids4} (one : i₁.Idle i₂) (two : i₂.Idle i₃) : i₁.Idle i₃ :=
  ⟨one.now.trans two.now, two.counters.trans one.counters, two.left.trans one.left⟩

/-- An event that owes no message and lets none leave. -/
def Ev.Silent4 : Ev → Prop
  | .send4 .. | .out .. => False
  | e => e.owes = []

/-- A message that leaves at the clock's time holds the counters to the end of its lifetime. -/
theorem Ids4.Step.out {cap : Nat} {counter : BitVec 32 → BitVec 32 → Nat → Nat} {ch : Choices} {i i' : Ids4}
    {cfg : HostConfig} {q q' : State} {f : StackBoundary.Frame} {waits : Prop}
    (step : StepAnyIds4 cfg ch q (.out i'.now f) q') (alive : 0 < cfg.mdl) (later : i.now ≤ i'.now)
    (same : i'.counters = i.counters) (more : i.left ≤ i'.left)
    (held : min (i'.now + cfg.mdl) cap ≤ i'.left) :
    i.Step cap counter ch waits (q'.sent4.drop q.sent4.length) (.out i'.now f) i' := by
  refine ⟨later, same, more, ?_⟩
  obtain ⟨s, ⟨_, _, -, -, -, -, -, -, rest⟩, added⟩ := step
  rw [added, List.drop_left]
  split at rest
  · cases congrArg State.sent4 rest; simp
  · obtain ⟨d, -, -, rest⟩ := rest
    obtain rfl := congrArg State.sent4 rest
    intro t life e member
    dsimp only at member
    split at member
    · obtain ⟨rfl, rfl, -⟩ : t = i'.now ∧ life = cfg.mdl ∧ e = d := by simpa using member
      exact ⟨rfl, alive, held⟩
    · simp at member

/-- What the counters `i` owe to the datagrams of the record `a`. -/
abbrev Ids4.Counted (cap : Nat) (counter : BitVec 32 → BitVec 32 → Nat → Nat) (i : Ids4) (a : Draws4) : Prop :=
  Ipv4IdCountedDraws cap counter i.now i.counters i.left a.drawn a.waiting a.sent

variable {cap : Nat} {counter : BitVec 32 → BitVec 32 → Nat → Nat} {ch : Choices} {i i' : Ids4} {a : Draws4}

/-- An event that owes no message and lets none leave keeps the counters. -/
theorem Ids4.Step.silent {waits : Prop} {added : List (Nat × Nat × Ipv4Datagram)} {e : Ev} (silent : e.Silent4)
    (idle : i.Idle i') : i.Step cap counter ch waits added e i' := by
  refine ⟨idle.now, ?_⟩
  cases e <;> first
    | exact silent.elim
    | exact ⟨idle.left, .inl ⟨idle.counters, fun f m => absurd m (by rw [silent]; exact List.not_mem_nil)⟩⟩

/-- Messages none of which draws from a counter become owed. -/
private theorem counted_owe_atomic (owe : List StackBoundary.Frame)
    (atomic : ∀ f ∈ owe, ∀ d, owedDatagram4 ch f = some d → Ipv4Atomic d) :
    ∀ {a : Draws4}, i.Counted cap counter a → i.Counted cap counter (a.owe ch owe) := by
  induction owe with
  | nil => exact id
  | cons f owe ih =>
    intro a h
    refine ih (fun g m => atomic g (List.mem_cons_of_mem _ m)) (a := a.oweOne ch f) ?_
    unfold Draws4.oweOne
    split
    · rename_i d is
      have none_ := atomic f List.mem_cons_self d is
      exact h.owe (waits := True) (fun _ _ => trivial) (absurd none_) (.of_atomic none_)
    · exact h.oweNone

/-- A message that draws from no counter leaves at once. -/
theorem Ids4.Counted.sendAtomic {f : StackBoundary.Frame} {life : Nat} (h : i.Counted cap counter a)
    (atomic : ∀ d, owedDatagram4 ch f = some d → Ipv4Atomic d) (alive : 0 < life) :
    i.Counted cap counter (a.send ((owedDatagram4 ch f).toList.map fun d => (i.now, life, d))) := by
  cases is : owedDatagram4 ch f with
  | none => exact h
  | some d =>
    exact h.send (waits := True) (fun _ _ => trivial) (absurd (atomic d is)) (.of_atomic (atomic d is)) alive
      (absurd (atomic d is))

/-- Messages become owed. -/
theorem Ids4.Owes.counted {waits : Prop} {owe : List StackBoundary.Frame} (o : i.Owes cap counter ch waits i' owe)
    (later : i.now ≤ i'.now) (left : i'.left = i.left) (queued : ∀ p, some p ∈ a.waiting → waits)
    (h : i.Counted cap counter a) : i'.Counted cap counter (a.owe ch owe) := by
  have h := h.advance later
  rw [← left] at h
  rcases o with ⟨same, atomic⟩ | ⟨early, f, more, d, rfl, is, atomic, draw⟩
  · rw [← same] at h
    exact counted_owe_atomic owe atomic h
  · have h := h.owe queued (fun _ => early) (left ▸ draw)
    refine counted_owe_atomic more atomic (a := a.oweOne ch f) ?_
    simpa only [Ids4.Counted, Draws4.oweOne, is] using h

/-- The places kept of the messages that wait are some of them, in order. -/
theorem kept_sublist (P : StackBoundary.Frame × Option Nat → Bool) :
    ∀ (owed : List StackBoundary.Frame) (waiting : List (Option Nat)),
      (((owed.zip waiting).filter P).map (·.2)).Sublist waiting
  | [], _ => by simp
  | _ :: _, [] => by simp
  | f :: owed, w :: waiting => by
      have ih := kept_sublist P owed waiting
      by_cases keep : P (f, w) = true
      · simpa [List.filter_cons, keep] using ih
      · simpa [List.filter_cons, keep] using ih.cons w

theorem eachWaiting_sublist (stays : Bool → StackBoundary.Frame → Prop) (owed : List StackBoundary.Frame)
    (waiting : List (Option Nat)) : (eachWaiting stays owed waiting).Sublist waiting := by
  conv_rhs => rw [← List.take_append_drop (owed.takeWhile laterFragment).length waiting]
  exact (kept_sublist _ _ _).append (kept_sublist _ _ _)

/-- What `out` adds to the datagrams sent is the message at the front of those owed, when it is an IPv4 one. -/
theorem sent_of_out {H : Hosts} {ch : Choices} {q q₁ : State} {now : Nat} {f : StackBoundary.Frame}
    (step : HostStep H ch { q with sent4 := [] } (.out now f) q₁) :
    (∃ rest, q.owed = f :: rest) ∧ q₁.sent4 = (owedDatagram4 ch f).toList.map fun d => (now, (H.now q).mdl, d) := by
  obtain ⟨rest, _, queue, -, -, -, -, -, left⟩ := step
  refine ⟨⟨rest, queue⟩, ?_⟩
  split at left
  · rename_i six
    subst left
    simp [owedDatagram4, six]
  · rename_i four
    obtain ⟨d, is, -, rfl⟩ := left
    simp only [owedDatagram4, four, is]
    split <;> simp [Hosts.now]

/-- A message with the place `w` leaves, and the places `mid` are forgotten. -/
theorem Ids4.Counted.leaves {waits : Prop} {before mid after : List (Option Nat)} {w : Option Nat} {now : Nat}
    {f : StackBoundary.Frame}
    {added : List (Nat × Nat × Ipv4Datagram)} (h : i.Counted cap counter a) (waiting : a.waiting = before ++ w :: (mid ++ after))
    (one : added.length ≤ 1) (ids : i.Step cap counter ch waits added (.out now f) i') :
    i'.Counted cap counter ({ a with waiting := w :: (before ++ after) }.out added) := by
  obtain ⟨later, same, more, each⟩ := ids
  have h := h.advance later
  rw [← same, waiting] at h
  have kept : (before ++ after).Sublist (before ++ (mid ++ after)) := (List.sublist_append_right mid after).append_left before
  have none_ := (h.forget (kept.trans ((List.sublist_cons_self w _).append_left before))).hold more
  match w, added with
  | none, _ => simpa [Ids4.Counted, Draws4.out] using none_
  | some _, [] => simpa [Ids4.Counted, Draws4.out] using none_
  | some _, [(t, life, d)] =>
    obtain ⟨rfl, alive, held⟩ := each t life d (.head _)
    simpa [Ids4.Counted, Draws4.out] using (h.leave alive more fun _ _ _ => held.trans (le_max_right _ _)).forget kept

/-- An owed message leaves at the place of its own draw. -/
theorem Ids4.Counted.out {q : State} {now life : Nat} {f : StackBoundary.Frame} {rest : List StackBoundary.Frame}
    {waits : Prop} (h : i.Counted cap counter a) (places : Places4 ch q a) (queue : q.owed = f :: rest)
    (ids : i.Step cap counter ch waits ((owedDatagram4 ch f).toList.map fun d => (now, life, d)) (.out now f) i') :
    i'.Counted cap counter (a.out ((owedDatagram4 ch f).toList.map fun d => (now, life, d))) := by
  unfold Places4 at places
  rw [queue] at places
  obtain ⟨w, waiting, -, -, waits⟩ := List.forall₂_cons_left_iff.1 places
  rw [show a = { a with waiting := w :: ([] ++ waiting) } by cases a; cases waits; rfl]
  exact h.leaves (mid := []) waits (by cases owedDatagram4 ch f <;> simp) ids

/-- A step keeps what the counters owe to the datagrams drawn. -/
theorem Ids4.Counted.step {H : Hosts} {q q' : State} {e : Ev} (h : i.Counted cap counter a)
    (places : Places4 ch q a) (step : HostStepAnyIds4 H ch q e q')
    (ids : i.Step cap counter ch (q.owed ≠ []) (q'.sent4.drop q.sent4.length) e i') :
    i'.Counted cap counter (a.next H ch q e q') := by
  have queued : ∀ p, some p ∈ a.waiting → q.owed ≠ [] := by
    rintro p m none_
    unfold Places4 at places
    rw [none_, List.forall₂_nil_left_iff] at places
    simp [places] at m
  obtain ⟨later, ids⟩ := ids
  have forget : ∀ {kept : List (Option Nat)}, kept.Sublist a.waiting → i'.left = i.left →
      i.Owes cap counter ch (q.owed ≠ []) i' [] → i'.Counted cap counter { a with waiting := kept } := by
    intro kept sub left owes
    exact (owes.counted later left queued h).forget sub
  cases e with
  | send4 now clockMs req r frames u =>
    obtain ⟨left, ⟨none_, same⟩ | ⟨life, d, one, alive, early, draw, held⟩⟩ := ids
    · simp only [Draws4.next, none_]
      have h := h.advance later
      rwa [← left, ← same] at h
    · simp only [Draws4.next, one]
      have h := h.advance later
      rw [← left] at h
      exact h.send queued early (left ▸ draw) alive held
  | out now f =>
    obtain ⟨q₁, s, rfl⟩ := step
    obtain ⟨⟨_, queue⟩, sent⟩ := sent_of_out s
    simp only [Draws4.next, List.drop_left, sent] at ids ⊢
    exact h.out (waits := q.owed ≠ []) places queue ⟨later, ids⟩
  | outUnsent f why => exact forget (List.drop_sublist _ _) ids.1 ids.2
  | outTooBig now f => exact forget (List.drop_sublist _ _) ids.1 ids.2
  | linkUnreachable nextHop => exact forget (kept_sublist _ _ _) ids.1 ids.2
  | linkMtu l =>
    simp only [Draws4.next]
    split
    · exact forget (List.Sublist.refl _) ids.1 ids.2
    · exact forget (eachWaiting_sublist _ _ _) ids.1 ids.2
  | linkAddress r =>
    simp only [Draws4.next]
    split
    · exact forget (List.Sublist.refl _) ids.1 ids.2
    · exact forget (eachWaiting_sublist _ _ _) ids.1 ids.2
  | setGateway4 gateway learned => exact forget (eachWaiting_sublist _ _ _) ids.1 ids.2
  | _ => exact ids.2.counted later ids.1 queued h

end FictionetSpec.Ip.Host.Whole
