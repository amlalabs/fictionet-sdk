module
public import TowerCourse
public import NetworkSpec
@[expose] public section

/-! # A toy two-layer stack on the network's packets

Two small machines under `Spec.stack`.

* `link`, the lower machine, faces the network spec. From below it takes the
  packets the network delivers at its port (`NetworkSpec.Packet`) and queues
  their bytes to go up. From above it takes byte strings and queues them to
  go down, to be offered to the network. It has no timer.
* `sender msg`, the upper machine, holds one deadline. A step at or after the
  deadline queues `msg` to go down and clears the deadline.

The sender's deadline is an inner wake: the pair's wake is the earlier of the
two machines' wakes, and nothing reaches the sender but a step of the pair.

`toy_sent`: in a fair course of the pair, from a moment at which the sender is
armed, `msg` has not been given down to the network, and later it has. The
proof is `stack_serves` for the deadline, then `rest_after` for the item the
sender queued, then the driver's pulls (`Fair.down`) for the link's queue.
The hand-off from the bottom outlet into `NetworkSpec.step` is the network
delivery unit's (N1) and is not repeated here. -/

open Aeneas.Std

namespace Machines.TowerToy

open NetworkSpec (Packet Bytes)

def natRank : Rank Nat := ⟨(· < ·), Nat.lt_wfRel.wf, Nat.lt_trans⟩

theorem nat_falls {p : Prop} {x y : Nat} (le : x ≤ y) (lt : p → x < y) : natRank.Falls p x y :=
  ⟨Nat.lt_or_eq_of_le le, lt⟩

theorem nonempty {α : Type} (xs : List α) :
    (xs ≠ [] ↔ 0 < xs.length) ∧ ((!xs.isEmpty) = true ↔ 0 < xs.length) := by
  cases xs <;> simp

/-! ## Outlets -/

/-- A queue as an outlet: a pull gives its head, if any. -/
def queueOutlet {S T : Type} (get : S → List T) (pop : S → T → List T → S)
    (popped : ∀ s x rest, get (pop s x rest) = rest) : Outlet S T where
  K := Nat
  rank := natRank
  measure s := (get s).length
  give s o s' := (get s = [] ∧ o = none ∧ s' = s) ∨
    ∃ x rest, get s = x :: rest ∧ o = some x ∧ s' = pop s x rest
  holds s := get s ≠ []
  some_lt := by
    rintro s _ x (⟨-, h, -⟩ | ⟨y, rest, e, -, rfl⟩)
    · cases h
    · show (get (pop s y rest)).length < (get s).length
      rw [popped, e]
      simp
  some_holds := by
    rintro s _ x (⟨-, h, -⟩ | ⟨y, rest, e, -, -⟩)
    · cases h
    · rw [e]
      simp
  none_same := by
    rintro s _ (⟨e, -, rfl⟩ | ⟨y, rest, -, h, -⟩)
    · exact ⟨fun h => h e, rfl⟩
    · cases h

/-- A run of pulls of a queue shortens it by the items it gave, and leaves
what a pop leaves. -/
theorem queue_gives {S T α : Type} {get : S → List T} {pop : S → T → List T → S}
    {popped : ∀ s x rest, get (pop s x rest) = rest} (other : S → α)
    {s s' : S} {ts : List T} (h : Gives (queueOutlet get pop popped).give s ts s')
    (keep : ∀ s x rest, other (pop s x rest) = other s) :
    (get s').length + ts.length = (get s).length ∧ other s' = other s := by
  induction h with
  | nil => exact ⟨by simp, rfl⟩
  | some hg _ ih =>
    rcases hg with ⟨-, h, -⟩ | ⟨y, rest, e, h, rfl⟩
    · cases h
    · cases h
      obtain ⟨l, o⟩ := ih
      rw [popped] at l
      rw [keep] at o
      refine ⟨?_, o⟩
      rw [e]
      simp only [List.length_cons]
      omega
  | none hg _ ih =>
    rcases hg with ⟨-, -, rfl⟩ | ⟨y, rest, -, h, -⟩
    · exact ih
    · cases h

/-- An outlet that never holds an item. -/
def nothingOutlet {S T : Type} : Outlet S T where
  K := Nat
  rank := natRank
  measure _ := 0
  give s o s' := o = none ∧ s' = s
  holds _ := False
  some_lt := by
    rintro s _ x ⟨h, -⟩
    cases h
  some_holds := by
    rintro s _ x ⟨h, -⟩
    cases h
  none_same := by
    rintro s _ ⟨-, rfl⟩
    exact ⟨id, rfl⟩

/-! ## The lower machine -/

structure Link where
  trace : Trace Packet Bytes Bytes Bytes
  inbox : List Bytes
  outbox : List Bytes

def Link.popIn (l : Link) (x : Bytes) (rest : List Bytes) : Link :=
  { l with inbox := rest, trace := { l.trace with up := l.trace.up ++ [x] } }

def Link.popOut (l : Link) (x : Bytes) (rest : List Bytes) : Link :=
  { l with outbox := rest, trace := { l.trace with down := l.trace.down ++ [x] } }

/-- Every byte string taken from above is still queued or was given down,
and everything queued or given down was taken from above. -/
def Link.Inv (l : Link) : Prop :=
  (∀ x ∈ l.trace.above, x ∈ l.outbox ∨ x ∈ l.trace.down) ∧
    (∀ x ∈ l.outbox, x ∈ l.trace.above) ∧ (∀ x ∈ l.trace.down, x ∈ l.trace.above)

def link : Spec Link Packet Bytes Bytes Bytes where
  init l := l = ⟨⟨[], [], [], []⟩, [], []⟩
  Inv := Link.Inv
  takeBelow l _ xs did l' := did = !xs.isEmpty ∧
    l' = { l with inbox := l.inbox ++ xs.map Packet.bytes
                  trace := { l.trace with below := l.trace.below ++ xs } }
  takeAbove l _ ws did l' := did = !ws.isEmpty ∧
    l' = { l with outbox := l.outbox ++ ws, trace := { l.trace with above := l.trace.above ++ ws } }
  roomBelow _ _ := True
  roomAbove _ _ := True
  wake _ := none
  spent _ := False
  up := queueOutlet Link.inbox Link.popIn (fun _ _ _ => rfl)
  down := queueOutlet Link.outbox Link.popOut (fun _ _ _ => rfl)
  trace l := l.trace
  AssumesBelow _ := True
  AssumesAbove _ := True
  GuaranteesUp _ := True
  GuaranteesDown _ := True

theorem link_laws : link.Laws where
  init_trace := by
    rintro a rfl
    rfl
  takeBelow := by
    rintro a now xs did a' ⟨-, rfl⟩
    rfl
  takeAbove := by
    rintro a now ws did a' ⟨-, rfl⟩
    rfl
  giveUp := by
    rintro a o a' (⟨-, rfl, rfl⟩ | ⟨x, rest, -, rfl, rfl⟩)
    · simp [link]
    · rfl
  giveDown := by
    rintro a o a' (⟨-, rfl, rfl⟩ | ⟨x, rest, -, rfl, rfl⟩)
    · simp [link]
    · rfl
  inv_init := by
    rintro a rfl
    simp [link, Link.Inv]
  inv_takeBelow := by
    rintro a now xs did a' i ⟨-, rfl⟩
    exact i
  inv_takeAbove := by
    rintro a now ws did a' ⟨h₁, h₂, h₃⟩ ⟨-, rfl⟩
    refine ⟨fun x hx => ?_, fun x hx => ?_, fun x hx => ?_⟩
    · rcases List.mem_append.mp hx with hx | hx
      · rcases h₁ x hx with h | h
        · exact Or.inl (List.mem_append_left _ h)
        · exact Or.inr h
      · exact Or.inl (List.mem_append_right _ hx)
    · rcases List.mem_append.mp hx with hx | hx
      · exact List.mem_append_left _ (h₂ x hx)
      · exact List.mem_append_right _ hx
    · exact List.mem_append_left _ (h₃ x hx)
  inv_giveUp := by
    rintro a o a' i (⟨-, -, rfl⟩ | ⟨x, rest, -, -, rfl⟩)
    · exact i
    · exact i
  inv_giveDown := by
    rintro a o a' ⟨h₁, h₂, h₃⟩ (⟨-, -, rfl⟩ | ⟨x, rest, e, -, rfl⟩)
    · exact ⟨h₁, h₂, h₃⟩
    · show Link.Inv (a.popOut x rest)
      simp only [Link.Inv, Link.popOut]
      rw [e] at h₁ h₂
      refine ⟨fun y hy => ?_, fun y hy => h₂ y (List.mem_cons_of_mem x hy), fun y hy => ?_⟩
      · rcases h₁ y hy with h | h
        · rcases List.mem_cons.mp h with rfl | h
          · exact Or.inr (List.mem_append_right _ (List.mem_singleton_self _))
          · exact Or.inl h
        · exact Or.inr (List.mem_append_left _ h)
      · rcases List.mem_append.mp hy with h | h
        · exact h₃ y h
        · rw [List.mem_singleton.mp h]
          exact h₂ x List.mem_cons_self
  guarantees := fun _ => ⟨trivial, trivial⟩

/-! ## The upper machine -/

structure Sender where
  trace : Trace Bytes Unit Unit Bytes
  due : Option U64
  out : List Bytes

def Sender.popOut (s : Sender) (x : Bytes) (rest : List Bytes) : Sender :=
  { s with out := rest, trace := { s.trace with down := s.trace.down ++ [x] } }

/-- The timer work of a step at `now`. `s₁` is the state with the step's
inputs taken into the trace, and `took` says whether there were any. If the
deadline has come, `msg` is queued to go down, the deadline is cleared, and
the step did something. Otherwise nothing more changes, and the step did
something only if it took an input. -/
def Sender.tick (msg : Bytes) (now : U64) (s s₁ : Sender) (took did : Bool) (s' : Sender) :
    Prop :=
  (Due s.due now ∧ did = true ∧ s' = { s₁ with due := none, out := s₁.out ++ [msg] }) ∨
    (¬ Due s.due now ∧ did = took ∧ s' = s₁)

/-- Once the deadline is cleared, `msg` is queued or was given down. While it
is set, nothing was queued or given down. -/
def Sender.Inv (msg : Bytes) (s : Sender) : Prop :=
  (s.due = none → msg ∈ s.out ∨ msg ∈ s.trace.down) ∧
    (s.due ≠ none → s.out = [] ∧ s.trace.down = [])

def sender (msg : Bytes) : Spec Sender Bytes Unit Unit Bytes where
  init s := s.trace = ⟨[], [], [], []⟩ ∧ s.out = [] ∧ s.due ≠ none
  Inv := Sender.Inv msg
  takeBelow s now xs did s' :=
    Sender.tick msg now s { s with trace := { s.trace with below := s.trace.below ++ xs } }
      (!xs.isEmpty) did s'
  takeAbove s now ws did s' :=
    Sender.tick msg now s { s with trace := { s.trace with above := s.trace.above ++ ws } }
      (!ws.isEmpty) did s'
  roomBelow _ _ := True
  roomAbove _ _ := True
  wake s := s.due
  spent _ := False
  up := nothingOutlet
  down := queueOutlet Sender.out Sender.popOut (fun _ _ _ => rfl)
  trace s := s.trace
  AssumesBelow _ := True
  AssumesAbove _ := True
  GuaranteesUp _ := True
  GuaranteesDown _ := True

/-- What the sender has left to do: its deadline counts three, each queued
item two. Firing trades the deadline for one queued item. -/
def senderWork (s : Sender) : Nat := 3 * (if s.due.isSome then 1 else 0) + 2 * s.out.length

section Tick

variable {msg : Bytes} {now : U64} {s s₁ s' : Sender} {took did : Bool}

theorem tick_trace (h : Sender.tick msg now s s₁ took did s') : s'.trace = s₁.trace := by
  rcases h with ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ <;> rfl

theorem tick_due (h : Sender.tick msg now s s₁ took did s') (e : s₁.due = s.due) :
    s'.due = s.due ∨ s'.due = none := by
  rcases h with ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩
  · exact Or.inr rfl
  · exact Or.inl e

theorem tick_quiet (h : Sender.tick msg now s s₁ took did s') (e : s₁.due = s.due)
    (o : s₁.out = s.out) (cleared : s.due = none) : s'.due = none ∧ s'.out = s.out := by
  rcases h with ⟨due, -, -⟩ | ⟨-, -, rfl⟩
  · rw [cleared] at due
    exact due.elim
  · exact ⟨e.trans cleared, o⟩

theorem tick_work (h : Sender.tick msg now s s₁ took did s') (e : s₁.due = s.due)
    (o : s₁.out = s.out) :
    senderWork s' ≤ senderWork s ∧ (did = true ↔ (took = true ∨ senderWork s' < senderWork s)) := by
  rcases h with ⟨due, rfl, rfl⟩ | ⟨-, hd, hs⟩
  · have set : s.due.isSome = true := by
      cases hd : s.due with
      | none =>
        rw [hd] at due
        exact due.elim
      | some _ => rfl
    have w : senderWork { s₁ with due := none, out := s₁.out ++ [msg] } + 1 = senderWork s := by
      simp only [senderWork, set, o, Option.isSome_none, List.length_append, List.length_singleton]
      simp
      omega
    exact ⟨by omega, by simp; omega⟩
  · have w : senderWork s' = senderWork s := by rw [hs]; simp only [senderWork, e, o]
    exact ⟨by omega, by rw [hd, w]; simp⟩

theorem tick_inv (h : Sender.tick msg now s s₁ took did s') (e : s₁.due = s.due)
    (o : s₁.out = s.out) (d : s₁.trace.down = s.trace.down) (i : Sender.Inv msg s) :
    Sender.Inv msg s' := by
  rcases h with ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩
  · exact ⟨fun _ => Or.inl (List.mem_append_right _ (List.mem_singleton_self _)),
      fun n => absurd rfl n⟩
  · refine ⟨fun n => ?_, fun n => ?_⟩
    · rw [o, d]
      exact i.1 (e ▸ n)
    · rw [o, d]
      exact i.2 (e ▸ n)

end Tick

theorem sender_laws (msg : Bytes) : (sender msg).Laws where
  init_trace := by
    rintro s ⟨h, -, -⟩
    exact h
  takeBelow := by
    rintro s now xs did s' h
    exact tick_trace h
  takeAbove := by
    rintro s now ws did s' h
    exact tick_trace h
  giveUp := by
    rintro s o s' ⟨rfl, rfl⟩
    simp [sender]
  giveDown := by
    rintro s o s' (⟨-, rfl, rfl⟩ | ⟨x, rest, -, rfl, rfl⟩)
    · simp [sender]
    · rfl
  inv_init := by
    rintro s ⟨ht, ho, hd⟩
    exact ⟨fun h => absurd h hd, fun _ => ⟨ho, by rw [ht]⟩⟩
  inv_takeBelow := by
    rintro s now xs did s' i h
    exact tick_inv h rfl rfl rfl i
  inv_takeAbove := by
    rintro s now ws did s' i h
    exact tick_inv h rfl rfl rfl i
  inv_giveUp := by
    rintro s o s' i ⟨-, rfl⟩
    exact i
  inv_giveDown := by
    rintro s o s' i (⟨-, -, rfl⟩ | ⟨x, rest, e, -, rfl⟩)
    · exact i
    · refine ⟨fun n => ?_, fun n => ?_⟩
      · rcases i.1 n with h | h
        · rw [e] at h
          rcases List.mem_cons.mp h with rfl | h
          · exact Or.inr (List.mem_append_right _ (List.mem_singleton_self _))
          · exact Or.inl h
        · exact Or.inr (List.mem_append_left _ h)
      · have := (i.2 n).1
        rw [e] at this
        cases this
  guarantees := fun _ => ⟨trivial, trivial⟩

/-! ## The pair -/

def linkWork (l : Link) : Nat := l.inbox.length + l.outbox.length

/-- The pair's work left, the joint rank's measure. -/
def work (a : Link × Sender) : Nat := linkWork a.1 + senderWork a.2

/-- The link gives up what the sender then takes: the link's inbox shrinks by
what crossed, and the sender's step does not raise its own work. -/
theorem hear_falls {msg : Bytes} {l l' : Link} {s s' : Sender} {now : U64} {ts : List Bytes}
    {did : Bool} (hg : Gives (link.up.map id).give l ts l')
    (hh : (sender msg).takeBelow s now ts did s') :
    natRank.Falls (ts ≠ [] ∨ did = true) (work (l', s')) (work (l, s)) := by
  obtain ⟨xs, rfl, hm⟩ := Outlet.gives_of_map hg
  obtain ⟨hl, ho⟩ := queue_gives (get := Link.inbox) (pop := Link.popIn)
    (popped := fun _ _ _ => rfl) Link.outbox hm
    (fun _ _ _ => rfl)
  obtain ⟨hw, hd⟩ := tick_work hh rfl rfl
  simp only [List.map_id] at hd ⊢
  have n := nonempty xs
  simp only [work, linkWork] at ⊢
  rw [ho]
  exact nat_falls (by omega) (by
    rintro (h | h)
    · have := n.1.mp h
      omega
    · rcases hd.mp h with h | h
      · have := n.2.mp h
        omega
      · omega)

/-- The sender gives down what the link then takes: each item moves from the
sender's queue, where it counts two, to the link's, where it counts one. -/
theorem back_falls {msg : Bytes} {l l' : Link} {s s' : Sender} {now : U64} {rs : List Bytes}
    {did : Bool} (hg : Gives ((sender msg).down.map id).give s rs s')
    (hb : link.takeAbove l now rs did l') :
    natRank.Falls (rs ≠ [] ∨ did = true) (work (l', s')) (work (l, s)) := by
  obtain ⟨xs, rfl, hm⟩ := Outlet.gives_of_map hg
  obtain ⟨hs, hd⟩ := queue_gives (get := Sender.out) (pop := Sender.popOut)
    (popped := fun _ _ _ => rfl) Sender.due hm
    (fun _ _ _ => rfl)
  obtain ⟨rfl, rfl⟩ := hb
  simp only [List.map_id] at ⊢
  have n := nonempty xs
  simp only [work, linkWork, senderWork, hd, List.length_append] at ⊢
  exact nat_falls (by omega) (by
    rintro (h | h)
    · have := n.1.mp h
      omega
    · have := n.2.mp h
      omega)

/-- The joint rank of the pair: its work left. -/
def toyJoint (msg : Bytes) : Joint link (sender msg) id id where
  K := Nat
  rank := natRank
  measure := work
  up :=
    { take := by
        rintro l now did l' s ⟨rfl, rfl⟩
        exact nat_falls (by simp [work, linkWork]) (by simp)
      hear := @fun _ _ _ _ now _ _ hg hh => hear_falls (now := now) hg hh
      back := @fun _ _ _ _ now _ _ hg hb => back_falls (now := now) hg hb }
  down :=
    { take := by
        rintro s now did s' l h
        obtain ⟨hw, hd⟩ := tick_work h rfl rfl
        exact nat_falls (by simp only [work]; omega) (by
          intro e
          rcases hd.mp e with h | h
          · simp at h
          · simp only [work]
            omega)
      hear := @fun _ _ _ _ now _ _ hg hh => back_falls (now := now) hg hh
      back := @fun _ _ _ _ now _ _ hg hb => hear_falls (now := now) hg hb }
  giveUp := by
    rintro s o s' l ⟨rfl, rfl⟩
    exact nat_falls (Nat.le_refl _) (by simp)
  giveDown := by
    rintro l o l' s (⟨-, rfl, rfl⟩ | ⟨x, rest, e, rfl, rfl⟩)
    · exact nat_falls (Nat.le_refl _) (by simp)
    · refine nat_falls ?_ (fun _ => ?_) <;>
        simp only [work, linkWork, Link.popOut, e, List.length_cons] <;> omega

/-- The pair on the network's packets. -/
noncomputable abbrev toy (msg : Bytes) : Spec (Link × Sender) Packet Unit Unit Bytes :=
  Spec.stack (toyJoint msg)

theorem toy_laws (msg : Bytes) : (toy msg).Laws :=
  Spec.stack_laws link_laws (sender_laws msg) (fun _ _ => trivial) (fun _ _ => trivial)
    (toyJoint msg)

/-! ## Where `msg` is -/

section Place

variable {msg : Bytes} {a : Link × Sender}

/-- Once the deadline is cleared, `msg` is in the sender's queue, in the
link's queue, or was given down to the network. -/
theorem placed (inv : (toy msg).Inv a) (cleared : a.2.due = none) :
    msg ∈ a.2.out ∨ msg ∈ a.1.outbox ∨ msg ∈ a.1.trace.down := by
  obtain ⟨i₁, i₂, -, ld, -, -⟩ := inv
  rcases i₂.1 cleared with h | h
  · exact Or.inl h
  · have e : a.1.trace.above = a.2.trace.down.map id := ld
    have above : msg ∈ a.1.trace.above := by
      rw [e, List.map_id]
      exact h
    rcases i₁.1 msg above with h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)

/-- While the deadline is set, `msg` was not given down. -/
theorem unsent (inv : (toy msg).Inv a) (armed : a.2.due ≠ none) : msg ∉ a.1.trace.down := by
  obtain ⟨i₁, i₂, -, ld, -, -⟩ := inv
  obtain ⟨-, hd⟩ := i₂.2 armed
  intro h
  have above := i₁.2.2 msg h
  have e : a.1.trace.above = a.2.trace.down.map id := ld
  rw [e, hd] at above
  simp at above

end Place

/-! ## What the sender's moves keep -/

section Moves

variable {msg : Bytes} {now : U64} {s s' : Sender}

/-- A move of the sender keeps its deadline or clears it. -/
theorem sender_due (h : (sender msg).MoveAt now s s') : s'.due = s.due ∨ s'.due = none := by
  rcases h with ⟨xs, did, h⟩ | ⟨ws, did, h⟩ | ⟨o, h⟩ | ⟨o, h⟩
  · exact tick_due h rfl
  · exact tick_due h rfl
  · obtain ⟨-, rfl⟩ := h
    exact Or.inl rfl
  · rcases h with ⟨-, -, rfl⟩ | ⟨x, rest, -, -, rfl⟩
    · exact Or.inl rfl
    · exact Or.inl rfl

/-- With the deadline cleared and nothing queued, a move of the sender queues
nothing. -/
theorem sender_quiet (h : (sender msg).MoveAt now s s') (q : s.due = none ∧ s.out = []) :
    s'.due = none ∧ s'.out = [] := by
  rcases h with ⟨xs, did, h⟩ | ⟨ws, did, h⟩ | ⟨o, h⟩ | ⟨o, h⟩
  · obtain ⟨d, o⟩ := tick_quiet h rfl rfl q.1
    exact ⟨d, o.trans q.2⟩
  · obtain ⟨d, o⟩ := tick_quiet h rfl rfl q.1
    exact ⟨d, o.trans q.2⟩
  · obtain ⟨-, rfl⟩ := h
    exact q
  · rcases h with ⟨-, -, rfl⟩ | ⟨x, rest, e, -, -⟩
    · exact q
    · have e' : s.out = x :: rest := e
      rw [q.2] at e'
      cases e'

end Moves

/-- A fact about the sender that each of its moves keeps is kept by every
move of the pair. -/
theorem pair_keeps {msg : Bytes} (P : Sender → Prop)
    (h : ∀ {now s s'}, (sender msg).MoveAt now s s' → P s → P s') {now : U64}
    {a a' : Link × Sender} (p : P a.2) (m : (toy msg).MoveAt now a a') : P a'.2 :=
  Steps.keeps P (fun mv q => h mv q) (Spec.stack_moveAt (toyJoint msg) m).2 p

/-! ## The toy is live -/

/-- In a fair course of the pair, from a moment at which the sender is armed,
`msg` has not been given down to the network, and at a later moment it has. -/
theorem toy_sent {msg : Bytes} (c : (toy msg).Course) (fair : c.Fair) {i : Nat} {d : U64}
    (armed : (c.state i).2.due = some d) :
    msg ∉ ((toy msg).trace (c.state i)).down ∧
      ∃ j, i ≤ j ∧ msg ∈ ((toy msg).trace (c.state j)).down := by
  have L := toy_laws msg
  refine ⟨unsent (c.inv L i) (by rw [armed]; simp), ?_⟩
  -- The deadline is `d` until it is cleared.
  have stays : ∀ j, i ≤ j → (c.state j).2.due = some d ∨ (c.state j).2.due = none :=
    c.keeps (fun a => a.2.due = some d ∨ a.2.due = none)
      (fun p m => pair_keeps (fun s => s.due = some d ∨ s.due = none)
        (fun mv q => by
          rcases sender_due mv with e | e
          · rw [e]
            exact q
          · exact Or.inr e) p m)
      (Or.inl armed)
  -- The pair serves the deadline: a step at or after `d` leaves it not due,
  -- so it is cleared.
  have cleared : ∃ m, i ≤ m ∧ (c.state m).2.due = none := by
    obtain ⟨j, ij, h⟩ := Spec.stack_serves (toyJoint msg) c fair d
      (Or.inr (by show (c.state i).2.due ≠ none; rw [armed]; simp))
    rcases h with ⟨now, dn, -, -, -, -, rest⟩ | ⟨-, none⟩
    · refine ⟨j + 1, by omega, ?_⟩
      rcases stays (j + 1) (by omega) with e | e
      · exfalso
        apply rest
        show Due (c.state (j + 1)).2.due now
        rw [e]
        exact dn
      · exact e
    · exact ⟨j, ij, none⟩
  obtain ⟨m, im, hm⟩ := cleared
  have clear : ∀ j, m ≤ j → (c.state j).2.due = none :=
    c.keeps (fun a => a.2.due = none)
      (fun p m => pair_keeps (fun s => s.due = none)
        (fun mv q => by
          rcases sender_due mv with e | e
          · rw [e]
            exact q
          · exact e) p m)
      hm
  -- An item in the sender's queue can cross, so the pair's wake has come; the
  -- step the clock owes it ends at rest, with the sender's queue empty.
  have emptied : ∃ p, m ≤ p ∧ (c.state p).2.out = [] := by
    by_cases ho : (c.state m).2.out = []
    · exact ⟨m, Nat.le_refl m, ho⟩
    · have cross : link.crossing (sender msg) id id (c.state m) :=
        Or.inr ⟨ho, fun _ _ _ => trivial⟩
      have set : (toy msg).wake (c.state m) ≠ none := Spec.stackWake_set (Or.inl cross)
      cases hv : (toy msg).wake (c.state m) with
      | none => exact absurd hv set
      | some v =>
        obtain ⟨k, mk, now, -, step⟩ := fair.wakes m v hv
        have rest := c.rest_after (Spec.stack_rests (toyJoint msg)) step
        refine ⟨k + 1, by omega, ?_⟩
        by_contra ne
        exact rest (Spec.due_stackWake.mpr (Or.inl (Or.inr ⟨ne, fun _ _ _ => trivial⟩)))
  obtain ⟨p, mp, hp⟩ := emptied
  have quiet : ∀ j, p ≤ j → (c.state j).2.due = none ∧ (c.state j).2.out = [] :=
    c.keeps (fun a => a.2.due = none ∧ a.2.out = [])
      (fun q m => pair_keeps (fun s => s.due = none ∧ s.out = []) (fun mv q => sender_quiet mv q) q m)
      ⟨clear p mp, hp⟩
  -- The driver pulls the link's queue until it is empty; then `msg` was given down.
  have given : ∀ j, p ≤ j → (c.state j).1.outbox = [] →
      msg ∈ ((toy msg).trace (c.state j)).down := by
    intro j pj hb
    obtain ⟨qd, qo⟩ := quiet j pj
    rcases placed (c.inv L j) qd with h | h | h
    · rw [qo] at h
      cases h
    · rw [hb] at h
      cases h
    · exact h
  by_cases hb : (c.state p).1.outbox = []
  · exact ⟨p, by omega, given p (Nat.le_refl p) hb⟩
  · obtain ⟨q, pq, hq⟩ := fair.down p hb
    have hq' : (c.state q).1.outbox = [] := by
      by_contra h
      exact hq h
    exact ⟨q, by omega, given q pq hq'⟩

#print axioms toy_sent

end Machines.TowerToy
