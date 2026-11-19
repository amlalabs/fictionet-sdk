import UdpEngineSpec
import Machine

/-! # UDP as one machine of a stack

The UDP engine spec (`UdpSpec.Transition`) as core's two-way machine
(`Machines.Spec`): IP below, the applications above. Spec only; nothing here
reads a translation. `UdpLayerRefines.lean` relates the translated engine
(`engines/udp/src/layer.rs`) to it.

* From below it takes IP's inputs (`ipStep`) while no verdict waits for IP
  (`ipRoom`): each datagram leaves one verdict, a Port Unreachable request
  or a release. What it cannot keep it drops and counts.
* From above it takes commands (`userStep`), each only while no command and
  no answer waits (`userRoom`).
* Up it gives the answer to the last command, or the oldest unread delivery
  of a bound endpoint with that endpoint (`answerOutput`, `userOutput`).
  Which one comes first is left open.
* Down it gives the requests for IP (`ipOutput`).

UDP keeps no timer, so its wake is never and it is never spent.

The tower's view of IP is fixed when it is built, so the spec has no
`setHost` step: an address change through a stack is a message, which is
DHCP's work (full-stack plan, "UDP-only points"). -/

namespace UdpSpec

open Machines Aeneas.Std

/-- What UDP gives the applications (the Rust `layer::HostUp`). -/
inductive Up where
  | answer (a : Answer)
  | delivery (b : Binding) (d : Delivery)

/-- The machine state: the engine's state and the ghost trace of what it took
and gave. -/
structure Shell where
  state : State
  trace : Trace IpInput Up Command IpOutput := ⟨[], [], [], []⟩

/-- The trace once an action's input is taken: an IP input is taken from
below, a command from above. -/
def Action.record (t : Trace IpInput Up Command IpOutput) : Action → Trace IpInput Up Command IpOutput
  | .ipStep (some i) => { t with below := t.below ++ [i] }
  | .userStep (some c) => { t with above := t.above ++ [c] }
  | _ => t

/-- One input taken: the engine's transition, which takes it, and the trace. -/
def takeInput (m : Shell) (act : Action) (_ : List Observation) (m' : Shell) : Prop :=
  Transition m.state act (.stepped true) m'.state ∧ m'.trace = Action.record m.trace act

/-- UDP has no timer: a step's own work is nothing. -/
def tick (m : Shell) (_ : U64) (did : Bool) (m' : Shell) : Prop := did = false ∧ m' = m

/-! ## Up: answers and deliveries -/

/-- Whether UDP holds something for the applications: an answer, or an unread
delivery of a bound endpoint. -/
def upHolds (s : State) : Prop := s.answer.isSome = true ∨ ∃ b ∈ s.bound, s.inbox b ≠ []

/-- What is held for the applications: the answer, and every unread delivery
of every bound endpoint (an endpoint listed twice counts twice). -/
def upHeld (s : State) : Nat :=
  (if s.answer.isSome then 1 else 0) + (s.bound.map fun b => (s.inbox b).length).sum

/-- A pull of what goes up: the answer, or the oldest delivery of any bound
endpoint that has one. -/
inductive upGive : Shell → Option Up → Shell → Prop
  | answer {m : Shell} {x : Answer} (held : m.state.answer = some x) :
      upGive m (some (.answer x))
        { state := (answerOutput m.state).2,
          trace := { m.trace with up := m.trace.up ++ [.answer x] } }
  | delivery {m : Shell} {b : Binding} {d : Delivery} (bound : b ∈ m.state.bound)
      (oldest : (userOutput m.state b).1 = some d) :
      upGive m (some (.delivery b d))
        { state := (userOutput m.state b).2,
          trace := { m.trace with up := m.trace.up ++ [.delivery b d] } }
  | none {m : Shell} (idle : ¬ upHolds m.state) : upGive m none m

theorem userOutput_some {s : State} {b : Binding} {d : Delivery}
    (h : (userOutput s b).1 = some d) : ∃ rest, s.inbox b = d :: rest ∧
      (userOutput s b).2 = { s with inbox := fun x => if x = b then rest else s.inbox x } := by
  unfold userOutput at h ⊢
  cases e : s.inbox b with
  | nil => simp [e] at h
  | cons y ys =>
    simp only [e, Option.some.injEq] at h
    subst h
    exact ⟨ys, rfl, rfl⟩

/-- Taking the head of one endpoint's inbox lowers the count over any list
that names the endpoint, and changes no other entry. -/
theorem sum_take_lt (l : List Binding) (f : Binding → List Delivery) (b : Binding)
    (rest : List Delivery) (d : Delivery) (hb : f b = d :: rest) (mem : b ∈ l) :
    (l.map fun x => (if x = b then rest else f x).length).sum <
      (l.map fun x => (f x).length).sum := by
  induction l with
  | nil => cases mem
  | cons y ys ih =>
    simp only [List.map_cons, List.sum_cons]
    have le : ∀ zs : List Binding, (zs.map fun x => (if x = b then rest else f x).length).sum ≤
        (zs.map fun x => (f x).length).sum := by
      intro zs
      induction zs with
      | nil => simp
      | cons z zs ihz =>
        simp only [List.map_cons, List.sum_cons]
        by_cases e : z = b
        · subst e; simp only [↓reduceIte, hb, List.length_cons]; omega
        · simp only [e, ↓reduceIte]; omega
    by_cases e : y = b
    · subst e
      simp only [↓reduceIte, hb, List.length_cons]
      have := le ys
      omega
    · simp only [e, ↓reduceIte]
      have m' : b ∈ ys := by
        rcases List.mem_cons.mp mem with h | h
        · exact absurd h.symm e
        · exact h
      have := ih m'
      omega

theorem upGive_some_lt {m m' : Shell} {x : Up} (h : upGive m (some x) m') :
    upHeld m'.state < upHeld m.state := by
  cases h with
  | answer held =>
    simp [upHeld, answerOutput, held]
  | delivery bound oldest =>
    obtain ⟨rest, hb, e⟩ := userOutput_some oldest
    rw [e]
    unfold upHeld
    simp only
    have := sum_take_lt _ _ _ rest _ hb bound
    omega

theorem upGive_some_holds {m m' : Shell} {x : Up} (h : upGive m (some x) m') :
    upHolds m.state := by
  cases h with
  | answer held => exact Or.inl (by simp [held])
  | delivery bound oldest =>
    obtain ⟨rest, hb, -⟩ := userOutput_some oldest
    exact Or.inr ⟨_, bound, by simp [hb]⟩

/-- A pull of what goes up. -/
def upOut : Outlet Shell Up where
  K := Nat
  rank := ⟨(· < ·), Nat.lt_wfRel.wf, Nat.lt_trans⟩
  measure m := upHeld m.state
  give := upGive
  holds m := upHolds m.state
  some_lt h := upGive_some_lt h
  some_holds h := upGive_some_holds h
  none_same := by
    intro m m' h
    cases h with
    | none idle => exact ⟨idle, rfl⟩

/-! ## Down: requests for IP -/

/-- One for a filled slot. -/
def slotCount {α : Type} (o : Option α) : Nat := if o.isSome then 1 else 0

/-- A pull of the requests for IP: `drainIp`. -/
def downOut : Outlet Shell IpOutput where
  K := Nat
  rank := ⟨(· < ·), Nat.lt_wfRel.wf, Nat.lt_trans⟩
  measure m := slotCount m.state.pending + slotCount m.state.verdict
  give m o m' := o = (ipOutput m.state).1 ∧
    m' = { state := (ipOutput m.state).2,
           trace := { m.trace with down := m.trace.down ++ o.toList } }
  holds m := m.state.pending.isSome = true ∨ m.state.verdict.isSome = true
  some_lt := by
    rintro ⟨s, t⟩ m' x ⟨ho, rfl⟩
    simp only at ho ⊢
    unfold ipOutput at ho ⊢
    cases hp : s.pending <;> cases hr : s.verdict <;> cases ht : s.ipTurn <;>
      simp_all [slotCount]
  some_holds := by
    rintro ⟨s, t⟩ m' x ⟨ho, -⟩
    simp only at ho ⊢
    unfold ipOutput at ho
    cases hp : s.pending <;> cases hr : s.verdict <;> cases ht : s.ipTurn <;> simp_all
  none_same := by
    rintro ⟨s, t⟩ m' ⟨ho, rfl⟩
    simp only at ho ⊢
    unfold ipOutput at ho ⊢
    cases hp : s.pending <;> cases hr : s.verdict <;> cases ht : s.ipTurn <;> simp_all

/-! ## The machine -/

/-- The UDP machine, started with settings `c` on a host with unicast
addresses `addresses` and IP's calls `ip`. Every input it takes and every
item it gives is in its ghost trace. It assumes nothing of what it takes and
promises nothing beyond its transitions. -/
def machine (c : Config) (addresses : List Address) (ip : IpServices) :
    Machines.Spec Shell IpInput Up Command IpOutput :=
  Spec.ofTransitions takeInput (fun _ i => .ipStep (some i)) (fun _ x => .userStep (some x)) tick
    (fun m => m.state = c.start addresses ip ∧ m.trace = ⟨[], [], [], []⟩)
    (fun _ => True)
    (fun m => ipRoom m.state = true)
    (fun m => userRoom m.state = true)
    (fun _ => none)
    (fun _ => False)
    upOut downOut Shell.trace
    (fun _ => True) (fun _ => True) (fun _ => True) (fun _ => True)

/-! ## Laws -/

theorem takes_trace_below {room : Shell → Prop} {now : U64} {m m' : Shell} {xs : List IpInput}
    {did : Bool}
    (h : Spec.Takes takeInput (fun _ i => Action.ipStep (some i)) room tick now m xs did m') :
    m'.trace = { m.trace with below := m.trace.below ++ xs } := by
  induction h with
  | done t => obtain ⟨-, rfl⟩ := t; simp
  | take _ t _ ih =>
    rw [ih, t.2]
    simp [Action.record]

theorem takes_trace_above {room : Shell → Prop} {now : U64} {m m' : Shell} {ws : List Command}
    {did : Bool}
    (h : Spec.Takes takeInput (fun _ x => Action.userStep (some x)) room tick now m ws did m') :
    m'.trace = { m.trace with above := m.trace.above ++ ws } := by
  induction h with
  | done t => obtain ⟨-, rfl⟩ := t; simp
  | take _ t _ ih =>
    rw [ih, t.2]
    simp [Action.record]

theorem upGive_trace {m m' : Shell} {o : Option Up} (h : upGive m o m') :
    m'.trace = { m.trace with up := m.trace.up ++ o.toList } := by
  cases h <;> simp

theorem machine_laws (c : Config) (addresses : List Address) (ip : IpServices) :
    (machine c addresses ip).Laws where
  init_trace h := h.2
  takeBelow h := takes_trace_below h
  takeAbove h := takes_trace_above h
  giveUp h := upGive_trace h
  giveDown h := by rw [h.2]; rfl
  inv_init _ := trivial
  inv_takeBelow _ _ := trivial
  inv_takeAbove _ _ := trivial
  inv_giveUp _ _ := trivial
  inv_giveDown _ _ := trivial
  guarantees _ := ⟨trivial, trivial⟩

/-! ## Progress -/

/-- A step that says it did nothing changed nothing. -/
theorem takes_quiet {X : Type} {input : U64 → X → Action} {room : Shell → Prop} {now : U64}
    {m m' : Shell} {xs : List X} (h : Spec.Takes takeInput input room tick now m xs false m') :
    xs = [] ∧ m' = m := by
  obtain ⟨e, t⟩ := Spec.Takes.quiet h
  exact ⟨e, t.2⟩

/-- A step that took nothing said it did nothing. -/
theorem takes_idle {X : Type} {input : U64 → X → Action} {room : Shell → Prop} {now : U64}
    {m m' : Shell} (h : Spec.Takes takeInput input room tick now m [] true m') : False := by
  have t := Spec.Takes.idle h
  cases t.1

theorem machine_progress (c : Config) (addresses : List Address) (ip : IpServices) :
    (machine c addresses ip).Progress where
  quietBelow h := by
    obtain ⟨e, rfl⟩ := takes_quiet h
    exact ⟨e, Spec.Same.refl _ _⟩
  quietAbove h := by
    obtain ⟨e, rfl⟩ := takes_quiet h
    exact ⟨e, Spec.Same.refl _ _⟩
  worksBelow _ due _ := absurd due (by simp [machine, Spec.ofTransitions, Due])
  worksAbove _ due _ := absurd due (by simp [machine, Spec.ofTransitions, Due])
  idleBelow _ h := (takes_idle h).elim
  idleAbove _ h := (takes_idle h).elim
  blocked := by
    intro m _ full
    simp only [machine, Spec.ofTransitions] at full ⊢
    simp only [ipRoom, userRoom, Bool.and_eq_true, Option.isNone_iff_eq_none, not_and_or]
      at full
    rcases full with v | p | a
    · right; left
      right
      cases h : m.state.verdict with
      | none => exact absurd h v
      | some _ => rfl
    · right; left
      left
      cases h : m.state.pending with
      | none => exact absurd h p
      | some _ => rfl
    · left
      left
      cases h : m.state.answer with
      | none => exact absurd h a
      | some _ => rfl
  live _ := id

end UdpSpec
