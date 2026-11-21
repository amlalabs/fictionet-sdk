import UdpEngineSpec
import UdpRank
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

/-! ## What UDP promises IP

UDP assumes nothing of its inputs as a trace statement: what IP hands up
(`IpInput.FromIp`) is a fact about IP's and the seam's states, which no
`GuaranteesUp` of the seam can give from the seam's invariant alone, so it
is proved over the stack's state instead. -/

/-- A send UDP gives IP: from one of the host's addresses, of the
destination's family (RFC 1122 4.1.3.6), and no longer than the UDP Length
field can say (RFC 768 Fields). -/
def SendOk (addresses : List Address) (o : Outgoing) : Prop :=
  o.source ∈ addresses ∧ sameFamily o.source o.destination = true ∧ o.bytes.length ≤ 65535

/-- What UDP promises IP: every send is `SendOk`, when IP's GET_SRCADDR
answers one of the host's addresses, of the remote's family
(`SourceSound`). That is IP's own fact about its configuration, so the
promise is stated over it. -/
def DownGuaranteed (addresses : List Address) (ip : IpServices) (tr : List IpOutput) : Prop :=
  SourceSound ip addresses → ∀ o, IpOutput.send o ∈ tr → SendOk addresses o

/-- The datagrams among IP's inputs, in order. -/
def taken (tr : List IpInput) : List Datagram :=
  tr.filterMap fun i => datagramIn (.ipStep (some i)) (.stepped true)

/-- The verdicts among the outputs to IP, in order. -/
def given (tr : List IpOutput) : List Verdict :=
  tr.filterMap fun o => (Observation.ip (some o)).verdictOut

theorem taken_append (l₁ l₂ : List IpInput) : taken (l₁ ++ l₂) = taken l₁ ++ taken l₂ :=
  List.filterMap_append

theorem given_append (l₁ l₂ : List IpOutput) : given (l₁ ++ l₂) = given l₁ ++ given l₂ :=
  List.filterMap_append

/-- A request waiting for IP, when it is a send, is `SendOk`. -/
def PendingOk (addresses : List Address) (s : State) : Prop :=
  ∀ o, s.pending = some (.send o) → SendOk addresses o

/-- What holds in every state the machine reaches. The view of IP is the one
it started with; the engine's bounds hold (`Bounded`: an unbound endpoint
holds no delivery) and no endpoint is bound twice; the sends waiting or
given are `SendOk` over a sound GET_SRCADDR; and the datagrams taken from IP
and the verdicts given it, with the one still waiting, pair up in order, one
verdict each (`Matched`). Each endpoint has room for at least one report
(`Config.Valid`). -/
structure Reached (addresses : List Address) (ip : IpServices) (m : Shell) : Prop where
  view_addresses : m.state.addresses = addresses
  view_ip : m.state.ip = ip
  bounded : Bounded m.state
  nodup : m.state.bound.Nodup
  sends : SourceSound ip addresses →
    PendingOk addresses m.state ∧ ∀ o, IpOutput.send o ∈ m.trace.down → SendOk addresses o
  verdicts : Matched (taken m.trace.below) (given m.trace.down ++ m.state.verdict.toList)
  positive : 0 < m.state.reportCapacity

/-! ## The machine -/

/-- The UDP machine, started with settings `c` on a host with unicast
addresses `addresses` and IP's calls `ip`. Every input it takes and every
item it gives is in its ghost trace. It promises IP what `DownGuaranteed`
says. -/
def machine (c : Config) (addresses : List Address) (ip : IpServices) :
    Machines.Spec Shell IpInput Up Command IpOutput :=
  Spec.ofTransitions takeInput (fun _ i => .ipStep (some i)) (fun _ x => .userStep (some x)) tick
    (fun m => m.state = c.start addresses ip ∧ m.trace = ⟨[], [], [], []⟩)
    (Reached addresses ip)
    (fun m _ => ipRoom m.state = true)
    (fun m _ => userRoom m.state = true)
    (fun _ => none)
    (fun _ => False)
    upOut downOut Shell.trace
    (fun _ => True) (fun _ => True) (fun _ => True) (DownGuaranteed addresses ip)

/-! ## What each step keeps -/

theorem lengthLimit_le (v4 : Bool) (n : Nat) : lengthLimit v4 n ≤ 65535 := by
  unfold lengthLimit
  split <;> omega

/-- A transition other than a new view keeps a sound waiting send sound, and
a send it gives IP is the one that waited, so it is sound too. -/
theorem Transition.pendingOk {s s' : State} {a : Action} {o : Observation}
    (t : Transition s a o s') (keeps : ∀ v, a ≠ .setHost v) (sound : SourceSound s.ip s.addresses)
    (h : PendingOk s.addresses s) :
    PendingOk s.addresses s' ∧ ∀ x, o = .ip (some (.send x)) → SendOk s.addresses x := by
  cases t with
  | ipEmpty => exact ⟨h, fun _ e => by cases e⟩
  | ipFull => exact ⟨h, fun _ e => by cases e⟩
  | ipInput i _ =>
    refine ⟨fun x hx => h x ?_, fun _ e => by cases e⟩
    rw [← (ipInput_keeps_pending s i).1]
    exact hx
  | userEmpty => exact ⟨h, fun _ e => by cases e⟩
  | userFull => exact ⟨h, fun _ e => by cases e⟩
  | userBind => exact ⟨fun x hx => h x hx, fun _ e => by cases e⟩
  | userUnbind => exact ⟨fun x hx => h x hx, fun _ e => by cases e⟩
  | userSend c result _ allowed =>
    refine ⟨fun x hx => ?_, fun _ e => by cases e⟩
    cases result with
    | error _ => cases hx
    | ok a =>
      simp only [send, Option.some.injEq, Request.send.injEq] at hx
      subst hx
      obtain ⟨mem, fam⟩ := send_source_local s c a sound allowed
      have fits := (sent_fits s c a allowed).1
      have lim := lengthLimit_le c.destination.isV4 c.options.length
      refine ⟨mem, fam, ?_⟩
      show (datagramFor c a).length ≤ 65535
      rw [datagramFor_length]
      omega
  | userSource => exact ⟨fun x hx => h x hx, fun _ e => by cases e⟩
  | userMaxSizes => exact ⟨fun x hx => h x hx, fun _ e => by cases e⟩
  | userAdvise => exact ⟨fun x hx => by simp [advise] at hx, fun _ e => by cases e⟩
  | drainUser b =>
    refine ⟨fun x hx => h x ?_, fun _ e => by cases e⟩
    have : (userOutput s b).2.pending = s.pending := by unfold userOutput; split <;> rfl
    rw [← this]
    exact hx
  | drainAnswer => exact ⟨fun x hx => h x hx, fun _ e => by cases e⟩
  | drainIp =>
    refine ⟨fun x hx => ?_, fun x e => h x (ipOutput_send s x (by injection e))⟩
    rcases ipOutput_pending s with e | e
    · rw [e] at hx; cases hx
    · rw [e] at hx; exact h x hx
  | setHost v => exact absurd rfl (keeps v)

/-- Only a new view changes the host's addresses or IP's services. -/
theorem Transition.keepsView {s s' : State} {a : Action} {o : Observation}
    (t : Transition s a o s') (keeps : ∀ v, a ≠ .setHost v) :
    s'.addresses = s.addresses ∧ s'.ip = s.ip := by
  have hv := t.view
  have e : a.viewAfter s.view = s.view := by
    cases a with
    | setHost v => exact absurd rfl (keeps v)
    | _ => rfl
  rw [e] at hv
  exact ⟨congrArg (·.addresses) hv, congrArg (·.services) hv⟩

/-- One transition of the machine keeps `Reached`, given how it extends the
ghost trace: the inputs from IP it took (`ins`) and the outputs to IP it gave
(`outs`), as its action and observation say. -/
theorem Reached.step {addresses : List Address} {ip : IpServices} {m m' : Shell} {a : Action}
    {o : Observation} (h : Reached addresses ip m) (t : Transition m.state a o m'.state)
    (keeps : ∀ v, a ≠ .setHost v) {ins : List IpInput} {outs : List IpOutput}
    (below : m'.trace.below = m.trace.below ++ ins) (down : m'.trace.down = m.trace.down ++ outs)
    (hins : taken ins = (datagramIn a o).toList) (houts : given outs = o.verdictOut.toList)
    (hsend : ∀ x, IpOutput.send x ∈ outs → o = .ip (some (.send x))) :
    Reached addresses ip m' := by
  obtain ⟨ea, ei⟩ := t.keepsView keeps
  refine ⟨ea.trans h.view_addresses, ei.trans h.view_ip, t.bounded h.bounded, t.nodup h.nodup,
    fun sound => ?_, ?_, by rw [t.fixed.2.2.1]; exact h.positive⟩
  · obtain ⟨pend, sent⟩ := h.sends sound
    have sound' : SourceSound m.state.ip m.state.addresses := by
      rw [h.view_addresses, h.view_ip]; exact sound
    rw [← h.view_addresses] at pend
    obtain ⟨pend', out⟩ := t.pendingOk keeps sound' pend
    rw [h.view_addresses] at pend' out
    refine ⟨pend', fun x mem => ?_⟩
    rw [down, List.mem_append] at mem
    rcases mem with old | new
    · exact sent x old
    · exact out x (hsend x new)
  · rw [below, down, taken_append, given_append, hins, houts]
    exact t.matched h.verdicts

/-! ## Laws -/

theorem takes_trace_below {room : Shell → IpInput → Prop} {now : U64} {m m' : Shell}
    {xs : List IpInput}
    {did : Bool}
    (h : Spec.Takes takeInput (fun _ i => Action.ipStep (some i)) room tick now m xs did m') :
    m'.trace = { m.trace with below := m.trace.below ++ xs } := by
  induction h with
  | done t => obtain ⟨-, rfl⟩ := t; simp
  | take _ t _ ih =>
    rw [ih, t.2]
    simp [Action.record]

theorem takes_trace_above {room : Shell → Command → Prop} {now : U64} {m m' : Shell}
    {ws : List Command}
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

/-! ## What every reached state keeps -/

theorem Reached.start (c : Config) (addresses : List Address) (ip : IpServices) (valid : c.Valid)
    {m : Shell} (h : m.state = c.start addresses ip ∧ m.trace = ⟨[], [], [], []⟩) :
    Reached addresses ip m := by
  obtain ⟨hs, ht⟩ := h
  refine ⟨by rw [hs]; rfl, by rw [hs]; rfl, by rw [hs]; exact start_bounded c addresses ip,
    by rw [hs]; exact List.nodup_nil,
    fun _ => ⟨fun o ho => ?_, fun o ho => ?_⟩, ?_, by rw [hs]; exact valid⟩
  · simp [hs, Config.start, initial] at ho
  · simp [ht] at ho
  · simp [hs, ht, Config.start, initial, taken, given, Matched]

theorem Matched.length_eq : ∀ {ps : List Datagram} {vs : List Verdict}, Matched ps vs →
    vs.length = ps.length
  | [], [], _ => rfl
  | _ :: _, _ :: _, ⟨_, h⟩ => by simp [Matched.length_eq h]
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim

/-- In every reached state UDP has given IP no more verdicts than it took
datagrams. -/
theorem Reached.verdicts_le {addresses : List Address} {ip : IpServices} {m : Shell}
    (h : Reached addresses ip m) : (given m.trace.down).length ≤ (taken m.trace.below).length := by
  have := h.verdicts.length_eq
  simp only [List.length_append] at this
  omega

/-- The verdicts among what one pull gives IP are the observation's. -/
theorem given_toList (o : Option IpOutput) : given o.toList = (Observation.ip o).verdictOut.toList := by
  rcases o with _ | (x | a | p | _) <;> rfl

theorem send_mem_toList {o : Option IpOutput} {x : Outgoing} (h : IpOutput.send x ∈ o.toList) :
    Observation.ip o = .ip (some (.send x)) := by
  rcases o with _ | y
  · cases h
  · simp only [Option.toList_some, List.mem_singleton] at h
    rw [h]

theorem Reached.takesBelow {addresses : List Address} {ip : IpServices}
    {room : Shell → IpInput → Prop}
    {now : U64} {m m' : Shell} {xs : List IpInput} {did : Bool}
    (h : Spec.Takes takeInput (fun _ i => Action.ipStep (some i)) room tick now m xs did m')
    (r : Reached addresses ip m) : Reached addresses ip m' := by
  induction h with
  | done t => obtain ⟨-, rfl⟩ := t; exact r
  | @take _ _ _ x _ _ _ t _ ih =>
    apply ih
    refine r.step t.1 (fun _ e => by cases e) (ins := [x]) (outs := []) ?_ ?_ ?_ rfl
      (fun _ e => by cases e)
    · rw [t.2]; simp [Action.record]
    · rw [t.2]; simp [Action.record]
    · unfold taken
      cases e : datagramIn (.ipStep (some x)) (.stepped true) <;> simp [e]

theorem Reached.takesAbove {addresses : List Address} {ip : IpServices}
    {room : Shell → Command → Prop}
    {now : U64} {m m' : Shell} {ws : List Command} {did : Bool}
    (h : Spec.Takes takeInput (fun _ x => Action.userStep (some x)) room tick now m ws did m')
    (r : Reached addresses ip m) : Reached addresses ip m' := by
  induction h with
  | done t => obtain ⟨-, rfl⟩ := t; exact r
  | take _ t _ ih =>
    apply ih
    refine r.step t.1 (fun _ e => by cases e) (ins := []) (outs := []) ?_ ?_ rfl rfl
      (fun _ e => by cases e)
    · rw [t.2]; simp [Action.record]
    · rw [t.2]; simp [Action.record]

theorem Reached.giveUp {addresses : List Address} {ip : IpServices} {m m' : Shell}
    {o : Option Up} (h : upGive m o m') (r : Reached addresses ip m) :
    Reached addresses ip m' := by
  cases h with
  | answer _ =>
    exact r.step (Transition.drainAnswer m.state) (fun _ e => by cases e) (ins := []) (outs := [])
      (by simp) (by simp) rfl rfl (fun _ e => by cases e)
  | delivery _ _ =>
    exact r.step (Transition.drainUser m.state _) (fun _ e => by cases e) (ins := []) (outs := [])
      (by simp) (by simp) rfl rfl (fun _ e => by cases e)
  | none _ => exact r

theorem Reached.giveDown {addresses : List Address} {ip : IpServices} {m m' : Shell}
    {o : Option IpOutput} (h : downOut.give m o m') (r : Reached addresses ip m) :
    Reached addresses ip m' := by
  obtain ⟨rfl, rfl⟩ := h
  exact r.step (Transition.drainIp m.state) (fun _ e => by cases e) (ins := [])
    (outs := (ipOutput m.state).1.toList) (by simp) rfl rfl (given_toList _)
    (fun _ mem => send_mem_toList mem)

/-- The machine's laws, for settings the spec admits (`Config.Valid`): with
no room for a report, an endpoint that is bound blocks every input from IP
while holding nothing to read, so `Reached` asks for room. -/
theorem machine_laws (c : Config) (addresses : List Address) (ip : IpServices)
    (valid : c.Valid) : (machine c addresses ip).Laws where
  init_trace h := h.2
  takeBelow h := takes_trace_below h
  takeAbove h := takes_trace_above h
  giveUp h := upGive_trace h
  giveDown h := by rw [h.2]; rfl
  inv_init h := Reached.start c addresses ip valid h
  inv_takeBelow i h := Reached.takesBelow h i
  inv_takeAbove i h := Reached.takesAbove h i
  inv_giveUp i h := Reached.giveUp h i
  inv_giveDown i h := Reached.giveDown h i
  guarantees i := ⟨trivial, fun sound o mem => (i.sends sound).2 o mem⟩

/-! ## Progress -/

/-- A step that says it did nothing changed nothing. -/
theorem takes_quiet {X : Type} {input : U64 → X → Action} {room : Shell → X → Prop} {now : U64}
    {m m' : Shell} {xs : List X} (h : Spec.Takes takeInput input room tick now m xs false m') :
    xs = [] ∧ m' = m := by
  obtain ⟨e, t⟩ := Spec.Takes.quiet h
  exact ⟨e, t.2⟩

/-- A step that took nothing said it did nothing. -/
theorem takes_idle {X : Type} {input : U64 → X → Action} {room : Shell → X → Prop} {now : U64}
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
    intro m inv full
    simp only [machine, Spec.ofTransitions] at full inv ⊢
    replace full : ¬ ipRoom m.state = true ∨ ¬ userRoom m.state = true :=
      full.imp (fun ⟨_, h⟩ => h) (fun ⟨_, h⟩ => h)
    simp only [ipRoom, userRoom, Bool.and_eq_true, Option.isNone_iff_eq_none, not_and_or]
      at full
    rcases full with (v | r) | p | a
    · right; left
      right
      cases h : m.state.verdict with
      | none => exact absurd h v
      | some _ => rfl
    · left
      right
      simp only [Bool.not_eq_true', Bool.not_eq_false, reportsFull, List.any_eq_true,
        decide_eq_true_eq] at r
      obtain ⟨b, hb, hfull⟩ := r
      refine ⟨b, hb, fun empty => ?_⟩
      have hpos := inv.positive
      simp only [reports, empty, List.map_nil, List.sum_nil] at hfull
      omega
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

#print axioms Transition.pendingOk
#print axioms Reached.step
#print axioms Reached.start
#print axioms Reached.verdicts_le
#print axioms machine_laws
#print axioms machine_progress

end UdpSpec
