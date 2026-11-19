import UdpSpecDone

/-! # Why a UDP request/reply ends

Spec-only; this file imports no translation. The translated Rust engine
takes every schedule of calls as a `UdpSpec.Run` (`UdpMachine`), so each run
theorem here holds of the Rust engine's runs too.

**No calm rank** (`no_calm_rank`). Core's reusable termination law
(`Calm` in `core/verification/Machine.lean`: `above_up`, a command from
above never raises the upward rank, and `giveUp_up`, every item pulled up
strictly lowers it) cannot hold for UDP's command and answer sides. From any
state that can take a command, a GET_SRCADDR call puts an answer in the
slot and pulling that answer gives back the very same state. Under external
control the same call and pull repeat forever at one `now`, so no strict
order on states can fall on every pull without rising on some call.

**UDP's own rank** (`work`, `Transition.work`, `run_outputs_le`). What UDP
can still hand out is counted by `work`: the answer slot, the request
waiting for IP, the verdict waiting for IP, and every unread delivery of
every bound endpoint. A step changes it only as its exterior call allows:
a taken command adds at most two (an answer and a request for IP), an input
from IP at most two (a datagram's verdict and a delivery), every pull
that hands out an item takes exactly one away (`drain_falls`), and nothing
else adds any. So over any run, the items handed out plus what is still
held is at most twice the commands plus twice the IP inputs. This is a rank in
terms of exterior calls: an upper machine that issues finitely many
commands at one `now` gets finitely many items back, so the joint rank of a
pair (core's `Joint`) can be built from the neighbour's own finite work.
Keyed reads (`drainUser b`) are counted, so the datagram return path to an
application such as DNS is covered, not only the command answers.
-/

namespace UdpSpec

/-! ## No calm rank -/

/-- Pulling the answer to a GET_SRCADDR call taken with an empty answer slot
gives back the state the call was taken in. -/
theorem querySource_answered (s : State) (free : s.answer = none) (remote : Address)
    (tos : Octet) : (answerOutput (querySource s remote tos)).2 = s := by
  cases s
  subst free
  rfl

/-- From a state that can take a command, no strict order on states falls
on every answer pulled and never rises on a command taken. -/
theorem calm_breaks_at {K : Type} (μ : State → K) (lt : K → K → Prop)
    (irrefl : ∀ x, ¬ lt x x) (trans : ∀ x y z, lt x y → lt y z → lt x z)
    (above : ∀ s c s', Transition s (.userStep (some c)) (.stepped true) s' →
      lt (μ s') (μ s) ∨ μ s' = μ s)
    (pull : ∀ s x s', Transition s .drainAnswer (.answer (some x)) s' → lt (μ s') (μ s))
    (s : State) (room : userRoom s = true) : False := by
  have free : s.answer = none := by
    simp only [userRoom, Bool.and_eq_true, Option.isNone_iff_eq_none] at room
    exact room.2
  let r : Address := .v4 [0, 0, 0, 0] rfl
  have t1 : Transition s (.userStep (some (.sourceAddress r 0))) (.stepped true)
      (querySource s r 0) := .userSource s r 0 room
  have t2 : Transition (querySource s r 0) .drainAnswer
      (.answer (some (.source r 0 (s.ip.source r 0)))) s := by
    have t := Transition.drainAnswer (querySource s r 0)
    rw [querySource_answered s free] at t
    exact t
  have h1 := pull _ _ _ t2
  rcases above _ _ _ t1 with h2 | h2
  · exact irrefl _ (trans _ _ _ h1 h2)
  · rw [h2] at h1
    exact irrefl _ h1

/-- The settings, host and IP calls of a start that can take a command. -/
def calmWitness : State :=
  Config.start (Config.mk 0 1 (PortRange.mk 49152 65535 (by decide) (by decide)) false false 1)
    [] ⟨fun _ _ => none, fun _ _ _ => (0, 0)⟩

/-- Core's `Calm` law cannot be met by UDP's command and answer sides: no
strict order (irreflexive and transitive) on UDP states never rises on a
command taken and falls on every answer pulled. -/
theorem no_calm_rank {K : Type} (μ : State → K) (lt : K → K → Prop)
    (irrefl : ∀ x, ¬ lt x x) (trans : ∀ x y z, lt x y → lt y z → lt x z)
    (above : ∀ s c s', Transition s (.userStep (some c)) (.stepped true) s' →
      lt (μ s') (μ s) ∨ μ s' = μ s)
    (pull : ∀ s x s', Transition s .drainAnswer (.answer (some x)) s' → lt (μ s') (μ s)) :
    False :=
  calm_breaks_at μ lt irrefl trans above pull calmWitness rfl

/-! ## UDP's rank -/

/-- One for a filled slot. -/
def filled {α : Type} (o : Option α) : Nat := if o.isSome then 1 else 0

@[simp] theorem filled_none {α : Type} : filled (none : Option α) = 0 := rfl

@[simp] theorem filled_some {α : Type} (x : α) : filled (some x) = 1 := rfl

theorem filled_le_one {α : Type} (o : Option α) : filled o ≤ 1 := by
  cases o <;> simp

/-- What UDP can still hand out: the answer, the request for IP, the
verdict for IP, and the unread deliveries of every bound endpoint. -/
def work (s : State) : Nat :=
  filled s.answer + filled s.pending + filled s.verdict + deliveries s

/-- One when an observation hands out an item. -/
def Observation.handsOut : Observation → Nat
  | .delivery _ (some _) => 1
  | .answer (some _) => 1
  | .ip (some _) => 1
  | _ => 0

/-- What an exterior call can add to `work`: two for a command (an answer
and a request for IP), one for an input from IP. -/
def Action.calls : Action → Nat
  | .userStep (some _) => 2
  | .ipStep (some _) => 2
  | _ => 0

/-! ### Sums over the bound endpoints -/

theorem sum_update (l : List Binding) (nd : l.Nodup) (f g : Binding → Nat) (k : Binding)
    (same : ∀ x, x ≠ k → g x = f x) :
    (l.map g).sum + (if k ∈ l then f k else 0) = (l.map f).sum + (if k ∈ l then g k else 0) := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.nodup_cons] at nd
    obtain ⟨ha, nt⟩ := nd
    have ih := ih nt
    by_cases hak : a = k
    · subst hak
      have ht : (t.map g).sum = (t.map f).sum := by
        congr 1
        exact List.map_congr_left (fun x hx => same x (fun e => ha (e ▸ hx)))
      simp only [List.map_cons, List.sum_cons, List.mem_cons_self, ↓reduceIte]
      omega
    · have hka : ¬ k = a := fun e => hak e.symm
      simp only [List.map_cons, List.sum_cons, same a hak, List.mem_cons, hka, false_or]
      by_cases hkt : k ∈ t
      · simp only [hkt, ↓reduceIte] at ih ⊢
        omega
      · simp only [hkt, ↓reduceIte] at ih ⊢
        omega

theorem sum_filter_le (l : List Binding) (p : Binding → Bool) (f : Binding → Nat) :
    ((l.filter p).map f).sum ≤ (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.filter_cons]
    split <;> simp only [List.map_cons, List.sum_cons] <;> omega

/-- Changing the inbox of one endpoint changes `deliveries` by the change
in its length, when it is bound. -/
theorem deliveries_change (s s' : State) (hb : s'.bound = s.bound) (nd : s.bound.Nodup)
    (k : Binding) (same : ∀ x, x ≠ k → s'.inbox x = s.inbox x) :
    deliveries s' + (if k ∈ s.bound then (s.inbox k).length else 0) =
      deliveries s + (if k ∈ s.bound then (s'.inbox k).length else 0) := by
  unfold deliveries
  rw [hb]
  exact sum_update s.bound nd (fun b => (s.inbox b).length) (fun b => (s'.inbox b).length) k
    (fun x hx => by simp only [same x hx])

/-! ### Each kind of step -/

theorem work_drop_le (s : State) (r : DropReason) : work (drop s r) ≤ work s + 1 := by
  show work s ≤ work s + 1
  omega

theorem work_enqueue (s : State) (nd : s.bound.Nodup) (k : Binding) (d : Delivery) :
    work (enqueue s k d) ≤ work s + 1 := by
  have h := deliveries_change s (enqueue s k d) rfl nd k (fun x hx => by simp [enqueue, hx])
  have hk : ((enqueue s k d).inbox k).length = (s.inbox k).length + 1 := by simp [enqueue]
  rw [hk] at h
  show filled s.answer + filled s.pending + filled s.verdict + deliveries (enqueue s k d) ≤
    filled s.answer + filled s.pending + filled s.verdict + deliveries s + 1
  split at h <;> omega

theorem work_release (s : State) : work (release s) ≤ work s + 1 := by
  show filled s.answer + filled s.pending + filled (some Verdict.release) + deliveries s ≤
    filled s.answer + filled s.pending + filled s.verdict + deliveries s + 1
  simp only [filled_some]
  omega

theorem work_release_drop (s : State) (r : DropReason) :
    work (release (drop s r)) ≤ work s + 2 := by
  have := work_release (drop s r)
  have := work_drop_le s r
  omega

theorem work_release_enqueue (s : State) (nd : s.bound.Nodup) (k : Binding) (d : Delivery) :
    work (release (enqueue s k d)) ≤ work s + 2 := by
  have := work_release (enqueue s k d)
  have := work_enqueue s nd k d
  omega

theorem work_drop_le_two (s : State) (r : DropReason) : work (drop s r) ≤ work s + 2 := by
  have := work_drop_le s r
  omega

theorem work_enqueue_two (s : State) (nd : s.bound.Nodup) (k : Binding) (d : Delivery) :
    work (enqueue s k d) ≤ work s + 2 := by
  have := work_enqueue s nd k d
  omega

theorem work_unreachable (s : State) (p : Datagram) : work (unreachable s p) ≤ work s + 2 := by
  unfold unreachable
  split
  · show filled s.answer + filled s.pending + filled (some (Verdict.portUnreachable p)) +
        deliveries s ≤ filled s.answer + filled s.pending + filled s.verdict + deliveries s + 2
    simp only [filled_some]
    omega
  · exact work_release_drop s .noPort

/-- An input from IP adds at most two items: for a datagram, its verdict
and a delivery; for an ICMP error, a delivery. -/
theorem ipInput_work (s : State) (nd : s.bound.Nodup) (i : IpInput) :
    work (ipInput s i) ≤ work s + 2 := by
  cases i with
  | datagram p =>
    simp only [ipInput, receive]
    repeat' split
    all_goals first
      | exact work_release_drop s _
      | exact work_release_enqueue s nd _ _
      | exact work_unreachable s p
  | icmp e =>
    simp only [ipInput, receiveIcmp]
    repeat' split
    all_goals first
      | exact work_drop_le_two s _
      | exact work_enqueue_two s nd _ _

/-- A binding granted is not bound yet. -/
theorem bind_fresh {s : State} {address : Option Address} {port : Word} {b : Binding}
    (allowed : BindResult s address port (.ok b)) : b ∉ s.bound := by
  intro hm
  have hc : conflicts s b = true := by
    unfold conflicts
    exact List.any_eq_true.mpr ⟨b, hm, by simp [overlap]⟩
  rw [bind_ok_free s address port b allowed] at hc
  cases hc

theorem deliveries_bind {s : State} (h : Bounded s) {address : Option Address} {port : Word}
    {result : Except BindError Binding} (allowed : BindResult s address port result) :
    deliveries (bind s address port result) = deliveries s := by
  cases result with
  | error e => rfl
  | ok b =>
    unfold deliveries
    show ((orderedBindings (b :: s.bound)).map (fun x => (s.inbox x).length)).sum =
      (s.bound.map (fun x => (s.inbox x).length)).sum
    rw [((orderedBindings_perm _).map _).sum_eq]
    simp [h.unbound b (bind_fresh allowed)]

theorem deliveries_unbind (s : State) (b : Binding) :
    deliveries (unbind s b) ≤ deliveries s := by
  unfold deliveries
  show ((s.bound.filter (fun x => x != b)).map
      (fun y => (if y = b then [] else s.inbox y).length)).sum ≤
    (s.bound.map (fun y => (s.inbox y).length)).sum
  rw [List.map_congr_left (g := fun y => (s.inbox y).length) (fun x hx => by
    have hne : x ≠ b := by simpa using (List.mem_filter.mp hx).2
    simp [hne])]
  exact sum_filter_le _ _ _

/-- A command taken from an idle engine adds at most an answer and a request
for IP: it keeps the verdict and adds no delivery. -/
theorem command_work {s s' : State} (room : userRoom s = true) (hr : s'.verdict = s.verdict)
    (hd : deliveries s' ≤ deliveries s) : work s' ≤ work s + 2 := by
  simp only [userRoom, Bool.and_eq_true, Option.isNone_iff_eq_none] at room
  have h1 := filled_le_one s'.answer
  have h2 := filled_le_one s'.pending
  unfold work
  rw [hr, room.1, room.2]
  simp only [filled_none]
  omega

/-- Pulling a binding's oldest delivery takes exactly one item away; a pull
of nothing changes nothing. -/
theorem drainUser_work {s : State} (h : Bounded s) (nd : s.bound.Nodup) (b : Binding) :
    work (userOutput s b).2 + (Observation.delivery b (userOutput s b).1).handsOut = work s := by
  unfold userOutput
  split
  · rename_i d rest hq
    have hm : b ∈ s.bound := by
      by_contra hn
      rw [h.unbound b hn] at hq
      cases hq
    have e := deliveries_change s { s with inbox := fun x => if x = b then rest else s.inbox x }
      rfl nd b (fun x hx => by simp [hx])
    simp only [hm, ↓reduceIte, hq, List.length_cons] at e
    show filled s.answer + filled s.pending + filled s.verdict +
        deliveries { s with inbox := fun x => if x = b then rest else s.inbox x } + 1 =
      filled s.answer + filled s.pending + filled s.verdict + deliveries s
    omega
  · rfl

theorem drainAnswer_work (s : State) :
    work (answerOutput s).2 + (Observation.answer (answerOutput s).1).handsOut = work s := by
  show filled none + filled s.pending + filled s.verdict + deliveries s +
      (Observation.answer s.answer).handsOut =
    filled s.answer + filled s.pending + filled s.verdict + deliveries s
  rcases s.answer with _ | x <;> simp only [filled_none, filled_some, Observation.handsOut] <;> omega

theorem drainIp_work (s : State) :
    work (ipOutput s).2 + (Observation.ip (ipOutput s).1).handsOut = work s := by
  have hd : deliveries (ipOutput s).2 = deliveries s := by
    unfold deliveries
    simp only [ipOutput]
    repeat' split
    all_goals rfl
  unfold work
  rw [hd]
  rcases hp : s.pending with _ | q <;> rcases hr : s.verdict with _ | r <;>
    cases ht : s.ipTurn <;> simp [ipOutput, hp, hr, ht, Observation.handsOut] <;> omega

/-- A new view adds nothing: it may only take a waiting send away. -/
theorem setHost_work (s : State) (v : HostView) : work (setHost s v) ≤ work s := by
  obtain ⟨-, -, hb, hi, -, -, -, -, -, -, ha, hr, -⟩ := setHost_keeps s v
  have hd : deliveries (setHost s v) = deliveries s := by
    unfold deliveries
    rw [hb, hi]
  have hp : filled (setHost s v).pending ≤ filled s.pending := by
    rw [setHost_pending]
    cases hq : s.pending with
    | none => simp
    | some r =>
      by_cases hw : r.withdrawn v = true <;> simp [hw]
  unfold work
  rw [ha, hr, hd]
  omega

/-! ### Steps and runs -/

/-- Every step keeps the bound endpoints free of repeats. -/
theorem Transition.nodup {s s' : State} {a : Action} {o : Observation}
    (t : Transition s a o s') (nd : s.bound.Nodup) : s'.bound.Nodup := by
  cases t with
  | ipInput i => rw [ipInput_bound]; exact nd
  | userBind _ _ result _ allowed =>
    cases result with
    | error e => exact nd
    | ok b =>
      show (orderedBindings (b :: s.bound)).Nodup
      exact (orderedBindings_perm _).nodup_iff.mpr (List.nodup_cons.mpr ⟨bind_fresh allowed, nd⟩)
  | userUnbind b => exact nd.filter _
  | drainUser b => unfold userOutput; split <;> exact nd
  | drainIp => simp only [ipOutput]; split <;> exact nd
  | setHost v => rw [(setHost_keeps s v).2.2.1]; exact nd
  | _ => exact nd

/-- Each step: what it hands out plus what is still held is at most what was
held plus what its exterior call can add. -/
theorem Transition.work {s s' : State} {a : Action} {o : Observation}
    (t : Transition s a o s') (h : Bounded s) (nd : s.bound.Nodup) :
    work s' + o.handsOut ≤ work s + a.calls := by
  cases t with
  | ipEmpty => simp [Observation.handsOut, Action.calls]
  | ipFull => simp [Observation.handsOut, Action.calls]
  | ipInput i =>
    have := ipInput_work s nd i
    simp only [Observation.handsOut, Action.calls]
    omega
  | userEmpty => simp [Observation.handsOut, Action.calls]
  | userFull => simp [Observation.handsOut, Action.calls]
  | userBind address port result room allowed =>
    have := command_work (s' := bind s address port result) room rfl
      (Nat.le_of_eq (deliveries_bind h allowed))
    simp only [Observation.handsOut, Action.calls]
    omega
  | userUnbind b room =>
    have := command_work (s' := unbind s b) room rfl (deliveries_unbind s b)
    simp only [Observation.handsOut, Action.calls]
    omega
  | userSend c result room =>
    have := command_work (s' := send s c result) room rfl (Nat.le_refl _)
    simp only [Observation.handsOut, Action.calls]
    omega
  | userSource remote tos room =>
    have := command_work (s' := querySource s remote tos) room rfl (Nat.le_refl _)
    simp only [Observation.handsOut, Action.calls]
    omega
  | userMaxSizes l remote tos room =>
    have := command_work (s' := queryMaxSizes s l remote tos) room rfl (Nat.le_refl _)
    simp only [Observation.handsOut, Action.calls]
    omega
  | userAdvise adv room =>
    have := command_work (s' := advise s adv) room rfl (Nat.le_refl _)
    simp only [Observation.handsOut, Action.calls]
    omega
  | drainUser b =>
    have := drainUser_work h nd b
    simp only [Action.calls]
    omega
  | drainAnswer =>
    have := drainAnswer_work s
    simp only [Action.calls]
    omega
  | drainIp =>
    have := drainIp_work s
    simp only [Action.calls]
    omega
  | setHost v =>
    have := setHost_work s v
    simp only [Observation.handsOut, Action.calls]
    omega

/-- Each pull that hands out an item lowers `work` by exactly one, and a
pull that hands out nothing leaves it as it was. -/
theorem drain_falls {s s' : State} {a : Action} {o : Observation}
    (t : Transition s a o s') (h : Bounded s) (nd : s.bound.Nodup)
    (drain : a = .drainAnswer ∨ a = .drainIp ∨ ∃ b, a = .drainUser b) :
    work s' + o.handsOut = work s ∧ (o.handsOut = 1 → work s' + 1 = work s) ∧
      (o.handsOut = 0 → work s' = work s) := by
  have e : work s' + o.handsOut = work s := by
    cases t with
    | drainUser b => exact drainUser_work h nd b
    | drainAnswer => exact drainAnswer_work s
    | drainIp => exact drainIp_work s
    | _ => rcases drain with e | e | ⟨b, e⟩ <;> cases e
  refine ⟨e, fun one => ?_, fun zero => ?_⟩ <;> omega

/-- Along a run: what it hands out plus what is still held at the end is at
most what was held plus what its exterior calls can add. -/
theorem Run.work {s t : State} {acts : List Action} {obs : List Observation}
    (run : Run s acts obs t) (h : Bounded s) (nd : s.bound.Nodup) :
    (obs.map Observation.handsOut).sum + work t ≤ work s + (acts.map Action.calls).sum := by
  revert h nd
  induction run with
  | nil => intro _ _; simp
  | cons step _ ih =>
    intro h nd
    have one := step.work h nd
    have rest := ih (step.bounded h) (step.nodup nd)
    simp only [List.map_cons, List.sum_cons]
    omega

/-- From the start, at one `now` or across any times: the items UDP hands
out (answers, requests and verdicts for IP, deliveries to any endpoint) plus
what it still holds are at most twice the commands offered plus twice the
inputs IP handed up. Finitely many exterior calls get finitely many items
back. -/
theorem run_outputs_le (c : Config) (addresses : List Address) (ip : IpServices)
    {acts : List Action} {obs : List Observation} {t : State}
    (run : Run (c.start addresses ip) acts obs t) :
    (obs.map Observation.handsOut).sum + work t ≤ (acts.map Action.calls).sum := by
  have h := run.work (start_bounded c addresses ip) List.nodup_nil
  have h0 : work (c.start addresses ip) = 0 := rfl
  omega

#print axioms no_calm_rank
#print axioms Transition.work
#print axioms drain_falls
#print axioms run_outputs_le

end UdpSpec
