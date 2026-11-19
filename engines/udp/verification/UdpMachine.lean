import IpSteps
import Send
import UdpInitial
import UdpSpecDone

/-! # The engine as a machine

`machine_refines`: from a state related to the spec, any finite schedule of
calls into the translated engine (an IP step over an ordered source, a user
step, a read of one endpoint, the answer, the output for IP) returns
normally, keeps the relation `Rel`, and takes a spec `Run` whose actions
are the calls' actions and whose observations are what the engine gave.

`machine_fixed_view` strengthens the schedule result to one fixed canonical
runtime projection. `new_fixed_run` supplies its initial relation from the
translated constructor. `UdpObligations.lean` presents these calls as the
abstract action interface and proves `UdpSpec.Obligations` for it.

The hypotheses are environment facts: `AsRefLaw` (the caller's buffers),
the IP law for the engine's IP interface value (`IpLaw ipI s.ip`; every step
but `set_ip` keeps `s.ip`, proved with each refinement), per call, that the
caller's sources hold their inputs in order, and, for each `set_ip`, the IP
law of the new value for the view the host gives (`Call.Lawful`). -/

open Aeneas Aeneas.Std Result
open fictionet_engine_udp UdpRefines UdpEngine
open fictionet_core.net.header fictionet_core.endpoints

namespace UdpMachine

variable {P B : Type} {N M : Usize}

/-- An IP step's input: an ordered, finite source and the time. -/
structure IpFeed (B : Type) where
  {I : Type}
  src : fictionet_core.Source I (fictionet_core.stack.Up (IpInput B))
  held : I → List (IpInput B)
  valid : I → Prop
  ordered : UdpIpSteps.Ordered src held valid
  start : I
  start_valid : valid start
  now : fictionet_core.Time

/-- A user step's input: a source, what its `next` gives, and the time. -/
structure CmdFeed (B : Type) where
  {J : Type}
  src : fictionet_core.Source J (fictionet_core.stack.Down (Command B))
  start : J
  input : Option (Command B)
  after : J
  next_eq : src.next start = ok (input, after)
  now : fictionet_core.Time

/-- One call into the engine. -/
inductive Call (P B : Type) : Type 1 where
  | ip (f : IpFeed B)
  | user (f : CmdFeed B)
  | read (b : Binding)
  | answer
  | out
  /-- `set_ip`: the host's new `Ip` value, and the view it answers for. -/
  | host (ip : P) (view : UdpSpec.HostView)

/-- The spec actions a call takes. -/
def actionsOf (bytes : B → List UdpSpec.Octet) : Call P B → List UdpSpec.Action
  | .ip f => UdpIpSteps.actions bytes (f.held f.start)
  | .user f => [.userStep (f.input.map (UdpCommands.commandOf bytes))]
  | .read b => [.drainUser (binding b)]
  | .answer => [.drainAnswer]
  | .out => [.drainIp]
  | .host _ v => [.setHost v]

/-- The engine's `Ip` value after a call: the new one a `set_ip` call gives,
else the one it had. -/
def Call.ipAfter (old : P) : Call P B → P
  | .host p _ => p
  | _ => old

/-- What the host owes for a call: a new `Ip` value answers for the view it
comes with. -/
def Call.Lawful (ipI : Ip P) : Call P B → Prop
  | .host p v => IpLaw ipI p v.addresses v.services
  | _ => True

/-- One call run on the translated engine, with what it showed as spec
observations. -/
def run1 (bytes : B → List UdpSpec.Octet) (ipI : Ip P) (asRef : core.convert.AsRef B (Slice U8))
    (s : Udp P B N M) : Call P B → Result (Udp P B N M × List UdpSpec.Observation)
  | .ip f => do
    let (_, s', after) ← Udp.Insts.Fictionet_coreSMUpIpInput.step ipI asRef f.src s f.now f.start
    ok (s', UdpIpSteps.shown ((f.held f.start).length - (f.held after).length)
      (f.held f.start).length)
  | .user f => do
    let (t, s', _) ← Udp.Insts.Fictionet_coreSMDownCommand.step ipI asRef f.src s f.now f.start
    ok (s', [.stepped t.isSome])
  | .read b => do
    let (o, s') ← Udp.read ipI asRef s b
    ok (s', [.delivery (binding b) (o.map (delivery bytes))])
  | .answer => do
    let (o, s') ← Udp.impl.answer ipI asRef s
    ok (s', [.answer (o.map answerOf)])
  | .out => do
    let (o, s') ← Udp.Insts.Fictionet_coreSourceDownIpOutput.next ipI asRef s
    ok (s', [.ip (o.map (ipOutput bytes))])
  | .host p _ => do
    let s' ← Udp.set_ip ipI asRef s p
    ok (s', [.stepped true])

/-- A schedule run on the translated engine. -/
def run (bytes : B → List UdpSpec.Octet) (ipI : Ip P) (asRef : core.convert.AsRef B (Slice U8)) :
    Udp P B N M → List (Call P B) → Result (Udp P B N M × List UdpSpec.Observation)
  | s, [] => ok (s, [])
  | s, c :: cs => do
    let (s1, o1) ← run1 bytes ipI asRef s c
    let (s2, o2) ← run bytes ipI asRef s1 cs
    ok (s2, o1 ++ o2)

theorem Run.append {a b c : UdpSpec.State} {xs ys : List UdpSpec.Action}
    {os ps : List UdpSpec.Observation} (h1 : UdpSpec.Run a xs os b) (h2 : UdpSpec.Run b ys ps c) :
    UdpSpec.Run a (xs ++ ys) (os ++ ps) c := by
  induction h1 with
  | nil => exact h2
  | cons t _ ih => exact .cons t (ih h2)

/-- Only a new view changes the host's addresses or IP's services. -/
theorem Transition.env {a a' : UdpSpec.State} {act : UdpSpec.Action} {o : UdpSpec.Observation}
    (h : UdpSpec.Transition a act o a') (keeps : ∀ v, act ≠ .setHost v) :
    a'.addresses = a.addresses ∧ a'.ip = a.ip := by
  have hv := h.view
  have e : act.viewAfter a.view = a.view := by
    cases act with
    | setHost v => exact absurd rfl (keeps v)
    | _ => rfl
  rw [e] at hv
  exact ⟨congrArg (·.addresses) hv, congrArg (·.services) hv⟩

theorem Run.env {a a' : UdpSpec.State} {xs : List UdpSpec.Action} {os : List UdpSpec.Observation}
    (h : UdpSpec.Run a xs os a') (keeps : ∀ x ∈ xs, ∀ v, x ≠ .setHost v) :
    a'.addresses = a.addresses ∧ a'.ip = a.ip := by
  induction h with
  | nil => exact ⟨rfl, rfl⟩
  | cons t _ ih =>
    obtain ⟨h1, h2⟩ := Transition.env t (keeps _ List.mem_cons_self)
    obtain ⟨h3, h4⟩ := ih (fun x hx => keeps x (List.mem_cons_of_mem _ hx))
    exact ⟨h3.trans h1, h4.trans h2⟩

/-- The host's view after a run: the last view a `setHost` gave, or the
first. -/
theorem Run.view {a a' : UdpSpec.State} {xs : List UdpSpec.Action}
    {os : List UdpSpec.Observation} (h : UdpSpec.Run a xs os a') :
    a'.view = xs.foldl UdpSpec.Action.viewAfter a.view := by
  induction h with
  | nil => rfl
  | cons t _ ih => rw [ih, List.foldl_cons, t.view]

/-- One call: it returns normally, keeps `Rel`, and takes its spec run. -/
theorem run1_refines (bytes : B → List UdpSpec.Octet) (ipI : Ip P)
    (asRef : core.convert.AsRef B (Slice U8)) (hasRef : AsRefLaw asRef bytes)
    (s : Udp P B N M) (a : UdpSpec.State) (h : Rel bytes s a)
    (hip : IpLaw ipI s.ip a.addresses a.ip) (c : Call P B) (lawful : c.Lawful ipI) :
    ∃ s' os a', run1 bytes ipI asRef s c = ok (s', os) ∧ Rel bytes s' a' ∧
      s'.ip = c.ipAfter s.ip ∧ IpLaw ipI s'.ip a'.addresses a'.ip ∧
      UdpSpec.Run a (actionsOf bytes c) os a' := by
  -- Every call but `host` keeps the engine's `Ip` value and the spec's view.
  have keep : c.ipAfter s.ip = s.ip → ∀ s' os a', run1 bytes ipI asRef s c = ok (s', os) →
      Rel bytes s' a' → s'.ip = s.ip → UdpSpec.Run a (actionsOf bytes c) os a' →
      (∀ x ∈ actionsOf bytes c, ∀ v, x ≠ .setHost v) →
      ∃ s' os a', run1 bytes ipI asRef s c = ok (s', os) ∧ Rel bytes s' a' ∧
        s'.ip = c.ipAfter s.ip ∧ IpLaw ipI s'.ip a'.addresses a'.ip ∧
        UdpSpec.Run a (actionsOf bytes c) os a' := by
    intro hc s' os a' hr hrel hsip hrun hk
    obtain ⟨e1, e2⟩ := Run.env hrun hk
    exact ⟨s', os, a', hr, hrel, by rw [hsip, hc], by rw [hsip, e1, e2]; exact hip, hrun⟩
  cases c with
  | ip f =>
    obtain ⟨s', a', i', k, hk, hs, -, he, hrel, hrun, -, hsip⟩ :=
      UdpIpSteps.step_refines bytes ipI asRef hasRef
        f.src f.held f.valid f.ordered s a h f.now f.start f.start_valid
    have taken : (f.held f.start).length - (f.held i').length = k := by
      rw [he, List.length_drop]; omega
    exact keep rfl s' _ a' (by simp [run1, hs, taken]) hrel hsip hrun
      (fun x hx v e => by
        simp only [actionsOf, UdpIpSteps.actions, List.mem_map] at hx
        obtain ⟨y, -, rfl⟩ := hx
        cases e)
  | user f =>
    rcases f with ⟨src, start, input, after, hn, now⟩
    cases hroom : UdpSpec.userRoom a with
    | false =>
      have hb := UdpCommands.user_step_busy bytes ipI asRef s a h hroom src now start
      refine ⟨s, [.stepped false], a, by simp [run1, hb], h, rfl, hip, ?_⟩
      simp only [actionsOf]
      cases input with
      | none => exact .cons (.userEmpty a) (.nil a)
      | some c => exact .cons (.userFull a _ hroom) (.nil a)
    | true =>
      revert hn
      cases input with
      | none =>
        intro hn _ _
        have he := UdpCommands.user_step_empty bytes ipI asRef s a h hroom src now start
          after hn
        refine ⟨s, [.stepped false], a, by simp [run1, he], h, rfl, hip, ?_⟩
        exact .cons (.userEmpty a) (.nil a)
      | some c =>
        intro hn _ keep
        obtain ⟨s', a', hs, hrel, ht, hsip⟩ := UdpSend.user_step_refines bytes ipI asRef hasRef s a h
          hip c hroom src now start after hn
        exact keep rfl s' _ a' (by simp [run1, hs]) hrel hsip (.cons ht (.nil a'))
          (fun x hx v e => by simp only [actionsOf, List.mem_singleton] at hx; subst hx; cases e)
  | read b =>
    obtain ⟨o, s', hs, ho, hrel, hsip⟩ := read_refines bytes ipI asRef s a h b
    refine keep rfl s' _ _ (by simp only [run1, hs, bind_ok]; rfl) hrel hsip ?_
      (fun x hx v e => by simp only [actionsOf, List.mem_singleton] at hx; subst hx; cases e)
    rw [ho]
    exact .cons (.drainUser a (binding b)) (.nil _)
  | answer =>
    obtain ⟨o, s', hs, ho, hrel, hsip⟩ := UdpOutputs.answer_refines bytes ipI asRef s a h
    refine keep rfl s' _ _ (by simp only [run1, hs, bind_ok]; rfl) hrel hsip ?_
      (fun x hx v e => by simp only [actionsOf, List.mem_singleton] at hx; subst hx; cases e)
    rw [ho]
    exact .cons (.drainAnswer a) (.nil _)
  | out =>
    obtain ⟨o, s', hs, ho, hrel, hsip⟩ := UdpOutputs.ip_refines bytes ipI asRef s a h
    refine keep rfl s' _ _ (by simp only [run1, hs, bind_ok]; rfl) hrel hsip ?_
      (fun x hx v e => by simp only [actionsOf, List.mem_singleton] at hx; subst hx; cases e)
    rw [ho]
    exact .cons (.drainIp a) (.nil _)
  | host p v =>
    obtain ⟨s', hs, hrel, hsip⟩ := set_ip_refines bytes ipI asRef s a h p v lawful
    obtain ⟨ha, hi, -⟩ := UdpSpec.setHost_keeps a v
    refine ⟨s', _, _, by simp only [run1, hs, bind_ok], hrel, hsip, ?_,
      .cons (.setHost a v) (.nil _)⟩
    rw [hsip, ha, hi]
    exact lawful

/-- Any finite schedule of calls into the translated engine, from a state
related to the spec, returns normally, keeps `Rel`, and takes the spec run
of the calls' actions, observing exactly what the engine gave. -/
theorem machine_refines (bytes : B → List UdpSpec.Octet) (ipI : Ip P)
    (asRef : core.convert.AsRef B (Slice U8)) (hasRef : AsRefLaw asRef bytes) :
    ∀ (cs : List (Call P B)) (s : Udp P B N M) (a : UdpSpec.State), Rel bytes s a →
      IpLaw ipI s.ip a.addresses a.ip → (∀ c ∈ cs, c.Lawful ipI) →
      ∃ s' os a', run bytes ipI asRef s cs = ok (s', os) ∧ Rel bytes s' a' ∧
        UdpSpec.Run a (cs.flatMap (actionsOf bytes)) os a'
  | [], s, a, h, _, _ => ⟨s, [], a, rfl, h, .nil a⟩
  | c :: cs, s, a, h, hip, lawful => by
    obtain ⟨s1, o1, a1, h1, hrel1, -, hip1, hrun1⟩ := run1_refines bytes ipI asRef hasRef s a h hip c
      (lawful c List.mem_cons_self)
    obtain ⟨s2, o2, a2, h2, hrel2, hrun2⟩ := machine_refines bytes ipI asRef hasRef cs s1 a1 hrel1 hip1
      (fun x hx => lawful x (List.mem_cons_of_mem _ hx))
    exact ⟨s2, o1 ++ o2, a2, by simp [run, h1, h2], hrel2, by
      simpa [List.flatMap_cons] using Run.append hrun1 hrun2⟩

#print axioms run1_refines
#print axioms machine_refines

/-- The host's view after a schedule: the last view a `set_ip` call gave, or
`v`. -/
def viewAfter (bytes : B → List UdpSpec.Octet) (v : UdpSpec.HostView) (cs : List (Call P B)) :
    UdpSpec.HostView :=
  (cs.flatMap (actionsOf bytes)).foldl UdpSpec.Action.viewAfter v

/-- Every translated schedule takes a specification run between fixed
runtime projections, with the observations the calls actually returned. The
projection at the end is for the host's view after the schedule. -/
theorem machine_fixed_view (bytes : B → List UdpSpec.Octet) (ipI : Ip P)
    (asRef : core.convert.AsRef B (Slice U8)) (hasRef : AsRefLaw asRef bytes)
    (cs : List (Call P B)) (s : Udp P B N M) (a : UdpSpec.State) (h : Rel bytes s a)
    (hip : IpLaw ipI s.ip a.addresses a.ip) (lawful : ∀ c ∈ cs, c.Lawful ipI)
    (ordered : UdpSpec.orderedBindings a.bound = a.bound) :
    ∃ s' os, run bytes ipI asRef s cs = ok (s', os) ∧
      UdpSpec.Run (fixedView bytes a.addresses a.ip s) (cs.flatMap (actionsOf bytes)) os
        (fixedView bytes (viewAfter bytes a.view cs).addresses
          (viewAfter bytes a.view cs).services s') := by
  obtain ⟨s', os, a', hr, hrel, hrun⟩ := machine_refines bytes ipI asRef hasRef cs s a h hip lawful
  refine ⟨s', os, hr, ?_⟩
  rw [fixedView_eq bytes s a h ordered]
  have hv : a'.view = viewAfter bytes a.view cs := Run.view hrun
  have ending : fixedView bytes (viewAfter bytes a.view cs).addresses
      (viewAfter bytes a.view cs).services s' = a' := by
    rw [← hv]
    exact fixedView_eq bytes s' a' hrel (hrun.ordered ordered)
  rw [ending]
  exact hrun

/-- Construction and every finite schedule of real Rust calls agree with
the specification from its initial state to one fixed runtime projection. -/
theorem new_fixed_run (bytes : B → List UdpSpec.Octet) (ipI : Ip P)
    (asRef : core.convert.AsRef B (Slice U8)) (hasRef : AsRefLaw asRef bytes)
    (c : Config) (ip : P) (addresses : List UdpSpec.Address) (services : UdpSpec.IpServices)
    (valid : UdpInitial.Valid c M) (hip : IpLaw ipI ip addresses services)
    (cs : List (Call P B)) (lawful : ∀ c ∈ cs, c.Lawful ipI) :
    ∃ s s' os, Udp.new N M ipI asRef c ip = ok (some s) ∧
      run bytes ipI asRef s cs = ok (s', os) ∧
      UdpSpec.Run (UdpSpec.initial addresses services c.receive_buffer.val c.report_capacity.val
        ⟨port c.ephemeral_low, port c.ephemeral_high, valid.1, valid.2.1⟩
        c.report_unreachable c.require_checksum N.val)
        (cs.flatMap (actionsOf bytes)) os
        (fixedView bytes (viewAfter bytes ⟨addresses, services⟩ cs).addresses
          (viewAfter bytes ⟨addresses, services⟩ cs).services s') := by
  obtain ⟨s, hs, hsip, hrel⟩ := UdpInitial.new_refines (N := N) (M := M)
    bytes ipI asRef c ip addresses services valid
  have host : IpLaw ipI s.ip addresses services := by rw [hsip]; exact hip
  have empty : UdpSpec.orderedBindings ([] : List UdpSpec.Binding) = [] := by
    simp [UdpSpec.orderedBindings]
  obtain ⟨s', os, hr, hrun⟩ := machine_fixed_view bytes ipI asRef hasRef cs s _ hrel host lawful
    empty
  rw [fixedView_eq bytes s _ hrel empty] at hrun
  exact ⟨s, s', os, hs, hr, hrun⟩

#print axioms machine_fixed_view
#print axioms new_fixed_run

end UdpMachine
