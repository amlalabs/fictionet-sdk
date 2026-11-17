import IpSteps
import Send
import UdpInitial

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
keeps `s.ip`, proved with each refinement), and, per call, that the caller's
sources hold their inputs in order. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_udp UdpRefines UdpEngine

namespace UdpMachine

variable {P B : Type} {N M : Usize}

/-- An IP step's input: an ordered, finite source and the time. -/
structure IpFeed (B : Type) where
  {I : Type}
  src : fictionet_core.Source I (IpInput B)
  held : I → List (IpInput B)
  valid : I → Prop
  ordered : UdpIpSteps.Ordered src held valid
  start : I
  start_valid : valid start
  now : fictionet_core.Time

/-- A user step's input: a source, what its `next` gives, and the time. -/
structure CmdFeed (B : Type) where
  {J : Type}
  src : fictionet_core.Source J (Command B)
  start : J
  input : Option (Command B)
  after : J
  next_eq : src.next start = ok (input, after)
  now : fictionet_core.Time

/-- One call into the engine. -/
inductive Call (B : Type) : Type 1 where
  | ip (f : IpFeed B)
  | user (f : CmdFeed B)
  | read (b : Binding)
  | answer
  | out

/-- The spec actions a call takes. -/
def actionsOf (bytes : B → List UdpSpec.Octet) : Call B → List UdpSpec.Action
  | .ip f => UdpIpSteps.actions bytes (f.held f.start)
  | .user f => [.userStep (f.input.map (UdpCommands.commandOf bytes))]
  | .read b => [.drainUser (binding b)]
  | .answer => [.drainAnswer]
  | .out => [.drainIp]

/-- One call run on the translated engine, with what it showed as spec
observations. -/
def run1 (bytes : B → List UdpSpec.Octet) (ipI : Ip P) (asRef : core.convert.AsRef B (Slice U8))
    (s : Udp P B N M) : Call B → Result (Udp P B N M × List UdpSpec.Observation)
  | .ip f => do
    let (_, s', _) ← Udp.Insts.Fictionet_coreSMIpInput.step ipI asRef f.src s f.now f.start
    ok (s', List.replicate (f.held f.start).length (.stepped true))
  | .user f => do
    let (t, s', _) ← Udp.Insts.Fictionet_coreSMCommand.step ipI asRef f.src s f.now f.start
    ok (s', [.stepped t.isSome])
  | .read b => do
    let (o, s') ← Udp.read ipI asRef s b
    ok (s', [.delivery (binding b) (o.map (delivery bytes))])
  | .answer => do
    let (o, s') ← Udp.Insts.Fictionet_coreSourceAnswer.next s
    ok (s', [.answer (o.map answerOf)])
  | .out => do
    let (o, s') ← Udp.Insts.Fictionet_coreSourceIpOutput.next s
    ok (s', [.ip (o.map (ipOutput bytes))])

/-- A schedule run on the translated engine. -/
def run (bytes : B → List UdpSpec.Octet) (ipI : Ip P) (asRef : core.convert.AsRef B (Slice U8)) :
    Udp P B N M → List (Call B) → Result (Udp P B N M × List UdpSpec.Observation)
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

/-- No transition changes the host's addresses or IP's services. -/
theorem Transition.env {a a' : UdpSpec.State} {act : UdpSpec.Action} {o : UdpSpec.Observation}
    (h : UdpSpec.Transition a act o a') : a'.addresses = a.addresses ∧ a'.ip = a.ip := by
  cases h <;>
    first
    | exact ⟨rfl, rfl⟩
    | (simp only [UdpSpec.ipInput, UdpSpec.receive, UdpSpec.receiveIcmp, UdpSpec.unreachable,
        UdpSpec.drop, UdpSpec.enqueue]
       repeat' split
       all_goals exact ⟨rfl, rfl⟩)
    | (simp only [UdpSpec.userOutput, UdpSpec.ipOutput]
       repeat' split
       all_goals exact ⟨rfl, rfl⟩)

theorem Run.env {a a' : UdpSpec.State} {xs : List UdpSpec.Action} {os : List UdpSpec.Observation}
    (h : UdpSpec.Run a xs os a') : a'.addresses = a.addresses ∧ a'.ip = a.ip := by
  induction h with
  | nil => exact ⟨rfl, rfl⟩
  | cons t _ ih =>
    obtain ⟨h1, h2⟩ := Transition.env t
    exact ⟨ih.1.trans h1, ih.2.trans h2⟩

/-- One call: it returns normally, keeps `Rel`, and takes its spec run. -/
theorem run1_refines (bytes : B → List UdpSpec.Octet) (ipI : Ip P)
    (asRef : core.convert.AsRef B (Slice U8)) (hasRef : AsRefLaw asRef bytes)
    (s : Udp P B N M) (a : UdpSpec.State) (h : Rel bytes s a)
    (hip : IpLaw ipI s.ip a.addresses a.ip) (c : Call B) :
    ∃ s' os a', run1 bytes ipI asRef s c = ok (s', os) ∧ Rel bytes s' a' ∧ s'.ip = s.ip ∧
      UdpSpec.Run a (actionsOf bytes c) os a' := by
  cases c with
  | ip f =>
    obtain ⟨s', a', i', hs, -, -, hrel, hrun, hsip⟩ := UdpIpSteps.step_refines bytes ipI asRef hasRef
      f.src f.held f.valid f.ordered s a h f.now f.start f.start_valid
    exact ⟨s', _, a', by simp [run1, hs], hrel, hsip, hrun⟩
  | user f =>
    rcases f with ⟨src, start, input, after, hn, now⟩
    cases hroom : UdpSpec.userRoom a with
    | false =>
      have hb := UdpCommands.user_step_busy bytes ipI asRef s a h hroom src now start
      refine ⟨s, [.stepped false], a, by simp [run1, hb], h, rfl, ?_⟩
      simp only [actionsOf]
      cases input with
      | none => exact .cons (.userEmpty a) (.nil a)
      | some c => exact .cons (.userFull a _ hroom) (.nil a)
    | true =>
      revert hn
      cases input with
      | none =>
        intro hn
        have he := UdpCommands.user_step_empty bytes ipI asRef s a h hroom src now start
          after hn
        refine ⟨s, [.stepped false], a, by simp [run1, he], h, rfl, ?_⟩
        exact .cons (.userEmpty a) (.nil a)
      | some c =>
        intro hn
        obtain ⟨s', a', hs, hrel, ht, hsip⟩ := UdpSend.user_step_refines bytes ipI asRef hasRef s a h
          hip c hroom src now start after hn
        refine ⟨s', [.stepped true], a', by simp [run1, hs], hrel, hsip, ?_⟩
        exact .cons ht (.nil a')
  | read b =>
    obtain ⟨o, s', hs, ho, hrel, hsip⟩ := read_refines bytes ipI asRef s a h b
    refine ⟨s', _, _, by simp only [run1, hs, bind_ok]; rfl, hrel, hsip, ?_⟩
    rw [ho]
    exact .cons (.drainUser a (binding b)) (.nil _)
  | answer =>
    obtain ⟨o, s', hs, ho, hrel, hsip⟩ := UdpOutputs.answer_refines bytes s a h
    refine ⟨s', _, _, by simp only [run1, hs, bind_ok]; rfl, hrel, hsip, ?_⟩
    rw [ho]
    exact .cons (.drainAnswer a) (.nil _)
  | out =>
    obtain ⟨o, s', hs, ho, hrel, hsip⟩ := UdpOutputs.ip_refines bytes s a h
    refine ⟨s', _, _, by simp only [run1, hs, bind_ok]; rfl, hrel, hsip, ?_⟩
    rw [ho]
    exact .cons (.drainIp a) (.nil _)

/-- Any finite schedule of calls into the translated engine, from a state
related to the spec, returns normally, keeps `Rel`, and takes the spec run
of the calls' actions, observing exactly what the engine gave. -/
theorem machine_refines (bytes : B → List UdpSpec.Octet) (ipI : Ip P)
    (asRef : core.convert.AsRef B (Slice U8)) (hasRef : AsRefLaw asRef bytes) :
    ∀ (cs : List (Call B)) (s : Udp P B N M) (a : UdpSpec.State), Rel bytes s a →
      IpLaw ipI s.ip a.addresses a.ip →
      ∃ s' os a', run bytes ipI asRef s cs = ok (s', os) ∧ Rel bytes s' a' ∧
        UdpSpec.Run a (cs.flatMap (actionsOf bytes)) os a'
  | [], s, a, h, _ => ⟨s, [], a, rfl, h, .nil a⟩
  | c :: cs, s, a, h, hip => by
    obtain ⟨s1, o1, a1, h1, hrel1, hsip1, hrun1⟩ := run1_refines bytes ipI asRef hasRef s a h hip c
    obtain ⟨he1, he2⟩ := Run.env hrun1
    have hip1 : IpLaw ipI s1.ip a1.addresses a1.ip := by rw [hsip1, he1, he2]; exact hip
    obtain ⟨s2, o2, a2, h2, hrel2, hrun2⟩ := machine_refines bytes ipI asRef hasRef cs s1 a1 hrel1 hip1
    exact ⟨s2, o1 ++ o2, a2, by simp [run, h1, h2], hrel2, by
      simpa [List.flatMap_cons] using Run.append hrun1 hrun2⟩

#print axioms run1_refines
#print axioms machine_refines

/-- Every translated schedule takes a specification run between fixed
runtime projections, with the observations the calls actually returned. -/
theorem machine_fixed_view (bytes : B → List UdpSpec.Octet) (ipI : Ip P)
    (asRef : core.convert.AsRef B (Slice U8)) (hasRef : AsRefLaw asRef bytes)
    (cs : List (Call B)) (s : Udp P B N M) (a : UdpSpec.State) (h : Rel bytes s a)
    (hip : IpLaw ipI s.ip a.addresses a.ip)
    (ordered : UdpSpec.orderedBindings a.bound = a.bound) :
    ∃ s' os, run bytes ipI asRef s cs = ok (s', os) ∧
      UdpSpec.Run (fixedView bytes a.addresses a.ip s) (cs.flatMap (actionsOf bytes)) os
        (fixedView bytes a.addresses a.ip s') := by
  obtain ⟨s', os, a', hr, hrel, hrun⟩ := machine_refines bytes ipI asRef hasRef cs s a h hip
  refine ⟨s', os, hr, ?_⟩
  rw [fixedView_eq bytes s a h ordered]
  obtain ⟨addresses, services⟩ := Run.env hrun
  have ending : fixedView bytes a.addresses a.ip s' = a' := by
    rw [← addresses, ← services]
    exact fixedView_eq bytes s' a' hrel (hrun.ordered ordered)
  rw [ending]
  exact hrun

/-- Construction and every finite schedule of real Rust calls agree with
the specification from its initial state to one fixed runtime projection. -/
theorem new_fixed_run (bytes : B → List UdpSpec.Octet) (ipI : Ip P)
    (asRef : core.convert.AsRef B (Slice U8)) (hasRef : AsRefLaw asRef bytes)
    (c : Config) (ip : P) (addresses : List UdpSpec.Address) (services : UdpSpec.IpServices)
    (valid : UdpInitial.Valid c M) (hip : IpLaw ipI ip addresses services)
    (cs : List (Call B)) :
    ∃ s s' os, Udp.new N M ipI asRef c ip = ok (some s) ∧
      run bytes ipI asRef s cs = ok (s', os) ∧
      UdpSpec.Run (UdpSpec.initial addresses services c.receive_buffer.val c.report_capacity.val
        ⟨port c.ephemeral_low, port c.ephemeral_high, valid.1, valid.2.1⟩
        c.report_unreachable c.require_checksum N.val)
        (cs.flatMap (actionsOf bytes)) os (fixedView bytes addresses services s') := by
  obtain ⟨s, hs, hsip, hrel⟩ := UdpInitial.new_refines (N := N) (M := M)
    bytes ipI asRef c ip addresses services valid
  have host : IpLaw ipI s.ip addresses services := by rw [hsip]; exact hip
  have empty : UdpSpec.orderedBindings ([] : List UdpSpec.Binding) = [] := by
    simp [UdpSpec.orderedBindings]
  obtain ⟨s', os, hr, hrun⟩ := machine_fixed_view bytes ipI asRef hasRef cs s _ hrel host empty
  rw [fixedView_eq bytes s _ hrel empty] at hrun
  exact ⟨s, s', os, hs, hr, hrun⟩

#print axioms machine_fixed_view
#print axioms new_fixed_run

end UdpMachine
