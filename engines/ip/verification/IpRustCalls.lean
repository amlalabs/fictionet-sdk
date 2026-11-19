import IpRustObligations

/-! This file states the engine's refinement over the Rust API as it is
called: every list of calls, consisting of step with any message, the two
drains and emit_icmp, from a related state is a run of checked calls, each
with the value the call returned and the spec message it stood for. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_ip

namespace IpRust

variable {B : Type} (bytes : B → List U8)

/-- What a call handed back to its caller. -/
inductive Returned (B : Type) where
  | flag (r : Bool)
  | output (o : Option (engine.Output B))
  | frame (f : Option (engine.Frame B))

/-- A call into the engine, with what it hands back. -/
def Call.run {Draft : Type} {Q S F H : Usize} (inst : buffer.Buffer B Draft)
    (s : engine.Ip B Q S F H) : Call B → Result (Returned B × engine.Ip B Q S F H)
  | .step message => do let r ← engine.Ip.step inst s message; ok (.flag r.1, r.2)
  | .takeReceived => do let r ← engine.Ip.take_received inst s; ok (.output r.1, r.2)
  | .takeTransmitted => do let r ← engine.Ip.take_transmitted inst s; ok (.frame r.1, r.2)
  | .emitIcmp => do let r ← send.Ip.emit_icmp inst s; ok (.flag r.1, r.2)

/-- The spec message a Rust message reads as in state `s`. A message that
names a delivery by handle reads as the spec message for the delivery the
handle names, and as nothing when it names none. -/
def ReadsAs {Q S F H : Usize} (s : engine.Ip B Q S F H) : engine.Message B → IpSpec.Message → Prop
  | .ReleaseDelivery h, msg => ∃ d, Reads bytes s h d ∧ msg = .releaseDelivery d
  | .PortUnreachable4 h l, msg =>
      ∃ d, Reads bytes s h d ∧ msg = .portUnreachable4 d.invoking (linkCast l)
  | .PortUnreachable6 h g, msg => ∃ d, Reads bytes s h d ∧ msg = .portUnreachable6 d.invoking g
  | x, msg => label bytes x = some msg

/-- What a call's return value says: `some msg` when the engine took the
call, which then reads as the spec message `msg`; `none` when it refused. -/
def Call.Took {Q S F H : Usize} (s : engine.Ip B Q S F H) :
    Call B → Returned B → Option IpSpec.Message → Prop
  | .step x, .flag r, some msg => taken x r = true ∧ ReadsAs bytes s x msg
  | .step x, .flag r, none => taken x r = false
  | .takeReceived, .output (some _), some msg => msg = .takeReceived
  | .takeReceived, .output none, none => True
  | .takeTransmitted, .frame (some _), some msg => msg = .takeTransmitted
  | .takeTransmitted, .frame none, none => True
  | .emitIcmp, .flag true, some msg => msg = .emitIcmp
  | .emitIcmp, .flag false, none => True
  | _, _, _ => False

/-- One call, checked: the translated call on the Rust state returns `obs.1`
and the next Rust state; both states are related to the spec machines beside
them; a call the engine took is an admitted spec step on the message it
reads as (`obs.2`), and a call it refused changes nothing; a value handed up
by a drain is the head of the spec's queue. -/
structure Checked {Draft : Type} {Q S F H : Usize} (inst : buffer.Buffer B Draft)
    (st : engine.Ip B Q S F H × IpSpec.Machine) (call : Call B)
    (obs : Returned B × Option IpSpec.Message)
    (st' : engine.Ip B Q S F H × IpSpec.Machine) : Prop where
  runs : Call.run inst st.1 call = ok (obs.1, st'.1)
  took : call.Took bytes st.1 obs.1 obs.2
  config : st'.1.config = st.1.config
  before : Rel bytes st.1 st.2
  after : Rel bytes st'.1 st'.2
  handles : HandlesStep st.1 st'.1
  spec : match obs.2 with
    | some msg => IpSpec.Admitted (conf st.1.config Q S F H) st.2 msg st'.2
    | none => st' = st
  received : ∀ o, obs.1 = .output (some o) → st.2.received.head? = some (output bytes o)
  transmitted : ∀ f, obs.1 = .frame (some f) → st.2.transmitted.head? = some (frame bytes f)

/-- Every call from a related state is a checked call: whatever Rust message
or handle it is given, the engine returns, and what it returns is checked. -/
theorem checked_of_steps {Draft : Type} {Q S F H : Usize} {inst : buffer.Buffer B Draft}
    (steps : Steps bytes inst (Q := Q) (S := S) (F := F) (H := H))
    {s : engine.Ip B Q S F H} {m : IpSpec.Machine} (rel : Rel bytes s m)
    (kept : IpSpec.Kept (conf s.config Q S F H) m) (call : Call B) :
    ∃ obs st', Checked bytes inst (s, m) call obs st' ∧
      IpSpec.Kept (conf st'.1.config Q S F H) st'.2 := by
  have stepChecked (x : engine.Message B) (msg : IpSpec.Message) (r : Bool)
      (s' : engine.Ip B Q S F H) (run : engine.Ip.step inst s x = ok (r, s'))
      (reads : ReadsAs bytes s x msg)
      (within : Within bytes (Limits s) s m msg (taken x r) s') :
      ∃ obs st', Checked bytes inst (s, m) (.step x) obs st' ∧
        IpSpec.Kept (conf st'.1.config Q S F H) st'.2 := by
    obtain ⟨cfg, hs, out⟩ := within
    cases yes : taken x r with
    | false =>
      simp only [yes, Bool.false_eq_true, ↓reduceIte] at out
      have same := out.1
      subst s'
      refine ⟨(.flag r, none), (s, m), ?_, kept⟩
      exact ⟨by simp [Call.run, run], yes, rfl, rel, rel, hs, rfl,
        (by intro o h; cases h), (by intro f h; cases h)⟩
    | true =>
      simp only [yes, ↓reduceIte] at out
      obtain ⟨m', adm, related⟩ := out
      refine ⟨(.flag r, some msg), (s', m'), ?_, ?_⟩
      · exact ⟨by simp [Call.run, run], ⟨yes, reads⟩, cfg, rel, related, hs, adm,
          (by intro o h; cases h), (by intro f h; cases h)⟩
      · rw [cfg]
        exact IpSpec.Kept.admitted rel.valid rel.good kept adm
  cases call with
  | step x =>
    cases hx : label bytes x with
    | some msg =>
      obtain ⟨r, s', run, within⟩ := Steps.labelled bytes inst steps x msg hx s m rel kept
      exact stepChecked x msg r s' run (by cases x <;> simp_all [ReadsAs, label]) within
    | none =>
      cases x <;> simp only [label, reduceCtorEq] at hx
      · rename_i h l
        obtain ⟨r, s', run, cfg, hs, out⟩ := steps.portUnreachable4 s m rel h l
        cases r with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at out
          have same := out.1
          subst s'
          refine ⟨(.flag false, none), (s, m), ?_, kept⟩
          exact ⟨by simp [Call.run, run], rfl, rfl, rel, rel, hs, rfl,
            (by intro o h; cases h), (by intro f h; cases h)⟩
        | true =>
          simp only [↓reduceIte] at out
          obtain ⟨k, row, e, t, _, names, item, _, _, adm, related, _⟩ := out
          exact stepChecked _ _ true s' run
            ⟨delivery bytes e, ⟨row, e, names, item, rfl⟩, rfl⟩
            ⟨cfg, hs, by simp only [taken, ↓reduceIte]; exact ⟨t, adm, related⟩⟩
      · rename_i h g
        obtain ⟨r, s', run, cfg, hs, out⟩ := steps.portUnreachable6 s m rel kept h g
        cases r with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at out
          have same := out.1
          subst s'
          refine ⟨(.flag false, none), (s, m), ?_, kept⟩
          exact ⟨by simp [Call.run, run], rfl, rfl, rel, rel, hs, rfl,
            (by intro o h; cases h), (by intro f h; cases h)⟩
        | true =>
          simp only [↓reduceIte] at out
          obtain ⟨k, row, e, t, _, names, item, _, _, adm, related, _⟩ := out
          exact stepChecked _ _ true s' run
            ⟨delivery bytes e, ⟨row, e, names, item, rfl⟩, rfl⟩
            ⟨cfg, hs, by simp only [taken, ↓reduceIte]; exact ⟨t, adm, related⟩⟩
      · rename_i h
        obtain ⟨r, s', run, cfg, hs, out⟩ := steps.releaseDelivery s m rel h
        cases r with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at out
          have same := out.1
          subst s'
          refine ⟨(.flag false, none), (s, m), ?_, kept⟩
          exact ⟨by simp [Call.run, run], rfl, rfl, rel, rel, hs, rfl,
            (by intro o h; cases h), (by intro f h; cases h)⟩
        | true =>
          simp only [↓reduceIte] at out
          obtain ⟨k, row, e, _, names, item, _, adm, related, _⟩ := out
          exact stepChecked _ _ true s' run
            ⟨delivery bytes e, ⟨row, e, names, item, rfl⟩, rfl⟩
            ⟨cfg, hs, by simp only [taken, ↓reduceIte]; exact ⟨_, adm, related⟩⟩
  | takeReceived =>
    obtain ⟨r, s', run, ⟨cfg, hs, out⟩, head⟩ := steps.takeReceived s m rel
    cases r with
    | none =>
      simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at out
      have same := out.1
      subst s'
      refine ⟨(.output none, none), (s, m), ?_, kept⟩
      exact ⟨by simp [Call.run, run], trivial, rfl, rel, rel, hs, rfl,
        (by intro o h; cases h), (by intro f h; cases h)⟩
    | some o =>
      simp only [Option.isSome_some, ↓reduceIte] at out
      obtain ⟨m', adm, related⟩ := out
      refine ⟨(.output (some o), some .takeReceived), (s', m'), ?_, ?_⟩
      · exact ⟨by simp [Call.run, run], rfl, cfg, rel, related, hs, adm,
          (by intro o' h; cases h; exact (head o rfl).1), (by intro f h; cases h)⟩
      · rw [cfg]
        exact IpSpec.Kept.admitted rel.valid rel.good kept adm
  | takeTransmitted =>
    obtain ⟨r, s', run, ⟨cfg, hs, out⟩, head⟩ := steps.takeTransmitted s m rel
    cases r with
    | none =>
      simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at out
      have same := out.1
      subst s'
      refine ⟨(.frame none, none), (s, m), ?_, kept⟩
      exact ⟨by simp [Call.run, run], trivial, rfl, rel, rel, hs, rfl,
        (by intro o h; cases h), (by intro f h; cases h)⟩
    | some f =>
      simp only [Option.isSome_some, ↓reduceIte] at out
      obtain ⟨m', adm, related⟩ := out
      refine ⟨(.frame (some f), some .takeTransmitted), (s', m'), ?_, ?_⟩
      · exact ⟨by simp [Call.run, run], rfl, cfg, rel, related, hs, adm,
          (by intro o h; cases h), (by intro f' h; cases h; exact head f rfl)⟩
      · rw [cfg]
        exact IpSpec.Kept.admitted rel.valid rel.good kept adm
  | emitIcmp =>
    obtain ⟨r, s', run, cfg, hs, out⟩ := steps.emitIcmp s m rel kept
    cases r with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at out
      have same := out.1
      subst s'
      refine ⟨(.flag false, none), (s, m), ?_, kept⟩
      exact ⟨by simp [Call.run, run], trivial, rfl, rel, rel, hs, rfl,
        (by intro o h; cases h), (by intro f h; cases h)⟩
    | true =>
      simp only [↓reduceIte] at out
      obtain ⟨m', adm, related⟩ := out
      refine ⟨(.flag true, some .emitIcmp), (s', m'), ?_, ?_⟩
      · exact ⟨by simp [Call.run, run], rfl, cfg, rel, related, hs, adm,
          (by intro o h; cases h), (by intro f h; cases h)⟩
      · rw [cfg]
        exact IpSpec.Kept.admitted rel.valid rel.good kept adm

/-- Every list of calls from a related state is a run of checked calls
(`Admission.Run`), one observation each, ending in a related state. -/
theorem run_of_calls {Draft : Type} {Q S F H : Usize} {inst : buffer.Buffer B Draft}
    (steps : Steps bytes inst (Q := Q) (S := S) (F := F) (H := H))
    (calls : List (Call B)) {s : engine.Ip B Q S F H} {m : IpSpec.Machine} (rel : Rel bytes s m)
    (kept : IpSpec.Kept (conf s.config Q S F H) m) :
    ∃ obs st', Admission.Run (Checked bytes inst) (s, m) calls obs st' ∧ Rel bytes st'.1 st'.2 := by
  induction calls generalizing s m with
  | nil => exact ⟨[], (s, m), .nil _, rel⟩
  | cons call calls ih =>
    obtain ⟨obs, ⟨s', m'⟩, checked, kept'⟩ := checked_of_steps bytes steps rel kept call
    obtain ⟨observations, st', run, related⟩ := ih checked.after kept'
    exact ⟨obs :: observations, st', .cons checked run, related⟩

/-- A checked call the engine took is a call of the older `CallRun`. -/
theorem Checked.callStep {Draft : Type} {Q S F H : Usize} {inst : buffer.Buffer B Draft}
    {st st' : engine.Ip B Q S F H × IpSpec.Machine} {call : Call B} {r : Returned B}
    {msg : IpSpec.Message} (c : Checked bytes inst st call (r, some msg) st') :
    CallStep bytes inst call msg st.1 st.2 st'.1 st'.2 := by
  refine ⟨?_, c.config, c.before, c.after, c.spec, c.handles⟩
  have run := congrArg
    (fun result : Result (Returned B × engine.Ip B Q S F H) =>
      do let pair ← result; ok pair.2) c.runs
  cases call <;> simpa [Call.run, Call.next, Bind.bind, Aeneas.Std.bind_assoc] using run

end IpRust

#print axioms IpRust.checked_of_steps
#print axioms IpRust.run_of_calls
#print axioms IpRust.Checked.callStep
