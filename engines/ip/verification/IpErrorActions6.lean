import IpErrorTrace4

namespace IpSpec.Interface

open FictionetSpec.Ip

/-- A queued report records a cause of its actual invoking packet, for every
quote the later ICMP action may select. -/
def ReportCause6 (cfg : Config) (r : Report) : Prop :=
  ∃ cause, ∀ quote, ∃ message,
    errorMessage r quote = .v6 message ∧
    Icmp6ErrorFor (protocolConfig6 cfg) r.invoking cause message

def Reports6 (cfg : Config) (s : Machine) : Prop :=
  ∀ r ∈ s.errors, r.ipv6 = true → ReportCause6 cfg r

theorem reportCause6_port (cfg : Config) (invoking : Bytes) :
    ReportCause6 cfg ⟨true, 1, 4, 0, invoking⟩ :=
  ⟨.portUnreachable, fun quote => ⟨.destinationUnreachable 4 quote, rfl, quote, rfl⟩⟩

theorem reportCause6_header (cfg : Config) (p : Bytes) (limit code pointer : Nat)
    (e : Ipv6Error)
    (has : Ipv6HasError (protocolConfig6 cfg) (problem6 p limit code pointer).invoking e)
    (report : e.report = .parameterProblem code pointer) :
    ReportCause6 cfg (problem6 p limit code pointer) := by
  refine ⟨.headerError e, fun quote =>
    ⟨.parameterProblem (BitVec.ofNat 8 code) (BitVec.ofNat 32 pointer) quote,
      errorMessage_problem6 p limit code pointer quote, has, ?_⟩⟩
  rw [report]
  exact ⟨quote, rfl⟩

theorem reports6_report {cfg : Config} {s : Machine} (valid : Reports6 cfg s)
    (allowed : Bool) (r : Report) (cause : r.ipv6 = true → ReportCause6 cfg r) :
    Reports6 cfg (s.report allowed r) := by
  intro x member family
  cases allowed with
  | false => exact valid x member family
  | true =>
    simp [Machine.report] at member
    rcases member with old | same
    · exact valid x old family
    · subst same; exact cause family

def ErrorMessage6 : Icmp6Message → Prop
  | .destinationUnreachable .. | .packetTooBig .. | .timeExceeded .. |
      .parameterProblem .. | .otherError .. => True
  | _ => False

def messageQuote6 : Icmp6Message → Bytes
  | .destinationUnreachable _ quote | .packetTooBig _ quote |
      .timeExceeded _ quote | .parameterProblem _ _ quote => quote
  | _ => []

def OutgoingCause6 (cfg : Config) (o : IcmpOutgoing) : Prop :=
  ∀ message, o.message = .v6 message → ErrorMessage6 message →
    ∃ invoking cause, Icmp6ErrorFor (protocolConfig6 cfg) invoking cause message ∧
      Icmp6Quote 0 invoking (messageQuote6 message) ∧ o.destination = source6 invoking

def OutgoingCauses6 (cfg : Config) (s : Machine) : Prop :=
  ∀ o ∈ s.icmpTransmitted, OutgoingCause6 cfg o

theorem errorAction_cause6 {cfg : Config} {s : Machine} {r : Report} {effect : IcmpEffect}
    (step : ErrorAction cfg s r effect)
    (cause : r.ipv6 = true → ReportCause6 cfg r) :
    ∀ o ∈ effect.outgoing, OutgoingCause6 cfg o := by
  cases step with
  | send source quote sourceValid enabled credit quoted bounded =>
    intro o member message matching error
    have same : o = ⟨source, if r.ipv6 then source6 r.invoking else source4 r.invoking,
        0, if r.ipv6 then s.hopLimit else s.ttl, [], errorMessage r quote, !r.ipv6⟩ := by
      simpa only [List.mem_singleton] using member
    rw [same] at matching
    cases family : r.ipv6 with
    | true =>
      obtain ⟨why, fact⟩ := cause family
      obtain ⟨actual, equal, valid⟩ := fact quote
      have quotedMessage : messageQuote6 actual = quote := by
        simp only [errorMessage, family, ite_true] at equal
        split at equal <;> cases equal <;> rfl
      have eq : actual = message := IcmpMessage.v6.inj (equal.symm.trans matching)
      subst eq
      refine ⟨r.invoking, why, valid, ?_, ?_⟩
      · rw [quotedMessage]
        simp only [family, ite_true] at quoted
        exact ⟨by decide, quoted⟩
      · rw [same]
        simp only [family, ite_true]
    | false =>
      simp only [errorMessage, family, Bool.false_eq_true, ite_false] at matching
      cases matching
  | limited | disabled | noSource => intro o member; cases member

theorem icmpAction_cause6 {cfg : Config} {s : Machine} {c : Control} {effect : IcmpEffect}
    (step : IcmpAction cfg s c effect) : ∀ o ∈ effect.outgoing, OutgoingCause6 cfg o := by
  cases step with
  | echo4 =>
    intro o member message same error
    simp only [List.mem_singleton] at member
    subst member
    cases same
  | echo6 =>
    intro o member message same error
    simp only [List.mem_singleton] at member
    subst member
    cases same
    cases error
  | error4 | error6 =>
    intro o member
    rw [reportReceived_outgoing] at member
    cases member
  | _ => intro o member; cases member

theorem icmpDrain_causes6 {cfg : Config} {s after : Machine} (step : IcmpDrain cfg s after)
    (reports : Reports6 cfg s) (outgoing : OutgoingCauses6 cfg s) :
    OutgoingCauses6 cfg after := by
  induction step with
  | done => exact outgoing
  | control s after c rest effect head action drain ih =>
    apply ih reports
    intro o member
    simp only [IcmpEffect.apply, List.mem_append] at member
    rcases member with prior | new
    · exact outgoing o prior
    · exact icmpAction_cause6 action o new
  | error s after r rest effect head action drain ih =>
    have tailReports : Reports6 cfg (effect.apply { s with errors := rest }) := by
      intro report member family
      exact reports report (by rw [head]; exact List.mem_cons_of_mem _ member) family
    apply ih tailReports
    intro o member
    simp only [IcmpEffect.apply, List.mem_append] at member
    rcases member with prior | new
    · exact outgoing o prior
    · exact errorAction_cause6 action (reports r (by rw [head]; simp)) o new

theorem reports6_empty {cfg : Config} {s : Machine} (empty : s.errors = []) : Reports6 cfg s := by
  intro r member
  rw [empty] at member
  cases member

#print axioms reportCause6_header
#print axioms reportCause6_port
#print axioms errorAction_cause6
#print axioms icmpAction_cause6
#print axioms icmpDrain_causes6

end IpSpec.Interface
