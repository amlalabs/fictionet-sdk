import IpErrorCauses
import IpProgress

namespace IpSpec.Interface

open FictionetSpec.Ip

/-- Every possible quote of a report uses a message for its actual cause.
Quote length and immutability are separately established by ErrorAction. -/
def ReportCause4 (cfg : Config) (r : Report) : Prop :=
  ∃ cause, ∀ quote, ∃ message,
    errorMessage r quote = .v4 message ∧
    Icmp4ErrorFor (errorContext4 cfg) r.invoking cause message

def Reports4 (cfg : Config) (s : Machine) : Prop :=
  ∀ r ∈ s.errors, r.ipv6 = false → ReportCause4 cfg r

theorem reportCause4_problem (cfg : Config) (p : Bytes) (pointer : Nat)
    (wf : WellFormed4 p) (fault : optionsFault4 p = some pointer) :
    ReportCause4 cfg (problem4 (datagram4 p) pointer) := by
  have wf' := (datagram4_facts p wf).1
  have fault' : optionsFault4 (datagram4 p) = some pointer := by
    rw [(datagram4_checks cfg p .unicast wf).1, fault]
  obtain ⟨e, has, report⟩ := optionsFault4_cause _ wf' pointer fault'
  refine ⟨.headerError e, fun quote => ⟨.parameterProblem 0 (BitVec.ofNat 8 pointer) quote,
    rfl, has, ?_⟩⟩
  rw [report]
  exact ⟨quote, rfl⟩

theorem reportCause4_route (cfg : Config) (p : Bytes) (wf : WellFormed4 p)
    (sound : optionsFault4 p = none) (unfinished : routeOpen4 p = true) :
    ReportCause4 cfg (routeFailed4 (datagram4 p)) := by
  have wf' := (datagram4_facts p wf).1
  obtain ⟨options, route, _⟩ := datagram4_checks cfg p .unicast wf
  exact ⟨.sourceRouteFailed, fun quote => ⟨.destinationUnreachable 5 none quote, rfl,
    routeFailed4_errorFor cfg _ quote wf' (options.trans sound) (route.trans unfinished)⟩⟩

theorem reportCause4_unknown (cfg : Config) (p : Bytes) (b : LinkCast)
    (wf : WellFormed4 p) (addressed : Addressed4 cfg p b) (clean : Clean4 p)
    (initial : v4FragmentOffset p = 0) (other : v4Protocol p ≠ 1)
    (unknown : cfg.upper4 (v4Protocol p) = false) :
    ReportCause4 cfg (unreachable4 (datagram4 p)) :=
  ⟨.protocolUnreachable, fun quote => ⟨.destinationUnreachable 2 none quote, rfl,
    unreachable4_errorFor cfg p quote b wf addressed clean initial other unknown⟩⟩

theorem reportCause4_port (cfg : Config) (p : Bytes) (b : LinkCast)
    (wf : WellFormed4 p) (addressed : Addressed4 cfg p b) (clean : Clean4 p)
    (initial : v4FragmentOffset p = 0) (known : cfg.upper4 (v4Protocol p) = true) :
    ReportCause4 cfg ⟨false, 3, 3, 0, datagram4 p⟩ :=
  ⟨.portUnreachable, fun quote => ⟨.destinationUnreachable 3 none quote, rfl,
    port4_errorFor cfg p quote b wf addressed clean initial known⟩⟩

theorem reportCause4_timeout (cfg : Config) {k : Key} {r : Reassembly}
    {packets : List (Nat × Bytes)} (held : Reassembly4.Held k r packets)
    (z : Zero) (zero : r.zero = some z) (source destination : Bytes) (protocol ident : Nat) :
    ReportCause4 cfg (timeExceeded (.v4 source destination protocol ident) z) :=
  ⟨.reassemblyTimeout, fun quote => ⟨.timeExceeded 1 quote, rfl,
    held_timeout4_errorFor cfg held z zero quote⟩⟩

theorem reports4_report {cfg : Config} {s : Machine} (valid : Reports4 cfg s)
    (allowed : Bool) (r : Report) (cause : r.ipv6 = false → ReportCause4 cfg r) :
    Reports4 cfg (s.report allowed r) := by
  intro x member family
  cases allowed with
  | false => exact valid x member family
  | true =>
    simp [Machine.report] at member
    rcases member with old | same
    · exact valid x old family
    · subst same; exact cause family

theorem protocol_header4 (p : Bytes) (wf : WellFormed4 p) :
    v4Protocol (header4 p) = v4Protocol p := by
  exact byteAt_take p _ 9 (by have := wf.2.2.1; omega)

theorem protocol_reassembled4 (p : Bytes) (wf : WellFormed4 p) (n code : Nat) :
    v4Protocol (reassembledEcn4 (header4 p) n code) = v4Protocol p := by
  simpa [v4Protocol, reassembledEcn4, reassembled4, Reassembly4.byteAt_set] using
    protocol_header4 p wf

theorem addressed_same_key4 (cfg : Config) (p first : Bytes) (b : LinkCast)
    (addressed : Addressed4 cfg p b) (key : key4 first = key4 p) :
    Addressed4 cfg first .unicast := by
  obtain ⟨source, destination, _, _⟩ := Key.v4.inj key
  exact ⟨by rw [destination]; exact addressed.1,
    by rw [source]; exact addressed.2.1, fun impossible => by cases impossible⟩

theorem reports4_dispatch {cfg : Config} {s after : Machine} {header payload invoking : Bytes}
    {fragmented reportable : Bool}
    (step : Dispatch4 cfg header payload fragmented reportable invoking s after)
    (old : Reports4 cfg s)
    (unknown : v4Protocol header ≠ 1 → cfg.upper4 (v4Protocol header) = false →
      ReportCause4 cfg (unreachable4 invoking)) : Reports4 cfg after := by
  cases step with
  | unknown protocol unsupported =>
    exact reports4_report old _ _ (fun _ => unknown protocol.1 unsupported)
  | _ => exact old

/-- Receiving IPv4 can queue only a header error the parser found, a failed
source route, or Protocol Unreachable for the actual addressed packet. On
completion the invoking header is the saved received fragment zero. -/
theorem reports4_receive {cfg : Config} (valid : cfg.Valid) {s after : Machine}
    {p : Bytes} {b : LinkCast} (step : Receive4 cfg s p b after)
    (hist : Key → List (Nat × Bytes)) (held : Reassembly4.Inv s hist) (fresh : Fresh cfg s)
    (old : Reports4 cfg s) : Reports4 cfg after := by
  cases step with
  | badOption =>
    exact reports4_report old _ _ (fun _ =>
      reportCause4_problem cfg p _ ‹WellFormed4 p› ‹optionsFault4 p = some _›)
  | sourceRouteFailed =>
    exact reports4_report old _ _ (fun _ =>
      reportCause4_route cfg p ‹WellFormed4 p› ‹optionsFault4 p = none› ‹routeOpen4 p = true›)
  | whole =>
    rename_i middle wf clean whole flush addressed dispatch
    have middleOld : Reports4 cfg middle := by
      rcases flush with same | ⟨_, same⟩ <;> subst same <;> exact old
    apply reports4_dispatch dispatch middleOld
    intro other unknown
    rw [protocol_header4 p wf] at other unknown
    exact reportCause4_unknown cfg p b wf addressed clean whole.2 other unknown
  | finish =>
    rename_i g n z out code fits sized wf clean fragmented shape room _ addressed done reassembled ecn
      dispatch
    obtain ⟨tracked, _, _⟩ :=
      Reassembly4.held_arriving valid held fresh b wf clean fragmented shape
    obtain ⟨tp, among, initial, header, invoking⟩ := tracked.zero z done.2.2
    obtain ⟨wf0, clean0, key0, _, _⟩ := tracked.packets tp among
    have proto : v4Protocol (reassembledEcn4 z.header n code) = v4Protocol tp.2 := by
      rw [header]; exact protocol_reassembled4 tp.2 wf0 n code
    apply reports4_dispatch dispatch old
    intro other unknown
    rw [proto] at other unknown
    rw [invoking]
    exact reportCause4_unknown cfg tp.2 .unicast wf0 (addressed_same_key4 cfg p tp.2 b addressed key0)
      clean0 initial other unknown
  | _ => exact old

/-- Retained transport deliveries preserve the actual accepted packet used
as an invoking packet if the transport subsequently reports an absent port. -/
def DeliveryAccepted4 (cfg : Config) (d : Delivery) : Prop :=
  ∃ p b, d.invoking = datagram4 p ∧ WellFormed4 p ∧ Addressed4 cfg p b ∧ Clean4 p ∧
    v4FragmentOffset p = 0 ∧ cfg.upper4 (v4Protocol p) = true

def Deliveries4 (cfg : Config) (s : Machine) : Prop :=
  ∀ d ∈ s.delivered, d.ipv6 = false → DeliveryAccepted4 cfg d

theorem report_delivered (s : Machine) (allowed : Bool) (r : Report) :
    (s.report allowed r).delivered = s.delivered := by cases allowed <;> rfl

theorem deliveries4_dispatch {cfg : Config} {s after : Machine} {header payload invoking : Bytes}
    {fragmented reportable : Bool}
    (step : Dispatch4 cfg header payload fragmented reportable invoking s after)
    (old : Deliveries4 cfg s)
    (accepted : cfg.upper4 (v4Protocol header) = true →
      ∃ p b, invoking = datagram4 p ∧ WellFormed4 p ∧ Addressed4 cfg p b ∧ Clean4 p ∧
        v4FragmentOffset p = 0 ∧ cfg.upper4 (v4Protocol p) = true) : Deliveries4 cfg after := by
  cases step with
  | upper spec other known specific =>
    intro d member family
    simp only [Machine.deliver, List.mem_append, List.mem_singleton] at member
    rcases member with prior | same
    · exact old d prior family
    · subst same
      exact accepted known
  | _ => simpa only [Deliveries4, Machine.drop, Machine.emit, Machine.put_eq, report_delivered] using old

theorem deliveries4_receive {cfg : Config} (valid : cfg.Valid) {s after : Machine}
    {p : Bytes} {b : LinkCast} (step : Receive4 cfg s p b after)
    (hist : Key → List (Nat × Bytes)) (held : Reassembly4.Inv s hist) (fresh : Fresh cfg s)
    (old : Deliveries4 cfg s) : Deliveries4 cfg after := by
  cases step with
  | whole =>
    rename_i middle wf clean whole flush addressed dispatch
    have middleOld : Deliveries4 cfg middle := by
      rcases flush with same | ⟨_, same⟩ <;> subst same <;> exact old
    apply deliveries4_dispatch dispatch middleOld
    intro known
    rw [protocol_header4 p wf] at known
    exact ⟨p, b, rfl, wf, addressed, clean, whole.2, known⟩
  | finish =>
    rename_i g n z out code fits sized wf clean fragmented shape room _ addressed done reassembled ecn
      dispatch
    obtain ⟨tracked, _, _⟩ :=
      Reassembly4.held_arriving valid held fresh b wf clean fragmented shape
    obtain ⟨tp, among, initial, header, invoking⟩ := tracked.zero z done.2.2
    obtain ⟨wf0, clean0, key0, _, _⟩ := tracked.packets tp among
    have proto : v4Protocol (reassembledEcn4 z.header n code) = v4Protocol tp.2 := by
      rw [header]; exact protocol_reassembled4 tp.2 wf0 n code
    apply deliveries4_dispatch dispatch old
    intro known
    rw [proto] at known
    exact ⟨tp.2, .unicast, invoking, wf0, addressed_same_key4 cfg p tp.2 b addressed key0,
      clean0, initial, known⟩
  | _ => simpa only [Deliveries4, Machine.drop, Machine.emit, Machine.put_eq, report_delivered] using old

theorem reports4_receive6 {cfg : Config} {s after : Machine} {p : Bytes}
    {limit nh position field : Nat} {first lm fragmented : Bool}
    (step : Receive6 cfg s p limit nh position field first lm fragmented after)
    (old : Reports4 cfg s) : Reports4 cfg after := by
  induction step with
  | upper =>
    rename_i dispatch
    cases dispatch <;> exact old
  | atomic | finish => rename_i ih; exact ih old
  | problem | unaligned | tooLong | headless =>
    exact reports4_report old _ _ (fun impossible => by cases impossible)
  | _ => exact old

theorem deliveries4_receive6 {cfg : Config} {s after : Machine} {p : Bytes}
    {limit nh position field : Nat} {first lm fragmented : Bool}
    (step : Receive6 cfg s p limit nh position field first lm fragmented after)
    (old : Deliveries4 cfg s) : Deliveries4 cfg after := by
  induction step with
  | upper =>
    rename_i dispatch
    cases dispatch with
    | upper =>
      intro d member family
      simp only [Machine.deliver, List.mem_append, List.mem_singleton] at member
      rcases member with prior | same
      · exact old d prior family
      · subst same; cases family
    | _ => simpa only [Deliveries4, Machine.drop, Machine.emit, Machine.put_eq, report_delivered] using old
  | atomic | finish => rename_i ih; exact ih old
  | _ => simpa only [Deliveries4, Machine.drop, Machine.emit, Machine.put_eq, report_delivered] using old

def ErrorMessage4 : Icmp4Message → Prop
  | .destinationUnreachable .. | .sourceQuench .. | .redirect .. | .timeExceeded .. |
      .parameterProblem .. => True
  | _ => False

def messageQuote4 : Icmp4Message → Bytes
  | .destinationUnreachable _ _ quote | .sourceQuench _ quote | .redirect _ _ quote |
      .timeExceeded _ quote | .parameterProblem _ _ quote => quote
  | _ => []

def OutgoingCause4 (cfg : Config) (o : IcmpOutgoing) : Prop :=
  ∀ message, o.message = .v4 message → ErrorMessage4 message →
    ∃ invoking cause, Icmp4ErrorFor (errorContext4 cfg) invoking cause message ∧
      Icmp4Quote invoking (messageQuote4 message) ∧ o.destination = source4 invoking

def OutgoingCauses4 (cfg : Config) (s : Machine) : Prop :=
  ∀ o ∈ s.icmpTransmitted, OutgoingCause4 cfg o

theorem errorAction_cause4 {cfg : Config} {s : Machine} {r : Report} {effect : IcmpEffect}
    (step : ErrorAction cfg s r effect)
    (cause : r.ipv6 = false → ReportCause4 cfg r) :
    ∀ o ∈ effect.outgoing, OutgoingCause4 cfg o := by
  cases step with
  | send source quote sourceValid enabled credit quoted bounded =>
    intro o member message matching error
    have same : o = ⟨source, if r.ipv6 then source6 r.invoking else source4 r.invoking,
        0, if r.ipv6 then s.hopLimit else s.ttl, [], errorMessage r quote, !r.ipv6⟩ := by
      simpa only [List.mem_singleton] using member
    rw [same] at matching
    cases family : r.ipv6 with
    | false =>
      obtain ⟨why, fact⟩ := cause family
      obtain ⟨actual, equal, valid⟩ := fact quote
      have quotedMessage : messageQuote4 actual = quote := by
        simp only [errorMessage, family, Bool.false_eq_true, ite_false] at equal
        split at equal <;> cases equal <;> rfl
      have eq : actual = message := IcmpMessage.v4.inj (equal.symm.trans matching)
      subst eq
      refine ⟨r.invoking, why, valid, ?_, ?_⟩
      · rw [quotedMessage]
        simp only [family, Bool.false_eq_true, ite_false] at quoted
        exact quoted
      · rw [same]
        simp only [family, Bool.false_eq_true, ite_false]
    | true =>
      simp only [errorMessage, family, ite_true] at matching
      cases matching
  | limited | disabled | noSource => intro o member; cases member

theorem icmpAction_cause4 {cfg : Config} {s : Machine} {c : Control} {effect : IcmpEffect}
    (step : IcmpAction cfg s c effect) : ∀ o ∈ effect.outgoing, OutgoingCause4 cfg o := by
  cases step with
  | echo4 =>
    intro o member message same error
    simp only [List.mem_singleton] at member
    subst member
    cases same
    cases error
  | echo6 =>
    intro o member message same error
    simp only [List.mem_singleton] at member
    subst member
    cases same
  | error4 | error6 =>
    intro o member
    rw [reportReceived_outgoing] at member
    cases member
  | _ => intro o member; cases member

theorem icmpDrain_delivered {cfg : Config} {s after : Machine} (step : IcmpDrain cfg s after) :
    after.delivered = s.delivered := by
  induction step with
  | done => rfl
  | control => rename_i ih; exact ih
  | error => rename_i ih; exact ih

theorem icmpDrain_clear {cfg : Config} {s after : Machine} (step : IcmpDrain cfg s after) :
    after.controls = [] ∧ after.errors = [] := by
  induction step with
  | done s controls errors => exact ⟨controls, errors⟩
  | control => rename_i ih; exact ih
  | error => rename_i ih; exact ih

theorem icmpDrain_causes4 {cfg : Config} {s after : Machine} (step : IcmpDrain cfg s after)
    (reports : Reports4 cfg s) (outgoing : OutgoingCauses4 cfg s) :
    OutgoingCauses4 cfg after := by
  induction step with
  | done => exact outgoing
  | control s after c rest effect head action drain ih =>
    apply ih reports
    intro o member
    simp only [IcmpEffect.apply, List.mem_append] at member
    rcases member with prior | new
    · exact outgoing o prior
    · exact icmpAction_cause4 action o new
  | error s after r rest effect head action drain ih =>
    have tailReports : Reports4 cfg (effect.apply { s with errors := rest }) := by
      intro report member family
      exact reports report (by rw [head]; exact List.mem_cons_of_mem _ member) family
    apply ih tailReports
    intro o member
    simp only [IcmpEffect.apply, List.mem_append] at member
    rcases member with prior | new
    · exact outgoing o prior
    · exact errorAction_cause4 action (reports r (by rw [head]; simp)) o new

theorem report_icmpTransmitted (s : Machine) (allowed : Bool) (r : Report) :
    (s.report allowed r).icmpTransmitted = s.icmpTransmitted := by cases allowed <;> rfl

theorem dispatch4_outgoing {cfg h payload fr rp inv} {s after : Machine}
    (step : Dispatch4 cfg h payload fr rp inv s after) :
    after.icmpTransmitted = s.icmpTransmitted := by
  cases step <;> simp only [Machine.emit, Machine.deliver, Machine.drop, report_icmpTransmitted]

theorem dispatch6_outgoing {cfg p limit protocol position fragmented linkGroup} {s after : Machine}
    (step : Dispatch6 cfg p limit protocol position fragmented linkGroup s after) :
    after.icmpTransmitted = s.icmpTransmitted := by
  cases step <;> rfl

theorem receive4_outgoing {cfg : Config} {s after : Machine} {p : Bytes} {b : LinkCast}
    (step : Receive4 cfg s p b after) : after.icmpTransmitted = s.icmpTransmitted := by
  cases step with
  | whole =>
    rename_i middle wf clean whole flush addressed dispatch
    rw [dispatch4_outgoing dispatch]
    rcases flush with same | ⟨_, same⟩ <;> subst same <;> rfl
  | finish => rename_i dispatch; simpa only [Machine.put_eq] using dispatch4_outgoing dispatch
  | _ => simp only [Machine.drop, Machine.put_eq, report_icmpTransmitted]

theorem receive6_outgoing {cfg : Config} {s after : Machine} {p : Bytes}
    {limit nh position field : Nat} {first lm fragmented : Bool}
    (step : Receive6 cfg s p limit nh position field first lm fragmented after) :
    after.icmpTransmitted = s.icmpTransmitted := by
  induction step with
  | upper => rename_i dispatch; exact dispatch6_outgoing dispatch
  | atomic | finish => rename_i ih; exact ih
  | _ => simp only [Machine.drop, Machine.put_eq, report_icmpTransmitted]

theorem reports4_tick {cfg : Config} {s : Machine} (hist : Key → List (Nat × Bytes))
    (held : Reassembly4.Inv s hist) (old : Reports4 cfg s) (now : Nat) :
    Reports4 cfg (s.tick cfg now) := by
  intro report member family
  simp only [Machine.tick_eq, List.mem_append] at member
  rcases member with prior | new
  · exact old report prior family
  · obtain ⟨e, among, made⟩ := List.mem_filterMap.mp new
    have member := (List.mem_filter.mp among).1
    obtain ⟨key, r⟩ := e
    cases key with
    | v4 source destination protocol ident =>
      obtain ⟨tracked, _⟩ := held _ member rfl
      unfold expiryReport at made
      cases abandoned : r.abandoned with
      | true => simp only [abandoned, ite_true] at made; cases made
      | false =>
        simp only [abandoned, Bool.false_eq_true, ite_false] at made
        cases zero : r.zero with
        | none => rw [zero] at made; cases made
        | some z =>
          rw [zero] at made
          dsimp only at made
          cases permitted : z.reportable with
          | true =>
            simp only [permitted, ite_true] at made
            cases made
            exact reportCause4_timeout cfg tracked z zero source destination protocol ident
          | false => simp only [permitted, Bool.false_eq_true, ite_false] at made; cases made
    | v6 source destination ident =>
      unfold expiryReport at made
      cases abandoned : r.abandoned with
      | true => simp only [abandoned, ite_true] at made; cases made
      | false =>
        simp only [abandoned, Bool.false_eq_true, ite_false] at made
        cases zero : r.zero with
        | none => rw [zero] at made; cases made
        | some z =>
          rw [zero] at made
          dsimp only at made
          cases permitted : z.reportable with
          | true => simp only [permitted, ite_true] at made; cases made; cases family
          | false => simp only [permitted, Bool.false_eq_true, ite_false] at made; cases made

theorem reports4_empty {cfg : Config} {s : Machine} (empty : s.errors = []) : Reports4 cfg s := by
  intro r member
  rw [empty] at member
  cases member

theorem deliveries4_forget {cfg : Config} {s : Machine} (old : Deliveries4 cfg s) (i : Nat) :
    Deliveries4 cfg (s.forgetDelivery i) := by
  intro x member family
  exact old x (List.mem_of_mem_eraseIdx member) family

theorem drain_causes4 {cfg : Config} {s after : Machine} (step : IcmpDrain cfg s after)
    (reports : Reports4 cfg s) (delivered : Deliveries4 cfg s) (outgoing : OutgoingCauses4 cfg s) :
    Deliveries4 cfg after ∧ OutgoingCauses4 cfg after ∧ after.controls = [] ∧ after.errors = [] := by
  refine ⟨?_, icmpDrain_causes4 step reports outgoing, icmpDrain_clear step⟩
  intro d member family
  rw [icmpDrain_delivered step] at member
  exact delivered d member family

/-- Every successful engine step preserves the cause of every queued IPv4
error. Receive-time checks, the actual saved reassembly header and retained
transport delivery supply the facts; no error-validity premise is imposed on
the peer or on a subsequent port-unreachable callback. -/
theorem transition_causes4 {cfg : Config} (valid : cfg.Valid) {s after : Machine} {message : Message}
    (step : Transition cfg s message after) (hist : Key → List (Nat × Bytes))
    (held : Reassembly4.Inv s hist) (fresh : Fresh cfg s)
    (delivered : Deliveries4 cfg s) (outgoing : OutgoingCauses4 cfg s)
    (clear : s.controls = [] ∧ s.errors = []) :
    Deliveries4 cfg after ∧ OutgoingCauses4 cfg after ∧ after.controls = [] ∧ after.errors = [] := by
  have reports : Reports4 cfg s := reports4_empty clear.2
  cases step with
  | packet4 middle after p b receive handled =>
    apply drain_causes4 handled (reports4_receive valid receive hist held fresh reports)
      (deliveries4_receive valid receive hist held fresh delivered)
    intro o member
    rw [receive4_outgoing receive] at member
    exact outgoing o member
  | packet6 middle after p lm wf addressed receive handled =>
    apply drain_causes4 handled (reports4_receive6 receive reports) (deliveries4_receive6 receive delivered)
    intro o member
    rw [receive6_outgoing receive] at member
    exact outgoing o member
  | tick after now later handled =>
    exact drain_causes4 handled (reports4_tick hist held reports now) delivered outgoing
  | portUnreachable4 after p b d i wf context handled =>
    obtain ⟨original, arrivalBroadcast, invoking, ok, addressed, clean, initial, known⟩ :=
      delivered d (List.mem_of_getElem? context.1) context.2.1
    have cause : ReportCause4 cfg ⟨false, 3, 3, 0, d.invoking⟩ := by
      rw [invoking]
      exact reportCause4_port cfg original arrivalBroadcast ok addressed clean initial known
    apply drain_causes4 handled
      (reports4_report (s := s.forgetDelivery i) reports d.reportable
        ⟨false, 3, 3, 0, d.invoking⟩ (fun _ => cause))
    · simpa only [Deliveries4, report_delivered] using deliveries4_forget delivered i
    · simpa only [OutgoingCauses4, Machine.forgetDelivery, report_icmpTransmitted] using outgoing
  | portUnreachable6 after p lm d i wf context handled =>
    apply drain_causes4 handled
      (reports4_report (s := s.forgetDelivery i) reports d.reportable
        ⟨true, 1, 4, 0, d.invoking⟩ (fun impossible => by cases impossible))
    · simpa only [Deliveries4, report_delivered] using deliveries4_forget delivered i
    · simpa only [OutgoingCauses4, Machine.forgetDelivery, report_icmpTransmitted] using outgoing
  | releaseDelivery d i context =>
    exact ⟨deliveries4_forget delivered i, outgoing, clear⟩
  | _ =>
    refine ⟨delivered, ?_, clear⟩
    intro o member
    apply outgoing o
    first
    | exact member
    | simp_all only [Machine.emit, OutgoingCauses4, List.mem_cons, or_true]

theorem run_causes4 {cfg : Config} {s after : Machine} (initial : Initial cfg s)
    (run : Run cfg s after) :
    Deliveries4 cfg after ∧ OutgoingCauses4 cfg after ∧ after.controls = [] ∧ after.errors = [] := by
  have quiet : s.delivered = [] ∧ s.icmpTransmitted = [] ∧ s.controls = [] ∧ s.errors = [] := by
    rw [initial_eq_start initial]
    exact ⟨rfl, rfl, rfl, rfl⟩
  induction run with
  | refl =>
    refine ⟨?_, ?_, quiet.2.2⟩
    · intro d member
      rw [quiet.1] at member; cases member
    · intro o member
      rw [quiet.2.1] at member; cases member
  | step message first next ih =>
    obtain ⟨inv, fresh⟩ := Reassembly4.initial_held initial
    obtain ⟨freshMid, hist, held⟩ := Reassembly4.run_held initial.1 first fresh _ inv
    exact transition_causes4 initial.1 next hist held freshMid ih.1 ih.2.1 ih.2.2

/-- Reconstruct an actual engine run from the implementation's successful
steps. Congestion steps preserve the complete observed state. -/
theorem Obligations.initial_run {State : Type} {e : Engine State} (o : Obligations e)
    (cfg : Config) {s : State} (reachable : e.Reachable cfg s) :
    ∃ before, Initial cfg before ∧ Run cfg before (e.view s) := by
  induction reachable with
  | initial now s valid created =>
    exact ⟨e.view s, (o.initial cfg now s valid created).1, .refl⟩
  | step before after message reachable stepped ih =>
    obtain ⟨start, initial, run⟩ := ih
    have admitted := o.step_sound cfg before message after reachable stepped
    generalize beforeView : e.view before = viewedBefore at admitted run
    generalize afterView : e.view after = viewedAfter at admitted ⊢
    cases admitted with
    | accept transition _ => exact ⟨start, initial, .step message run transition⟩
    | congested => exact ⟨start, initial, run⟩

/-- Every IPv4 ICMP error an implementation queues in any reachable state has
the protocol cause. The input sequence and received packet octets are arbitrary. -/
theorem Obligations.error_causes4 {State : Type} {e : Engine State} (o : Obligations e)
    (cfg : Config) {s : State} (reachable : e.Reachable cfg s) :
    OutgoingCauses4 cfg (e.view s) := by
  obtain ⟨start, initial, run⟩ := o.initial_run cfg reachable
  exact (run_causes4 initial run).2.1

#print axioms reportCause4_problem
#print axioms reportCause4_timeout
#print axioms reports4_receive
#print axioms transition_causes4
#print axioms run_causes4
#print axioms Obligations.error_causes4

end IpSpec.Interface
