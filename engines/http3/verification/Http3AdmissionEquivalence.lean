import Http3EngineSpec

/-!
# The HTTP/3 definitions the shared admission algebra replaced

`Http3Engine.Interface.Output.mandatoryCharge` and `applicationCharge` are
now `Admission.charge` of the lower commands each budget selects, from
core's `admission-spec`. The definitions they had before are kept here,
unchanged, under `Http3Engine.Interface.Output.Before`, with a proof that
each equals its replacement. Nothing else imports this file.

The two budgets themselves stay separate and local: mandatory control
frames and QPACK feedback never compete with application DATA for room
(RFC 9114 section 6.2.1; RFC 9204 sections 2.1.3, 2.2.2.1 and 4.4).

The equivalences live beside the engine rather than beside the shared
definitions, because they mention the engine's own types and the shared
package cannot import an engine.
-/

namespace Http3Engine.Interface.Output.Before

open Http3Engine.Interface.Output

/-- `Output.mandatoryCharge` as it was. -/
def mandatoryCharge (outs : List Http3Engine.Lower) : Nat :=
  ((outs.filter Mandatory).map lower).sum

/-- `Output.applicationCharge` as it was. -/
def applicationCharge (outs : List Http3Engine.Lower) : Nat :=
  ((outs.filter fun out => !Mandatory out).map lower).sum

end Http3Engine.Interface.Output.Before

namespace Http3Engine.Interface.Output.AdmissionEquivalence

open Http3Engine.Interface.Output

theorem mandatoryCharge_eq (outs : List Http3Engine.Lower) :
    Before.mandatoryCharge outs = mandatoryCharge outs := rfl

theorem applicationCharge_eq (outs : List Http3Engine.Lower) :
    Before.applicationCharge outs = applicationCharge outs := rfl

#print axioms mandatoryCharge_eq
#print axioms applicationCharge_eq

end Http3Engine.Interface.Output.AdmissionEquivalence
