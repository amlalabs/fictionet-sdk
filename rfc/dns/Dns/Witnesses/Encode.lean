import Dns.Witnesses.Fixtures

section

namespace Dns
namespace Opcode
end Opcode
namespace Rcode
end Rcode
namespace RRType
end RRType
namespace RRClass
end RRClass
section
set_option maxRecDepth 8192
/-- RFC 1035 4.1.1, RFC 6895 2: a query with the Z bit (header bit 9) set
breaks the sender rules, with or without AD and CD. -/
example : ∀ z : Fin 8, 4 ≤ z.val →
    ¬ SenderRules { sampleQuery with header := { sampleHeader with z := z } } := by
  intro z hz h
  exact absurd h.1 (by simpa [sampleQuery] using hz)

/-- The same two responses, decided: a server that considers nothing
authentic may not set AD on an answer. -/
example : AdResponseRule (fun _ => False) (sampleFull [sampleAlias] []) ∧
    ¬ AdResponseRule (fun _ => False)
      { sampleFull [sampleAlias] [] with header := { sampleHeader with qr := true, z := 2 } } := by
  decide

/-- QTYPE ANY matches the CNAME (step 3a): the CNAME itself ends the
answer, with the RRSIG beside it. -/
example : TerminalAnswer { sigQuery with question := [⟨[[97]], 255, 1⟩] }
    (sigFull [sampleAlias, sigA] []) 1 := by
  intro qn hqn _
  have eq : qn = ⟨[[97]], 255, 1⟩ := by simpa using hqn
  subst qn
  exact ⟨sampleAlias, by simp [sigFull], rfl, .question _ rfl, by decide, Or.inl rfl⟩

end
section RfcExamples
set_option maxRecDepth 8192
end RfcExamples
end Dns

end

section

namespace Dns.ResponderWitnesses
open Dns.Run Dns.Satisfiable Dns.Roles Dns.Encode
set_option maxRecDepth 100000
/-- RFC 1034 4.3.5: NOERROR with an empty answer is neither an error nor a
transfer that starts with the zone's SOA, and fails `AxfrAnswerOk`. -/
theorem axfr_empty : ¬ AxfrAnswerOk qAxfr rAxfrEmpty := by
  intro h
  rcases h ⟨⟨exN, 252, 1⟩, by simp, rfl⟩ with hrc | ⟨rr, hrr, -⟩
  · exact hrc (by decide)
  · cases hrr

section BesideCname
open Dns.AuditWitnesses
end BesideCname
end Dns.ResponderWitnesses

end
