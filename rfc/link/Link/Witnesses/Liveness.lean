import Link.Facts.Liveness
import Link.Witnesses.Fixtures

section

namespace Link.Nd.Host.Machine
/-- The three timeouts take a fresh INCOMPLETE entry to deletion. -/
example (r : Bool) : runEntry (some ⟨.incomplete, none, r⟩)
    [.nud (.retransTimeout 1), .nud (.retransTimeout 2), .nud (.retransTimeout 3)] = none := by
  simp [runEntry, entryStep, nudStep, maxMulticastSolicit]

end Link.Nd.Host.Machine
namespace Link.Arp
end Link.Arp

end
