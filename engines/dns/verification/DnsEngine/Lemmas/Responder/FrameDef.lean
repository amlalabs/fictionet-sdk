import DnsEngine.Inv.Responder.Run
import DnsEngine.Record.Responder.Frame

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderRun

namespace DnsResponderBare

variable {M Z R B O S X : Type}

/-- An answer that changes only the frame serves the same data. -/
theorem Frame.data {MI : responder.Memory M Z R B O S X} {s s' : responder.Server M Z R B O S X}
    (h : Frame MI s s') : dataOf MI s' = dataOf MI s := by
  obtain ⟨t, t2, sc, hF⟩ := h
  rw [hF.eq]; rfl


end DnsResponderBare
