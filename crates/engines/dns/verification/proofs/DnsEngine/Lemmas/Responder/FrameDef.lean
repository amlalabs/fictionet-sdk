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

theorem Frame.refl (MI : responder.Memory M Z R B O S X) (s : responder.Server M Z R B O S X) : Frame MI s s :=
  ⟨s.arenas.stage, s.arenas.sections, s.scratch, { eq := rfl, stage := fun st h => ⟨st, h, rfl⟩, sections := fun rs h => ⟨rs, h, rfl⟩ }⟩

theorem Frame.trans {MI : responder.Memory M Z R B O S X} {s s1 s2 : responder.Server M Z R B O S X}
    (h1 : Frame MI s s1) (h2 : Frame MI s1 s2) :
    Frame MI s s2 := by
  obtain ⟨t, t2, sc, F1⟩ := h1
  obtain ⟨u, u2, sc', F2⟩ := h2
  have e1 := F1.eq; subst e1
  refine ⟨u, u2, sc', { eq := by rw [F2.eq], stage := fun st h => ?_, sections := fun rs h => ?_ }⟩
  · obtain ⟨st', h', hl⟩ := F1.stage st h
    obtain ⟨st'', h'', hl'⟩ := F2.stage st' h'
    exact ⟨st'', h'', hl'.trans hl⟩
  · obtain ⟨rs', h', hl⟩ := F1.sections rs h
    obtain ⟨rs'', h'', hl'⟩ := F2.sections rs' h'
    exact ⟨rs'', h'', hl'.trans hl⟩

end DnsResponderBare
