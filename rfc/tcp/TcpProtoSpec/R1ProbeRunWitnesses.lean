import TcpProtoSpec.EndpointSatisfiable
import TcpProtoSpec.R1R2TimeWaitWitnesses
import TcpProtoSpec.ZeroWindow

/-!
# R1 witnesses: each run of unanswered probes is reported by itself

A processed ACK ends a run of unanswered probes of the closed window
(RFC 9293 §3.8.6.1, MUST-37), and the next probe starts another
(`sameProbeStall`). R1 is reported in each run that reaches it, also when both
runs start in the same millisecond.
-/

namespace TcpProtoSpec.R1ProbeRunWitnesses

open TcpProtoSpec TcpProtoSpec.Decide TcpProtoSpec.Satisfiable TcpProtoSpec.ZeroWindow
open TcpProtoSpec.EndpointSatisfiable (inRange32_some)
open TcpProtoSpec.R1R2TimeWaitWitnesses (ecfgR)

def probe : Entry Unit := .sent (emptyProbeAt 4000) sendMore

/-- The peer's ACK of a probe, its window still closed. -/
def answer : Entry Unit := .received (rx 4000 (wire rp lp 5001 1001 16 0 [] []) [] 5001) recvMore

/-- Five octets wait for a closed window; a probe, three expiries of its timer
(R1), the advice to IP, the report, and the next probe. -/
def firstRun : List (Entry Unit) :=
  [probeRun 0, probeRun 1, probeRun 2, probeRun 3,                          -- 0 to 3
   probe, .probeExpired 4000, .probeExpired 4000, .probeExpired 4000,       -- 4 to 7
   .negativeAdvice 4000, .report 4000 .excessiveRetransmission, probe]      -- 8 to 10

/-- The peer answers, and a second run reaches R1 in the same millisecond,
again with its report. -/
def bothTold : List (Entry Unit) :=
  firstRun ++ [answer, probe, .probeExpired 4000, .probeExpired 4000,       -- 11 to 14
    .probeExpired 4000, .negativeAdvice 4000,                               -- 15, 16
    .report 4000 .excessiveRetransmission, probe]                           -- 17, 18

/-- The same without the second run's report. -/
def secondUntold : List (Entry Unit) :=
  firstRun ++ [answer, probe, .probeExpired 4000, .probeExpired 4000,       -- 11 to 14
    .probeExpired 4000, .negativeAdvice 4000, probe]                        -- 15 to 17

/-- **Positive:** each run is reported. -/
theorem both_runs_told : R1Ok ecfgR agreed bothTold := by
  constructor
  · intro i j x m z n y before _ sent _ _ _ occupied _ _ _ _
    have bound : j < 19 := (List.getElem?_eq_some_iff.mp sent).1
    have empty : z.seg.segLen = 0 := by
      interval_cases j <;> first | omega | (cases sent; rfl) | cases sent
    obtain ⟨k, within, -⟩ := inRange32_some occupied
    omega
  · intro i j x m z n before first sent probeI _ reached _ last
    have bound : j < 19 := (List.getElem?_eq_some_iff.mp sent).1
    interval_cases j <;> first | omega | cases sent
    · exact absurd probeI (by interval_cases i <;> cases first; decide +kernel)
    · exact absurd reached (by decide +kernel)
    · interval_cases i <;> first | cases first
      · exact absurd probeI (by decide +kernel)
      · exact absurd probeI (by decide +kernel)
      · refine ⟨⟨8, 4000, by decide, by decide, rfl⟩, fun _ _ _ _ _ _ =>
          ⟨9, 4000, ⟨by decide, by decide +kernel, ?_⟩, by decide +kernel, rfl⟩⟩
        intro l r m from_ within heard
        interval_cases l; cases heard
    · exact absurd reached (by decide +kernel)
    · have second : i = 12 := by
        by_contra other
        interval_cases i <;> first
          | omega
          | cases first
        · exact absurd (last 12 (by decide) (by decide) _ _ rfl) (by decide +kernel)
        · exact absurd (last 12 (by decide) (by decide) _ _ rfl) (by decide +kernel)
        · exact absurd (last 12 (by decide) (by decide) _ _ rfl) (by decide +kernel)
        · exact absurd (last 12 (by decide) (by decide) _ _ rfl) (by decide +kernel)
      subst second
      refine ⟨⟨16, 4000, by decide, by decide, rfl⟩, fun _ _ _ _ _ _ =>
        ⟨17, 4000, ⟨by decide, by decide +kernel, ?_⟩, by decide +kernel, rfl⟩⟩
      intro l r m from_ within heard
      interval_cases l; cases heard

/-- **Negative:** the first run's report does not answer for the second run,
though both started at 4000. -/
theorem second_run_untold : ¬ R1Ok ecfgR agreed secondUntold := by
  intro ok
  obtain ⟨k, t, ⟨before, -, unanswered⟩, -, told⟩ :=
    (ok.2 12 17 _ _ _ _ (by decide) rfl rfl (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by
        intro k from_ within w o sent
        interval_cases k <;> cases sent)).2 15 4000
      ⟨by decide, by decide +kernel, by
        intro l r m from_ within heard
        interval_cases l <;> cases heard⟩
      (.inl ⟨rfl, by decide +kernel⟩) (by decide +kernel) (by decide +kernel)
  have first : k = 9 := by
    interval_cases k <;> first | rfl | cases told
  subst first
  exact unanswered 11 _ _ (by decide) (by decide) rfl rfl rfl

end TcpProtoSpec.R1ProbeRunWitnesses
