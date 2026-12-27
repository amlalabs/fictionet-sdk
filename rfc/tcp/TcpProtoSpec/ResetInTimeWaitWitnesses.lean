import TcpProtoSpec.R1R2TimeWaitWitnesses

/-! # A reset in TIME-WAIT: witnesses

RFC 9293 §3.6, MUST-12: the application is told whether the connection "closed normally or was
aborted". In TIME-WAIT both FINs are acknowledged, so a reset there is told as a normal close. In
CLOSING, one segment earlier, it is an abort. -/

namespace TcpProtoSpec.ResetInTimeWaitWitnesses

open TcpProtoSpec TcpProtoSpec.TcpAuditR3Witnesses TcpProtoSpec.R1R2TimeWaitWitnesses

/-- The peer's reset, with its timestamp. -/
def reset : Rx := mkRx 40 5002 0 fRst 5002 (opts := [.timestamps 97 25]) (tsVal := some 97) (action := .reset)

/-- An active close up to the first `n` entries, a reset, and what the application is told. -/
def told (n : Nat) (report : Report) : List (Entry Unit) :=
  tsTwTr.take n ++ [.received reset rMore, .report 40 report]

/-- With all of the close the connection is in TIME-WAIT, without the last ACK in CLOSING. -/
theorem states : timeWait agreedTs (proj (tsTwTr.take 7)) = true ∧
    closing agreedTs (proj (tsTwTr.take 6)) = true := by decide +kernel

theorem reports : resetReport agreedTs (proj (tsTwTr.take 7)) = .closedNormally ∧
    resetReport agreedTs (proj (tsTwTr.take 6)) = .aborted := by decide +kernel

private theorem only_report {n : Nat} {report r : Report} {i t : Nat} (size : n ≤ 7)
    (at_ : (told n report)[i]? = some (.report t r)) : i = n + 1 ∧ r = report := by
  have short : i < n + 2 := by
    have := (List.getElem?_eq_some_iff.mp at_).1
    simpa [told, tsTwTr, Nat.min_eq_left size] using this
  interval_cases n <;> interval_cases i <;> simp_all [told, tsTwTr]

/-- "Closed normally" after a reset in TIME-WAIT. -/
theorem normal_close_accepted : ReportSoundOk ecfg agreedTs (told 7 .closedNormally) := by
  intro i t r at_
  obtain ⟨rfl, rfl⟩ := only_report (by decide) at_
  exact .inr ⟨7, reset, rMore, by decide +kernel, rfl, rfl, by decide +kernel⟩

/-- "Aborted" after a reset in CLOSING. -/
theorem abort_in_closing_accepted : ReportSoundOk ecfg agreedTs (told 6 .aborted) := by
  intro i t r at_
  obtain ⟨rfl, rfl⟩ := only_report (by decide) at_
  exact .inl ⟨6, reset, rMore, by decide +kernel, rfl, rfl, by decide +kernel⟩

/-- "Aborted" after a reset in TIME-WAIT is refused, and so is "closed normally" after one in CLOSING. -/
theorem wrong_reports_refused : ¬ ReportSoundOk ecfg agreedTs (told 7 .aborted) ∧
    ¬ ReportSoundOk ecfg agreedTs (told 6 .closedNormally) := by
  constructor <;> intro sound
  · rcases sound 8 40 .aborted rfl with ⟨j, x, m, -, at_, reset_, state⟩ | ⟨j, _, -, at_⟩ | ⟨j, _, -, at_⟩ |
      ⟨j, _, -, at_⟩ | ⟨j, _, -, at_⟩ <;>
    · have short : j < 9 := (List.getElem?_eq_some_iff.mp at_).1
      interval_cases j <;> simp only [told, tsTwTr] at at_ <;> cases at_ <;>
        first | exact absurd reset_ (by decide) | exact absurd state (by decide +kernel)
  · rcases sound 7 40 .closedNormally rfl with ⟨j, _, _, -, at_, -⟩ | ⟨j, x, m, -, at_, reset_, state⟩ <;>
    · have short : j < 8 := (List.getElem?_eq_some_iff.mp at_).1
      interval_cases j <;> simp only [told, tsTwTr] at at_ <;> cases at_ <;>
        first | exact absurd reset_ (by decide) | exact absurd state (by decide +kernel)

end TcpProtoSpec.ResetInTimeWaitWitnesses
