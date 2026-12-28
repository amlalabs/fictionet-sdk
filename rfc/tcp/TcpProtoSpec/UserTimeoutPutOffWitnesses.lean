import TcpProtoSpec.R1R2TimeWaitWitnesses

/-!
# The user timeout of a segment that the layer below put off

RFC 9293 §3.9.1.1: "If data is not successfully delivered to the destination within the timeout
period, the TCP endpoint will abort the connection." Time spent in the layer below counts. A SYN
is put off at 0 with a user timeout of 10 s: the connection ends at 10 s, whether the SYN never
went or went at 3 s.
-/

namespace TcpProtoSpec.UserTimeoutPutOffWitnesses

open TcpProtoSpec TcpProtoSpec.TcpAuditR3Witnesses TcpProtoSpec.R1R2TimeWaitWitnesses

/-- The SYN was put off at 0, and `third` came before the timer ran out at 7 s. -/
def waiting (third : Entry Unit) : List (Entry Unit) :=
  [.user 0 (.setUserTimeout (some 10000)), .lowerDeferred 0 1000 true, third, .timerExpired 7000]

/-- The layer below still has no way for the SYN. -/
def held : Entry Unit := .timerExpired 3000

/-- The SYN goes at 3 s. -/
def goes : Entry Unit := .sent (mkTx 3000 1000 0 fSyn) sMore

def endedAt (third : Entry Unit) (t : Nat) : List (Entry Unit) :=
  waiting third ++ [.wire (.closed t .timeout), .report t .userTimeout]

theorem expires_at_ten_seconds : ∀ third ∈ [held, goes],
    userTimeoutExpiredAt agreed (waiting third) 9999 = false ∧
      userTimeoutExpiredAt agreed (waiting third) 10000 = true := by
  decide +kernel

theorem end_accepted : ∀ third ∈ [held, goes],
    TimeoutCloseOk ecfgR agreed (endedAt third 10000) ∧
      ReportSoundOk ecfgR agreed (endedAt third 10000) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  all_goals
    intro i t _
    first | intro _ at_ | intro at_
    match i with
    | 0 | 1 | 2 | 3 => cases at_
    | 4 =>
      cases at_
      try exact .inr (.inr (.inl ⟨rfl, by decide +kernel, 10000, 1000, 0, by decide +kernel,
        by decide +kernel, .inl (by decide +kernel), by decide +kernel, by decide⟩))
    | 5 =>
      cases at_
      try exact .inr ⟨4, 10000, by decide +kernel, rfl, by decide +kernel⟩
    | _ + 6 => cases at_

/-- A host that ends the connection a millisecond early. -/
theorem early_end_refused : ∀ third ∈ [held, goes],
    ¬ TimeoutCloseOk ecfgR agreed (endedAt third 9999) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  constructor
  all_goals
    intro ok
    rcases ok 4 9999 .timeout (.inl rfl) rfl with
      ⟨j, te, y, r2, response, at_, _, oldest, limit, over, _⟩ | ⟨_, _, _, _, _, expired, _⟩ |
      ⟨_, _, ms, y, f, set_, oldest, _, since, over⟩ | ⟨_, waits, _⟩ | ⟨_, _, _, on, _⟩
    · have before := lt_of_inResponse response
      match j with
      | 0 | 1 => cases at_
      | 2 | 3 =>
        cases at_
        all_goals
          obtain rfl : y = 1000 := Option.some.inj (oldest.symm.trans (by decide +kernel))
          obtain rfl : r2 = .timeoutsAndElapsed 4 180000 := Option.some.inj (limit.symm.trans (by decide +kernel))
          exact absurd over (by decide +kernel)
      | _ + 4 => omega
    · exact noProbeTimeouts_absurd (by decide +kernel) expired
    · obtain rfl : ms = 10000 := Option.some.inj (set_.symm.trans (by decide +kernel))
      obtain rfl : y = 1000 := Option.some.inj (oldest.symm.trans (by decide +kernel))
      obtain rfl : f = 0 := Option.some.inj (since.symm.trans (by decide +kernel))
      omega
    · exact absurd waits (by decide +kernel)
    · exact absurd on (by decide +kernel)

/-- A host that sends the SYN at 10 s in place of ending the connection. -/
theorem no_end_refused : ∀ third ∈ [held, goes],
    ¬ UserTimeoutOk agreed (waiting third ++ [.timerExpired 10000, .sent (mkTx 10000 1000 0 fSyn) sMore]) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  constructor
  all_goals
    intro ok
    obtain ⟨k, _, _, closed, _⟩ := (ok.1 4 10000 (.inl rfl) (by decide +kernel)).1 (by decide)
    match k with
    | 0 | 1 | 2 | 3 | 4 | 5 => cases closed
    | _ + 6 => cases closed

/-- The peer's answer to the SYN ends that wait: text sent at 9 s has 10 s of its own. -/
theorem answer_starts_anew :
    ordinaryRtoStallSince agreed (waiting goes ++
      [.received (mkRx 8000 5000 1001 fSynAck 0) rMore, .sent (mkTx 9000 1001 5001 fAck (data := [65])) sMore])
      1001 = some 9000 := by
  decide +kernel

end TcpProtoSpec.UserTimeoutPutOffWitnesses
