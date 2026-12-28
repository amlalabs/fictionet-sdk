import TcpProtoSpec.ProbePutOffWitnesses

/-!
# Timeouts that come too early

One octet goes at 12 ms, or the layer below puts it off then. The RTO is one second at first. The timeouts of a correct
host are at 1,012 ms and 3,012 ms.
-/

namespace TcpProtoSpec.TimerExpiryWitnesses

open TcpProtoSpec TcpProtoSpec.TcpAuditR3Witnesses

/-- The octet goes. -/
def goes : Entry Unit := .sent (mkTx 12 1001 5001 fAck (data := [65])) sMore

/-- The layer below puts the octet off, and never takes it. -/
def putOff : Entry Unit := .lowerDeferred 12 1001 false

/-- The octet, and two timeouts with nothing sent between them. -/
def timeouts (first : Entry Unit) (one two : Nat) : List (Entry Unit) :=
  [.sent openSyn sMore, .received peerSynAck rMore, .sent synAckAck sMore, .user 12 (.send [65] false false), first,
    .timerExpired one, .timerExpired two]

/-- `TimerExpiryOk` as a computation. -/
def inTime (tr : List (Entry Unit)) : Bool :=
  (prefixes tr).all fun pe => match pe.2 with
    | .timerExpired t =>
      ((earliestOutstanding agreed (proj pe.1)).bind (lastSend rtoStd agreed pe.1)).all
        (fun last => decide ((last.1 : Rat) + last.2 ≤ t)) &&
      ((earliestRtoPosition agreed pe.1).all fun y => (rtoStallSince agreed pe.1 y).all fun (since : Nat) =>
        decide ((since : Rat) + rtoBackoffFrom rtoStd rtoStd.floor (retransmissionTimeouts agreed pe.1 y + 1) ≤
          (t : Rat) + rtoStd.floor))
    | _ => true

theorem of_inTime {tr : List (Entry Unit)} (checked : inTime tr = true) : TimerExpiryOk rtoStd agreed tr := by
  rintro ⟨before, e⟩ among
  have here := List.all_eq_true.1 checked _ among
  cases e <;> try trivial
  simp only [Bool.and_eq_true, Option.all_eq_true, Option.bind_eq_some_iff, decide_eq_true_eq] at here
  exact ⟨fun y t0 r0 first last => here.1 (t0, r0) ⟨y, first, last⟩,
    fun y since _ _ first stalled => here.2 y first since stalled⟩

/-- A correct host. -/
theorem backed_off_accepted : ∀ first ∈ [goes, putOff], TimerExpiryOk rtoStd agreed (timeouts first 1012 3012) :=
  fun first among => of_inTime <|
    (by decide +kernel : ∀ first ∈ [goes, putOff], inTime (timeouts first 1012 3012) = true) first among

/-- The timer runs out one millisecond after the octet went. -/
theorem early_refused : ¬ TimerExpiryOk rtoStd agreed (timeouts goes 13 14) := by
  intro ok
  have after := (ok (_, .timerExpired 13) (List.mem_of_getElem? (i := 5) rfl)).1 1001 12 1000
    (by decide +kernel) (by decide +kernel)
  revert after
  decide +kernel

/-- The octet is due again at the first timeout and does not go. The second timeout, one millisecond later, does not
count to R1 and R2. -/
theorem second_early_refused : ∀ first ∈ [goes, putOff],
    ¬ TimerExpiryOk rtoStd agreed (timeouts first 1012 1013) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  constructor
  all_goals
    intro ok
    have counted := (ok (_, .timerExpired 1013) (List.mem_of_getElem? (i := 6) rfl)).2 1001 12
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    revert counted
    decide +kernel

/-- What the two rules leave open: the first timeout of a segment that was put off may be the end of the pause after an
ECN-Echo. The segment has no previous transmission, and the count converts no first timeout. `TimerManagedOk` refuses
this host (`ProbePutOffWitnesses.pause_taken_refused`). -/
theorem pause_taken_left_open : ∀ window ∈ [0, 65535],
    TimerExpiryOk rtoStd agreed (ProbePutOffWitnesses.pauseTaken window) :=
  fun window among => of_inTime <|
    (by decide +kernel : ∀ window ∈ [0, 65535], inTime (ProbePutOffWitnesses.pauseTaken window) = true) window among

end TcpProtoSpec.TimerExpiryWitnesses
