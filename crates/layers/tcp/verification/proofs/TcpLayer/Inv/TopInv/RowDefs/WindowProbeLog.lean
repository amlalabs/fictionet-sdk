import TcpProtoSpec.Endpoint.RetryThresholds
import TcpProtoSpec.SendStream

/-! # The probes of a closed window, entry by entry

What one more entry does to the unanswered probes of the log (`windowProbes`), to their answer
(`windowProbesAnswer`) and to a run of unanswered probes (`sameProbeStall`), RFC 9293 section 3.8.6.1. -/

open TcpProtoSpec

set_option autoImplicit false

namespace TcpLayerTopInv

variable {M : Type} {a : Agreed} {log : List (Entry M)} {e : Entry M}

/-- The entry sends no probe of a closed window and puts none off, is no processed ACK, and is no timeout that
counts for a probe. -/
def ProbeQuiet (a : Agreed) (log : List (Entry M)) : Entry M → Prop
  | .sent x _ => isWindowProbe a log x.seg = false
  | .received r _ => (r.seg.header.flags.ack && r.d.action == .process) = false
  | .lowerDeferred .. => windowWaits a log = false
  | .probeExpired _ => probePutOff a log = false → (windowProbes a log).2.2 = none
  | .timerExpired _ => probePutOff a log = true → (windowProbes a log).2.2 = none
  | _ => True

theorem windowProbes_snoc (a : Agreed) (log : List (Entry M)) (e : Entry M) :
    windowProbes a (log ++ [e]) = match e with
      | .sent x _ => if isWindowProbe a log x.seg then
          ((windowProbes a log).1 + 1, (windowProbes a log).2.1, (windowProbes a log).2.2.or (some x.t))
        else windowProbes a log
      | .received r _ =>
        if r.seg.header.flags.ack && r.d.action == .process then (0, 0, none) else windowProbes a log
      | .lowerDeferred t _ _ => if windowWaits a log then
          ((windowProbes a log).1, (windowProbes a log).2.1, (windowProbes a log).2.2.or (some t))
        else windowProbes a log
      | .probeExpired _ => if (windowProbes a log).2.2.isSome && !probePutOff a log then
          ((windowProbes a log).1, (windowProbes a log).2.1 + 1, (windowProbes a log).2.2)
        else windowProbes a log
      | .timerExpired _ => if (windowProbes a log).2.2.isSome && probePutOff a log then
          ((windowProbes a log).1, (windowProbes a log).2.1 + 1, (windowProbes a log).2.2)
        else windowProbes a log
      | _ => windowProbes a log := by
  rw [windowProbes, prefixes_append_singleton, List.foldl_append]
  rfl

theorem windowProbesAnswer_snoc (a : Agreed) (log : List (Entry M)) (e : Entry M) :
    windowProbesAnswer a (log ++ [e]) = match e with
      | .sent x _ => if isWindowProbe a log x.seg then some false else windowProbesAnswer a log
      | .received r _ => if opensWindow a (proj log) (.received r) then none
        else if r.seg.header.flags.ack && r.d.action == .process then (windowProbesAnswer a log).map fun _ => true
        else windowProbesAnswer a log
      | .lowerDeferred .. => if windowWaits a log then some false else windowProbesAnswer a log
      | _ => windowProbesAnswer a log := by
  rw [windowProbesAnswer, prefixes_append_singleton, List.foldl_append]
  cases e <;> rfl

theorem windowProbes_quiet (quiet : ProbeQuiet a log e) : windowProbes a (log ++ [e]) = windowProbes a log := by
  rw [windowProbes_snoc]
  cases e with
  | timerExpired t | probeExpired t => exact ite_eq_right fun counts => by simp_all [ProbeQuiet]
  | _ => simp_all [ProbeQuiet]

theorem windowProbesAnswer_quiet (quiet : ProbeQuiet a log e) :
    windowProbesAnswer a (log ++ [e]) = windowProbesAnswer a log := by
  rw [windowProbesAnswer_snoc]
  cases e with
  | received r m =>
    have shut : opensWindow a (proj log) (.received r) = false := by
      simp only [opensWindow, show (r.seg.header.flags.ack && r.d.action == .process) = false from quiet,
        Bool.false_and]
    simp only [shut, show (r.seg.header.flags.ack && r.d.action == .process) = false from quiet,
      Bool.false_eq_true, ↓reduceIte]
  | _ => simp_all [ProbeQuiet]

theorem windowProbes_acked (r : Rx) (m : RecvMore) (ack : r.seg.header.flags.ack = true)
    (taken : r.d.action = .process) : windowProbes a (log ++ [.received r m]) = (0, 0, none) := by
  simp [windowProbes_snoc, ack, taken]

/-- A processed ACK answers the probes, and one that opens the window ends them. -/
theorem windowProbesAnswer_acked (r : Rx) (m : RecvMore) (ack : r.seg.header.flags.ack = true)
    (taken : r.d.action = .process) : windowProbesAnswer a (log ++ [.received r m]) =
      if adoptedZero a (proj log ++ [.received r]) then (windowProbesAnswer a log).map fun _ => true else none := by
  cases shut : adoptedZero a (proj log ++ [.received r]) <;>
    simp [windowProbesAnswer_snoc, opensWindow, ack, taken, shut]

/-- With no probe unanswered none has gone and no expiry is counted. -/
theorem windowProbes_eq_none (none_ : (windowProbes a log).2.2 = none) : windowProbes a log = (0, 0, none) := by
  induction log using List.reverseRecOn with
  | nil => rfl
  | append_singleton log e ih =>
    rw [windowProbes_snoc] at none_ ⊢
    cases e with
    | sent x m =>
      dsimp only at none_ ⊢
      split at none_
      · simp at none_
      · next other => rw [ite_eq_right other]; exact ih none_
    | received r m =>
      dsimp only at none_ ⊢
      split at none_
      · next acked => rw [ite_eq_left acked]
      · next other => rw [ite_eq_right other]; exact ih none_
    | lowerDeferred t _ _ =>
      dsimp only at none_ ⊢
      split at none_
      · simp at none_
      · next other => rw [ite_eq_right other]; exact ih none_
    | timerExpired t | probeExpired t =>
      dsimp only at none_ ⊢
      split at none_
      · next started => simp_all
      · next other => rw [ite_eq_right other]; exact ih none_
    | _ => exact ih none_

/-- While a probe is unanswered the probes are not answered. -/
theorem windowProbesAnswered_of_some (started : (windowProbes a log).2.2.isSome = true) :
    windowProbesAnswered a log = false := by
  suffices windowProbesAnswer a log = some true → (windowProbes a log).2.2 = none by
    unfold windowProbesAnswered
    cases answer : windowProbesAnswer a log with
    | none => simp
    | some yes => cases yes <;> simp_all
  clear started
  induction log using List.reverseRecOn with
  | nil => exact fun _ => rfl
  | append_singleton log e ih =>
    rw [windowProbesAnswer_snoc, windowProbes_snoc]
    cases e with
    | sent x m => dsimp only; split <;> simp_all
    | received r m => dsimp only; split <;> split <;> simp_all
    | lowerDeferred t _ _ => dsimp only; split <;> simp_all
    | timerExpired t | probeExpired t => dsimp only; split <;> exact ih
    | _ => exact ih

theorem windowWaits_of_not_synAcked (waits : (sndState a (proj log)).synAcked = false) :
    windowWaits a log = false := by
  simp [windowWaits, zeroWindowRegime, waits]

/-- With our SYN not acknowledged no window is probed. -/
theorem not_isWindowProbe_of_not_synAcked (waits : (sndState a (proj log)).synAcked = false) (s : Segment) :
    isWindowProbe a log s = false := by
  simp [isWindowProbe, windowWaits_of_not_synAcked waits]

private theorem not_synAcked_of_snoc (waits : (sndState a (proj (log ++ [e]))).synAcked = false) :
    (sndState a (proj log)).synAcked = false := by
  by_contra acked
  rw [show proj (log ++ [e]) = proj log ++ proj [e] by simp [proj, List.filterMap_append],
    SendStream.sndState_synAcked_append a _ _ (by simpa using acked)] at waits
  cases waits

theorem windowProbes_of_not_synAcked (waits : (sndState a (proj log)).synAcked = false) :
    (windowProbes a log).2.2 = none := by
  induction log using List.reverseRecOn with
  | nil => rfl
  | append_singleton log e ih =>
    have waited := not_synAcked_of_snoc waits
    rw [windowProbes_snoc, windowProbes_eq_none (ih waited)]
    cases e <;> simp [not_isWindowProbe_of_not_synAcked waited, windowWaits_of_not_synAcked waited]

/-- An entry other than a processed ACK keeps the time of the first unanswered probe. -/
theorem windowProbes_first_snoc (started : (windowProbes a log).2.2.isSome = true)
    (unanswered : ∀ r m, e = .received r m → r.seg.header.flags.ack = true → r.d.action ≠ .process) :
    (windowProbes a (log ++ [e])).2.2 = (windowProbes a log).2.2 := by
  obtain ⟨first, at_⟩ := Option.isSome_iff_exists.mp started
  rw [windowProbes_snoc]
  cases e with
  | sent x m => dsimp only; split <;> simp [at_]
  | received r m =>
    dsimp only
    rw [ite_eq_right (by simpa using unanswered r m rfl)]
  | lowerDeferred t _ _ => dsimp only; split <;> simp [at_]
  | timerExpired t | probeExpired t => dsimp only; split <;> rfl
  | _ => rfl

/-- The first probe of a run of unanswered probes is that of each part of the run. -/
theorem windowProbes_first_of_sameProbeStall {k j : Nat} (stall : sameProbeStall a log k j) :
    (windowProbes a (log.take j)).2.2 = (windowProbes a (log.take k)).2.2 := by
  obtain ⟨before, started, unanswered⟩ := stall
  have step (n : Nat) (within : k + n ≤ j) :
      (windowProbes a (log.take (k + n))).2.2 = (windowProbes a (log.take k)).2.2 := by
    induction n with
    | zero => rfl
    | succ n ih =>
      have same := ih (by omega)
      by_cases short : k + n < log.length
      · rw [← Nat.add_assoc, List.take_succ_eq_append_getElem short]
        refine (windowProbes_first_snoc (by rw [same]; exact started) fun r m heard => ?_).trans same
        exact unanswered (k + n) r m (by omega) (by omega) (by rw [List.getElem?_eq_getElem short, heard])
      · rw [← same, List.take_of_length_le (by omega), List.take_of_length_le (by omega)]
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_lt before
  exact step (n + 1) (Nat.le_refl _)

/-- An entry that is no processed ACK keeps a run of unanswered probes going. -/
theorem sameProbeStall_snoc {k : Nat} (stall : sameProbeStall a log k log.length)
    (unanswered : ∀ r m, e = .received r m → r.seg.header.flags.ack = true → r.d.action ≠ .process) :
    sameProbeStall a (log ++ [e]) k (log ++ [e]).length := by
  obtain ⟨before, started, old⟩ := stall
  refine ⟨by rw [List.length_append]; omega, ?_, fun l r m from_ _ heard => ?_⟩
  · rw [List.take_append_of_le_length before.le]; exact started
  · by_cases within : l < log.length
    · rw [List.getElem?_append_left within] at heard
      exact old l r m from_ within heard
    · rw [List.getElem?_append_right (Nat.not_lt.mp within)] at heard
      exact unanswered r m (List.mem_singleton.mp (List.mem_of_getElem? heard)).symm

/-- A run that started before the last entry was a run before it. -/
theorem sameProbeStall_of_snoc {k : Nat} (stall : sameProbeStall a (log ++ [e]) k (log ++ [e]).length)
    (before : k < log.length) : sameProbeStall a log k log.length := by
  obtain ⟨-, started, old⟩ := stall
  rw [List.take_append_of_le_length before.le] at started
  refine ⟨before, started, fun l r m from_ within heard => old l r m from_ ?_ ?_⟩
  · rw [List.length_append]; omega
  · rw [List.getElem?_append_left within]; exact heard

/-- With nothing waiting for the retransmission timer nothing is put off. -/
theorem probePutOff_of_no_position (none_ : earliestRtoPosition a log = none) : probePutOff a log = false := by
  simp only [earliestRtoPosition, Option.or_eq_none_iff, Option.map_eq_none_iff] at none_
  simp [probePutOff, none_.2]

/-- With a segment in flight no probe is put off. -/
theorem probePutOff_of_outstanding (flight : (earliestOutstanding a (proj log)).isSome = true) :
    probePutOff a log = false := by
  simp [probePutOff, windowWaits, Option.isNone_eq_false_iff.mpr flight]

/-- The entry after `log` is a timeout of the probes at `t` (`probeTimedOut`). -/
def Expiry (a : Agreed) (log : List (Entry M)) (t : Nat) (e : Entry M) : Prop :=
  (e = .probeExpired t ∧ probePutOff a log = false) ∨ (e = .timerExpired t ∧ probePutOff a log = true)

theorem expiry_iff {t : Nat} : probeTimedOut a (log ++ [e]) log.length t ↔ Expiry a log t e := by
  simp [probeTimedOut, Expiry]

/-- What a timeout logs: its expiry, the negative advice at R1 (RFC 9293 section 3.8.3 (b)) and the report of R1
(3.8.3 (e)). -/
def expiryEntries (expiry : Entry M) (t : Nat) (advice report : Bool) : List (Entry M) :=
  expiry :: ((if advice then [.negativeAdvice t] else []) ++
    if report then [.report t .excessiveRetransmission] else [])

/-- What a timeout of the probes' timer at `t` logs. -/
abbrev probeEntries (t : Nat) (advice report : Bool) : List (Entry M) := expiryEntries (.probeExpired t) t advice report

variable (a : Agreed) (log : List (Entry M)) (t : Nat) (advice report : Bool)

theorem append_expiryEntries (expiry : Entry M) : log ++ expiryEntries expiry t advice report =
    log ++ [expiry] ++ (if advice then [.negativeAdvice t] else []) ++
      if report then [.report t .excessiveRetransmission] else [] := by
  simp [expiryEntries]

/-- A timeout answers nothing. -/
theorem windowProbesAnswer_expiryEntries {t : Nat} (expiry : Expiry a log t e) :
    windowProbesAnswer a (log ++ expiryEntries e t advice report) = windowProbesAnswer a log := by
  rw [append_expiryEntries]
  rcases expiry with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> cases advice <;> cases report <;>
    simp only [Bool.false_eq_true, ↓reduceIte, List.append_nil, windowProbesAnswer_snoc]

/-- The advice and the report count nothing. -/
theorem windowProbes_expiryEntries (expiry : Entry M) : windowProbes a (log ++ expiryEntries expiry t advice report) =
    windowProbes a (log ++ [expiry]) := by
  rw [append_expiryEntries]
  cases advice <;> cases report <;>
    simp only [Bool.false_eq_true, ↓reduceIte, List.append_nil, windowProbes_snoc a (log ++ [_]),
      windowProbes_snoc a (log ++ [_] ++ [_])]

/-- The expiry counts once a probe is unanswered. -/
theorem windowProbes_expiry {t : Nat} (expiry : Expiry a log t e) : windowProbes a (log ++ [e]) =
    if (windowProbes a log).2.2.isSome then
      ((windowProbes a log).1, (windowProbes a log).2.1 + 1, (windowProbes a log).2.2)
    else windowProbes a log := by
  rcases expiry with ⟨rfl, waited⟩ | ⟨rfl, waited⟩ <;> simp [windowProbes_snoc, *]

end TcpLayerTopInv
