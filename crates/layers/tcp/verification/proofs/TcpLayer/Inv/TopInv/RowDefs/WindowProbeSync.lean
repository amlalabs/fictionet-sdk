import TcpLayer.Effect.Output.Probing
import TcpLayer.Effect.Output.Sent.Persist
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowDefs.WindowProbeLog

/-! # The probes of a closed window: the row clause and its frame

With the window closed and nothing in flight (`Shut`), the row's probe fields say what the log says
(RFC 9293 section 3.8.6.1): how many timeouts left a probe unanswered, and when the first of those probes went or was
put off by the layer below. An ACK starts all of it again.

A step takes the clause by the frame `WindowProbeSync.quiet` when its entry moves no probe, by `acked` after a
processed ACK and by `probed` after a probe. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls

set_option autoImplicit false

namespace TcpLayerTopInv

variable {Bf Rn : Type} {M : Type}

/-- The peer's window is closed, our SYN acknowledged, and nothing is in flight. -/
def Shut (a : Agreed) (log : List (Entry M)) : Prop :=
  zeroWindowRegime a (proj log) = true ∧ (earliestOutstanding a (proj log)).isNone = true

/-- The user has had negative advice since the last probe went. -/
def AdvisedSinceProbe (a : Agreed) (log : List (Entry M)) : Prop :=
  ∀ i x m, log[i]? = some (.sent x m) → isWindowProbe a (log.take i) x.seg = true →
    (∀ k, i < k → k < log.length → ∀ w o, log[k]? = some (.sent w o) → isWindowProbe a (log.take k) w.seg = false) →
    ∃ k t, i < k ∧ log[k]? = some (.negativeAdvice t)

/-- R1 was reported in the run of unanswered probes that still goes on. -/
def R1Reported (a : Agreed) (log : List (Entry M)) : Prop :=
  ∃ k t, sameProbeStall a log k log.length ∧
    windowProbesReached a (log.take k) t (windowThresholds tcpEndpointConfig (log.take k)).1 = true ∧
    log[k]? = some (.report t .excessiveRetransmission)

/-- A timeout of the probes that reached R1 in the run that still goes on was reported, with the reports on. -/
def R1Told (a : Agreed) (log : List (Entry M)) : Prop :=
  ∀ k t, sameProbeStall a log k log.length → probeTimedOut a log k t →
    windowProbesReached a (log.take (k + 1)) t (windowThresholds tcpEndpointConfig (log.take (k + 1))).1 = true →
    reportsOn tcpEndpointConfig (log.take k) = true → R1Reported a log

/-- A probe went, and the wait for the next one runs, or a probe is owed. -/
def Probes (row : conn.Conn Bf Rn) : Prop := row.retrans.probe_ms ≠ 0#u64 ∨ row.retrans.probe_owed ≠ .No

/-- A row that does not probe has no probe running and owes none. -/
theorem no_probe {row : conn.Conn Bf Rn} (quiet : ¬ Probes row) :
    row.retrans.probe_ms = 0#u64 ∧ row.retrans.probe_owed = .No := by
  refine ⟨not_not.mp fun probed => quiet (.inl probed), ?_⟩
  cases owed : row.retrans.probe_owed with
  | No => rfl
  | _ => exact absurd (.inr (by rw [owed]; exact nofun)) quiet

/-- A row probes until the window opens or text goes, and once a probe went nothing waits for the layer below. -/
structure Asks (row : conn.Conn Bf Rn) : Prop where
  probing : Probes row → TcpEffect.probing row = true
  handoff : row.retrans.probe_ms ≠ 0#u64 → row.retrans.first_handoff = .None

/-- The row's probe fields against the log, with the window closed and nothing in flight. -/
structure ProbeStall (row : conn.Conn Bf Rn) (a : Agreed) (log : List (Entry M)) : Prop where
  unprobed : row.retrans.first_handoff = .None → row.retrans.probe_ms = 0#u64 → (windowProbes a log).2.2 = none
  count : row.retrans.retransmissions.val = min (windowProbes a log).2.1 255
  first : (windowProbes a log).2.2 =
    if row.retrans.probe_since = seq.FAR then none else some row.retrans.probe_since.val
  reported : row.retrans.r1_advised = true → reportsOn tcpEndpointConfig log = true → R1Reported a log
  advised : row.retrans.probe_owed ≠ .No ∨ row.retrans.first_handoff = .Deferred →
    3 ≤ (windowProbes a log).2.1 → AdvisedSinceProbe a log
  waits : row.retrans.probe_since ≠ seq.FAR → TcpEffect.probing row = true

variable {before after : conn.Conn Bf Rn} {a : Agreed} {log : List (Entry M)} {e : Entry M}

/-- A segment that is no SYN and no reset went: it acknowledged what the peer had sent. -/
def AckWent (log : List (Entry M)) : Prop :=
  ∃ x m, .sent x m ∈ log ∧ x.seg.header.flags.syn = false ∧ x.seg.header.flags.rst = false

theorem AckWent.append (went : AckWent log) (more : List (Entry M)) : AckWent (log ++ more) :=
  have ⟨x, m, sent, flags⟩ := went
  ⟨x, m, List.mem_append_left _ sent, flags⟩

/-- The probes of a closed window on the row and in the log. In TIME-WAIT nothing is probed. -/
structure WindowProbeSync (row : conn.Conn Bf Rn) (a : Agreed) (log : List (Entry M)) : Prop where
  asks : HasFourTuple row.state → row.state ≠ .TimeWait → Asks row
  asked : HasFourTuple row.state → row.state ≠ .TimeWait → row.retrans.probe_ms ≠ 0#u64 →
    (windowProbesAnswer a log).isSome = true
  told : HasFourTuple row.state → row.state ≠ .TimeWait → R1Told a log
  stall : HasFourTuple row.state → row.state ≠ .TimeWait → Shut a log → ProbeStall row a log
  next : HasFourTuple row.state → row.state ≠ .TimeWait → row.retrans.probe_owed = .Next → AckWent log

/-- The row fields that `WindowProbeSync` reads, but the mark that R1 was advised, which may also end. -/
@[simp] def probeFields (row : conn.Conn Bf Rn) :=
  (row.retrans.probe_ms, row.retrans.probe_since, row.retrans.retransmissions, row.retrans.first_handoff,
    row.retrans.probe_owed)

/-- With no probe unanswered no run goes on. -/
theorem R1Told.of_none (none_ : (windowProbes a log).2.2 = none) : R1Told a log := by
  intro k _ stall
  have started := stall.2.1
  rw [← windowProbes_first_of_sameProbeStall stall, List.take_length, none_] at started
  cases started

/-- Without a connection, and in TIME-WAIT, nothing is asked. -/
theorem WindowProbeSync.of_off (off : HasFourTuple after.state → ¬ after.state ≠ .TimeWait) :
    WindowProbeSync after a log :=
  ⟨fun four up => absurd up (off four), fun four up => absurd up (off four),
    fun four up => absurd up (off four), fun four up => absurd up (off four), fun four up => absurd up (off four)⟩

theorem WindowProbeSync.of_timeWait (timeWait : after.state = .TimeWait) : WindowProbeSync after a log :=
  .of_off fun _ up => up timeWait

/-- Frame of the row: the log stands and the row keeps its probe fields. -/
theorem WindowProbeSync.row_frame (kept : WindowProbeSync before a log)
    (live : HasFourTuple after.state → after.state ≠ .TimeWait → HasFourTuple before.state ∧ before.state ≠ .TimeWait)
    (fields : probeFields after = probeFields before)
    (probing : TcpEffect.probing after = TcpEffect.probing before)
    (advised : after.retrans.r1_advised = true → before.retrans.r1_advised = true := by exact id) :
    WindowProbeSync after a log := by
  simp only [probeFields, Prod.mk.injEq] at fields
  obtain ⟨ms, since, count, handoff, owed⟩ := fields
  constructor
  · intro four up
    have asks := kept.asks (live four up).1 (live four up).2
    refine ⟨?_, by rw [ms, handoff]; exact asks.handoff⟩
    rw [Probes, ms, owed, probing]
    exact asks.probing
  · exact fun four up probed => kept.asked (live four up).1 (live four up).2 (ms ▸ probed)
  · exact fun four up => kept.told (live four up).1 (live four up).2
  · intro four up shut
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := kept.stall (live four up).1 (live four up).2 shut
    constructor <;> try simp only [ms, since, count, handoff, owed, probing]
    exacts [h1, h2, h3, h4 ∘ advised, h5, h6]
  · exact fun four up next => kept.next (live four up).1 (live four up).2 (owed ▸ next)

/-- Until our SYN is acknowledged no window is probed. -/
theorem WindowProbeSync.of_not_synAcked (waits : (sndState a (proj log)).synAcked = false)
    (unprobed : after.retrans.probe_ms = 0#u64) (unowed : after.retrans.probe_owed = .No) : WindowProbeSync after a log where
  asks _ _ := ⟨(·.elim (absurd unprobed) (absurd unowed)), absurd unprobed⟩
  asked _ _ := absurd unprobed
  told _ _ := .of_none (windowProbes_of_not_synAcked waits)
  stall _ _ shut := by simp [Shut, zeroWindowRegime, waits] at shut
  next _ _ next := nomatch unowed.symm.trans next

theorem AdvisedSinceProbe.snoc (told : AdvisedSinceProbe a log)
    (other : ∀ x m, e = .sent x m → isWindowProbe a log x.seg = false) : AdvisedSinceProbe a (log ++ [e]) := by
  intro i x m at_ probe last
  by_cases old : i < log.length
  · rw [List.getElem?_append_left old] at at_
    rw [List.take_append_of_le_length old.le] at probe
    obtain ⟨k, t, later, advice⟩ := told i x m at_ probe fun k later within w o sent => by
      have none_ := last k later (by rw [List.length_append]; omega) w o (by rwa [List.getElem?_append_left within])
      rwa [List.take_append_of_le_length within.le] at none_
    exact ⟨k, t, later, by rwa [List.getElem?_append_left (List.getElem?_eq_some_iff.mp advice).1]⟩
  · rw [List.getElem?_append_right (Nat.not_lt.mp old)] at at_
    obtain rfl : i = log.length := by
      have := (List.getElem?_eq_some_iff.mp at_).1
      simp at this
      omega
    rw [List.take_left' rfl, other x m (by simpa using at_)] at probe
    cases probe

theorem R1Reported.snoc (told : R1Reported a log)
    (unanswered : ∀ r m, e = .received r m → r.seg.header.flags.ack = true → r.d.action ≠ .process) :
    R1Reported a (log ++ [e]) := by
  obtain ⟨k, t, stall, reached, report⟩ := told
  exact ⟨k, t, sameProbeStall_snoc stall unanswered, by rwa [List.take_append_of_le_length stall.1.le],
    by rwa [List.getElem?_append_left stall.1]⟩

theorem R1Told.snoc (told : R1Told a log)
    (unanswered : ∀ r m, e = .received r m → r.seg.header.flags.ack = true → r.d.action ≠ .process)
    (first : ∀ t, probeTimedOut a (log ++ [e]) log.length t → (windowProbes a log).2.2 = none) :
    R1Told a (log ++ [e]) := by
  intro k t stall expired reached on
  by_cases old : k < log.length
  · rw [probeTimedOut_append old] at expired
    rw [List.take_append_of_le_length old] at reached
    rw [List.take_append_of_le_length old.le] at on
    exact (told k t (sameProbeStall_of_snoc stall old) expired reached on).snoc unanswered
  · obtain rfl : k = log.length := by
      have := stall.1
      rw [List.length_append, List.length_singleton] at this
      omega
    have started := stall.2.1
    rw [List.take_left' rfl, first t expired] at started
    cases started

/-- Frame: the entry moves no probe and the row keeps its probe fields. -/
theorem WindowProbeSync.quiet (kept : WindowProbeSync before a log) (quiet : ProbeQuiet a log e)
    (shut : Shut a (log ++ [e]) → Shut a log)
    (reports : before.retrans.r1_advised = true → reportsOn tcpEndpointConfig (log ++ [e]) = true →
      reportsOn tcpEndpointConfig log = true)
    (live : HasFourTuple after.state → after.state ≠ .TimeWait → HasFourTuple before.state ∧ before.state ≠ .TimeWait)
    (asks : Probes before ∨ before.retrans.probe_since ≠ seq.FAR → TcpEffect.probing before = true →
      TcpEffect.probing after = true)
    (fields : probeFields after = probeFields before := by rfl)
    (advised : after.retrans.r1_advised = true → before.retrans.r1_advised = true := by exact id) :
    WindowProbeSync after a (log ++ [e]) := by
  simp only [probeFields, Prod.mk.injEq] at fields
  obtain ⟨ms, since, count, handoff, owed⟩ := fields
  have other : ∀ x m, e = .sent x m → isWindowProbe a log x.seg = false := by rintro x m rfl; exact quiet
  have unanswered : ∀ r m, e = .received r m → r.seg.header.flags.ack = true → r.d.action ≠ .process := by
    rintro r m rfl ack taken
    simp [ProbeQuiet, ack, taken] at quiet
  constructor
  · intro four up
    have old := kept.asks (live four up).1 (live four up).2
    refine ⟨?_, by rw [ms, handoff]; exact old.handoff⟩
    rw [Probes, ms, owed]
    exact fun probes => asks (.inl probes) (old.probing probes)
  · intro four up probed
    rw [windowProbesAnswer_quiet quiet]
    exact kept.asked (live four up).1 (live four up).2 (ms ▸ probed)
  · exact fun four up => (kept.told (live four up).1 (live four up).2).snoc unanswered
      fun t timeout => by
        rcases expiry_iff.mp timeout with ⟨rfl, waited⟩ | ⟨rfl, waited⟩ <;> exact quiet waited
  · intro four up shut_
    have old := kept.stall (live four up).1 (live four up).2 (shut shut_)
    constructor <;>
      try simp only [windowProbes_quiet quiet, ms, since, count, handoff, owed]
    · exact old.unprobed
    · exact old.count
    · exact old.first
    · exact fun told on => (old.reported (advised told) (reports (advised told) on)).snoc unanswered
    · exact fun is_ three => (old.advised is_ three).snoc other
    · exact fun begun => asks (.inr begun) (old.waits begun)
  · exact fun four up next => (kept.next (live four up).1 (live four up).2 (owed ▸ next)).append _

/-- An acknowledgment went, so a probe that is owed goes next. -/
theorem WindowProbeSync.goes_next (kept : WindowProbeSync before a log) (went : AckWent log)
    (live : after.state = before.state) (probing : TcpEffect.probing after = TcpEffect.probing before)
    (fields : probeFields after = probeFields (TcpEffect.probeNext before))
    (advised : after.retrans.r1_advised = before.retrans.r1_advised) : WindowProbeSync after a log := by
  simp only [probeFields, Prod.mk.injEq] at fields
  obtain ⟨ms, since, count, handoff, owed⟩ := fields
  have none_ : after.retrans.probe_owed ≠ .No ↔ before.retrans.probe_owed ≠ .No := by
    rw [owed]; cases before.retrans.probe_owed <;> simp
  refine ⟨fun four up => ?_, ?_, live ▸ kept.told, fun four up shut => ?_, fun _ _ _ => went⟩
  · rw [live] at four up
    have asks := kept.asks four up
    exact ⟨by rw [Probes, ms, none_, probing]; exact asks.probing, by rw [ms, handoff]; exact asks.handoff⟩
  · rw [live, ms]; exact kept.asked
  · rw [live] at four up
    have old := kept.stall four up shut
    constructor <;> simp only [ms, since, count, handoff, none_, advised, probing]
    exacts [old.unprobed, old.count, old.first, old.reported, old.advised, old.waits]

/-- After a processed ACK: with the window still closed the row's count starts again. -/
theorem WindowProbeSync.acked {r : Rx} {m : RecvMore}
    (ack : r.seg.header.flags.ack = true) (taken : r.d.action = .process)
    (asks : HasFourTuple after.state → after.state ≠ .TimeWait → Asks after)
    (asked : HasFourTuple after.state → after.state ≠ .TimeWait → after.retrans.probe_ms ≠ 0#u64 →
      (windowProbesAnswer a (log ++ [.received r m])).isSome = true)
    (next : HasFourTuple after.state → after.state ≠ .TimeWait → after.retrans.probe_owed = .Next → AckWent log)
    (restarted : after.state ≠ .TimeWait → Shut a (log ++ [.received r m]) →
      after.retrans.retransmissions = 0#u8 ∧ after.retrans.probe_since = seq.FAR ∧ after.retrans.r1_advised = false) :
    WindowProbeSync after a (log ++ [.received r m]) := by
  have none_ := windowProbes_acked (a := a) (log := log) r m ack taken
  constructor
  · exact asks
  · exact asked
  · exact fun _ _ => .of_none (by rw [none_])
  · intro four up shut
    obtain ⟨count, since, r1⟩ := restarted up shut
    refine ⟨?_, ?_, ?_, ?_, ?_, absurd since⟩
    · exact fun _ _ => by rw [none_]
    · rw [none_, count]; rfl
    · rw [none_, since, ite_eq_left rfl]
    · exact fun told => by rw [r1] at told; cases told
    · exact fun _ three => by rw [none_] at three; exact absurd three (by decide)
  · exact fun four up goes => (next four up goes).append _

/-- After a probe. -/
theorem WindowProbeSync.probed {x : Tx} {m : SendMore} {now : U64} (kept : WindowProbeSync before a log)
    (probe : isWindowProbe a log x.seg = true) (time : x.t = now.val) (early : now ≠ seq.FAR)
    (asks : TcpEffect.probing after = true)
    (reports : reportsOn tcpEndpointConfig (log ++ [.sent x m]) = reportsOn tcpEndpointConfig log)
    (wait : TcpEffect.sentProbeMs before ≠ 0#u64) (state : after.state = before.state)
    (fields : probeFields after = probeFields (TcpEffect.sentProbeRow before now) := by rfl)
    (advised : after.retrans.r1_advised = true → (TcpEffect.sentProbeRow before now).retrans.r1_advised = true := by exact id) :
    WindowProbeSync after a (log ++ [.sent x m]) := by
  simp only [probeFields, TcpEffect.sentProbeRow, Prod.mk.injEq] at fields
  obtain ⟨ms, since, count, handoff, owed⟩ := fields
  have shut : Shut a log := by
    simp only [isWindowProbe, windowWaits, Bool.and_eq_true] at probe
    exact probe.1.1.1
  have none_ (four : HasFourTuple before.state) (up : before.state ≠ .TimeWait) :
      (if before.retrans.probe_ms = 0#u64 then conn.FirstHandoff.None else before.retrans.first_handoff) = .None := by
    split
    · rfl
    · next more => exact (kept.asks four up).handoff more
  constructor
  · intro four up
    rw [state] at four up
    exact ⟨fun _ => asks, fun _ => handoff.trans (none_ four up)⟩
  · intro _ _ _
    rw [windowProbesAnswer_snoc]
    simp [probe]
  · intro four up
    rw [state] at four up
    exact (kept.told four up).snoc (fun _ _ same => nomatch same)
      fun t timeout => by simp [expiry_iff, Expiry] at timeout
  · intro four up _
    rw [state] at four up
    have old := kept.stall four up shut
    have asked := windowProbes_snoc a log (.sent x m)
    simp only [probe, ↓reduceIte] at asked
    constructor <;> try simp only [asked, ms, since, count, handoff, owed]
    · exact fun _ zero => absurd zero wait
    · split
      · next off => rw [windowProbes_eq_none (old.first.trans (ite_eq_left off))]; rfl
      · exact old.count
    · rw [old.first]
      by_cases off : before.retrans.probe_since = seq.FAR
      · rw [ite_eq_left off, ite_eq_left off, ite_eq_right early, time]; rfl
      · rw [ite_eq_right off, ite_eq_right off, ite_eq_right off]; rfl
    · intro told on
      have told := advised told
      change (if before.retrans.probe_since = seq.FAR then false else before.retrans.r1_advised) = true at told
      split at told
      · cases told
      · exact (old.reported told (reports.symm.trans on)).snoc fun _ _ same => nomatch same
    · exact fun owed => owed.elim (absurd rfl) fun put => nomatch (none_ four up).symm.trans put
    · exact fun _ => asks
  · exact fun _ _ next => nomatch owed.symm.trans next

end TcpLayerTopInv
