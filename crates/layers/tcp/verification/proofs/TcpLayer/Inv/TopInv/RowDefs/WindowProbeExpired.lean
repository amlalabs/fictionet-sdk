import TcpLayer.Effect.Output.ProbeTimeout
import TcpLayer.Effect.Output.Shut
import TcpLayer.Inv.TopInv.RowDefs.WindowProbeSync

/-! # The probes of a closed window across a timeout of their timer

A timeout that finds a probe unanswered counts it, and at R1 it logs the negative advice and, once in a run of
unanswered probes, the report (RFC 9293 sections 3.8.3, 3.8.6.1). Then a probe is owed. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerRetransmitTimeout (advised counted firstR1 r1Reached zeroWindow)

set_option autoImplicit false

namespace TcpLayerTopInv

variable {Bf Rn M : Type} {row after : conn.Conn Bf Rn} {a : Agreed} {log : List (Entry M)}

/-- What a timeout of the probes' timer at `now` logs for the row: the expiry alone while the link has put something
off. -/
def rowProbeEntries (row : conn.Conn Bf Rn) (now : U64) : List (Entry M) :=
  probeEntries now.val (TcpEffect.probeCounts row && r1Reached row)
    (TcpEffect.probeCounts row && (firstR1 row && TcpLayerRetransmitTimeout.reportsOn row))

theorem rowProbeEntries_put_off {now : U64} (put : row.retrans.first_handoff = .Deferred) :
    (rowProbeEntries row now : List (Entry M)) = [.probeExpired now.val] := by
  simp [rowProbeEntries, expiryEntries, TcpEffect.probeCounts, put]

theorem rowProbeEntries_counted {now : U64} (none_ : row.retrans.first_handoff = .None) :
    (rowProbeEntries row now : List (Entry M)) =
      probeEntries now.val (r1Reached row) (firstR1 row && TcpLayerRetransmitTimeout.reportsOn row) := by
  simp only [rowProbeEntries, TcpEffect.probeCounts, none_, Bool.true_and]

/-- With a probe unanswered the retransmission timer counts just while the row has something put off by the link. -/
structure ProbeTimer (row : conn.Conn Bf Rn) (a : Agreed) (log : List (Entry M)) : Prop where
  counted : row.retrans.first_handoff = .None → probePutOff a log = false
  put_off : row.retrans.first_handoff = .Deferred → probePutOff a log = false → (windowProbes a log).2.2 = none

section log
variable (expiry : Entry M) (now : Nat) (advice report : Bool)

variable {expiry} in
theorem sameProbeStall_expiryEntries {k : Nat} (is : Expiry a log now expiry) (stall : sameProbeStall a log k log.length) :
    sameProbeStall a (log ++ expiryEntries expiry now advice report) k
      (log ++ expiryEntries expiry now advice report).length := by
  rw [append_expiryEntries]
  rcases is with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> cases advice <;> cases report <;>
    simp only [Bool.false_eq_true, ↓reduceIte, List.append_nil] <;>
    repeat' first | exact stall | refine sameProbeStall_snoc ?_ (fun _ _ same => nomatch same)

variable {expiry} in
theorem R1Reported.expiryEntries (is : Expiry a log now expiry) (told : R1Reported a log) :
    R1Reported a (log ++ expiryEntries expiry now advice report) := by
  obtain ⟨k, t, stall, reached, at_⟩ := told
  exact ⟨k, t, sameProbeStall_expiryEntries now advice report is stall,
    by rwa [List.take_append_of_le_length stall.1.le], by rwa [List.getElem?_append_left stall.1]⟩

variable {expiry now} in
/-- The report that an expiry at R1 logs stands in its run. -/
theorem R1Reported.of_report (is : Expiry a log now expiry) (started : (windowProbes a log).2.2.isSome = true)
    (three : 3 ≤ (windowProbes a log).2.1 + 1) :
    R1Reported a (log ++ TcpLayerTopInv.expiryEntries expiry now true true) := by
  have before := (windowProbes_expiryEntries a log now true false expiry).trans (windowProbes_expiry a log is)
  simp only [started, ↓reduceIte] at before
  rw [show log ++ TcpLayerTopInv.expiryEntries expiry now true true =
    (log ++ TcpLayerTopInv.expiryEntries expiry now true false) ++ [.report now .excessiveRetransmission] by
      simp [TcpLayerTopInv.expiryEntries]]
  refine ⟨(log ++ TcpLayerTopInv.expiryEntries expiry now true false).length, now,
    ⟨by simp, ?_, fun l r m from_ _ heard => ?_⟩, ?_, ?_⟩
  · rw [List.take_left' rfl, before]; exact started
  · rw [List.getElem?_append_right from_] at heard
    exact nomatch List.mem_singleton.mp (List.mem_of_getElem? heard)
  · rw [List.take_left' rfl]
    change decide (3 ≤ (windowProbes a (log ++ TcpLayerTopInv.expiryEntries expiry now true false)).2.1) = true
    rw [before]
    exact decide_eq_true three
  · rw [List.getElem?_append_right le_rfl, Nat.sub_self]; rfl

variable {expiry} in
theorem reportsOn_expiryEntries (is : Expiry a log now expiry) :
    reportsOn tcpEndpointConfig (log ++ expiryEntries expiry now advice report) = reportsOn tcpEndpointConfig log := by
  unfold reportsOn settingsNow
  rw [Settings.read_append]
  rcases is with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> cases advice <;> cases report <;> rfl

/-- Among the entries of a timeout only the first is one. -/
theorem eq_zero_of_timedOut {n t : Nat} (timeout : probeTimedOut a (log ++ expiryEntries expiry now advice report)
    (log.length + n) t) : n = 0 := by
  simp only [probeTimedOut, List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left] at timeout
  revert timeout
  cases advice <;> cases report <;> rcases n with _ | _ | _ | n <;> simp [expiryEntries]

end log

/-- The first unanswered probe on the row and in the log. -/
theorem ProbeStall.since (stall : ProbeStall row a log) (zero : zeroWindow row = true) : (windowProbes a log).2.2 =
    if TcpLayerRetransmitTimeout.since row = seq.FAR then none else some (TcpLayerRetransmitTimeout.since row).val := by
  have same : TcpLayerRetransmitTimeout.since row = row.retrans.probe_since := by
    unfold TcpLayerRetransmitTimeout.since; rw [zero]; rfl
  rw [same]
  exact stall.first

/-- With nothing in flight no resend is answered. -/
theorem probeAnswered_of_idle (idle : row.send.max = row.send.una) :
    TcpLayerRetransmitTimeout.probeAnswered row = false := by
  simp [TcpLayerRetransmitTimeout.probeAnswered, TcpEffect.resendAnswered, idle]

/-- With the window closed and nothing in flight the row counts the timeout exactly when the log has a probe
unanswered. -/
theorem ProbeStall.counted (stall : ProbeStall row a log) (zero : zeroWindow row = true)
    (idle : row.send.max = row.send.una) :
    (counted row).val = min ((windowProbes a log).2.1 + if (windowProbes a log).2.2.isSome then 1 else 0) 255 ∧
      (r1Reached row = true ↔ (windowProbes a log).2.2.isSome = true ∧ 3 ≤ (windowProbes a log).2.1 + 1) := by
  have count := stall.count
  have since := stall.since zero
  have far := seq.FAR_val
  have three := conn.R1_RETRANSMISSIONS_val
  by_cases off : TcpLayerRetransmitTimeout.since row = seq.FAR
  · rw [ite_eq_left off] at since
    simp [TcpLayerRetransmitTimeout.counted, r1Reached, since, off, count]
  · rw [ite_eq_right off] at since
    have no := probeAnswered_of_idle idle
    have before : TcpLayerRetransmitTimeout.since row < seq.FAR := by
      have : (TcpLayerRetransmitTimeout.since row).val ≠ seq.FAR.val := fun same => off (UScalar.eq_of_val_eq same)
      scalar_tac
    have more : (TcpLayerRetransmitTimeout.counted row).val = min ((windowProbes a log).2.1 + 1) 255 := by
      simp only [TcpLayerRetransmitTimeout.counted, before, no, decide_true, Bool.false_eq_true, not_false_eq_true,
        Bool.and_self, ↓reduceIte, core.num.U8.saturating_add_val_eq]
      change min _ (row.retrans.retransmissions.val + 1) = _
      rw [count]
      scalar_tac
    refine ⟨by rw [more, since]; rfl, ?_⟩
    simp only [r1Reached, before, no, since, decide_true, Bool.true_and, Bool.false_eq_true, not_false_eq_true,
      Bool.and_true, decide_eq_true_eq, Option.isSome_some, true_and, ge_iff_le, UScalar.le_equiv, three, more]
    omega

/-- A timeout in the closed window, of the probes' timer or of what the layer below put off. -/
theorem WindowProbeSync.expired {expiry : Entry M} {now : U64} (kept : WindowProbeSync row a log)
    (is : Expiry a log now.val expiry) (zero : zeroWindow row = true) (idle : row.send.max = row.send.una)
    (live : HasFourTuple row.state ∧ row.state ≠ .TimeWait) (shut : Shut a log)
    (reports : reportsOn tcpEndpointConfig log = TcpLayerRetransmitTimeout.reportsOn row)
    (asks : HasFourTuple after.state → after.state ≠ .TimeWait → Asks after)
    (still : TcpEffect.probing after = TcpEffect.probing row)
    (ms : after.retrans.probe_ms = row.retrans.probe_ms) (handoff : after.retrans.first_handoff = row.retrans.first_handoff)
    (since : after.retrans.probe_since = row.retrans.probe_since) (count : after.retrans.retransmissions = counted row)
    (stays : after.retrans.probe_owed = .Next → row.retrans.probe_owed = .Next)
    (advised_ : after.retrans.r1_advised = true → (advised row).retrans.r1_advised = true := by exact id) :
    WindowProbeSync after a
      (log ++ expiryEntries expiry now.val (r1Reached row) (firstR1 row && TcpLayerRetransmitTimeout.reportsOn row)) := by
  have old := kept.stall live.1 live.2 shut
  obtain ⟨counted_, reached⟩ := old.counted zero idle
  have asked := (windowProbes_expiryEntries a log now.val (r1Reached row)
    (firstR1 row && TcpLayerRetransmitTimeout.reportsOn row) expiry).trans (windowProbes_expiry a log is)
  /- R1 is reported in the run, once the row says so. -/
  have told (advised_ : (r1Reached row || row.retrans.r1_advised) = true)
      (on : TcpLayerRetransmitTimeout.reportsOn row = true) : R1Reported a (log ++ expiryEntries expiry now.val
        (r1Reached row) (firstR1 row && TcpLayerRetransmitTimeout.reportsOn row)) := by
    cases before : row.retrans.r1_advised with
    | true => exact (old.reported before (reports.trans on)).expiryEntries _ _ _ is
    | false =>
      have hit : r1Reached row = true := by simpa [before] using advised_
      have fresh : firstR1 row = true := by
        unfold firstR1; rw [hit]; exact congrArg not before
      rw [hit, fresh, on]
      exact .of_report is (reached.mp hit).1 (reached.mp hit).2
  refine ⟨asks, fun _ _ probed => ?_, fun _ _ => ?_, fun _ _ _ => ?_,
    fun _ _ next => (kept.next live.1 live.2 (stays next)).append _⟩
  · rw [windowProbesAnswer_expiryEntries a log _ _ is]
    exact kept.asked live.1 live.2 (ms ▸ probed)
  · intro k t stall timeout hit on
    by_cases within : k < log.length
    · rw [probeTimedOut_append within] at timeout
      rw [List.take_append_of_le_length within] at hit
      rw [List.take_append_of_le_length within.le] at on
      refine (kept.told live.1 live.2 k t ⟨within, ?_, fun l r m from_ below heard => ?_⟩ timeout hit on).expiryEntries _ _ _ is
      · have := stall.2.1; rwa [List.take_append_of_le_length within.le] at this
      · exact stall.2.2 l r m from_ (by rw [List.length_append]; omega) (by rwa [List.getElem?_append_left below])
    · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt within)
      obtain rfl := eq_zero_of_timedOut _ _ _ _ timeout
      have started := stall.2.1
      rw [Nat.add_zero, List.take_left' rfl] at started on
      rw [Nat.add_zero, append_expiryEntries, List.append_assoc, List.take_append_of_le_length (by simp),
        List.take_of_length_le (by simp)] at hit
      change decide (3 ≤ (windowProbes a (log ++ [expiry])).2.1) = true at hit
      rw [windowProbes_expiry a log is] at hit
      simp only [started, ↓reduceIte, decide_eq_true_eq] at hit
      exact told (by rw [reached.mpr ⟨started, hit⟩]; rfl) (reports.symm.trans on)
  · constructor <;> try simp only [asked, ms, since, count, handoff]
    · exact fun none_ unprobed => by rw [old.unprobed none_ unprobed]; exact old.unprobed none_ unprobed
    · rw [counted_]; split <;> rfl
    · split <;> exact old.first
    · intro told_ on
      rw [reportsOn_expiryEntries _ _ _ is, reports] at on
      exact told (advised_ told_) on
    · intro _ three i x m sent _ _
      split at three
      swap
      · next no =>
        rw [windowProbes_eq_none (Option.not_isSome_iff_eq_none.mp no)] at three
        exact absurd three (by decide)
      next started =>
      have hit := reached.mpr ⟨started, three⟩
      have within : i < log.length := by
        by_contra beyond
        rw [List.getElem?_append_right (Nat.le_of_not_lt beyond)] at sent
        have := List.mem_of_getElem? sent
        revert this
        rcases is with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> cases r1Reached row <;> cases firstR1 row <;>
          cases TcpLayerRetransmitTimeout.reportsOn row <;> simp [expiryEntries]
      refine ⟨log.length + 1, now.val, by omega, ?_⟩
      rw [List.getElem?_append_right (Nat.le_add_right _ 1), Nat.add_sub_cancel_left, hit]
      rfl
    · exact fun begun => still.trans (old.waits begun)

/-- A timeout of the probes' timer that does not count, since the link has put something off: a probe is owed. -/
private theorem WindowProbeSync.expired_put_off {now : U64} (kept : WindowProbeSync row a log)
    (quiet : ProbeQuiet a log (.probeExpired now.val)) (put : row.retrans.first_handoff = .Deferred)
    (probes : TcpEffect.probing row = true) (state : after.state = row.state)
    (still : TcpEffect.probing after = TcpEffect.probing row)
    (fields : probeFields after = probeFields (TcpEffect.probeOwed row now))
    (advised_ : after.retrans.r1_advised = true → row.retrans.r1_advised = true) :
    WindowProbeSync after a (log ++ [.probeExpired now.val]) := by
  let before := { after with incarnation.retrans.probe_owed := row.retrans.probe_owed }
  simp only [probeFields, Prod.mk.injEq] at fields
  obtain ⟨ms, since, count, handoff, owed⟩ := fields
  have same : proj (log ++ [.probeExpired now.val]) = proj log := by simp [proj, Entry.event?]
  have old : WindowProbeSync before a (log ++ [.probeExpired now.val]) :=
    kept.quiet quiet (by rw [Shut, Shut, same]; exact id)
      (fun _ => by rw [reportsOn, reportsOn, settingsNow, settingsNow, Settings.read_append]; exact id)
      (fun four up => by rw [show before.state = row.state from state] at four up; exact ⟨four, up⟩)
      (fun _ _ => still.trans probes) (by simp only [probeFields, Prod.mk.injEq]; exact ⟨ms, since, count, handoff, rfl⟩)
      advised_
  refine ⟨fun four up => ⟨fun _ => still.trans probes, (old.asks four up).handoff⟩, old.asked, old.told, fun four up shut => ?_,
    fun four up next => old.next four up (TcpEffect.probeAsked_next.mp (owed.symm.trans next))⟩
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := old.stall four up shut
  exact ⟨h1, h2, h3, h4, fun _ => h5 (.inr (handoff.trans put)), h6⟩

/-- A timeout of the probes' timer: a probe is owed then. -/
theorem WindowProbeSync.timed_out {now : U64} (kept : WindowProbeSync row a log) (probes : TcpEffect.probing row = true)
    (live : HasFourTuple row.state ∧ row.state ≠ .TimeWait) (shut : Shut a log) (timer : ProbeTimer row a log)
    (reports : reportsOn tcpEndpointConfig log = TcpLayerRetransmitTimeout.reportsOn row)
    (state : after.state = row.state) (still : TcpEffect.probing after = TcpEffect.probing row)
    (fields : probeFields after = probeFields (TcpEffect.probeOwed (TcpEffect.timedOut row) now) := by rfl)
    (advised_ : after.retrans.r1_advised = true → (TcpEffect.timedOut row).retrans.r1_advised = true := by exact id) :
    WindowProbeSync after a (log ++ rowProbeEntries row now) := by
  cases handoff : row.retrans.first_handoff with
  | Deferred =>
    rw [TcpEffect.timedOut_put_off handoff] at fields advised_
    rw [rowProbeEntries_put_off handoff]
    exact kept.expired_put_off (timer.put_off handoff) handoff probes state still fields advised_
  | None =>
    rw [TcpEffect.timedOut_counted handoff] at fields advised_
    rw [rowProbeEntries_counted handoff]
    simp only [probeFields, Prod.mk.injEq] at fields
    obtain ⟨ms, since, count, same, owed⟩ := fields
    exact kept.expired (.inl ⟨rfl, timer.counted handoff⟩) (TcpEffect.zeroWindow_of_probing probes)
      (TcpEffect.probing_iff.mp probes).2.1 live shut reports
      (fun _ _ => ⟨fun _ => still.trans probes, fun _ => same.trans handoff⟩)
      still ms same since count (TcpEffect.probeAsked_next.mp <| owed.symm.trans ·) advised_

end TcpLayerTopInv
