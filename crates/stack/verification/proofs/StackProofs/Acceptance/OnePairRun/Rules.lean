import TcpProtoSpec.EndpointSatisfiable

/-! # Reading the rules of a connection over a written log

A rule of `EndpointTrace` ranges over the entries of a log, by their place or with all that is before each. For a log that is written
out, these two tactics go through its entries and let the kernel decide what is left. -/

/-- A rule over the entries, each with those before it. -/
macro "prefix_rule" log:ident : tactic => `(tactic| (
  simp only [$log:ident, TcpProtoSpec.prefixes, TcpProtoSpec.prefixesAux, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, List.nil_append, List.cons_append]
  and_intros
  all_goals (try dsimp only)
  all_goals (try trivial)
  all_goals decide +kernel))

/-- From `is : log[i]? = some x`, one goal for each entry that `x` can be, with its place for `i`. -/
macro "entry_at" log:ident i:ident is:ident : tactic => `(tactic| (
  have inside := (List.getElem?_eq_some_iff.1 $is).1
  simp only [$log:ident, List.length_cons, List.length_nil] at inside
  interval_cases $i:ident <;>
  simp only [$log:ident, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq, reduceCtorEq, TcpProtoSpec.Entry.sent.injEq,
    TcpProtoSpec.Entry.received.injEq, TcpProtoSpec.Entry.user.injEq, TcpProtoSpec.Entry.wire.injEq, TcpProtoSpec.Entry.report.injEq,
    TcpProtoSpec.Entry.rtt.injEq, TcpProtoSpec.Entry.congestion.injEq, TcpProtoSpec.Entry.timerExpired.injEq, TcpProtoSpec.Event.closed.injEq, and_false, false_and] at $is:ident <;>
  clear inside))

theorem StackAccept.OnePair.entryTimes_of_pairwise {M : Type} {log : List (TcpProtoSpec.Entry M)} (sorted : (log.map TcpProtoSpec.Entry.time).Pairwise (· ≤ ·)) :
    TcpProtoSpec.EntryTimesOk log := by
  intro i j before x y hx hy
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.1 hx
  obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.1 hy
  have := List.pairwise_iff_getElem.1 sorted i j (by rwa [List.length_map]) (by rwa [List.length_map]) before
  rwa [List.getElem_map, List.getElem_map] at this

open TcpProtoSpec TcpProtoSpec.EndpointSatisfiable

set_option hygiene false in
/-- `LossRecoveryOk` of a log in which no loss was found from duplicate ACKs. -/
macro "no_recovery" log:ident : tactic => `(tactic| (
  refine ⟨fun i t y h => by entry_at $log:ident i h, by unfold RecoveryRoundOk; decide +kernel, ?_, ?_, ?_, fun i t y h => by entry_at $log:ident i h, ?_⟩
  · intro i x m h repaired
    entry_at $log:ident i h <;> obtain ⟨rfl, rfl⟩ := h <;> exact absurd repaired (by decide +kernel)
  · intro i x m h repaired
    entry_at $log:ident i h <;> obtain ⟨rfl, rfl⟩ := h <;> exact absurd repaired (by decide +kernel)
  · intro i j s n x m h repaired
    entry_at $log:ident i h <;> obtain ⟨rfl, rfl⟩ := h <;> exact absurd repaired (by decide +kernel)
  · intro i s n e r h _
    entry_at $log:ident i h <;> obtain ⟨rfl, rfl⟩ := h <;> exact fun is => absurd is (ne_some_of_isNone (by decide +kernel) e)))

set_option hygiene false in
/-- The rules of `EndpointTrace` about what a log like these doesn't have: a FIN, an urgent octet, ECN, a report, a refused call.
`chosen` is the microsecond at which the clock shows the number of the first SYN. -/
macro "quiet_rules" log:ident chosen:num : tactic => `(tactic| (
  case times => exact entryTimes_of_pairwise (by decide)
  case rttClear => unfold RttClearOk; prefix_rule $log:ident
  case timeoutClose => intro i t c hc h; rcases hc with rfl | rfl <;> entry_at $log:ident i h
  case keepAlive => unfold KeepAliveOk; prefix_rule $log:ident
  case cwndBound => unfold CwndBoundOk; prefix_rule $log:ident
  case eceTimer =>
    constructor <;> intro i x m h _ ece <;> entry_at $log:ident i h <;> obtain ⟨rfl, rfl⟩ := h <;> exact absurd ece (by decide +kernel)
  case ecnResponse => intro i x m c h _ ece; entry_at $log:ident i h <;> obtain ⟨rfl, rfl⟩ := h <;> exact absurd ece (by decide +kernel)
  case closeReport =>
    refine fun i _ => ⟨fun x m h reset => ?_, fun t c h => by entry_at $log:ident i h <;> obtain ⟨rfl, rfl⟩ := h <;> simp⟩
    entry_at $log:ident i h <;> obtain ⟨rfl, rfl⟩ := h <;> exact absurd reset (by decide)
  case urgentReport =>
    intro i x m h
    entry_at $log:ident i h <;> obtain ⟨rfl, rfl⟩ := h <;> intro _ _ _ _ _ _ u hu <;> exact absurd hu (ne_some_of_isNone (by decide +kernel) u)
  case sendUrgent =>
    unfold SendUrgentOk
    simp only [$log:ident, prefixes, prefixesAux, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, List.nil_append,
      List.cons_append]
    and_intros
    all_goals (try trivial)
    all_goals exact fun _ _ _ _ _ => rfl
  case callsState => unfold UserCallsStateOk; prefix_rule $log:ident
  case push => intro _; prefix_rule $log:ident
  case icmp => exact ⟨⟨fun i t c h => by entry_at $log:ident i h, fun i t e h => by entry_at $log:ident i h⟩, (fun i _ _ h => by entry_at $log:ident i h), fun i _ _ h => by entry_at $log:ident i h⟩
  case ipFields =>
    unfold IpFieldsOk
    simp only [$log:ident, prefixes, prefixesAux, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, List.nil_append,
      List.cons_append]
    and_intros
    all_goals (try trivial)
    all_goals
      split
      · next r is => exact absurd is (ne_some_of_isNone (by decide +kernel) r)
      · exact fun _ some_ => absurd some_ (by decide +kernel)
  case localAddress =>
    intro i j x m _ hx
    entry_at $log:ident j hx <;> obtain ⟨rfl, rfl⟩ := hx <;> refine ⟨fun y n hy => ?_, fun y n hy => ?_⟩ <;> entry_at $log:ident i hy <;>
      obtain ⟨rfl, rfl⟩ := hy <;> rfl
  case sendData => unfold SendDataOk; prefix_rule $log:ident
  case sendAfterClose => unfold SendAfterCloseOk; prefix_rule $log:ident
  case finAfterClose => unfold FinAfterCloseOk; prefix_rule $log:ident
  case abortCall => unfold AbortCallOk; prefix_rule $log:ident
  case receiveData => unfold ReceiveDataOk; prefix_rule $log:ident
  case abortClose => intro i t h; entry_at $log:ident i h
  case refused => unfold RefusedOk; prefix_rule $log:ident
  case lossDetected => unfold LossDetectedOk; prefix_rule $log:ident
  case synRequiresOpen => unfold SynRequiresOpenOk; prefix_rule $log:ident
  case reportSound => intro i t r h; entry_at $log:ident i h
  case challengeThrottle =>
    intro i x m h
    entry_at $log:ident i h <;> obtain ⟨rfl, rfl⟩ := h <;> exact ⟨fun no => absurd no (by decide), fun no => absurd no (by decide)⟩
  case isn => exact fun _ _ => .of_time $chosen (by prefix_rule $log:ident)
  case last => intro i t h; entry_at $log:ident i h))
