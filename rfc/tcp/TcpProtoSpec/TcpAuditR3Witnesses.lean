import TcpProtoSpec.TcpAuditR3Witnesses.OptionsTimers
import TcpProtoSpec.TcpAuditR3Witnesses.Causal

namespace TcpProtoSpec.TcpAuditR3Witnesses

open PrivateHelpers

open TcpProtoSpec TcpProtoSpec.Decide

section RefusalReport

private def peerRefusal : Rx := mkRx 15 5001 1001 fRst 5001 (action := .reset)
private def activeRefusalTrace : List (Entry Unit) :=
  [.user 0 (.openActive none false none), .sent openSyn sMore,
    .received (mkRx 10 5000 0 fSyn 0) rMore,
    .received peerRefusal rMore, .report 15 .refused]

private def establishedRefusalTrace : List (Entry Unit) :=
  [.user 0 (.openActive none false none), .sent openSyn sMore,
    .received peerSynAck rMore, .sent synAckAck sMore,
    .received peerRefusal rMore, .report 15 .refused]

theorem active_syn_received_refusal_report_allowed :
    ReportSoundOk ecfg agreed activeRefusalTrace := by
  intro i t r hi
  have hlt : i < 5 := (List.getElem?_eq_some_iff.1 hi).1
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 by omega) with
    rfl | rfl | rfl | rfl | rfl <;> try cases hi
  exact ⟨3, peerRefusal, rMore, by decide +kernel, rfl, rfl, by decide +kernel⟩

theorem established_refusal_report_rejected :
    ¬ ReportSoundOk ecfg agreed establishedRefusalTrace := by
  intro h
  obtain ⟨j, x, m, _, hr, _, hp⟩ := h 5 15 .refused rfl
  have hlt : j < 6 := (List.getElem?_eq_some_iff.1 hr).1
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl <;> try cases hr
  all_goals exact absurd hp (by decide +kernel)

end RefusalReport

section PassiveResetReport

/-! RFC 9293 §3.10.2, SEND, SYN-RECEIVED STATE: "Queue the data for
transmission after entering ESTABLISHED state."

RFC 9293 §3.10.7.4, second check,
SYN-RECEIVED STATE: "If this connection was initiated with a passive OPEN
(i.e., came from the LISTEN state), then return this connection to LISTEN
state and return. The user need not be informed." The SENDs queued in
SYN-RECEIVED go with that connection; `.abandoned n` tells the user, `n` at
least the octets queued. With nothing queued, or fewer octets reported than
were queued, the report has no cause. -/

private def passiveSyn : Rx := mkRx 10 1000 0 fSyn 0
private def passiveSynAck : Tx := mkTx 10 5000 1001 fSynAck
private def passiveReset : Rx := mkRx 15 1001 0 fRst 1001 (action := .toListen)
private def passiveInWindowSyn : Rx := mkRx 15 1001 0 fSyn 1001 (action := .toListen)

private def passiveResetQueued (n : Nat) : List (Entry Unit) :=
  [.user 0 (.openPassive none), .received passiveSyn rMore, .sent passiveSynAck sMore,
    .user 12 (.send [1, 2, 3] false true),
    .received passiveReset rMore, .report 15 (.abandoned n)]

private def passiveSynQueued (n : Nat) : List (Entry Unit) :=
  [.user 0 (.openPassive none), .received passiveSyn rMore, .sent passiveSynAck sMore,
    .user 12 (.send [1, 2, 3] false true),
    .received passiveInWindowSyn rMore, .report 15 (.abandoned n)]

private def passiveHardIcmpQueued (n : Nat) : List (Entry Unit) :=
  [.user 0 (.openPassive none), .received passiveSyn rMore, .sent passiveSynAck sMore,
    .user 12 (.send [1, 2, 3] false true),
    .icmp 15 (mkIcmp false 3 2 (some 5000)),
    .wire (.closed 15 (.hardIcmp true)), .report 15 (.abandoned n)]

private def passiveR2Queued (n : Nat) : List (Entry Unit) :=
  [.user 0 (.openPassive none), .received passiveSyn rMore, .sent passiveSynAck sMore,
    .user 12 (.send [1, 2, 3] false true),
    .timerExpired 200010,
    .wire (.closed 200010 .toListenTimeout), .report 200010 (.abandoned n)]

private def passiveResetEmpty : List (Entry Unit) :=
  [.user 0 (.openPassive none), .received passiveSyn rMore, .sent passiveSynAck sMore,
    .received passiveReset rMore, .report 15 (.abandoned 3)]

private def activeHardIcmpQueued : List (Entry Unit) :=
  [.user 0 (.openPassive none), .received passiveSyn rMore, .sent passiveSynAck sMore,
    .user 12 (.send [1, 2, 3] false true),
    .icmp 15 (mkIcmp false 3 2 (some 5000)),
    .wire (.closed 15 (.hardIcmp false)), .report 15 (.abandoned 3)]

private def passiveResetAcrossInput : List (Entry Unit) :=
  [.user 0 (.openPassive none), .received passiveSyn rMore, .sent passiveSynAck sMore,
    .user 12 (.send [1, 2, 3] false true),
    .received passiveReset rMore, .user 16 .status, .report 16 (.abandoned 3)]

theorem passive_reset_queued_send_report_allowed :
    ReportSoundOk ecfg agreed (passiveResetQueued 3) := by
  intro i t r hi
  have hlt : i < 6 := (List.getElem?_eq_some_iff.1 hi).1
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl <;> try cases hi
  exact Or.inl ⟨4, passiveReset, rMore, by decide +kernel, rfl, rfl, by decide +kernel,
    by decide +kernel⟩

theorem passive_in_window_syn_queued_send_report_allowed :
    ReportSoundOk ecfg agreed (passiveSynQueued 5) := by
  intro i t r hi
  have hlt : i < 6 := (List.getElem?_eq_some_iff.1 hi).1
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl <;> try cases hi
  exact Or.inl ⟨4, passiveInWindowSyn, rMore, by decide +kernel, rfl, rfl, by decide +kernel,
    by decide +kernel⟩

theorem passive_hard_icmp_queued_send_report_allowed :
    ReportSoundOk ecfg agreed (passiveHardIcmpQueued 3) := by
  intro i t r hi
  have hlt : i < 7 := (List.getElem?_eq_some_iff.1 hi).1
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> try cases hi
  exact Or.inr ⟨5, 15, .hardIcmp true, by decide +kernel, rfl, Or.inl rfl, by decide +kernel,
    by decide +kernel⟩

theorem passive_r2_queued_send_report_allowed :
    ReportSoundOk ecfg agreed (passiveR2Queued 3) := by
  intro i t r hi
  have hlt : i < 7 := (List.getElem?_eq_some_iff.1 hi).1
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> try cases hi
  exact Or.inr ⟨5, 200010, .toListenTimeout, by decide +kernel, rfl, Or.inr rfl, by decide +kernel,
    by decide +kernel⟩

theorem passive_reset_nothing_queued_report_rejected :
    ¬ ReportSoundOk ecfg agreed passiveResetEmpty := by
  intro h
  rcases h 4 15 (.abandoned 3) rfl with ⟨j, x, m, _, hr, hact, hq, _⟩ | ⟨j, tc, c, _, hw, _, _, _⟩
  · have hlt : j < 5 := (List.getElem?_eq_some_iff.1 hr).1
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 by omega) with
      rfl | rfl | rfl | rfl | rfl <;> try cases hr
    all_goals first | exact absurd hact (by decide +kernel) | exact absurd hq (by decide +kernel)
  · have hlt : j < 5 := (List.getElem?_eq_some_iff.1 hw).1
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 by omega) with
      rfl | rfl | rfl | rfl | rfl <;> cases hw

theorem passive_reset_short_report_rejected :
    ¬ ReportSoundOk ecfg agreed (passiveResetQueued 2) := by
  intro h
  rcases h 5 15 (.abandoned 2) rfl with ⟨j, x, m, _, hr, hact, _, hle⟩ | ⟨j, tc, c, _, hw, _, _, _⟩
  · have hlt : j < 6 := (List.getElem?_eq_some_iff.1 hr).1
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl <;> try cases hr
    all_goals first | exact absurd hact (by decide +kernel) | exact absurd hle (by decide +kernel)
  · have hlt : j < 6 := (List.getElem?_eq_some_iff.1 hw).1
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl <;> cases hw

theorem active_hard_icmp_abandoned_report_rejected :
    ¬ ReportSoundOk ecfg agreed activeHardIcmpQueued := by
  intro h
  rcases h 6 15 (.abandoned 3) rfl with ⟨j, x, m, _, hr, hact, _, _⟩ | ⟨j, tc, c, _, hw, hc, _, _⟩
  · have hlt : j < 7 := (List.getElem?_eq_some_iff.1 hr).1
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> try cases hr
    exact absurd hact (by decide +kernel)
  · have hlt : j < 7 := (List.getElem?_eq_some_iff.1 hw).1
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> try cases hw
    rcases hc with h1 | h1 <;> cases h1

theorem passive_reset_abandoned_across_input_rejected :
    ¬ ReportSoundOk ecfg agreed passiveResetAcrossInput := by
  intro h
  rcases h 6 16 (.abandoned 3) rfl with ⟨j, x, m, hresp, hr, _, _, _⟩ | ⟨j, tc, c, _, hw, _, _, _⟩
  · have hlt : j < 7 := (List.getElem?_eq_some_iff.1 hr).1
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> try cases hr
    all_goals exact absurd hresp (by decide +kernel)
  · have hlt : j < 7 := (List.getElem?_eq_some_iff.1 hw).1
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> cases hw

end PassiveResetReport

private def pathFeedbackFlight : List (Entry Unit) :=
  [.sent openSyn sMore, .received peerSynAck rMore, .sent synAckAck sMore,
    .sent (mkTx 20 1001 5001 fAck (data := List.replicate 536 1)) sMore]

private def pathFeedbackNotice : IcmpError Unit :=
  let notice := mkIcmp false 3 4 (some 1001)
  { notice with
    rest := [0, 0, 2, 8]
    quotedTotalLength := 576 }

/-- The notice reports an MTU of 520, below 552: the recorded limit is 532
(`flooredLimit`; rfc/ip/DEVIATIONS.md, "IPv4 path MTU floor of 552"). -/
private theorem pathFeedbackRead :
    pathFeedbackNotice.pathMtuFeedback agreed (proj pathFeedbackFlight)
      (pathLimit exWireConfig (proj pathFeedbackFlight)) = some (.explicit 532) := by
  decide +kernel

/-- The entry after the four-entry flight. Read off the flight's length, so
the segment's 536 octets of data are never evaluated. -/
private theorem pathFeedbackFlight_next (a b : Entry Unit) :
    (pathFeedbackFlight ++ [a, b])[4]? = some a := by
  have four : pathFeedbackFlight.length = 4 := rfl
  rw [List.getElem?_append_right (by omega), four]
  rfl

theorem fragmentation_needed_updates_limit :
    let tr := pathFeedbackFlight ++ [.icmp 22 pathFeedbackNotice, .wire (.pathMtuReduced 22 532)]
    IcmpPathMtuOk exWireConfig agreed tr ∧ pathLimit exWireConfig (proj tr) = 532 := by
  refine ⟨?_, by decide +kernel⟩
  refine ⟨fun i t e hi => ?_, fun i t limit found => by
    rcases i with _ | _ | _ | _ | _ | _ | i <;> cases found
    exact ⟨_, rfl, .inl ⟨_, rfl⟩⟩⟩
  have hlt : i < 6 := (List.getElem?_eq_some_iff.1 hi).1
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl <;> try cases hi
  dsimp only
  rw [show (pathFeedbackFlight ++ [Entry.icmp 22 pathFeedbackNotice,
    .wire (.pathMtuReduced 22 532)]).take 4 = pathFeedbackFlight from rfl,
    show exWireConfig.pathVersion (if pathFeedbackNotice.ipv6 = true then .v6 else .v4) =
      exWireConfig from rfl, pathFeedbackRead]
  rfl

theorem fragmentation_needed_old_limit_rejected :
    ¬ IcmpPathMtuOk exWireConfig agreed
      (pathFeedbackFlight ++ [.icmp 22 pathFeedbackNotice, .user 23 .status]) := by
  intro h
  -- Name the trace, so reading `h` at entry 4 evaluates nothing.
  generalize trace : pathFeedbackFlight ++ [Entry.icmp 22 pathFeedbackNotice, .user 23 .status] = tr at h
  have missing := h.1 4 22 pathFeedbackNotice (trace ▸ pathFeedbackFlight_next _ _)
  dsimp only at missing
  rw [show tr.take 4 = pathFeedbackFlight by rw [← trace]; rfl,
    show exWireConfig.pathVersion (if pathFeedbackNotice.ipv6 = true then .v6 else .v4) =
      exWireConfig from rfl, pathFeedbackRead] at missing
  subst trace
  cases missing

private def pathNoticeWithMtu (mtu : Nat) : IcmpError Unit :=
  { pathFeedbackNotice with
    rest := [0, 0, UInt8.ofNat (mtu / 256), UInt8.ofNat mtu] }

private theorem pathNoticeIndex (notice : IcmpError Unit) (answer : Entry Unit)
    (other : ∀ t e, answer ≠ .icmp t e) {i t : Nat} {e : IcmpError Unit}
    (found : (pathFeedbackFlight ++ [.icmp 22 notice, answer])[i]? = some (.icmp t e)) :
    i = 4 ∧ t = 22 ∧ e = notice := by
  have bound : i < 6 := (List.getElem?_eq_some_iff.mp found).1
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl
  · cases found
  · cases found
  · cases found
  · cases found
  · cases found
    exact ⟨rfl, rfl, rfl⟩
  · exact (other _ _ (Option.some.inj found)).elim

/-- A valid IPv4 report that agrees with or exceeds the current limit is
accepted as an input with no reduction. -/
theorem nonreducing_ipv4_mtu_reports_are_ignored (mtu : Nat)
    (amount : mtu = 1520 ∨ mtu = 1600) :
    let tr := pathFeedbackFlight ++ [.icmp 22 (pathNoticeWithMtu mtu), .user 23 .status]
    IcmpPathMtuOk exWireConfig agreed tr ∧ pathLimit exWireConfig (proj tr) = 1500 := by
  refine ⟨?_, ?_⟩
  · refine ⟨fun i t e found => ?_, fun i t limit found => by
      rcases i with _ | _ | _ | _ | _ | _ | i <;> cases found⟩
    obtain ⟨rfl, rfl, rfl⟩ := pathNoticeIndex _ _ (by intro _ _ impossible; cases impossible) found
    dsimp only
    have ignored : (pathNoticeWithMtu mtu).pathMtuFeedback agreed (proj pathFeedbackFlight)
        (pathLimit exWireConfig (proj pathFeedbackFlight)) = none := by
      rcases amount with rfl | rfl <;> decide +kernel
    rw [show (pathFeedbackFlight ++ [Entry.icmp 22 (pathNoticeWithMtu mtu),
      .user 23 .status]).take 4 = pathFeedbackFlight from rfl,
    show exWireConfig.pathVersion (if (pathNoticeWithMtu mtu).ipv6 = true then .v6 else .v4) =
        exWireConfig from rfl, ignored]
    intro next limit contradict
    cases contradict
  · rcases amount with rfl | rfl <;> decide +kernel

/-- An ignored IPv4 report cannot justify a reduction, even to a different
value that would itself be within the normal MTU bounds. -/
theorem nonreducing_ipv4_mtu_report_does_not_authorize_reduction :
    ¬ IcmpPathMtuOk exWireConfig agreed
      (pathFeedbackFlight ++ [.icmp 22 (pathNoticeWithMtu 1600), .wire (.pathMtuReduced 22 900)]) := by
  intro ok
  -- Name the trace, so reading `ok` at entry 4 evaluates nothing.
  generalize trace : pathFeedbackFlight ++
    [Entry.icmp 22 (pathNoticeWithMtu 1600), .wire (.pathMtuReduced 22 900)] = tr at ok
  have reaction := ok.1 4 22 (pathNoticeWithMtu 1600) (trace ▸ pathFeedbackFlight_next _ _)
  dsimp only at reaction
  have ignored : (pathNoticeWithMtu 1600).pathMtuFeedback agreed (proj pathFeedbackFlight)
      (pathLimit exWireConfig (proj pathFeedbackFlight)) = none := by decide +kernel
  rw [show tr.take 4 = pathFeedbackFlight by rw [← trace]; rfl,
      show exWireConfig.pathVersion (if (pathNoticeWithMtu 1600).ipv6 = true then .v6 else .v4) =
      exWireConfig from rfl, ignored] at reaction
  subst trace
  exact reaction 22 900 rfl

private theorem legacyPathNoticeRead :
    (pathNoticeWithMtu 0).pathMtuFeedback agreed (proj pathFeedbackFlight)
      (pathLimit exWireConfig (proj pathFeedbackFlight)) = some (.legacy 1500 false) := by
  decide +kernel

/-- A zero report allows different safe reductions, at or above
`flooredLimit`'s floor of 532, rather than requiring a particular plateau. -/
theorem legacy_ipv4_mtu_allows_different_reductions (limit : Nat) (floor : 532 ≤ limit) (lower : limit < 1500) :
    let tr := pathFeedbackFlight ++ [.icmp 22 (pathNoticeWithMtu 0), .wire (.pathMtuReduced 22 limit)]
    IcmpPathMtuOk exWireConfig agreed tr ∧ pathLimit exWireConfig (proj tr) = limit := by
  refine ⟨?_, ?_⟩
  · refine ⟨fun i t e found => ?_, fun i t limit found => by
      rcases i with _ | _ | _ | _ | _ | _ | i <;> cases found
      exact ⟨_, rfl, .inl ⟨_, rfl⟩⟩⟩
    obtain ⟨rfl, rfl, rfl⟩ := pathNoticeIndex _ _ (by intro _ _ impossible; cases impossible) found
    dsimp only
    rw [show (pathFeedbackFlight ++ [Entry.icmp 22 (pathNoticeWithMtu 0),
      .wire (.pathMtuReduced 22 limit)]).take 4 = pathFeedbackFlight from rfl,
    show exWireConfig.pathVersion (if (pathNoticeWithMtu 0).ipv6 = true then .v6 else .v4) =
      exWireConfig from rfl, legacyPathNoticeRead]
    exact Or.inl ⟨limit, floor, lower, rfl⟩
  · change min 1500 limit = limit
    exact Nat.min_eq_right (Nat.le_of_lt lower)

/-- A legacy report cannot justify going below 532 IPv4 octets (552 less the
IPv4 header) or keeping the same limit under a reduction record. -/
theorem legacy_ipv4_mtu_rejects_unsafe_reductions (limit : Nat)
    (outOfRange : limit < 532 ∨ 1500 ≤ limit) :
    ¬ IcmpPathMtuOk exWireConfig agreed
      (pathFeedbackFlight ++ [.icmp 22 (pathNoticeWithMtu 0), .wire (.pathMtuReduced 22 limit)]) := by
  intro ok
  -- Name the trace, so reading `ok` at entry 4 evaluates nothing.
  generalize trace : pathFeedbackFlight ++
    [Entry.icmp 22 (pathNoticeWithMtu 0), .wire (.pathMtuReduced 22 limit)] = tr at ok
  have reaction := ok.1 4 22 (pathNoticeWithMtu 0) (trace ▸ pathFeedbackFlight_next _ _)
  dsimp only at reaction
  rw [show tr.take 4 = pathFeedbackFlight by rw [← trace]; rfl,
    show exWireConfig.pathVersion (if (pathNoticeWithMtu 0).ipv6 = true then .v6 else .v4) =
      exWireConfig from rfl, legacyPathNoticeRead] at reaction
  subst trace
  rcases reaction with ⟨chosen, floor, lower, record⟩ | ⟨below, _⟩
  · have same : limit = chosen := by
      change some (Entry.wire (.pathMtuReduced 22 limit)) =
        some (Entry.wire (.pathMtuReduced 22 chosen)) at record
      cases record
      rfl
    unfold minPathMtu4 at floor
    omega
  · cases below

/-! ### The TSval of a reset (RFC 7323 §5.2, §5.4)

Inside a connection using Timestamps a reset carries the timestamp clock as
every other segment does; TSval 0 is allowed on the reset that closes the
connection and while no Timestamps are in use. `exWireConfig`'s clock reads `t`
at time `t`. -/

/-- The Timestamps handshake of `f1NegTsTr`: SYN, SYN,ACK and ACK, all with
Timestamps (`agreedTs`). -/
private def rstTsPre : List Event :=
  [.sent f1TsSyn, .received f1TsSynAck, .sent f1TsAck]

/-- A SYN with Timestamps <77, 11> in the window of the ESTABLISHED connection:
it closes with a reset (`rstClose`, RFC 9293 §3.10.7.4 fourth check). -/
private def rstTsCloseRx : Rx :=
  mkRx 40 5001 0 fSyn 5001 (action := .rstClose) (opts := [.timestamps 77 11])

/-- `<SEQ=0><ACK=SEG.SEQ+SEG.LEN><CTL=RST,ACK>` with Timestamps <0, 77>. -/
private def rstTsCloseTx : Tx :=
  mkTx 41 0 5002 (fRst + fAck) (window := 0) (opts := [.timestamps 0 77])

/-- **Positive, the closing reset:** with Timestamps in use, the reset that
closes the connection may carry TSval 0. -/
theorem rst_tsval_zero_closing_pos :
    SendRules net exWireConfig agreedTs (rstTsPre ++ [.received rstTsCloseRx]) rstTsCloseTx := by
  have h1 : rstTsCloseTx.loc.held = fun _ => false := rfl
  have h2 : rstTsCloseTx.seg.sackValues = [] := rfl
  have h4 : owedReplies agreedTs (rstTsPre ++ [.received rstTsCloseRx]) =
      [.rst rstTsCloseRx.seg] := by
    decide +kernel
  have h3 : rstTsCloseTx.seg.tsValues = [(0, 77)] := rfl
  simp only [SendRules, h1, h2, h3, h4, Bool.false_eq_true, implies_true,
    List.not_mem_nil, IsEmpty.forall_iff, true_and]
  and_intros
  all_goals first
    | decide +kernel
    | (intro q hq
       rw [List.mem_singleton] at hq
       subst hq
       exact ⟨Or.inr ⟨rfl, Or.inr (Or.inl (by decide +kernel)), rfl⟩,
         fun _ => Or.inr ⟨rfl, by decide +kernel⟩⟩)

/-- ESTABLISHED, this side's own reset `<SEQ=SND.NXT><CTL=RST>` (ABORT, §3.10.5)
at 30 ms with Timestamps <`v`, 0>. -/
private def rstTsInsideTx (v : UInt32) : Tx :=
  mkTx 30 1001 0 fRst (window := 0) (opts := [.timestamps v 0])

/-- **Negative, inside a connection using Timestamps:** the reset with TSval 0
while the clock reads 30 breaks `SendRules`. -/
theorem rst_tsval_zero_inside_neg :
    ¬ SendRules net exWireConfig agreedTs rstTsPre (rstTsInsideTx 0) := by
  intro h
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hts, -⟩ := h
  have h3 : (rstTsInsideTx 0).seg.tsValues = [(0, 0)] := rfl
  rcases (hts (0, 0) (by rw [h3]; exact List.mem_singleton_self _)).1 with clock | ⟨-, outside, -⟩
  · revert clock; decide +kernel
  · revert outside; decide +kernel

/-- **Positive, inside a connection using Timestamps:** the same reset with the
clock's value, TSval 30, meets `SendRules`. -/
theorem rst_tsval_clock_inside_pos :
    SendRules net exWireConfig agreedTs rstTsPre (rstTsInsideTx 30) := by
  have h1 : (rstTsInsideTx 30).loc.held = fun _ => false := rfl
  have h2 : (rstTsInsideTx 30).seg.sackValues = [] := rfl
  have h4 : owedReplies agreedTs rstTsPre = [] := by decide +kernel
  have h3 : (rstTsInsideTx 30).seg.tsValues = [(30, 0)] := rfl
  simp only [SendRules, h1, h2, h3, h4, Bool.false_eq_true, implies_true,
    List.not_mem_nil, IsEmpty.forall_iff, true_and]
  and_intros
  all_goals first
    | decide +kernel
    | (intro q hq
       rw [List.mem_singleton] at hq
       subst hq
       exact ⟨Or.inl (by decide +kernel), fun h => absurd h (by decide +kernel)⟩)

/-- ESTABLISHED without Timestamps (`v21EstabPre`, `agreed`): this side's own reset
at 20 ms with Timestamps <0, 0>. -/
private def rstNoTsTx : Tx :=
  mkTx 20 5001 0 fRst (window := 0) (opts := [.timestamps 0 0])

/-- **Positive, no Timestamps in use:** a connection that agreed no Timestamps may
send its reset with TSval 0. -/
theorem rst_tsval_zero_no_timestamps_pos :
    SendRules net exWireConfig agreed v21EstabPre rstNoTsTx := by
  have h1 : rstNoTsTx.loc.held = fun _ => false := rfl
  have h2 : rstNoTsTx.seg.sackValues = [] := rfl
  have h4 : owedReplies agreed v21EstabPre = [] := by decide +kernel
  have h3 : rstNoTsTx.seg.tsValues = [(0, 0)] := rfl
  simp only [SendRules, h1, h2, h3, h4, Bool.false_eq_true, implies_true,
    List.not_mem_nil, IsEmpty.forall_iff, true_and]
  and_intros
  all_goals first
    | decide +kernel
    | (intro q hq
       rw [List.mem_singleton] at hq
       subst hq
       exact ⟨Or.inr ⟨rfl, Or.inr (Or.inr (by decide +kernel)), rfl⟩,
         fun h => absurd h (by decide +kernel)⟩)

/-! ## RFC 6298 §5.7: `lastSend` takes the re-initialised RTO

The run of `crates/layers/tcp/tests/suite/closing_syn_unacked.rs`
(`closing_ack_of_our_syn_after_short_syn_timeouts`): the peer's SYN at 0, our
SYN,ACK at 0, 1000 and 3000 (RTO 1000, 2000, 4000; both expiries happen with
an RTO under 3 s, so `shortSyn`), CLOSE at 3500 sends our FIN at ISS+1 with
the RTO at 4000, the peer's FIN at ACK = ISS at 3600, and the peer's ACK of our
SYN alone (ACK = ISS+1) at 3700. That ACK completes the handshake, the RTO is
re-initialised to 3000 (§5.7), and the FIN's retransmission is governed by it:
`lastSend` of ISS+1 is `(3500, 4000)` before the ACK and `(3500, 3000)` after,
so the native restart at 3700 + 3000 is no earlier than 3500 + 3000. A later
ACK that does not complete the handshake leaves it. -/

def s57PeerSyn : Rx := mkRx 0 5000 0 fSyn 5001
def s57SynAck (t : Nat) : Tx := mkTx t 1000 5001 fSynAck
def s57Fin : Tx := mkTx 3500 1001 5001 fAckFin
def s57PeerFin : Rx := mkRx 3600 5001 1000 fAckFin 5002
def s57FinAck : Tx := mkTx 3600 1002 5002 fAck
def s57PeerAck : Rx := mkRx 3700 5002 1001 fAck 5002
def s57PeerDup : Rx := mkRx 3800 5002 1001 fAck 5002

def s57Tr : List (Entry Unit) :=
  [.received s57PeerSyn (rMore),   -- 0
   .sent (s57SynAck 0) (sMore),     -- 1 (RTO 1000)
   .timerExpired 1000,              -- 2 (RTO 2000, short SYN timeout)
   .sent (s57SynAck 1000) (sMore),  -- 3
   .timerExpired 3000,              -- 4 (RTO 4000)
   .sent (s57SynAck 3000) (sMore),  -- 5
   .user 3500 .close,               -- 6
   .sent s57Fin (sMore),            -- 7 (our FIN at ISS+1, RTO 4000)
   .received s57PeerFin (rMore),    -- 8 (ACK = ISS: CLOSING)
   .sent s57FinAck (sMore),         -- 9
   .received s57PeerAck (rMore),    -- 10 (ACK = ISS+1: handshake completes)
   .received s57PeerDup (rMore)]    -- 11 (a later ACK)

/-- **§5.7 positive:** the ACK that completes the handshake re-initialises the
RTO to 3000 and our outstanding FIN's `lastSend` takes it, keeping the send
time; the native timer restart 3700 + 3000 is no earlier. -/
theorem s57_lastSend_reinit :
    synRtoReinit rtoStd agreed (s57Tr.take 10) (.received s57PeerAck (rMore)) = true ∧
    (rtoAfter rtoStd agreed (s57Tr.take 11)).rto = 3000 ∧
    lastSend rtoStd agreed (s57Tr.take 11) 1001 = some (3500, 3000) ∧
    (3500 : Rat) + 3000 ≤ 3700 + 3000 := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- **§5.7 negative:** before the completing ACK the FIN's `lastSend` carries the
RTO at its transmission (4000), and an ACK that does not complete the
handshake (the peer's FIN at ACK = ISS, the later ACK) does not re-initialise
anything. -/
theorem s57_lastSend_no_reinit :
    lastSend rtoStd agreed (s57Tr.take 10) 1001 = some (3500, 4000) ∧
    synRtoReinit rtoStd agreed (s57Tr.take 8) (.received s57PeerFin (rMore)) = false ∧
    synRtoReinit rtoStd agreed (s57Tr.take 11) (.received s57PeerDup (rMore)) = false ∧
    lastSend rtoStd agreed s57Tr 1001 = some (3500, 3000) := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

end TcpProtoSpec.TcpAuditR3Witnesses
