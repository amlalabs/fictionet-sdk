import TcpProtoSpec.TcpAuditR3Witnesses

/-! # Witnesses for IP's size refusal before a path reduction

The native run `a_size_refusal_right_after_an_ignored_icmp_error_lowers_the_send_mss`
(`crates/layers/tcp/tests/suite/icmp_paths.rs`): the connection ignores an ICMP Port
Unreachable that quotes a sequence number outside its flight, and then IP
refuses the next SEND as too large (`SendRefusal::TooLarge(1000)`), which
lowers the send MSS to 980 with no input in between. The log records IP's
refusal, `Entry.sizeRefusal`, an input, and then the reduction.
`IcmpPathMtuOk` reads the entry right after each ICMP entry:

* an ICMP error with path feedback still requires its reduction right after
  it, and IP's refusal there does not stand in for it
  (`feedback_icmp_still_requires_its_reduction`);
* an ignored ICMP error still forbids a reduction right after it
  (`ignored_icmp_still_forbids_a_reduction`);
* the native sequence, the ignored ICMP error, IP's refusal, then the
  reduction to 1000, is allowed and leaves the path limit at 1000
  (`ignored_icmp_then_size_refusal_allows_the_reduction`). -/

namespace TcpProtoSpec.SizeRefusalInputWitnesses

open TcpProtoSpec TcpProtoSpec.TcpAuditR3Witnesses

private def flight : List (Entry Unit) :=
  [.sent openSyn sMore, .received peerSynAck rMore, .sent synAckAck sMore,
    .sent (mkTx 20 1001 5001 fAck (data := List.replicate 536 1)) sMore]

/-- A Fragmentation Needed reporting an MTU of 520: path feedback the
connection takes, recorded as a reduction to 532 (`flooredLimit`). -/
private def feedbackNotice : IcmpError Unit :=
  let notice := mkIcmp false 3 4 (some 1001)
  { notice with
    rest := [0, 0, 2, 8]
    quotedTotalLength := 576 }

/-- A Port Unreachable quoting a sequence number outside the flight, as the
native run sends: no path feedback. -/
private def ignoredNotice : IcmpError Unit := mkIcmp false 3 3 (some 1)

private theorem feedbackRead :
    feedbackNotice.pathMtuFeedback agreed (proj flight)
      (pathLimit exWireConfig (proj flight)) = some (.explicit 532) := by
  decide +kernel

private theorem ignoredRead :
    ignoredNotice.pathMtuFeedback agreed (proj flight)
      (pathLimit exWireConfig (proj flight)) = none := by
  decide +kernel

/-- The entry after the ICMP entry, read off the flight's length so the
segment's 536 octets of data are never evaluated. -/
private theorem after_icmp (a b : Entry Unit) (rest : List (Entry Unit)) :
    (flight ++ a :: b :: rest)[5]? = some b := by
  have four : flight.length = 4 := rfl
  rw [List.getElem?_append_right (by omega), four]
  rfl

private theorem at_icmp (a : Entry Unit) (rest : List (Entry Unit)) :
    (flight ++ a :: rest)[4]? = some a := by
  have four : flight.length = 4 := rfl
  rw [List.getElem?_append_right (by omega), four]
  rfl

private theorem take_icmp (rest : List (Entry Unit)) : (flight ++ rest).take 4 = flight := by
  have four : flight.length = 4 := rfl
  rw [List.take_append_of_le_length (by omega), ← four, List.take_length]

/-- An ICMP error with path feedback, then IP's refusal and a reduction:
rejected. The feedback asks for its own reduction right after it, and IP's
refusal is not one. -/
theorem feedback_icmp_still_requires_its_reduction :
    ¬ IcmpPathMtuOk exWireConfig agreed
      (flight ++ [.icmp 22 feedbackNotice, .sizeRefusal 23 1000,
        .wire (.pathMtuReduced 23 1000)]) := by
  intro ok
  -- Name the trace, so reading `ok` at entry 4 evaluates nothing.
  generalize trace : flight ++ [Entry.icmp 22 feedbackNotice, .sizeRefusal 23 1000,
    .wire (.pathMtuReduced 23 1000)] = tr at ok
  have reaction := ok.1 4 22 feedbackNotice (trace ▸ at_icmp _ _)
  dsimp only at reaction
  rw [← trace, take_icmp,
    show exWireConfig.pathVersion (if feedbackNotice.ipv6 = true then .v6 else .v4) =
      exWireConfig from rfl, feedbackRead, after_icmp] at reaction
  cases reaction

/-- The same feedback answered by its reduction right after it is allowed:
the reading the first witness rejects is the only one it rules out. -/
theorem feedback_icmp_with_its_reduction_is_allowed :
    IcmpPathMtuOk exWireConfig agreed
      (flight ++ [.icmp 22 feedbackNotice, .wire (.pathMtuReduced 22 532),
        .sizeRefusal 23 500]) := by
  refine ⟨fun i t e found => ?_, fun i t limit found => by
    rcases i with _ | _ | _ | _ | _ | _ | _ | i <;> cases found
    exact ⟨_, rfl, .inl ⟨_, rfl⟩⟩⟩
  have bound : i < 7 := (List.getElem?_eq_some_iff.mp found).1
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> try cases found
  dsimp only
  rw [take_icmp,
    show exWireConfig.pathVersion (if feedbackNotice.ipv6 = true then .v6 else .v4) =
      exWireConfig from rfl, feedbackRead, after_icmp]

/-- An ignored ICMP error with a reduction right after it: rejected. -/
theorem ignored_icmp_still_forbids_a_reduction :
    ¬ IcmpPathMtuOk exWireConfig agreed
      (flight ++ [.icmp 22 ignoredNotice, .wire (.pathMtuReduced 23 1000)]) := by
  intro ok
  -- Name the trace, so reading `ok` at entry 4 evaluates nothing.
  generalize trace : flight ++ [Entry.icmp 22 ignoredNotice, .wire (.pathMtuReduced 23 1000)] = tr
    at ok
  have reaction := ok.1 4 22 ignoredNotice (trace ▸ at_icmp _ _)
  dsimp only at reaction
  rw [← trace, take_icmp,
    show exWireConfig.pathVersion (if ignoredNotice.ipv6 = true then .v6 else .v4) =
      exWireConfig from rfl, ignoredRead] at reaction
  exact reaction 23 1000 (after_icmp _ _ [])

/-- The native sequence: the ignored ICMP error, IP's refusal of the next
SEND as too large, then the reduction it brings. Allowed: the entry after
the ICMP entry is IP's refusal, an input, not a reduction. The path limit
after it is 1000. -/
theorem ignored_icmp_then_size_refusal_allows_the_reduction :
    let tr := flight ++ [.icmp 22 ignoredNotice, .sizeRefusal 23 1000,
      .wire (.pathMtuReduced 23 1000)]
    IcmpPathMtuOk exWireConfig agreed tr ∧ pathLimit exWireConfig (proj tr) = 1000 := by
  refine ⟨?_, by decide +kernel⟩
  refine ⟨fun i t e found => ?_, fun i t limit found => by
    rcases i with _ | _ | _ | _ | _ | _ | _ | i <;> cases found
    exact ⟨_, rfl, .inr rfl⟩⟩
  have bound : i < 7 := (List.getElem?_eq_some_iff.mp found).1
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> try cases found
  dsimp only
  rw [take_icmp,
    show exWireConfig.pathVersion (if ignoredNotice.ipv6 = true then .v6 else .v4) =
      exWireConfig from rfl, ignoredRead, after_icmp]
  intro t' limit same
  cases same

/-- IP's refusal is an input: the reduction after it is not in the response
to the ICMP entry. -/
theorem size_refusal_ends_the_icmp_response :
    inResponse (flight ++ [.icmp 22 ignoredNotice, .sizeRefusal 23 1000,
      .wire (.pathMtuReduced 23 1000)]) 4 6 = false := by
  have refusal : (flight ++ [Entry.icmp 22 ignoredNotice, .sizeRefusal 23 1000,
      .wire (.pathMtuReduced 23 1000)])[5]?.any Entry.input = true := by
    rw [after_icmp]
    rfl
  apply Bool.eq_false_iff.mpr
  intro within
  unfold inResponse at within
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range] at within
  have five := within.2 5 (by omega)
  rw [refusal] at five
  simp at five

end TcpProtoSpec.SizeRefusalInputWitnesses
