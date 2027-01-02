import TcpProtoSpec.TcpAuditR3Witnesses

/-! # Witnesses for a size refusal above the send MSS

The native run `size_refusal_above_send_mss_lowers_the_path_mss_only`
(`crates/layers/tcp/tests/suite/icmp_paths.rs`): the peer's MSS option holds the
send MSS at 536; IP refuses the next segment, 536 octets of data, as too
large with transport limit 1000 (`SendRefusal::TooLarge(1000)`).
`too_large_chosen` runs `limit_segment` (the path MSS falls to 980, the send
MSS stays) and then `unsent_chosen` (the segment counts as sent, lost on the
way). The log reads IP's refusal, the reduction, then the segment sent
(`CallsEv.pathLimited … true`):

* the segment sent is in the response to the reduction, an input
  (`lost_segment_answers_the_reduction`);
* it fits the reduced path: its 536 octets are within the effective send MSS
  under the new limit (`lost_segment_fits_the_reduced_path`);
* after an ignored ICMP error, IP's refusal, the reduction and the segment
  keep `IcmpPathMtuOk` (`ignored_icmp_then_lost_size_refusal`). -/

namespace TcpProtoSpec.SizeRefusalLostWitnesses

open TcpProtoSpec TcpProtoSpec.TcpAuditR3Witnesses

private def flight : List (Entry Unit) :=
  [.sent openSyn sMore, .received peerSynAck rMore, .sent synAckAck sMore]

/-- The refused segment, 536 octets of data. -/
private def refused : Tx := mkTx 23 1001 5001 fAck (data := List.replicate 536 1)

/-- A Port Unreachable quoting a sequence number outside the flight: no
path feedback. -/
private def ignoredNotice : IcmpError Unit := mkIcmp false 3 3 (some 1)

private def lostLog : List (Entry Unit) :=
  flight ++ [.sizeRefusal 23 1000, .wire (.pathMtuReduced 23 1000), .sent refused sMore]

theorem lost_segment_answers_the_reduction : inResponse lostLog 4 5 = true :=
  inResponse_next _ _

theorem lost_segment_fits_the_reduced_path :
    pathLimit exWireConfig (proj (lostLog.take 5)) = 1000 ∧
    SegmentSizeOk 536 (pathLimit exWireConfig (proj (lostLog.take 5))) 0 refused.seg := by
  have limit : pathLimit exWireConfig (proj (lostLog.take 5)) = 1000 := by decide +kernel
  refine ⟨limit, ?_⟩
  rw [limit]
  unfold SegmentSizeOk
  have len : refused.seg.data.length = 536 := by
    decide +kernel
  rw [len]
  decide +kernel

private theorem ignoredRead :
    ignoredNotice.pathMtuFeedback agreed (proj flight)
      (pathLimit exWireConfig (proj flight)) = none := by
  decide +kernel

theorem ignored_icmp_then_lost_size_refusal :
    IcmpPathMtuOk exWireConfig agreed
      (flight ++ [.icmp 22 ignoredNotice, .sizeRefusal 23 1000,
        .wire (.pathMtuReduced 23 1000), .sent refused sMore]) := by
  refine ⟨fun i t e found => ?_, fun i t limit found => by
    rcases i with _ | _ | _ | _ | _ | _ | _ | i <;> cases found
    exact ⟨_, rfl, .inr rfl⟩⟩
  have bound : i < 7 := (List.getElem?_eq_some_iff.mp found).1
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> try cases found
  dsimp only
  have take : (flight ++ [Entry.icmp 22 ignoredNotice, .sizeRefusal 23 1000,
      .wire (.pathMtuReduced 23 1000), .sent refused sMore]).take 3 = flight := rfl
  rw [take,
    show exWireConfig.pathVersion (if ignoredNotice.ipv6 = true then .v6 else .v4) =
      exWireConfig from rfl, ignoredRead]
  intro t' limit same
  cases same

end TcpProtoSpec.SizeRefusalLostWitnesses
