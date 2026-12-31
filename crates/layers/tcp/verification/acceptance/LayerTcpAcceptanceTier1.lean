import RfcAcceptance
import AddressOctets
import TcpLayer.Effect.Congestion.HystartRound
import TcpLayer.Effect.Congestion.HystartOn
import TcpLayer.Effect.Arrive.SampleFromAck
import TcpLayer.Effect.Icmp.IcmpErrorWithQuote
import TcpLayer.Effect.Tcp.NetworkOf
import TcpLayer.Effect.Arrive.SampleKarn
import TcpLayer.Step.Dispatch.CookieConfirmationLowestListenerRfc
import TcpLayer.Step.Dispatch.FindForLowestListenerRfc
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Tier1.OfferWakeActiveIff
import TcpLayer.Step.Tier1.HostOpenCollisionRfc
import TcpLayer.Lemmas.Tier1.R1R2Thresholds
import TcpWireSpec
import TcpProtoSpec.Lookup
import TcpLayer.Effect.Conn.TakeReport
import TcpLayer.Effect.Seq.Constants
import RfcAcceptance
import TcpLayer.Effect.Tcp.TakeGeneral
import TcpLayer.Acceptance.SliceFixtures
import TcpLayer.Acceptance.UserFixtures
import TcpLayer.Effect.Conn.SynTimestampOffer
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpSegmentCheck
import LayerTcpAcceptance.Segments
import LayerTcpAcceptance.Congestion
import LayerTcpAcceptance.Reopen
import LayerTcpAcceptance.SentOnce
import LayerTcpAcceptance.Tier1

/-! # RFC acceptance: the TCP Tier-1 gaps

The Tier-1 RFC gap theorems of `crates/layers/tcp`, several passive OPENs on one
port, SYN cookies, challenge ACKs and the reopen ISN guard, each checked
against the TCP spec. The examples are in `LayerTcpAcceptance/Tier1.lean`
and `LayerTcpAcceptance/Reopen.lean`. See `core/verification/README.md`,
"The RFC acceptance test". -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp TcpSegmentCheck

namespace TcpLayerAcceptance

/-! ## Tier-1 RFC gaps 1–6 (`TcpLayerTier1`) -/


#rfc_acceptance TcpLayerTier1.r1_r2_thresholds_rfc
  (witness := by
    obtain ⟨c', hc'⟩ := retransmit_timeout_abort_wit
    exact ⟨Slice U8, Slice assemble.Run, asRef, asMut, asRefRuns, asMutRuns, r1r2AbortRow, c', 6000#u64, hc', trivial⟩)
  (mutant output.Conn.retransmit_timeout := fun _ _ _ _ c _ =>
    ok { c with
         incarnation := { c.incarnation with state := .Closed },
         reports := { c.reports with close := .Aborted, pending := true } })
  (refutes := fun claim => by
    let zwpRow : conn.Conn (Slice U8) (Slice assemble.Run) :=
      { r1r2AbortRow with
        incarnation :=
          { r1r2AbortRow.incarnation with
            send := { r1r2AbortRow.incarnation.send with window := 0#u64, max := 4294967298#u64 },
            probe_answered := .Yes } }
    have h := (claim asRef asMut asRefRuns asMutRuns zwpRow
      { zwpRow with
        incarnation := { zwpRow.incarnation with state := .Closed },
        reports := { zwpRow.reports with close := .Aborted, pending := true } }
      6000#u64 rfl).2.1 ⟨rfl, ⟨rfl, by decide⟩, rfl⟩
    simp [zwpRow, r1r2AbortRow] at h)
  (pin := 11395701028149253030)


#rfc_acceptance TcpLayerTier1.karn_rtt_rfc
  (witness := by
    obtain ⟨after, sampled, -⟩ := sample_taken_wit
    exact ⟨Slice U8, Slice assemble.Run, Unit, asRef, asMut, asRefRuns, asMutRuns, fourRow 20#u64,
      fourRow 20#u64, fourRow 20#u64, after, 0#u64, 10#u64, 10#u64, 50#u64, 4294968297#u64,
      4294968301#u64, congestion.NO_RTT, none, fourRow_sent_karn, fourRow_sample_karn, sampled, trivial⟩)
  (mutant output.Conn.sent_karn := fun _ _ _ _ c _ _ _ _ => ok c)
  (refutes := fun claim => by
    let actRow : conn.Conn (Slice U8) (Slice assemble.Run) :=
      { karnRow with
        incarnation := { karnRow.incarnation with karn := { karnRow.incarnation.karn with active := true } } }
    have hsk : arrive.Conn.sample_karn asRef asMut asRefRuns asMutRuns actRow = ok (congestion.NO_RTT, karnRow) :=
      (TcpEffect.sample_karn_effect asRef asMut asRefRuns asMutRuns actRow karnRow _).mpr
        (.early (show (50#u64 : U64) < 100#u64 from by decide))
    have hsa : arrive.Conn.sample_from_ack asRef asMut asRefRuns asMutRuns actRow none 0#u64 5#u64 = ok actRow := by
      obtain ⟨_, first⟩ := karnRow_first
      exact sample_from_ack_quiet actRow _ _ first (by decide)
        (.inr (show (5#u64 : U64) < 10#u64 from by decide)) (Nat.le_refl _)
    have h := (claim (Message := Unit) asRef asMut asRefRuns asMutRuns actRow actRow karnRow actRow
      0#u64 10#u64 10#u64 50#u64 0#u64 5#u64 congestion.NO_RTT none rfl hsk hsa).1 (by decide)
    simp [actRow] at h)
  (pin := 7243142789484863781)


#rfc_acceptance TcpLayerTier1.ip_fields_rfc
  (witness := by
    obtain ⟨c_tos, htos⟩ := set_tos_row_wit
    obtain ⟨ip, hip⟩ := send_of_with_wit 0#u8 (some 0#u8)
    exact ⟨Slice U8, Slice assemble.Run, Unit, asRef, asMut, asRefRuns, asMutRuns, row, row, c_tos, false, some 0#u8, 0#u8, v4, 20#usize,
      ip, set_hop_limit_zero_wit, htos, hip, trivial⟩)
  (mutant conn.Conn.set_hop_limit := fun _ _ _ _ c hl =>
    ok (true, { c with settings := { c.settings with hop_limit := hl } }))
  (refutes := fun claim => by
    obtain ⟨c_tos, htos⟩ := set_tos_row_wit
    obtain ⟨ip, hip⟩ := send_of_with_wit 0#u8 (some 0#u8)
    have h := (claim (Message := Unit) asRef asMut asRefRuns asMutRuns row
      { row with settings := { row.settings with hop_limit := some 0#u8 } } c_tos
      true (some 0#u8) 0#u8 v4 20#usize ip rfl htos hip).1 rfl
    exact absurd h.1 (by simp))
  (pin := 18152068219633046472)


#rfc_acceptance TcpLayerTier1.send_urgent_rfc
  (witness := by
    obtain ⟨c_wr, hwr⟩ := send_written_urgent_row_wit defReports defSendCold
    obtain ⟨out, hout⟩ := outgoing_row_ack_wit
    exact ⟨Slice U8, Slice assemble.Run, asRef, asMut, asRefRuns, asMutRuns, row, c_wr, 0#usize, ackPlan, 0#u16, out, hwr, hout, trivial⟩)
  (mutant output.Conn.outgoing := fun _ _ _ _ _ pl win =>
    ok { source_port := 0#u16, destination_port := 0#u16, sequence := 0#u32,
         acknowledgment := 0#u32, flags := pl.flags, window := win, urgent := 0#u16,
         options := emptySummary })
  (refutes := fun claim => by
    let sc : conn.SendCold := { defSendCold with urgent_active := true, urgent := 4294967310#u64 }
    let urgRow : conn.Conn (Slice U8) (Slice assemble.Run) :=
      { row with reports := defReports, incarnation := { row.incarnation with send_cold := sc } }
    obtain ⟨c_wr, hcwr⟩ := send_written_urgent_row_wit defReports sc
    have h := (claim asRef asMut asRefRuns asMutRuns urgRow c_wr 0#usize ackPlan 0#u16
      { source_port := 0#u16, destination_port := 0#u16, sequence := 0#u32,
        acknowledgment := 0#u32, flags := ackPlan.flags, window := 0#u16, urgent := 0#u16,
        options := emptySummary } hcwr rfl).2.1
      ⟨rfl, by decide, by decide, by decide⟩
    have hurg := h.1
    revert hurg
    decide)
  (pin := 6900332138095667173)


#rfc_acceptance TcpLayerTier1.icmp_soft_report_rfc
  (witness := by
    obtain ⟨c', hc'⟩ := soft_icmp_error_wit
    exact ⟨Slice U8, Slice assemble.Run, Unit, asRef, asMut, asRefRuns, asMutRuns, icmpWindowRow, c', softIcmpMsg, false, 0#u32,
      0#u16, 0#u16, 4294967296#u64, .Kept, softIcmpErr, rfl, rfl, rfl, by decide, lift_zero_wit (.inl rfl),
      ⟨by decide, by decide⟩, hc', trivial⟩)
  (mutant icmp.Conn.icmp_error_with_quote := fun _ _ _ _ c _ _ _ _ _ => ok (.Abort, c))
  (refutes := fun claim => by
    have h := (claim asRef asMut asRefRuns asMutRuns icmpWindowRow icmpWindowRow softIcmpMsg false 0#u32
      0#u16 0#u16 4294967296#u64 .Abort softIcmpErr rfl rfl rfl (by decide) (lift_zero_wit (.inl rfl))
      ⟨by decide, by decide⟩ rfl).1
    cases h)
  (pin := 9848392413848132367)


#rfc_acceptance TcpLayerTier1.upward_reports_and_urgent_rfc
  (witness := by
    obtain ⟨c_urg, rem, hup, hnote, hrem⟩ := note_urgent_row_wit defReports
    obtain ⟨c_wr, hwr⟩ := send_written_urgent_row_wit defReports defSendCold
    obtain ⟨out, hout⟩ := outgoing_row_reports_wit defReports
    have hpos : seq.lift_seq row.incarnation.send.una 0#u32 = ok 4294967296#u64 := lift_zero_wit (.inr rfl)
    have hrep : conn.Conn.take_report asRef asMut asRefRuns asMutRuns row = ok (none, row) := by
      exact (conn.Conn.take_report_effect _ _ _ _ _ _ _).mpr
        (.idle (by simp [reportNext, row, defReports]))
    exact ⟨Unit, Slice U8, Slice assemble.Run, Slice (Option (conn.Conn (Slice U8) (Slice assemble.Run))), Slice Owed, Unit, testMem,
      testHost, 0#u64, row, row, c_urg, c_wr, row, none, ackSegR, 4294967296#u64, 4294967296#u64,
      rem, 0#usize, ackPlan, 0#u16, out, quenchMsg, false, 0#u32, 0#u16, 0#u16, 4294967296#u64, .Kept,
      quenchErr, hrep, hup, hnote, hrem, hwr, hout, rfl, rfl, rfl, hpos, quench_kept, trivial⟩)
  (mutant conn.Conn.take_report := fun _ _ _ _ c => ok (none, c))
  (refutes := fun claim => by
    let rep : conn.Reports := { defReports with pending := true, close := .Normal }
    let rRep : conn.Conn (Slice U8) (Slice assemble.Run) := { row with reports := rep }
    obtain ⟨c_urg, rem, hup, hnote, hrem⟩ := note_urgent_row_wit rep
    obtain ⟨c_wr, hwr⟩ := send_written_urgent_row_wit rep defSendCold
    obtain ⟨out, hout⟩ := outgoing_row_reports_wit rep
    have hpos : seq.lift_seq rRep.incarnation.send.una 0#u32 = ok 4294967296#u64 := lift_zero_wit (.inr rfl)
    have hicmp : icmp.Conn.icmp_error_with_quote asRef asMut asRefRuns asMutRuns rRep quenchMsg false 0#u32
        0#u16 0#u16 = ok (.Kept, rRep) := by
      exact (TcpEffect.icmp_error_with_quote_effect _ _ _ _ _ _ _ _ _ _ _).mpr (.quench quench_reading)
    have h := (claim (mem := testMem) testHost 0#u64 rRep rRep c_urg c_wr rRep none ackSegR
      4294967296#u64 4294967296#u64 rem 0#usize ackPlan 0#u16 out quenchMsg false 0#u32 0#u16 0#u16
      4294967296#u64 .Kept quenchErr rfl hup hnote hrem hwr hout rfl rfl rfl hpos hicmp).2.1.1
      rfl rfl
    cases h.1)
  (pin := 18168601467419481889)


/-! ## Several passive OPENs on one port -/


section SeveralListeners



#rfc_acceptance TcpLayerTier1.host_open_collision_rfc
  (witness := ⟨Unit, Slice U8, Slice assemble.Run, Slice (Option (conn.Conn (Slice U8) (Slice assemble.Run))), Slice Owed, testMem,
    testHost, 1#usize, testHost_count, 0#usize, 80#u16, .Any,
    .V4 (core.num.U32.to_be_bytes 1#u32), .V4 (core.num.U32.to_be_bytes 3758096385#u32), groupEnds,
    by simp [TcpEffect.network_of_eq, groupEnds, lift, AddressOctets.u32_from_to], 0#u64, row,
    by simp [testMem, sliceRows, testHost, sl1], trivial⟩)
  (mutant Tcp.host_open_passive := fun mem s at_ port b => do
    let o ← mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows 1#usize
    match o with
    | some r =>
      match r.incarnation.state with
      | .Listen => ok (.Refused .InsufficientResources, s)
      | _ => Tcp.host_open_passive mem s at_ port b
    | none => Tcp.host_open_passive mem s at_ port b)
  (refutes := fun claim => by
    obtain ⟨g, s', h, -⟩ := (claim pairMem pairHost 2#usize rfl 0#usize 80#u16 .Any
      (.V4 (core.num.U32.to_be_bytes 1#u32)) (.V4 (core.num.U32.to_be_bytes 3758096385#u32)) groupEnds
      (by simp [TcpEffect.network_of_eq, groupEnds, lift, AddressOctets.u32_from_to]) 0#u64 closedSliceRow
      (by simp [pairMem, pairRows, pairHost])).1
      (fun x => ⟨x, fun y => y, rfl, rfl, fun _ _ => rfl⟩)
      (fun x => ⟨x, fun y => y, rfl, rfl, fun _ _ => rfl⟩)
      pairRows_lawful
      (fun x => ⟨x, fun y => y, rfl, rfl, fun _ _ => rfl⟩)
      rfl pair_reusable pair_ring pair_memory
    simp [pairMem, pairRows, pairHost, listenRow80] at h)
  (pin := 241203021289152607)

/-- A row in CLOSED that has given its memory back. -/
def bareRow : conn.Conn (Slice U8) (Slice assemble.Run) :=
  { closedSliceRow with sacked := { noRuns with rows := runRows [] } }

def bareHost : Tcp Unit (Slice U8) (Slice assemble.Run) (Slice (Option (conn.Conn (Slice U8) (Slice assemble.Run))))
    (Slice Owed) :=
  { testHost with rows := sl1 (some bareRow) }

theorem bare_has_no_memory : Tcp.has_memory testMem bareHost 0#usize = ok false := by
  simp [Tcp.has_memory, testMem, sliceRows, bareHost, bareRow, sl1, closedSliceRow, row, ring.Ring.capacity,
    assemble.Runs.capacity, asRef, asRefRuns]

/-- The last part of `host_open_collision_rfc` speaks of a host that there is: on `bareHost` it refuses the OPEN. -/
example : Tcp.host_open_passive testMem bareHost 0#usize 80#u16 .Any = ok (.Refused .InsufficientResources, bareHost) :=
  ((TcpLayerTier1.host_open_collision_rfc testMem bareHost (Slice.len bareHost.rows) rfl
    0#usize 80#u16 .Any (.V4 (core.num.U32.to_be_bytes 1#u32)) (.V4 (core.num.U32.to_be_bytes 3758096385#u32)) groupEnds
    (by simp [TcpEffect.network_of_eq, groupEnds, lift, AddressOctets.u32_from_to]) 0#u64 bareRow
    (by simp [testMem, sliceRows, bareHost, sl1])).2.2.2 bare_has_no_memory).1

/-- Of the two like listeners on port 80 the one in row 0 comes first. -/
private theorem twoListeners_first (j : Nat) (r : conn.Conn (Slice U8) (Slice assemble.Run)) (other : j ≠ (0#usize : Usize).val)
    (got : [some listenRow80, some listenRow80][j]? = some (some r)) :
    (listenRow80.bound ≠ .Any ∧ r.bound = .Any) ∨
      ((listenRow80.bound = .Any ↔ r.bound = .Any) ∧ (0#usize : Usize).val < j) := by
  match j, got with
  | 0, _ => exact absurd rfl other
  | 1, got => obtain rfl := Option.some.inj (Option.some.inj got); exact .inr ⟨Iff.rfl, by decide⟩
  | _ + 2, got => simp at got

#rfc_acceptance TcpLayerDispatch.find_for_lowest_listener_rfc
  (witness := ⟨Unit, Slice U8, Slice assemble.Run, Slice (Option (conn.Conn (Slice U8) (Slice assemble.Run))), Slice Owed, testMem,
    twoListeners, [some listenRow80, some listenRow80], toPort80, 1#u16, 80#u16, _, rfl,
    plainRstArr, 2#usize, twoListeners_count, rfl,
    fun _ _ => by simp [testMem, sliceRows, twoListeners],
    0#usize, listenRow80, rfl, rfl,
    by simp [TcpProtoSpec.Lookup.Dispatch, TcpProtoSpec.Lookup.Awaits.takes, listenRow80,
      row]; decide,
    fun j r other got _ _ => twoListeners_first j r other got, trivial⟩)
  (mutant Tcp.find_for := fun _ _ _ _ _ => ok (some 1#usize))
  (refutes := fun claim => by
    have h := claim (mem := testMem) twoListeners [some listenRow80, some listenRow80] toPort80
      1#u16 80#u16 _ rfl plainRstArr 2#usize twoListeners_count rfl
      (fun _ _ => by simp [testMem, sliceRows, twoListeners]) 0#usize listenRow80 rfl rfl
      (by simp [TcpProtoSpec.Lookup.Dispatch, TcpProtoSpec.Lookup.Awaits.takes, listenRow80,
        row]; decide)
      (fun j r other got _ _ => twoListeners_first j r other got)
    have e := Option.some.inj (TcpLayerScoreboard.ok_inj h)
    have v : (1#usize : Usize).val = (0#usize : Usize).val := congrArg UScalar.val e
    simp at v)
  (pin := 13005171964914463339)


/-! ## SYN cookies (RFC 4987 §3.6) -/


#rfc_acceptance TcpLayerDispatch.cookie_confirmation_lowest_listener_rfc
  (witness := ⟨Unit, Slice U8, Slice assemble.Run, Slice (Option (conn.Conn (Slice U8) (Slice assemble.Run))), Slice Owed, testMem,
    twoListeners, [some listenRow80, some listenRow80], toPort80, 1#u16, 80#u16, _, rfl,
    plainRstArr, 2#usize, twoListeners_count, rfl,
    fun _ _ => by simp [testMem, sliceRows, twoListeners],
    0#usize, listenRow80, rfl, rfl,
    by simp [TcpProtoSpec.Lookup.Dispatch, TcpProtoSpec.Lookup.Awaits.takes, listenRow80,
      row]; decide,
    fun j r other got _ _ => twoListeners_first j r other got, trivial⟩)
  (mutant Tcp.find_for := fun _ _ _ _ _ => ok (some 1#usize))
  (refutes := fun claim => by
    have h := (claim (mem := testMem) twoListeners [some listenRow80, some listenRow80] toPort80
      1#u16 80#u16 _ rfl plainRstArr 2#usize twoListeners_count rfl
      (fun _ _ => by simp [testMem, sliceRows, twoListeners]) 0#usize listenRow80 rfl rfl
      (by simp [TcpProtoSpec.Lookup.Dispatch, TcpProtoSpec.Lookup.Awaits.takes, listenRow80,
        row]; decide)
      (fun j r other got _ _ => twoListeners_first j r other got)).1
    have e := Option.some.inj (TcpLayerScoreboard.ok_inj h)
    have v : (1#usize : Usize).val = (0#usize : Usize).val := congrArg UScalar.val e
    simp at v)
  (pin := 11490242868300213362)



end SeveralListeners


#rfc_acceptance TcpLayerTier1.owe_challenge_ack_rfc
  (witness := ⟨Slice U8, Slice assemble.Run, asRef, asMut, asRefRuns, asMutRuns, chalThrottledRow,
    chalThrottledRowAfter, owe_challenge_throttled_wit, trivial⟩)
  (mutant conn.Conn.owe_challenge_ack := fun _ _ _ _ c =>
    ok { c with
         incarnation :=
           { c.incarnation with
             ack_owed := true,
             challenge := { c.incarnation.challenge with
               count := core.num.U32.saturating_add c.incarnation.challenge.count 1#u32 } } })
  (refutes := fun claim => by
    let cBad : conn.Conn (Slice U8) (Slice assemble.Run) :=
      { chalThrottledRow with
        incarnation :=
          { chalThrottledRow.incarnation with
            ack_owed := true,
            challenge := { chalThrottledRow.incarnation.challenge with
              count := core.num.U32.saturating_add chalThrottledRow.incarnation.challenge.count 1#u32 } } }
    have hp : decide (chalThrottledRow.incarnation.recv_cold.invalid_ack_at.val ≤ chalThrottledRow.now.val ∧
        chalThrottledRow.now.val - chalThrottledRow.incarnation.recv_cold.invalid_ack_at.val <
          conn.INVALID_RATELIMIT_MS.val) = false := by
      simp [chalThrottledRow, row, defRecvCold, seq.FAR_val]
    have h := ((claim asRef asMut asRefRuns asMutRuns chalThrottledRow cBad rfl).2.1 hp).2.2.2
      (by simp [chalThrottledRow])
    have ha := h.1
    simp [cBad, chalThrottledRow] at ha)
  (pin := 12243691327559310142)


#rfc_acceptance TcpLayerTier1.may_hand_off_time_wait_rfc
  (witness := ⟨Slice U8, Slice assemble.Run, asRef, asMut, asRefRuns, asMutRuns, twDonor,
    freshSynR, false, trivial⟩)
  (mutant arrive.Conn.may_hand_off_time_wait := fun _ _ _ _ _ _ _ => ok false)
  (refutes := fun claim => by
    have h := (claim asRef asMut asRefRuns asMutRuns twDonor freshSynR false).trans
      ((TcpLayerTier1.may_hand_off_time_wait_rfc asRef asMut asRefRuns asMutRuns twDonor
        freshSynR false).symm.trans tw_donor_hands_off)
    simp at h)
  (pin := 3695794187894873252)


/-! ### Reopen ISN guard and combined Gap 6 witness (`plan_row`) -/


#rfc_acceptance TcpLayerTier1.plan_row_reopen_isn_rfc
  (witness := by
    obtain ⟨okFlag, row', built', hp⟩ := plan_row_reopen_wit
    exact ⟨Slice U8, Slice assemble.Run, asRef, asMut, asRefRuns, asMutRuns, reopenRow, row', Array.repeat 32#usize 0#u8, 0#u64, emptyBuilt, built',
      0#u64, okFlag, syn_unsent_reopen_wit, rfl, hp, trivial⟩)
  (mutant plan_row := fun _ _ _ _ r _ _ b _ =>
    ok (0#u8, { r with incarnation := { r.incarnation with send := { r.incarnation.send with iss := core.num.U64.saturating_sub r.reopen.prev_max 1#u64 } } }, b))
  (refutes := fun claim => by
    let rBad : conn.Conn (Slice U8) (Slice assemble.Run) :=
      { reopenRow with incarnation := { reopenRow.incarnation with send := { reopenRow.incarnation.send with iss := 99#u64 } } }
    have hp : (ok (0#u8,
      { reopenRow with incarnation := { reopenRow.incarnation with send := { reopenRow.incarnation.send with iss := core.num.U64.saturating_sub reopenRow.reopen.prev_max 1#u64 } } },
      emptyBuilt) : Result _) = ok (0#u8, rBad, emptyBuilt) := by
      dsimp only [rBad, reopenRow, defReopen]
      rw [sat_sub_u64_eq 100#u64 1#u64 99#u64 (by decide)]
    have h := (claim asRef asMut asRefRuns asMutRuns reopenRow rBad (Array.repeat 32#usize 0#u8) (micros := 0#u64)
      emptyBuilt emptyBuilt 0#u64 0#u8 syn_unsent_reopen_wit rfl hp).1
    revert h
    decide)
  (pin := 13724846726381990196)


#rfc_acceptance TcpLayerTier1.challenge_ack_and_tw_reopen_rfc
  (witness := by
    obtain ⟨c_chal, hchal⟩ := owe_chal_tw_ok
    obtain ⟨okFlag, row', built', hplan⟩ := plan_row_reopen_wit
    exact ⟨Slice U8, Slice assemble.Run, asRef, asMut, asRefRuns, asMutRuns,
      handoffTimeWaitRow, c_chal, reopenRow, row', { ackSegR with flags := 2#u8, seq := 1#u32 },
      false, Array.repeat 32#usize 0#u8, 0#u64, emptyBuilt, built', 0#u64, okFlag,
      hchal, syn_unsent_reopen_wit, rfl, hplan, trivial⟩)
  (mutant arrive.Conn.may_hand_off_time_wait := fun _ _ _ _ c _ _ =>
    ok (match c.incarnation.state with | .TimeWait => true | _ => false))
  (refutes := fun claim => by
    obtain ⟨c_chal, hchal⟩ := owe_chal_tw_ok
    obtain ⟨okFlag, row', built', hplan⟩ := plan_row_reopen_wit
    have h := (claim asRef asMut asRefRuns asMutRuns handoffTimeWaitRow c_chal reopenRow row'
      { ackSegR with seq := 1#u32 } false (Array.repeat 32#usize 0#u8)
      emptyBuilt built' 0#u64 okFlag hchal syn_unsent_reopen_wit rfl hplan).2.1
    simp [handoffTimeWaitRow, rowT, rowA, ackSegR, TcpProtoSpec.Flags.ofNat,
      show Nat.testBit 16 1 = false by decide] at h)
  (pin := 17625885958675449247)


end TcpLayerAcceptance
