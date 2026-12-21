import StorageLaws
import TcpLayer.Effect.Congestion.HystartRound
import TcpLayer.Effect.Congestion.HystartOn
import TcpLayer.Effect.Arrive.SampleFromAck
import TcpLayer.Effect.Tcp.AddressesOf
import TcpLayer.Effect.Ring.Capacity
import TcpLayer.Effect.Conn.OweChallengeAck
import TcpLayer.Effect.Arrive.CloseRow
import TcpLayer.Effect.Ring.Commit
import TcpLayer.Effect.Seq.Max64
import TcpLayer.Effect.Icmp.IcmpErrorWithQuote
import TcpLayer.Effect.Conn.InvalidAckPaced
import TcpLayer.Effect.User.SendPastLimit
import TcpLayer.Effect.Icmp.Reading
import TcpLayer.Effect.Ring.Clear
import TcpLayer.Effect.Ring.Room
import TcpLayer.Effect.Assemble.RunsClear
import TcpLayer.Effect.Arrive.SampleKarn
import TcpLayer.Effect.User.SendRefusal
import TcpLayer.Effect.Tcp.SendOfWith
import TcpLayer.Effect.User.SendWrittenUrgent
import TcpLayer.Effect.Output.SentKarn
import TcpLayer.Effect.Seq.Sub0
import TcpLayer.Lemmas.Data.Ring.UpTo
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Effect.Output.RetransmitTimeout
import TcpLayer.Effect.Arrive.ReturnsToListen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Tier1.OfferWakeActiveIff
import TcpProtoSpec.Endpoint
import TcpLayer.Effect.Conn.Constants
import TcpLayer.Effect.Conn.ClearLimitedTransmit
import TcpLayer.Effect.Conn.SetHopLimit
import TcpLayer.Effect.Conn.SetTos
import TcpLayer.Effect.Seq.Constants
import RfcAcceptance
import TcpLayer.Effect.Tcp.TakeGeneral
import TcpLayer.Acceptance.SliceFixtures
import TcpLayer.Effect.Conn.SynTimestampOffer
import TcpSegmentCheck
import LayerTcpAcceptance.Segments
import LayerTcpAcceptance.Congestion

/-! # Examples: the Tier-1 gaps and several listeners

The examples of the checks in `LayerTcpAcceptanceTier1`: the Tier-1 RFC
gaps, several passive OPENs on one port, SYN cookies and challenge ACKs. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp TcpSegmentCheck

namespace TcpLayerAcceptance

/-! ## Tier-1 RFC gaps 1–6 (`TcpLayerTier1`) -/


def r1r2AbortRetrans : conn.RetransLimits where
  r2_syn_ms := 180000#u64
  una_since := 0#u64
  retry_since := 0#u64
  probe_since := 0#u64
  probe_at := seq.FAR
  retransmissions := 3#u8
  first_handoff := .None
  r1_advised := false
  probe_seen := false
  negative_advice_owed := false


def r1r2AbortRow : conn.Conn (Slice U8) (Slice assemble.Run) :=
  { row with
    incarnation :=
      { row.incarnation with
        state := .Established,
        send := { row.incarnation.send with una := 4294967297#u64, window := 1000#u64 },
        retrans := r1r2AbortRetrans },
    settings := { row.settings with r2_ms := 5000#u64 } }


theorem sat_add_u8_eq (a b r : U8) (h : min 255 (a.val + b.val) = r.val) :
    core.num.U8.saturating_add a b = r :=
  UScalar.eq_of_val_eq (by rw [core.num.U8.saturating_add_val_eq]; simpa [UScalar.max, U8.max, U8.numBits, UScalarTy.numBits] using h)


theorem retransmit_timeout_abort_wit :
    ∃ c', output.Conn.retransmit_timeout asRef asMut asRefRuns asMutRuns r1r2AbortRow 6000#u64 = ok c' := by
  have hcl : conn.Conn.clear_limited_transmit asRef asMut asRefRuns asMutRuns r1r2AbortRow =
      ok r1r2AbortRow := by
    (rewrite [conn.Conn.clear_limited_transmit_eq]; rewrite [conn.COLD_LIMITED_eq])
    simp [r1r2AbortRow, row, lift]
  have hsince : TcpLayerRetransmitTimeout.since r1r2AbortRow = 0#u64 := by
    unfold TcpLayerRetransmitTimeout.since
    split <;> rfl
  have elapsed : seq.sub0 6000#u64 (TcpLayerRetransmitTimeout.since r1r2AbortRow) = ok 6000#u64 := by
    rw [hsince, TcpEffect.sub0_eq, sat_sub_u64_eq 6000#u64 0#u64 6000#u64 (by decide)]
  have r2 : TcpLayerRetransmitTimeout.r2Due r1r2AbortRow 6000#u64 = true := by
    unfold TcpLayerRetransmitTimeout.r2Due TcpLayerRetransmitTimeout.counted
      TcpLayerRetransmitTimeout.r2Limit TcpLayerRetransmitTimeout.probeAnswered
      TcpLayerRetransmitTimeout.zeroWindow
    rw [hsince]
    simp only [r1r2AbortRow, r1r2AbortRetrans, row,
      show (4294967297#u64 = 4294967296#u64) = False from by decide,
      show (1000#u64 = 0#u64) = False from by decide,
      decide_false, decide_true, not_false_eq_true, Bool.false_and, Bool.and_false, Bool.false_eq_true,
      Bool.and_true, ↓reduceIte]
    rw [sat_add_u8_eq 3#u8 1#u8 4#u8 (by decide), seq.FAR_eq, conn.R1_RETRANSMISSIONS_eq]
    decide
  have closeRun := TcpEffect.close_row_eq asRef asMut asRefRuns asMutRuns
    (TcpLayerRetransmitTimeout.aborted (TcpLayerRetransmitTimeout.advised r1r2AbortRow)
      { r1r2AbortRow.send_buffer with start := 0#usize, len := 0#usize }
      { r1r2AbortRow.early with len := 0#usize, dropped := 0#u64 }
      { r1r2AbortRow.sacked with len := 0#usize, dropped := 0#u64 })
  exact ⟨_, (TcpLayerRetransmitTimeout.retransmit_timeout_effect asRef asMut asRefRuns asMutRuns
    r1r2AbortRow 6000#u64 _).mpr (.close hcl elapsed r2
      (TcpLayerReturnsToListen.returns_to_listen_eq asRef asMut asRefRuns asMutRuns _) rfl
      (TcpEffect.ring_clear_eq _ _ _)
      (TcpEffect.runs_clear_eq _ _ _) (TcpEffect.runs_clear_eq _ _ _) closeRun)⟩


def karnRow : conn.Conn (Slice U8) (Slice assemble.Run) :=
  { row with
    incarnation :=
      { row.incarnation with
        agreed := { row.incarnation.agreed with stamps := .Off },
        karn := { seq := 10#u64, sent_at := 100#u64, active := false } },
    now := 50#u64 }


theorem sent_karn_wit :
    output.Conn.sent_karn asRef asMut asRefRuns asMutRuns karnRow 0#u64 10#u64 10#u64 50#u64 = ok karnRow := by
  rw [TcpEffect.sent_karn_retransmit_eq asRef asMut asRefRuns asMutRuns karnRow 0#u64 10#u64 10#u64 50#u64
    (by decide)]
  simp [karnRow]


theorem sample_karn_wit :
    arrive.Conn.sample_karn asRef asMut asRefRuns asMutRuns karnRow = ok (congestion.NO_RTT, karnRow) := by
  have early := TcpEffect.SampleKarnRun.early (iR := asRef) (iM := asMut) (eR := asRefRuns) (eM := asMutRuns)
    (x := karnRow) (show (50#u64 : U64) < 100#u64 from by decide)
  have kept : TcpEffect.unkarned karnRow = karnRow := rfl
  rw [kept] at early
  exact (TcpEffect.sample_karn_effect asRef asMut asRefRuns asMutRuns karnRow karnRow _).mpr early


/-- The example rows do not run HyStart++ (ssthresh is not the largest window). -/
theorem karnRow_rounded (ack : U64) (pass : Bool) : TcpEffect.rounded karnRow ack pass = karnRow := by
  have off : TcpEffect.Congestion.hyStartOn karnRow.incarnation.congestion = false := by decide
  unfold TcpEffect.rounded
  cases pass
  · rfl
  · simp only [↓reduceIte]
    rw [TcpEffect.Congestion.hyRound_of_off _ _ _ off]


theorem sample_from_ack_wit :
    arrive.Conn.sample_from_ack asRef asMut asRefRuns asMutRuns karnRow none 5#u64 = ok karnRow := by
  obtain ⟨i, first, -⟩ := TcpLayerAcceptable.ok_of_spec
    (UScalar.add_spec (x := karnRow.incarnation.send.iss) (y := 1#u64) (by simp [karnRow, row]; scalar_tac))
  have run := TcpEffect.SampleFromAckRun.untimed (iR := asRef) (iM := asMut) (eR := asRefRuns) (eM := asMutRuns)
    (x := karnRow) (stamps := none) (ack := 5#u64) first (Or.inl rfl) rfl
  rw [karnRow_rounded] at run
  exact (TcpEffect.sample_from_ack_effect asRef asMut asRefRuns asMutRuns karnRow karnRow none 5#u64).mpr run


theorem set_hop_limit_zero_wit :
    conn.Conn.set_hop_limit asRef asMut asRefRuns asMutRuns row (some 0#u8) = ok (false, row) := by
  exact (conn.Conn.set_hop_limit_effect asRef asMut asRefRuns asMutRuns row (some 0#u8) false row).mpr .zero


theorem set_tos_row_wit :
    ∃ c', conn.Conn.set_tos asRef asMut asRefRuns asMutRuns row 0#u8 = ok c' := by
  rewrite [conn.Conn.set_tos_eq]
  simp only [lift, bind_ok]
  obtain ⟨m, hm⟩ := refresh_cold_mask_ok asRef asMut asRefRuns asMutRuns
    { row with settings := { row.settings with tos := 0#u8 &&& 252#u8 } }
  exact ⟨_, hm⟩


theorem send_of_with_wit (tos : U8) (hl : Option U8) :
    ∃ ip, send_of_with v4 20#usize tos hl = ok ip := by
  simp only [TcpEffect.send_of_with_eq, TcpEffect.addresses_of_eq, fictionet_interface_datagrams.length,
    fictionet_core.addresses.Address.v4]
  simp only [v4, lift, bind_ok]
  split <;> (simp only [bind_ok]; exact ⟨_, rfl⟩)


/-- `Conn::send_past_limit` on a row with an empty send queue and SND.UNA far below `LIMIT`: SEND is not
refused for the sequence ceiling. -/
theorem send_past_limit_small (c : conn.Conn (Slice U8) (Slice assemble.Run))
    (h0 : (Slice.len c.send_buffer.storage).val = 0)
    (hu : c.incarnation.send.una.val < 1099511627776) :
    user.Conn.send_past_limit asRef asMut asRefRuns asMutRuns c = ok false := by
  have hcap : ring.Ring.capacity asRef asMut c.send_buffer = ok (Slice.len c.send_buffer.storage) := by
    exact TcpEffect.capacity_eq (show asRef.as_ref c.send_buffer.storage = ok c.send_buffer.storage from rfl)
  rw [TcpEffect.send_past_limit_eq asRef asMut asRefRuns asMutRuns hcap]
  congr 1
  unfold TcpEffect.pastLimit
  apply decide_eq_false
  show ¬ (seq.LIMIT.val ≤ _)
  have hmax : UScalar.max .U64 = 18446744073709551615 := by
    rw [UScalar.max_def]; simp [UScalarTy.numBits]
  have hl : seq.LIMIT.val = 4611686018427387904 := seq.LIMIT_val
  have hcy : seq.CYCLE.val = 4294967296 := seq.CYCLE_val
  have h4 : (4#u64 : U64).val = 4 := rfl
  rw [core.num.U64.saturating_add_val_eq, core.num.U64.saturating_add_val_eq,
    core.num.U64.saturating_add_val_eq, TcpLayerArrive.cast_usize_u64, hmax, h4, h0]
  omega


theorem send_written_urgent_row_wit (rep : conn.Reports) (sc : conn.SendCold) :
    ∃ c_wr, user.Conn.send_written_urgent asRef asMut asRefRuns asMutRuns
      { row with reports := rep, incarnation := { row.incarnation with send_cold := sc } } 0#usize true =
      ok (.Ok (), c_wr) := by
  let c : conn.Conn (Slice U8) (Slice assemble.Run) :=
    { row with reports := rep, incarnation := { row.incarnation with send_cold := sc } }
  have hrefusal : user.Conn.send_refusal c = ok none := by
    simp [TcpEffect.send_refusal_eq, TcpEffect.sendRefusal, c, row]
  have hpast : user.Conn.send_past_limit asRef asMut asRefRuns asMutRuns c = ok false :=
    send_past_limit_small _ (by simp [c, row, sl]) (by simp [c, row])
  have hlen : ∀ h, Slice.len (sl ([] : List U8) h) = 0#usize := fun _ =>
    UScalar.eq_of_val_eq (by simp [sl])
  obtain ⟨s0, hs0, hs0v⟩ := TcpLayerAcceptable.ok_of_spec (UScalar.sub_spec (x := 0#usize) (y := 0#usize) (by decide))
  have hs0_0 : s0 = 0#usize := UScalar.eq_of_val_eq (by simpa using hs0v)
  obtain ⟨a0, ha0, ha0v⟩ := TcpLayerAcceptable.ok_of_spec (UScalar.add_spec (x := 0#usize) (y := 0#usize) (by scalar_tac))
  have ha0_0 : a0 = 0#usize := UScalar.eq_of_val_eq (by simpa using ha0v)
  have hroom : ring.Ring.room asRef asMut c.send_buffer = ok 0#usize := by
    rw [TcpEffect.room_query_eq]
    simp only [c, row]
    rw [show asRef.as_ref (sl ([] : List U8)) = ok (sl ([] : List U8)) from rfl, bind_ok]
    simp only [hlen, hs0, hs0_0]
  have hcommit : ring.Ring.commit asRef asMut c.send_buffer 0#usize =
      ok { c.send_buffer with len := 0#usize } := by
    rw [TcpEffect.commit_eq]
    simp only [c, row]
    rw [show asRef.as_ref (sl ([] : List U8)) = ok (sl ([] : List U8)) from rfl, bind_ok]
    simp only [hlen, hs0, hs0_0, ha0, ha0_0, bind_ok, TcpEffect.upTo, lt_irrefl, ↓reduceIte]
  have hmax : seq.max64 c.incarnation.send.una
      (core.num.U64.saturating_add c.incarnation.send.iss 1#u64) = ok 4294967297#u64 := by
    simp only [c, row]
    simp only [TcpEffect.max64_eq, TcpEffect.greater]
    rw [sat_add_u64_eq 4294967296#u64 1#u64 4294967297#u64 (by decide)]
    simp only [show (4294967296#u64 < 4294967297#u64) from by decide, ↓reduceIte]
  obtain ⟨m, hm⟩ := refresh_cold_mask_ok asRef asMut asRefRuns asMutRuns
    (TcpEffect.urgentRow c 0#usize 4294967297#u64 { c.send_buffer with len := 0#usize })
  exact ⟨_, (TcpEffect.send_written_urgent_effect asRef asMut asRefRuns asMutRuns c 0#usize true _).mpr
    (.takenUrgent hrefusal hpast hroom (by decide) hcommit hmax hm)⟩


theorem note_urgent_row_wit (rep : conn.Reports) :
    ∃ c_urg rem,
      seq.lift_seq 4294967296#u64 (core.num.U32.wrapping_add ackSegR.seq (UScalar.cast .U32 ackSegR.urgent)) =
        ok 4294967296#u64 ∧
      arrive.Conn.note_urgent asRef asMut asRefRuns asMutRuns { row with reports := rep } ackSegR 4294967296#u64 = ok c_urg ∧
      conn.Conn.urgent_remaining asRef asMut asRefRuns asMutRuns c_urg = ok rem := by
  have hup : seq.lift_seq 4294967296#u64
      (core.num.U32.wrapping_add ackSegR.seq (UScalar.cast .U32 ackSegR.urgent)) = ok 4294967296#u64 := by
    have hwa : core.num.U32.wrapping_add ackSegR.seq (UScalar.cast .U32 ackSegR.urgent) = 0#u32 := by
      apply UScalar.eq_of_val_eq; simp [ackSegR, core.num.U32.wrapping_add_val_eq]
    rw [hwa]
    obtain ⟨p, hp, hpv⟩ := TcpLayerAcceptable.ok_of_spec (TcpLayerAcceptable.lift_seq_spec 4294967296#u64 0#u32 (by decide))
    rw [hp]; exact congrArg ok (UScalar.eq_of_val_eq (by rw [hpv]; decide))
  have hnote : ∃ c_urg, arrive.Conn.note_urgent asRef asMut asRefRuns asMutRuns { row with reports := rep } ackSegR 4294967296#u64 = ok c_urg := by
    unfold arrive.Conn.note_urgent; simp only [TcpEffect.sub0_eq]
    simp only [row, ackSegR, lift, bind_ok]
    have h0 : (UScalar.cast UScalarTy.U64 (0#usize : Usize)) = 0#u64 := UScalar.eq_of_val_eq (by simp)
    have h1 : (UScalar.cast_fromBool UScalarTy.U64 false) = 0#u64 := UScalar.eq_of_val_eq (by simp)
    rw [h0, h1]
    obtain ⟨a0, ha0, ha0v⟩ := TcpLayerAcceptable.ok_of_spec (UScalar.add_spec (x := 0#u64) (y := 0#u64) (by scalar_tac))
    have ha0_0 : a0 = 0#u64 := UScalar.eq_of_val_eq (by simpa using ha0v)
    rw [ha0, ha0_0, bind_ok]
    rw [sat_sub_u64_eq 4294967297#u64 0#u64 4294967297#u64 (by decide)]
    have hup' : seq.lift_seq 4294967296#u64
        (core.num.U32.wrapping_add 0#u32 (UScalar.cast UScalarTy.U32 0#u16)) = ok 4294967296#u64 := hup
    rw [hup', bind_ok]
    simp only [show ¬ (4294967296#u64 > 4294967297#u64) from by decide, ↓reduceIte, bind_ok]
    exact ⟨_, rfl⟩
  obtain ⟨c_urg, hcu⟩ := hnote
  refine ⟨c_urg, core.num.U64.saturating_sub c_urg.incarnation.recv.urgent c_urg.incarnation.recv_cold.consumed, hup, hcu, ?_⟩
  exact TcpEffect.sub0_eq _ _


def softIcmpMsg : fictionet_interface_datagrams.IcmpMessage :=
  { kind := 3#u8, code := 0#u8, rest := Std.Array.repeat 4#usize 0#u8 }


def softIcmpErr : TcpProtoSpec.IcmpError Unit :=
  { quenchErr with type := 3 }


def icmpWindowRow : conn.Conn (Slice U8) (Slice assemble.Run) :=
  { row with
    incarnation :=
      { row.incarnation with
        send := { row.incarnation.send with una := 4294967296#u64, «max» := 4294967310#u64 } },
    settings := { row.settings with reports := .On } }


theorem soft_icmp_lift_wit :
    seq.lift_seq icmpWindowRow.incarnation.send.una 0#u32 = ok 4294967296#u64 := by
  obtain ⟨p, hp, hpv⟩ := TcpLayerAcceptable.ok_of_spec
    (TcpLayerAcceptable.lift_seq_spec icmpWindowRow.incarnation.send.una 0#u32 (by decide))
  rw [hp]; exact congrArg ok (UScalar.eq_of_val_eq (by rw [hpv]; decide))


theorem soft_icmp_reading : icmp.reading softIcmpMsg false = ok .Soft := by
  exact (TcpEffect.reading_effect softIcmpMsg false .Soft).mpr
    (.softV4 (notQuench := by decide)
      (notUnreachable := fun _ => ⟨by decide, by decide, by decide⟩))


theorem soft_icmp_error_wit :
    ∃ c', icmp.Conn.icmp_error_with_quote asRef asMut asRefRuns asMutRuns icmpWindowRow softIcmpMsg false 0#u32
      0#u16 0#u16 = ok (.Kept, c') := by
  exact ⟨_, (TcpEffect.icmp_error_with_quote_effect _ _ _ _ _ _ _ _ _ _ _).mpr
    (.ordinary soft_icmp_reading (Or.inr rfl) soft_icmp_lift_wit ⟨by decide, by decide⟩)⟩


/-! ## Several passive OPENs on one port -/


section SeveralListeners



/-- A row in LISTEN on port 80, any local address. -/
def listenRow80 : conn.Conn (Slice U8) (Slice assemble.Run) :=
  { row with
    incarnation :=
      { row.incarnation with
        state := .Listen,
        ends := { row.incarnation.ends with local_port := 80#u16 } } }


/-- A row in CLOSED, owing nothing. -/
def closedSliceRow : conn.Conn (Slice U8) (Slice assemble.Run) :=
  { row with incarnation := { row.incarnation with state := .Closed } }


/-- Two places of rows, each written back where it was read. -/
def pairRows : fictionet_core.layer.Rows
    (Option (conn.Conn (Slice U8) (Slice assemble.Run)) ×
      Option (conn.Conn (Slice U8) (Slice assemble.Run)))
    (conn.Conn (Slice U8) (Slice assemble.Run)) where
  count := fun _ => ok 2#usize
  row := fun t i => ok (if i.val = 0 then t.1 else if i.val = 1 then t.2 else none)
  row_mut := fun t i => ok (if i.val = 0 then (t.1, fun o => (o, t.2))
    else if i.val = 1 then (t.2, fun o => (t.1, o)) else (none, fun _ => t))


theorem pairRows_lawful : Machines.Storage.RowsLawful pairRows := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t i
    by_cases h0 : i.val = 0
    · exact ⟨t.1, fun o => (o, t.2), by simp [pairRows, h0], by simp [pairRows, h0]⟩
    · by_cases h1 : i.val = 1
      · exact ⟨t.2, fun o => (t.1, o), by simp [pairRows, h1], by simp [pairRows, h1]⟩
      · exact ⟨none, fun _ => t, by simp [pairRows, h0, h1], by simp [pairRows, h0, h1]⟩
  · intro t i x back h y
    refine ⟨rfl, fun j => ?_⟩
    simp only [pairRows] at h
    by_cases h0 : i.val = 0
    · simp only [h0, ↓reduceIte] at h
      obtain rfl := (Prod.mk.inj (TcpLayerScoreboard.ok_inj h)).2
      by_cases hj : j = i
      · subst hj; simp [pairRows, h0]
      · have hj0 : j.val ≠ 0 := fun e => hj (UScalar.eq_of_val_eq (by omega))
        simp [pairRows, hj, hj0]
    · by_cases h1 : i.val = 1
      · simp only [h1, ↓reduceIte] at h
        obtain rfl := (Prod.mk.inj (TcpLayerScoreboard.ok_inj h)).2
        by_cases hj : j = i
        · subst hj; simp [pairRows, h1]
        · have hj1 : j.val ≠ 1 := fun e => hj (UScalar.eq_of_val_eq (by omega))
          simp [pairRows, hj, hj1]
      · simp only [h0, h1, ↓reduceIte] at h
        cases (Prod.mk.inj (TcpLayerScoreboard.ok_inj h)).1
  · intro t n i hn hle
    simp only [pairRows, Result.ok.injEq] at hn
    subst hn
    have h0 : i.val ≠ 0 := by simp at hle; omega
    have h1 : i.val ≠ 1 := by simp at hle; omega
    simp [pairRows, h0, h1]
  · intro t i back h
    simp only [pairRows] at h
    by_cases h0 : i.val = 0
    · simp only [h0, ↓reduceIte] at h
      obtain ⟨e, rfl⟩ := Prod.mk.inj (TcpLayerScoreboard.ok_inj h)
      exact Prod.ext e.symm rfl
    · by_cases h1 : i.val = 1
      · simp only [h1, ↓reduceIte] at h
        obtain ⟨e, rfl⟩ := Prod.mk.inj (TcpLayerScoreboard.ok_inj h)
        exact Prod.ext rfl e.symm
      · simp only [h0, h1, ↓reduceIte] at h
        obtain ⟨-, rfl⟩ := Prod.mk.inj (TcpLayerScoreboard.ok_inj h)
        rfl


def pairMem : memory.Memory Unit (Slice U8) (Slice assemble.Run)
    (Option (conn.Conn (Slice U8) (Slice assemble.Run)) ×
      Option (conn.Conn (Slice U8) (Slice assemble.Run))) (Slice Owed) where
  coreconvertAsRefSelf_BufferSliceU8Inst := asRef
  coreconvertAsMutSelf_BufferSliceU8Inst := asMut
  coreconvertAsRefSelf_RunsSliceRunInst := asRefRuns
  coreconvertAsMutSelf_RunsSliceRunInst := asMutRuns
  fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst := pairRows
  fictionet_corelayerPlacesSelf_RowsConnInst.place := fun t _ x => ok (.Err x, t)
  fictionet_corelayerPlacesSelf_RowsConnInst.take := fun t _ => ok (none, t)
  coreconvertAsRefSelf_OwedSliceOwedInst := asRefOwed
  coreconvertAsMutSelf_OwedSliceOwedInst := asMutOwed


/-- A host with a CLOSED row at 0 and a row listening on port 80 at 1. -/
def pairHost : Tcp Unit (Slice U8) (Slice assemble.Run)
    (Option (conn.Conn (Slice U8) (Slice assemble.Run)) ×
      Option (conn.Conn (Slice U8) (Slice assemble.Run))) (Slice Owed) :=
  { testHost with rows := (some closedSliceRow, some listenRow80) }


theorem pair_reusable : Tcp.row_reusable pairMem pairHost 0#usize = ok true := by
  have notMax : (0#u64 : U64) ≠ core.num.U64.MAX := fun h => by
    have := congrArg UScalar.val h
    simp [core.num.U64.MAX, U64.rMax] at this
  simp [Tcp.row_reusable, pairMem, pairRows, pairHost, closedSliceRow, row, defReports, testHost,
    notMax, asRefOwed]


theorem pair_ring : ∀ places,
    pairMem.coreconvertAsRefSelf_OwedSliceOwedInst.as_ref pairHost.owed = ok places →
      pairHost.owed_start.val < places.length ∧ places.length ≤ Usize.max / 2 := by
  intro places hp
  simp only [pairMem, asRefOwed, pairHost, testHost, Result.ok.injEq] at hp
  subst hp
  exact ⟨by simp [pairHost, testHost, Slice.length], by simp [Slice.length]; scalar_tac⟩


/-- Two rows listening on port 80, any local address. -/
def twoListeners : Tcp Unit (Slice U8) (Slice assemble.Run)
    (Slice (Option (conn.Conn (Slice U8) (Slice assemble.Run)))) (Slice Owed) :=
  { testHost with rows := Slice.from [some listenRow80, some listenRow80] (by simp; scalar_tac) }


theorem twoListeners_count :
    testMem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count twoListeners.rows =
      ok 2#usize := by
  simp only [testMem, sliceRows, twoListeners, ok.injEq]
  apply UScalar.eq_of_val_eq
  simp


/-- A segment from 0.0.0.3 port 1 to 0.0.0.2 port 80. -/
def toPort80 : fictionet_proto_tcp.segment.Network := .V4 3#u32 2#u32


/-! ## SYN cookies (RFC 4987 §3.6) -/


-- The two listener rows of `twoListeners` again, for the cookie confirmation.

end SeveralListeners


def chalThrottledRow : conn.Conn (Slice U8) (Slice assemble.Run) :=
  { row with
    now := 500#u64,
    incarnation :=
      { row.incarnation with
        ack_owed := false,
        challenge := { window_ms := 100#u64, count := 100#u32 } },
    settings :=
      { row.settings with
        challenge_limit := 100#u32,
        challenge_interval_ms := 1000#u64 } }


def chalThrottledRowAfter : conn.Conn (Slice U8) (Slice assemble.Run) :=
  { chalThrottledRow with
    incarnation.recv_cold.invalid_ack_at := chalThrottledRow.now }


theorem owe_challenge_throttled_wit :
    conn.Conn.owe_challenge_ack asRef asMut asRefRuns asMutRuns chalThrottledRow =
      ok chalThrottledRowAfter := by
  rw [TcpEffect.owe_challenge_ack_eq]
  congr 1
  have hp : TcpEffect.invalidAckWithinPace chalThrottledRow = false := by
    unfold TcpEffect.invalidAckWithinPace
    simp [chalThrottledRow, row, defRecvCold, seq.FAR_val]
  have hr : TcpEffect.challengeWindowRolls chalThrottledRow = false := by
    unfold TcpEffect.challengeWindowRolls
    simp [chalThrottledRow]
  unfold TcpEffect.oweChallengeAckRow
  rw [hp]
  simp only [Bool.false_eq_true, ↓reduceIte]
  unfold TcpEffect.challengeEffWindow TcpEffect.challengeEffCountU32
  rw [hr]
  simp [chalThrottledRow, chalThrottledRowAfter]


/-- A TIME-WAIT row that may hand its port to a new connection: no ACK owed
or timed, nothing buffered, RCV.NXT at sequence number 1. -/
def twDonor : conn.Conn (Slice U8) (Slice assemble.Run) :=
  { rowT with owes := false, incarnation.ack_owed := false, incarnation.timers.ack := seq.FAR }


/-- A bare SYN for the donor's port, sequence number 1000: beyond RCV.NXT - 1,
so new under RFC 6191 with no timestamps. -/
def freshSynR : arrive.Seg := { ackSegR with seq := 1000#u32, flags := 2#u8 }


/-- The donor hands its port off to the fresh SYN (the selected listener
offers no timestamps). -/
theorem tw_donor_hands_off :
    arrive.Conn.may_hand_off_time_wait asRef asMut asRefRuns asMutRuns twDonor freshSynR false =
      ok true := by
  rw [TcpLayerTier1.may_hand_off_time_wait_rfc]
  simp [twDonor, rowT, rowA, freshSynR, ackSegR, noRuns, seq.LIMIT_eq, seq.FAR_eq]
  decide


/-! ### Reopen ISN guard and combined Gap 6 witness (`plan_row`) -/


theorem quarter_round_ok (s : Array U32 16#usize) (a b c d : Usize)
    (ha : a.val < 16) (hb : b.val < 16) (hc : c.val < 16) (hd : d.val < 16) :
    fictionet_core.entropy.quarter_round s a b c d ⦃ _ => True ⦄ := by
  unfold fictionet_core.entropy.quarter_round
  step*


theorem double_round_ok (s : Array U32 16#usize) :
    fictionet_core.entropy.double_round s ⦃ _ => True ⦄ := by
  unfold fictionet_core.entropy.double_round
  step with quarter_round_ok s 0#usize 4#usize 8#usize 12#usize (by decide) (by decide) (by decide) (by decide)
  step with quarter_round_ok s1 1#usize 5#usize 9#usize 13#usize (by decide) (by decide) (by decide) (by decide)
  step with quarter_round_ok s2 2#usize 6#usize 10#usize 14#usize (by decide) (by decide) (by decide) (by decide)
  step with quarter_round_ok s3 3#usize 7#usize 11#usize 15#usize (by decide) (by decide) (by decide) (by decide)
  step with quarter_round_ok s4 0#usize 5#usize 10#usize 15#usize (by decide) (by decide) (by decide) (by decide)
  step with quarter_round_ok s5 1#usize 6#usize 11#usize 12#usize (by decide) (by decide) (by decide) (by decide)
  step with quarter_round_ok s6 2#usize 7#usize 8#usize 13#usize (by decide) (by decide) (by decide) (by decide)
  exact quarter_round_ok s7 3#usize 4#usize 9#usize 14#usize (by decide) (by decide) (by decide) (by decide)


theorem chacha_loop0_ok (seed : Array U8 32#usize) :
    ∀ k (init : Array U32 16#usize) (i : Usize), 8 - i.val ≤ k →
      ∃ res, fictionet_core.entropy.ChaCha20.Insts.Fictionet_coreEntropyGenerator.block_loop0
        seed init i = ok res := by
  intro k
  induction k with
  | zero =>
    intro init i hk
    unfold fictionet_core.entropy.ChaCha20.Insts.Fictionet_coreEntropyGenerator.block_loop0
    rw [loop]
    unfold fictionet_core.entropy.ChaCha20.Insts.Fictionet_coreEntropyGenerator.block_loop0.body
    have hnot : ¬ (i < 8#usize) := by intro h; have : i.val < 8 := h; omega
    simp [hnot]
  | succ k ih =>
    intro init i hk
    unfold fictionet_core.entropy.ChaCha20.Insts.Fictionet_coreEntropyGenerator.block_loop0
    rw [loop]
    unfold fictionet_core.entropy.ChaCha20.Insts.Fictionet_coreEntropyGenerator.block_loop0.body
    by_cases hlt : i < 8#usize
    · have hlt_v : i.val < 8 := hlt
      have hbody : (do
          let «at» ← 4#usize * i
          let i1 ← Array.index_usize seed «at»
          let i2 ← lift (core.convert.num.FromU32U8.from i1)
          let i3 ← «at» + 1#usize
          let i4 ← Array.index_usize seed i3
          let i5 ← lift (core.convert.num.FromU32U8.from i4)
          let i6 ← i5 * 256#u32
          let i7 ← i2 + i6
          let i8 ← «at» + 2#usize
          let i9 ← Array.index_usize seed i8
          let i10 ← lift (core.convert.num.FromU32U8.from i9)
          let i11 ← i10 * 65536#u32
          let i12 ← i7 + i11
          let i13 ← «at» + 3#usize
          let i14 ← Array.index_usize seed i13
          let i15 ← lift (core.convert.num.FromU32U8.from i14)
          let i16 ← i15 * 16777216#u32
          let i17 ← i12 + i16
          let i18 ← 4#usize + i
          let a ← Array.update init i18 i17
          let i19 ← i + 1#usize
          (ok (ControlFlow.cont (a, i19)) :
            Result (ControlFlow ((Array U32 16#usize) × Usize) (Array U32 16#usize))))
          ⦃ r => ∃ a' i', r = ControlFlow.cont (a', i') ∧ i'.val = i.val + 1 ⦄ := by
        have hf : ∀ x : U8, (core.convert.num.FromU32U8.from x).val = x.val :=
          core.convert.num.FromU32U8.from_val_eq
        simp only [lift, bind_ok]
        step as ⟨at0, hat0⟩
        step as ⟨i1, hi1⟩
        have h1b : (core.convert.num.FromU32U8.from i1).val < 256 := by rw [hf]; scalar_tac
        step as ⟨i3, hi3⟩
        step as ⟨i4, hi4⟩
        have h4b : (core.convert.num.FromU32U8.from i4).val < 256 := by rw [hf]; scalar_tac
        step as ⟨i6, hi6⟩
        step as ⟨i7, hi7⟩
        step as ⟨i8, hi8⟩
        step as ⟨i9, hi9⟩
        have h9b : (core.convert.num.FromU32U8.from i9).val < 256 := by rw [hf]; scalar_tac
        step as ⟨i11, hi11⟩
        step as ⟨i12, hi12⟩
        step as ⟨i13, hi13⟩
        step as ⟨i14, hi14⟩
        have h14b : (core.convert.num.FromU32U8.from i14).val < 256 := by rw [hf]; scalar_tac
        step as ⟨i16, hi16⟩
        step as ⟨i17, hi17⟩
        step as ⟨i18, hi18⟩
        step as ⟨a, ha⟩
        step as ⟨i19, hi19⟩
        exact ⟨a, i19, rfl, by omega⟩
      obtain ⟨r, hr, a', i', hr_eq, hi'⟩ := TcpLayerAcceptable.ok_of_spec hbody
      simp only [hlt, ↓reduceIte, hr, hr_eq, bind_ok]
      exact ih a' i' (by omega)
    · simp [hlt]


theorem chacha_loop1_ok :
    ∀ k (state : Array U32 16#usize) (round : I32), 0 ≤ round.val → (10 - round.val).toNat ≤ k →
      ∃ res, fictionet_core.entropy.ChaCha20.Insts.Fictionet_coreEntropyGenerator.block_loop1
        state round = ok res := by
  intro k
  induction k with
  | zero =>
    intro state round h0 hk
    unfold fictionet_core.entropy.ChaCha20.Insts.Fictionet_coreEntropyGenerator.block_loop1
    rw [loop]
    unfold fictionet_core.entropy.ChaCha20.Insts.Fictionet_coreEntropyGenerator.block_loop1.body
    have hnot : ¬ (round < 10#i32) := by intro h; have : round.val < 10 := h; omega
    simp [hnot]
  | succ k ih =>
    intro state round h0 hk
    unfold fictionet_core.entropy.ChaCha20.Insts.Fictionet_coreEntropyGenerator.block_loop1
    rw [loop]
    unfold fictionet_core.entropy.ChaCha20.Insts.Fictionet_coreEntropyGenerator.block_loop1.body
    by_cases hlt : round < 10#i32
    · have hlt_v : round.val < 10 := hlt
      obtain ⟨s1, hs1, -⟩ := TcpLayerAcceptable.ok_of_spec (double_round_ok state)
      obtain ⟨r1, hr1, hr1v⟩ := TcpLayerAcceptable.ok_of_spec
        (IScalar.add_spec (x := round) (y := 1#i32) (by scalar_tac) (by scalar_tac))
      have h1 : (1#i32 : I32).val = 1 := rfl
      simp only [hlt, ↓reduceIte, hs1, hr1, bind_ok]
      exact ih s1 r1 (by omega) (by omega)
    · simp [hlt]


theorem chacha_loop2_ok (init state : Array U32 16#usize) :
    ∀ k (out : Array U8 64#usize) (i : Usize), 16 - i.val ≤ k →
      ∃ res, fictionet_core.entropy.ChaCha20.Insts.Fictionet_coreEntropyGenerator.block_loop2
        init state out i = ok res := by
  intro k
  induction k with
  | zero =>
    intro out i hk
    unfold fictionet_core.entropy.ChaCha20.Insts.Fictionet_coreEntropyGenerator.block_loop2
    rw [loop]
    unfold fictionet_core.entropy.ChaCha20.Insts.Fictionet_coreEntropyGenerator.block_loop2.body
    have hnot : ¬ (i < 16#usize) := by intro h; have : i.val < 16 := h; omega
    simp [hnot]
  | succ k ih =>
    intro out i hk
    unfold fictionet_core.entropy.ChaCha20.Insts.Fictionet_coreEntropyGenerator.block_loop2
    rw [loop]
    unfold fictionet_core.entropy.ChaCha20.Insts.Fictionet_coreEntropyGenerator.block_loop2.body
    by_cases hlt : i < 16#usize
    · have hlt_v : i.val < 16 := hlt
      have hbody : (do
          let i1 ← Array.index_usize state i
          let i2 ← Array.index_usize init i
          let word ← lift (core.num.U32.wrapping_add i1 i2)
          let «at» ← 4#usize * i
          let i3 ← lift (UScalar.cast .U8 word)
          let out1 ← Array.update out «at» i3
          let i4 ← word >>> 8#i32
          let i5 ← «at» + 1#usize
          let i6 ← lift (UScalar.cast .U8 i4)
          let out2 ← Array.update out1 i5 i6
          let i7 ← word >>> 16#i32
          let i8 ← «at» + 2#usize
          let i9 ← lift (UScalar.cast .U8 i7)
          let out3 ← Array.update out2 i8 i9
          let i10 ← word >>> 24#i32
          let i11 ← «at» + 3#usize
          let i12 ← lift (UScalar.cast .U8 i10)
          let a ← Array.update out3 i11 i12
          let i13 ← i + 1#usize
          (ok (ControlFlow.cont (a, i13)) :
            Result (ControlFlow ((Array U8 64#usize) × Usize) (Array U8 64#usize))))
          ⦃ r => ∃ a' i', r = ControlFlow.cont (a', i') ∧ i'.val = i.val + 1 ⦄ := by
        step*
      obtain ⟨r, hr, a', i', hr_eq, hi'⟩ := TcpLayerAcceptable.ok_of_spec hbody
      simp only [hlt, ↓reduceIte, hr, hr_eq, bind_ok]
      exact ih a' i' (by omega)
    · simp [hlt]


theorem chacha_block_ok (seed : Array U8 32#usize) (counter : U64) :
    ∃ b, fictionet_core.entropy.ChaCha20.Insts.Fictionet_coreEntropyGenerator.block () seed counter = ok b := by
  unfold fictionet_core.entropy.ChaCha20.Insts.Fictionet_coreEntropyGenerator.block
  dsimp only
  obtain ⟨init1, h0, -⟩ := TcpLayerAcceptable.ok_of_spec
    (Array.update_spec (Array.repeat 16#usize 0#u32) 0#usize 1634760805#u32 (by simp))
  obtain ⟨init2, h1, -⟩ := TcpLayerAcceptable.ok_of_spec
    (Array.update_spec init1 1#usize 857760878#u32 (by simp))
  obtain ⟨init3, h2, -⟩ := TcpLayerAcceptable.ok_of_spec
    (Array.update_spec init2 2#usize 2036477234#u32 (by simp))
  obtain ⟨a, h3, -⟩ := TcpLayerAcceptable.ok_of_spec
    (Array.update_spec init3 3#usize 1797285236#u32 (by simp))
  rw [h0, bind_ok, h1, bind_ok, h2, bind_ok, h3, bind_ok]
  obtain ⟨init4, h4⟩ := chacha_loop0_ok seed 8 a 0#usize (by decide)
  rw [h4, bind_ok]
  simp only [lift, bind_ok]
  obtain ⟨init5, h5, -⟩ := TcpLayerAcceptable.ok_of_spec
    (Array.update_spec init4 12#usize (UScalar.cast .U32 counter) (by simp))
  obtain ⟨i1, hi1, -⟩ := TcpLayerAcceptable.ok_of_spec
    (UScalar.ShiftRight_IScalar_spec counter 32#i32 (by decide) (by decide))
  obtain ⟨init6, h6, -⟩ := TcpLayerAcceptable.ok_of_spec
    (Array.update_spec init5 13#usize (UScalar.cast .U32 i1) (by simp))
  rw [h5, bind_ok, hi1, bind_ok, h6, bind_ok]
  obtain ⟨st, hst⟩ := chacha_loop1_ok 10 init6 0#i32 (by decide) (by decide)
  rw [hst, bind_ok]
  exact chacha_loop2_ok init6 st 16 (Array.repeat 64#usize 0#u8) 0#usize (by decide)


theorem put_address_v4_ok (out : Array U8 40#usize) (pos : Usize) (a : Array U8 4#usize)
    (hpos : pos.val + 5 ≤ 40) :
    ∃ pos' out', fictionet_core.endpoints.put_address out pos (.V4 a) = ok (pos', out') ∧
      pos'.val = pos.val + 5 := by
  have hloop : ∀ k (o : Array U8 40#usize) (i : Usize), 4 - i.val ≤ k →
      ∃ o', fictionet_core.endpoints.put_address_loop0 o pos a i = ok o' := by
    intro k
    induction k with
    | zero =>
      intro o i hk
      unfold fictionet_core.endpoints.put_address_loop0
      rw [loop]
      unfold fictionet_core.endpoints.put_address_loop0.body
      have hnot : ¬ (i < 4#usize) := by intro h; have : i.val < 4 := h; omega
      simp [hnot]
    | succ k ih =>
      intro o i hk
      unfold fictionet_core.endpoints.put_address_loop0
      rw [loop]
      unfold fictionet_core.endpoints.put_address_loop0.body
      by_cases hlt : i < 4#usize
      · have hlt_v : i.val < 4 := hlt
        have hb : (do
            let i1 ← Array.index_usize a i
            let i2 ← pos + 1#usize
            let i3 ← i2 + i
            let a1 ← Array.update o i3 i1
            let i4 ← i + 1#usize
            (ok (ControlFlow.cont (a1, i4)) :
              Result (ControlFlow ((Array U8 40#usize) × Usize) (Array U8 40#usize))))
            ⦃ r => ∃ o' i', r = ControlFlow.cont (o', i') ∧ i'.val = i.val + 1 ⦄ := by
          step*
        obtain ⟨r, hr, o', i', hr_eq, hi'⟩ := TcpLayerAcceptable.ok_of_spec hb
        simp only [hlt, ↓reduceIte, hr, hr_eq, bind_ok]
        exact ih o' i' (by omega)
      · simp [hlt]
  unfold fictionet_core.endpoints.put_address
  dsimp only
  obtain ⟨a1, ha1, -⟩ := TcpLayerAcceptable.ok_of_spec
    (Array.update_spec out pos 4#u8 (by simp; omega))
  obtain ⟨o1, ho1⟩ := hloop 4 a1 0#usize (by decide)
  obtain ⟨p1, hp1, hp1v⟩ := TcpLayerAcceptable.ok_of_spec
    (UScalar.add_spec (x := pos) (y := 5#usize) (by scalar_tac))
  rw [ha1, bind_ok, ho1, bind_ok, hp1, bind_ok]
  exact ⟨p1, o1, rfl, by simpa using hp1v⟩


theorem put_port_ok (out : Array U8 40#usize) (pos : Usize) (port : U16)
    (hpos : pos.val + 2 ≤ 40) :
    ∃ pos' out', fictionet_core.endpoints.put_port out pos port = ok (pos', out') ∧
      pos'.val = pos.val + 2 := by
  unfold fictionet_core.endpoints.put_port
  have hb : (do
      let i ← lift (UScalar.cast .U8 port)
      let out1 ← Array.update out pos i
      let i1 ← port >>> 8#i32
      let i2 ← pos + 1#usize
      let i3 ← lift (UScalar.cast .U8 i1)
      let out2 ← Array.update out1 i2 i3
      let i4 ← pos + 2#usize
      ok (i4, out2)) ⦃ r => r.1.val = pos.val + 2 ⦄ := by
    step*
  obtain ⟨⟨p1, out2⟩, hr, hp1⟩ := TcpLayerAcceptable.ok_of_spec hb
  exact ⟨p1, out2, hr, hp1⟩


theorem prf_v4_ok (key : Array U8 32#usize) (msg : Slice U8) (hlen : msg.length = 14) :
    ∃ a, fictionet_core.endpoints.prf
      fictionet_core.entropy.ChaCha20.Insts.Fictionet_coreEntropyGenerator () key msg = ok a := by
  have hl0 : ∀ k (pad : Array U8 48#usize) (o : Usize), 8 - o.val ≤ k →
      ∃ p', fictionet_core.endpoints.prf_loop0 14#usize pad o = ok p' := by
    intro k; induction k with
    | zero =>
      intro pad o hk
      unfold fictionet_core.endpoints.prf_loop0; rw [loop]
      unfold fictionet_core.endpoints.prf_loop0.body
      have hnot : ¬ (o < 8#usize) := by intro h; have : o.val < 8 := h; omega
      simp [hnot]
    | succ k ih =>
      intro pad o hk
      unfold fictionet_core.endpoints.prf_loop0; rw [loop]
      unfold fictionet_core.endpoints.prf_loop0.body
      by_cases hlt : o < 8#usize
      · have hlt_v : o.val < 8 := hlt
        have hb : (do
            let i ← lift (UScalar.cast .U64 14#usize)
            let i1 ← 8#usize * o
            let i2 ← i >>> i1
            let i3 ← lift (UScalar.cast .U8 i2)
            let a ← Array.update pad o i3
            let octet1 ← o + 1#usize
            (ok (ControlFlow.cont (a, octet1)) :
              Result (ControlFlow ((Array U8 48#usize) × Usize) (Array U8 48#usize))))
            ⦃ r => ∃ p' o', r = ControlFlow.cont (p', o') ∧ o'.val = o.val + 1 ⦄ := by
          step*
        obtain ⟨r, hr, p', o', hr_eq, ho'⟩ := TcpLayerAcceptable.ok_of_spec hb
        simp only [hlt, ↓reduceIte, hr, hr_eq, bind_ok]
        exact ih p' o' (by omega)
      · simp [hlt]
  have hl1 : ∀ k (pad : Array U8 48#usize) (pos : Usize), 14 - pos.val ≤ k →
      ∃ p', fictionet_core.endpoints.prf_loop1 msg 14#usize pad pos = ok p' := by
    intro k; induction k with
    | zero =>
      intro pad pos hk
      unfold fictionet_core.endpoints.prf_loop1; rw [loop]
      unfold fictionet_core.endpoints.prf_loop1.body
      have hnot : ¬ (pos < 14#usize) := by intro h; have : pos.val < 14 := h; omega
      simp [hnot]
    | succ k ih =>
      intro pad pos hk
      unfold fictionet_core.endpoints.prf_loop1; rw [loop]
      unfold fictionet_core.endpoints.prf_loop1.body
      by_cases hlt : pos < 14#usize
      · have hlt_v : pos.val < 14 := hlt
        have hb : (do
            let i ← Slice.index_usize msg pos
            let i1 ← 8#usize + pos
            let a ← Array.update pad i1 i
            let at1 ← pos + 1#usize
            (ok (ControlFlow.cont (a, at1)) :
              Result (ControlFlow ((Array U8 48#usize) × Usize) (Array U8 48#usize))))
            ⦃ r => ∃ p' pos', r = ControlFlow.cont (p', pos') ∧ pos'.val = pos.val + 1 ⦄ := by
          step*
        obtain ⟨r, hr, p', pos', hr_eq, hpos'⟩ := TcpLayerAcceptable.ok_of_spec hb
        simp only [hlt, ↓reduceIte, hr, hr_eq, bind_ok]
        exact ih p' pos' (by omega)
      · simp [hlt]
  have hl20 : ∀ (pad : Array U8 48#usize) (done1 : Usize), done1.val < 3 →
      ∀ k (word : U64) (shift : Usize), 8 - shift.val ≤ k →
        ∃ w', fictionet_core.endpoints.prf_loop2_loop0 pad done1 word shift = ok w' := by
    intro pad done1 hdone k; induction k with
    | zero =>
      intro word shift hk
      unfold fictionet_core.endpoints.prf_loop2_loop0; rw [loop]
      unfold fictionet_core.endpoints.prf_loop2_loop0.body
      have hnot : ¬ (shift < 8#usize) := by intro h; have : shift.val < 8 := h; omega
      simp [hnot]
    | succ k ih =>
      intro word shift hk
      unfold fictionet_core.endpoints.prf_loop2_loop0; rw [loop]
      unfold fictionet_core.endpoints.prf_loop2_loop0.body
      by_cases hlt : shift < 8#usize
      · have hlt_v : shift.val < 8 := hlt
        have hb : (do
            let i ← 8#usize * done1
            let i1 ← i + shift
            let i2 ← Array.index_usize pad i1
            let i3 ← lift (core.convert.num.FromU64U8.from i2)
            let i4 ← 8#usize * shift
            let i5 ← i3 <<< i4
            let word1 ← lift (word ||| i5)
            let shift1 ← shift + 1#usize
            (ok (ControlFlow.cont (word1, shift1)) :
              Result (ControlFlow (U64 × Usize) U64)))
            ⦃ r => ∃ w' s', r = ControlFlow.cont (w', s') ∧ s'.val = shift.val + 1 ⦄ := by
          simp only [lift, bind_ok]
          step*
        obtain ⟨r, hr, w', s', hr_eq, hs'⟩ := TcpLayerAcceptable.ok_of_spec hb
        simp only [hlt, ↓reduceIte, hr, hr_eq, bind_ok]
        exact ih w' s' (by omega)
      · simp [hlt]
  have hl21 : ∀ (blk : Array U8 64#usize) k (st : Array U8 32#usize) (c : Usize), 32 - c.val ≤ k →
      ∃ st', fictionet_core.endpoints.prf_loop2_loop1 st blk c = ok st' := by
    intro blk k; induction k with
    | zero =>
      intro st c hk
      unfold fictionet_core.endpoints.prf_loop2_loop1; rw [loop]
      unfold fictionet_core.endpoints.prf_loop2_loop1.body
      have hnot : ¬ (c < 32#usize) := by intro h; have : c.val < 32 := h; omega
      simp [hnot]
    | succ k ih =>
      intro st c hk
      unfold fictionet_core.endpoints.prf_loop2_loop1; rw [loop]
      unfold fictionet_core.endpoints.prf_loop2_loop1.body
      by_cases hlt : c < 32#usize
      · have hlt_v : c.val < 32 := hlt
        have hb : (do
            let i ← Array.index_usize blk c
            let a ← Array.update st c i
            let copied1 ← c + 1#usize
            (ok (ControlFlow.cont (a, copied1)) :
              Result (ControlFlow ((Array U8 32#usize) × Usize) (Array U8 32#usize))))
            ⦃ r => ∃ s' c', r = ControlFlow.cont (s', c') ∧ c'.val = c.val + 1 ⦄ := by
          step*
        obtain ⟨r, hr, s', c', hr_eq, hc'⟩ := TcpLayerAcceptable.ok_of_spec hb
        simp only [hlt, ↓reduceIte, hr, hr_eq, bind_ok]
        exact ih s' c' (by omega)
      · simp [hlt]
  have hl2 : ∀ (pad : Array U8 48#usize) k (st : Array U8 32#usize) (d : Usize), 3 - d.val ≤ k →
      ∃ st', fictionet_core.endpoints.prf_loop2
        fictionet_core.entropy.ChaCha20.Insts.Fictionet_coreEntropyGenerator () pad 3#usize st d = ok st' := by
    intro pad k; induction k with
    | zero =>
      intro st d hk
      unfold fictionet_core.endpoints.prf_loop2; rw [loop]
      unfold fictionet_core.endpoints.prf_loop2.body
      have hnot : ¬ (d < 3#usize) := by intro h; have : d.val < 3 := h; omega
      simp [hnot]
    | succ k ih =>
      intro st d hk
      unfold fictionet_core.endpoints.prf_loop2; rw [loop]
      unfold fictionet_core.endpoints.prf_loop2.body
      by_cases hlt : d < 3#usize
      · have hlt_v : d.val < 3 := hlt
        obtain ⟨w, hw⟩ := hl20 pad d hlt_v 8 0#u64 0#usize (by decide)
        obtain ⟨blk, hblk⟩ := chacha_block_ok st w
        obtain ⟨st1, hst1⟩ := hl21 blk 32 st 0#usize (by decide)
        obtain ⟨d2, hd2, hd2v⟩ := TcpLayerAcceptable.ok_of_spec
          (UScalar.add_spec (x := d) (y := 1#usize) (by scalar_tac))
        have h1 : (1#usize : Usize).val = 1 := rfl
        simp only [hlt, ↓reduceIte, hw, bind_ok]
        rw [show fictionet_core.entropy.ChaCha20.Insts.Fictionet_coreEntropyGenerator.block () st w = ok blk from hblk,
          bind_ok, hst1, bind_ok, hd2, bind_ok]
        simp only [bind_ok]
        exact ih st1 d2 (by omega)
      · simp [hlt]
  unfold fictionet_core.endpoints.prf fictionet_core.endpoints.PRF_MESSAGE
  have hsl : Slice.len msg = 14#usize := UScalar.eq_of_val_eq (by simpa using hlen)
  rw [hsl]
  simp only [show (14#usize < 40#usize) from by decide, ↓reduceIte, bind_ok]
  obtain ⟨p1, hp1⟩ := hl0 8 (Array.repeat 48#usize 0#u8) 0#usize (by decide)
  rw [hp1, bind_ok]
  obtain ⟨p2, hp2⟩ := hl1 14 p1 0#usize (by decide)
  rw [hp2, bind_ok]
  obtain ⟨i1, hi1, hi1v⟩ := TcpLayerAcceptable.ok_of_spec
    (UScalar.add_spec (x := 8#usize) (y := 14#usize) (by scalar_tac))
  have hi1_22 : i1 = 22#usize := UScalar.eq_of_val_eq (by simpa using hi1v)
  rw [hi1, hi1_22, bind_ok]
  obtain ⟨w, hw, hwv⟩ := TcpLayerAcceptable.ok_of_spec
    (UScalar.div_ceil.spec 22#usize 8#usize (by decide))
  have hw_3 : w = 3#usize := UScalar.eq_of_val_eq (by rw [hwv]; decide)
  rw [show core.num.Usize.div_ceil 22#usize 8#usize = ok 3#usize by rw [core.num.Usize.div_ceil, hw, hw_3],
    bind_ok]
  exact hl2 p2 3 key 0#usize (by decide)


end TcpLayerAcceptance
