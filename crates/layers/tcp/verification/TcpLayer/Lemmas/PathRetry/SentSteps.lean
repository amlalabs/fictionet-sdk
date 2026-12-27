import TcpLayer.Lemmas.PathRetry.Record
import TcpLayer.Lemmas.PathRetry.Resent
import TcpLayer.Lemmas.PathRetry.RecordFin
import TcpLayer.Lemmas.Flight.SentTrace
import TcpLayer.Lemmas.Flight.Groups
import TcpLayer.Lemmas.Flight.Repair
import TcpLayer.Lemmas.Flight.Retransmit
import TcpLayer.Effect.Seq.Min64
import TcpLayer.Effect.Flight.Record
import TcpLayer.Effect.Flight.SmallestMss

/-! # The three table writes of a sent segment, one at a time

`Conn::sent` writes the flight table in three stages (`SentFlightTrace`):
the repair or resend of data below SND.MAX, the FIN packet, and the record
of data at or past SND.MAX. For each stage this file gives what the path
retry reads: `SentKeeps`, the origin of every group
(`PacketReplacementOrigin`), the pending mark and the table's
well-formedness. `TcpLayer.Lemmas.PathRetry.SentTable` joins them. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpEffect TcpLayerTopInv
open TcpLayerFlight (FlightRecordPost PacketReplacementOrigin SentFinWrite)

set_option autoImplicit false

namespace TcpLayerPathRetry

variable {B E : Type}
  {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

/-- A selectable position lies below the table's bound. -/
theorem Selectable.below {law : PoolProofs.Lawful eR eM} {stored : flight.Flight E}
    {iss una maxBound textBound mss pos : Nat}
    (wf : FlightWf law stored iss una maxBound textBound)
    (selectable : Selectable law stored mss pos) : pos < maxBound := by
  obtain ⟨i, present, _, high, _⟩ := selectable
  obtain ⟨_, _, _, _, groupEnd, _⟩ := wf.groups_wf i present
  omega

/-- A table left as it was, over a range that holds no selectable position. -/
theorem SentKeeps.unwritten {law : PoolProofs.Lawful eR eM} {stored : flight.Flight E}
    {una mss lo hi : Nat}
    (marked : stored.pending_packet_end ≠ 0#u64 → stored.retry_end ≠ 0#u64)
    (clear : ∀ pos, una ≤ pos → Selectable law stored mss pos → pos < lo ∨ hi ≤ pos) :
    SentKeeps law stored stored una mss lo hi :=
  ⟨fun pos low selectable => ⟨selectable, clear pos low selectable⟩, marked, id⟩

/-- Two table writes of one segment. `gap`: a position that was selectable
and lies in neither written range is outside the segment's data. -/
theorem SentKeeps.join {law : PoolProofs.Lawful eR eM} {before between after : flight.Flight E}
    {una mss s1 e1 s2 e2 start finish : Nat}
    (first : SentKeeps law before between una mss s1 e1)
    (second : SentKeeps law between after una mss s2 e2)
    (gap : ∀ pos, una ≤ pos → Selectable law before mss pos → (pos < s1 ∨ e1 ≤ pos) →
      (pos < s2 ∨ e2 ≤ pos) → (pos < start ∨ finish ≤ pos)) :
    SentKeeps law before after una mss start finish := by
  refine ⟨?_, second.marked, fun active => first.running (second.running active)⟩
  intro pos low selectable
  obtain ⟨midway, outsideSecond⟩ := second.selectable pos low selectable
  obtain ⟨earlier, outsideFirst⟩ := first.selectable pos low midway
  exact ⟨earlier, gap pos low earlier outsideFirst outsideSecond⟩

/-- The origin of the groups of a table left as it was, over a range that
holds no stored position. -/
theorem origin_unwritten {law : PoolProofs.Lawful eR eM} {stored : flight.Flight E} {lo hi : Nat}
    (clear : ∀ i pos, i < stored.len.val → (flightGroupAt law stored i).1 ≤ pos →
      pos < (flightGroupAt law stored i).2.1 → pos < lo ∨ hi ≤ pos) :
    PacketReplacementOrigin law stored stored lo hi := by
  intro i pos present
  dsimp only
  intro low high
  exact Or.inr ⟨clear i pos present low high, i, present, low, high, Nat.le_refl _⟩

/-- The origin of the groups after two table writes of one segment. -/
theorem origin_join {law : PoolProofs.Lawful eR eM} {before between after : flight.Flight E}
    {s1 e1 s2 e2 start finish : Nat}
    (first : PacketReplacementOrigin law before between s1 e1)
    (second : PacketReplacementOrigin law between after s2 e2)
    (inFirst : s1 < e1 → start ≤ s1 ∧ e1 ≤ finish)
    (inSecond : s2 < e2 → start ≤ s2 ∧ e2 ≤ finish)
    (gap : ∀ k pos, k < before.len.val → (flightGroupAt law before k).1 ≤ pos →
      pos < (flightGroupAt law before k).2.1 → (pos < s1 ∨ e1 ≤ pos) → (pos < s2 ∨ e2 ≤ pos) →
      (pos < start ∨ finish ≤ pos)) :
    PacketReplacementOrigin law before after start finish := by
  intro i pos present
  dsimp only
  intro low high
  rcases second i pos present low high with ⟨from2, to2, len2⟩ |
    ⟨out2, m, midPresent, midLow, midHigh, midLen⟩
  · have within := inSecond (by omega)
    exact Or.inl ⟨by omega, by omega, by omega⟩
  · rcases first m pos midPresent midLow midHigh with ⟨from1, to1, len1⟩ |
      ⟨out1, k, old, oldLow, oldHigh, oldLen⟩
    · have within := inFirst (by omega)
      exact Or.inl ⟨by omega, by omega, by omega⟩
    · exact Or.inr ⟨gap k pos old oldLow oldHigh out1 out2, k, old, oldLow, oldHigh,
        midLen.trans oldLen⟩

/-- The origin of the groups after a recorded packet `[start, finish)` at or
past every stored group. -/
theorem FlightRecordPost.packetOrigin {law : PoolProofs.Lawful eR eM}
    {before after : flight.Flight E} {start finish packetLen : Nat}
    (post : FlightRecordPost law before after start finish packetLen)
    (ends : ∀ k, k < before.len.val → (flightGroupAt law before k).2.1 ≤ start)
    (length : packetLen ≤ finish - start) :
    PacketReplacementOrigin law before after start finish := by
  intro i pos present
  dsimp only
  intro low high
  have origin := post.group_origin i present
  dsimp only at origin
  rcases origin with ⟨k, old, lo, sameEnd, sameLen⟩ |
    ⟨k, old, sameStart, priorEnd, groupEnd, sameLen, isLen⟩ | whole
  · have stop := ends k old
    exact Or.inr ⟨by omega, k, old, by omega, by omega, by omega⟩
  · by_cases earlier : pos < start
    · exact Or.inr ⟨Or.inl earlier, k, old, by omega, by omega, by omega⟩
    · exact Or.inl ⟨by omega, by omega, by omega⟩
  · rw [whole] at low high ⊢
    dsimp only at low high ⊢
    exact Or.inl ⟨low, high, length⟩

/-- **Stage 0.** The repair or resend of data below SND.MAX, over
`[plan.seq, min dataEnd SND.MAX)`. A repair is the planner's path retry
(`retryPlan`, from `plan_owed_origin`). -/
theorem sent_repair_table {law : PoolProofs.Lawful eR eM} {row : conn.Conn B E}
    {plan : output.Plan} {stored : flight.Flight E} {dataEnd : U64} {textBound : Nat}
    (wf : FlightWf law row.flight row.incarnation.send.iss.val row.incarnation.send.una.val
      row.incarnation.send.max.val textBound)
    (pending : PendingWf law row.flight row.incarnation.send.max.val)
    (marked : row.flight.pending_packet_end ≠ 0#u64 → row.flight.retry_end ≠ 0#u64)
    (maxInRange : row.incarnation.send.max.val < seq.LIMIT.val)
    (room : row.incarnation.send.max.val - row.incarnation.send.una.val ≤ 1073741826)
    (added : plan.seq + plan.text = ok dataEnd)
    (fits : plan.text.val ≤ row.incarnation.agreed.send_mss.val)
    (small : plan.text.val ≤ 65535)
    (dataBound : 0 < plan.text.val → dataEnd.val ≤ textBound)
    (textPastIss : 0 < plan.text.val → row.incarnation.send.iss.val < plan.seq.val)
    (retryPlan : sentRepairCond row plan = true →
      output.Conn.plan_path_retry bR bM eR eM row = ok (some plan))
    (run : SentRepairRun eR eM row plan stored) :
    SentKeeps law row.flight stored row.incarnation.send.una.val
        row.incarnation.agreed.send_mss.val plan.seq.val
        (min dataEnd.val row.incarnation.send.max.val) ∧
      PacketReplacementOrigin law row.flight stored plan.seq.val
        (min dataEnd.val row.incarnation.send.max.val) ∧
      PendingWf law stored row.incarnation.send.max.val ∧
      FlightWf law stored row.incarnation.send.iss.val row.incarnation.send.una.val
        row.incarnation.send.max.val textBound := by
  have dataValue : dataEnd.val = plan.seq.val + plan.text.val := Library.add_val added
  match run with
  | .skip (no_retx := skipped) .. =>
    have outside : ∀ pos, pos < row.incarnation.send.max.val →
        pos < plan.seq.val ∨ min dataEnd.val row.incarnation.send.max.val ≤ pos := by
      intro pos below
      by_cases earlier : plan.seq.val < row.incarnation.send.max.val
      · have empty : ¬ 0 < plan.text.val := fun text => skipped ⟨earlier, text⟩
        omega
      · omega
    refine ⟨.unwritten marked (fun pos _ selectable => outside pos (selectable.below wf)),
      origin_unwritten (fun i pos present _ high => outside pos ?_), pending, wf⟩
    obtain ⟨_, _, _, _, groupEnd, _⟩ := wf.groups_wf i present
    omega
  | .repaired (repEnd := repEnd) (cond := cond) (end_ok := endOk) (repaired_ok := repaired) .. =>
    have same : dataEnd = repEnd := Library.ok_inj (added.symm.trans endOk)
    subst same
    have chosen := retryPlan cond
    have positive : 0 < plan.text.val := by
      simp only [sentRepairCond, Bool.and_eq_true, decide_eq_true_eq] at cond
      exact cond.1.2
    obtain ⟨_, _, _, _, _, withinMax, _⟩ := TcpLayerFlight.plan_path_retry_some_pure chosen
    obtain ⟨i, present, active, _, _, groupStart, _, groupEnd, _, why⟩ :=
      TcpLayerFlight.plan_path_retry_witness wf maxInRange chosen positive
    have finishEq : min dataEnd.val row.incarnation.send.max.val = dataEnd.val := by omega
    rw [finishEq]
    obtain ⟨result, actual, resultWf, _, cutOf⟩ := TcpLayerFlight.flight_repaired_total wf maxInRange
      row.incarnation.send.una plan.seq dataEnd row.incarnation.agreed.send_mss
      (by omega) (by omega)
    have sameTable : stored = result := Library.ok_inj (repaired.symm.trans actual)
    subst sameTable
    have selected := TcpLayerFlight.plan_path_retry_data_in_packet wf maxInRange chosen positive
    rw [← dataValue] at selected
    have cut := cutOf selected (by omega)
    have running : row.flight.retry_end ≠ 0#u64 := by
      intro stopped
      rw [stopped] at active
      exact active rfl
    obtain ⟨keeps, pendingAfter⟩ := RepairedCut.sentKeeps (una := row.incarnation.send.una.val)
      (mss := row.incarnation.agreed.send_mss.val) cut wf pending (by omega) (by omega) running
      ⟨i, present, groupStart, by omega, by rw [dataValue]; exact why⟩
    exact ⟨keeps, cut.groups.packetOrigin, pendingAfter, resultWf⟩
  | .retransmitted (repEnd := repEnd) (retxEnd := retxEnd) (before_max := beforeMax)
      (has_text := hasText) (end_ok := endOk) (min_ok := minOk) (retrans_ok := resent) .. =>
    have same : dataEnd = repEnd := Library.ok_inj (added.symm.trans endOk)
    subst same
    have positive : 0 < plan.text.val := hasText
    have below : plan.seq.val < row.incarnation.send.max.val := beforeMax
    have lesser : lesser dataEnd row.incarnation.send.max = retxEnd :=
      Library.ok_inj ((min64_eq dataEnd row.incarnation.send.max).symm.trans minOk)
    have stop : retxEnd.val = min dataEnd.val row.incarnation.send.max.val := by
      rw [← lesser]
      exact lesser_val _ _
    rw [← stop]
    have bound := dataBound positive
    obtain ⟨result, actual, resultWf, cutOf⟩ := TcpLayerFlight.flight_retransmitted_total wf
      maxInRange plan.seq retxEnd row.incarnation.send.una (by omega) (by omega) (by omega)
      (by omega) (textPastIss positive)
    have sameTable : stored = result := Library.ok_inj (resent.symm.trans actual)
    subst sameTable
    have cut := cutOf (by omega)
    obtain ⟨keeps, pendingAfter⟩ := RetransmittedCut.sentKeeps
      (una := row.incarnation.send.una.val) (mss := row.incarnation.agreed.send_mss.val) cut
      pending (by omega) marked
    exact ⟨keeps, cut.groups.packetOrigin, pendingAfter, resultWf⟩

/-- **The FIN stage.** `at_` is any position: the stage writes no data. With
FIN, no FIN repair is pending afterwards, and the stored FIN length is the
packet's or the table has no storage. -/
theorem sent_fin_table {law : PoolProofs.Lawful eR eM} {stored finished : flight.Flight E}
    {plan : output.Plan} {header : Usize} {repairs : Bool}
    {una mss at_ iss sndUna maxBound textBound : Nat}
    (wf : FlightWf law stored iss sndUna maxBound textBound)
    (pending : PendingWf law stored maxBound)
    (marked : stored.pending_packet_end ≠ 0#u64 → stored.retry_end ≠ 0#u64)
    (write : SentFinWrite eR eM plan header repairs stored finished) :
    SentKeeps law stored finished una mss at_ at_ ∧
      PacketReplacementOrigin law stored finished at_ at_ ∧
      PendingWf law finished maxBound ∧
      FlightWf law finished iss sndUna maxBound textBound ∧
      (sentHasFin plan = 0#u64 → finished = stored) ∧
      (sentHasFin plan ≠ 0#u64 → finished.retry_fin = false ∧
        ∃ packetLen : U64, plan.text + UScalar.cast .U64 header = ok packetLen ∧
          (finished.fin_packet_len = packetLen ∨
            (finished.fin_packet_len = 0#u64 ∧ stored.fin_packet_len = 0#u64))) := by
  match write with
  | .none noFin =>
    exact ⟨.unwritten marked (fun pos _ _ => Nat.lt_or_ge pos at_),
      origin_unwritten (fun _ pos _ _ _ => Nat.lt_or_ge pos at_), pending, wf, fun _ => rfl,
      fun hasFin => (hasFin noFin).elim⟩
  | .recorded (packetLen := packetLen) hasFin length run =>
    have table := flight_record_fin_table wf run
    obtain ⟨result, actual, resultWf⟩ :=
      TcpLayerFlight.flight_record_fin_total packetLen repairs wf
    have sameTable : finished = result := Library.ok_inj (run.symm.trans actual)
    subst sameTable
    refine ⟨table.sentKeeps marked, ?_, table.pending pending, resultWf,
      fun noFin => (hasFin noFin).elim, fun _ => ⟨table.noRepair, packetLen, length, table.stored⟩⟩
    intro i pos present
    dsimp only
    intro low high
    rw [table.groups i present] at low high ⊢
    exact Or.inr ⟨Nat.lt_or_ge pos at_, i, table.len ▸ present, low, high, Nat.le_refl _⟩

/-- **The record stage.** New data at or past SND.MAX, over
`[max plan.seq SND.MAX, dataEnd)`. -/
theorem sent_record_table {law : PoolProofs.Lawful eR eM} {row mid : conn.Conn B E}
    {plan : output.Plan} {dataEnd endSeq : U64} {final : flight.Flight E} {textBound mss : Nat}
    (wf : FlightWf law mid.flight row.incarnation.send.iss.val row.incarnation.send.una.val
      row.incarnation.send.max.val textBound)
    (pending : PendingWf law mid.flight row.incarnation.send.max.val)
    (marked : mid.flight.pending_packet_end ≠ 0#u64 → mid.flight.retry_end ≠ 0#u64)
    (midUna : mid.incarnation.send.una = row.incarnation.send.una)
    (room : row.incarnation.send.max.val - row.incarnation.send.una.val ≤ 1073741826)
    (added : plan.seq + plan.text = ok dataEnd)
    (fits : plan.text.val ≤ mss)
    (small : plan.text.val ≤ 65535)
    (dataBound : 0 < plan.text.val → dataEnd.val ≤ textBound)
    (textPastIss : 0 < plan.text.val → row.incarnation.send.iss.val < plan.seq.val)
    (seqLe : plan.seq.val ≤ row.incarnation.send.max.val)
    (textLimit : textBound < seq.LIMIT.val)
    (maxInRange : row.incarnation.send.max.val < seq.LIMIT.val)
    (run : SentFlightRecordRun eR eM row mid plan dataEnd endSeq final) :
    SentKeeps law mid.flight final row.incarnation.send.una.val mss
        (max plan.seq.val row.incarnation.send.max.val) dataEnd.val ∧
      PacketReplacementOrigin law mid.flight final
        (max plan.seq.val row.incarnation.send.max.val) dataEnd.val ∧
      PendingWf law final (max row.incarnation.send.max.val dataEnd.val) ∧
      FlightWf law final row.incarnation.send.iss.val row.incarnation.send.una.val
        (max row.incarnation.send.max.val dataEnd.val) textBound := by
  have dataValue : dataEnd.val = plan.seq.val + plan.text.val := Library.add_val added
  have ends : ∀ k, k < mid.flight.len.val →
      (flightGroupAt law mid.flight k).2.1 ≤ row.incarnation.send.max.val := by
    intro k old
    obtain ⟨_, _, _, _, groupEnd, _⟩ := wf.groups_wf k old
    exact groupEnd
  have keepFlight : FlightWf law mid.flight row.incarnation.send.iss.val
      row.incarnation.send.una.val (max row.incarnation.send.max.val dataEnd.val) textBound :=
    wf.mono (Nat.le_max_left _ _) (Nat.le_refl _) id
  have unwritten : SentKeeps law mid.flight mid.flight row.incarnation.send.una.val mss
        (max plan.seq.val row.incarnation.send.max.val) dataEnd.val ∧
      PacketReplacementOrigin law mid.flight mid.flight
        (max plan.seq.val row.incarnation.send.max.val) dataEnd.val ∧
      PendingWf law mid.flight (max row.incarnation.send.max.val dataEnd.val) ∧
      FlightWf law mid.flight row.incarnation.send.iss.val row.incarnation.send.una.val
        (max row.incarnation.send.max.val dataEnd.val) textBound := by
    refine ⟨.unwritten marked (fun pos _ selectable => ?_),
      origin_unwritten (fun k pos old _ high => ?_), pending.mono (Nat.le_max_left _ _), keepFlight⟩
    · have below := selectable.below wf
      omega
    · have stop := ends k old
      omega
  -- A packet `[start, dataEnd)` of length `packetLen` recorded at or past SND.MAX.
  have recorded : ∀ (start packetLen : U64),
      row.incarnation.send.max.val ≤ start.val → start.val < dataEnd.val →
      packetLen.val = dataEnd.val - start.val → 16 < packetLen.val →
      start.val = max plan.seq.val row.incarnation.send.max.val →
      flight.Flight.record_packet eR eM mid.flight start dataEnd mid.incarnation.send.una
        packetLen = ok final →
      SentKeeps law mid.flight final row.incarnation.send.una.val mss
          (max plan.seq.val row.incarnation.send.max.val) dataEnd.val ∧
        PacketReplacementOrigin law mid.flight final
          (max plan.seq.val row.incarnation.send.max.val) dataEnd.val ∧
        PendingWf law final (max row.incarnation.send.max.val dataEnd.val) ∧
        FlightWf law final row.incarnation.send.iss.val row.incarnation.send.una.val
          (max row.incarnation.send.max.val dataEnd.val) textBound := by
    intro start packetLen atMax ordered length long place native
    have positive : 0 < plan.text.val := by omega
    have bound := dataBound positive
    have after : ∀ k, k < mid.flight.len.val → (flightGroupAt law mid.flight k).2.1 ≤ start.val :=
      fun k old => (ends k old).trans atMax
    have group : PacketGroupWf (start.val, dataEnd.val, packetLen.val)
        (max row.incarnation.send.max.val dataEnd.val) textBound := by
      dsimp only [PacketGroupWf]
      exact ⟨by omega, by omega, ordered, ⟨1, by omega⟩, Nat.le_max_right _ _, bound⟩
    obtain ⟨result, actual, resultWf, post⟩ := TcpLayerFlight.flight_record_packet_total keepFlight
      (by omega) start dataEnd mid.incarnation.send.una packetLen (by rw [midUna]; omega) group after
      (by have := textPastIss positive; omega)
    have sameTable : final = result := Library.ok_inj (native.symm.trans actual)
    subst sameTable
    rw [← place]
    exact ⟨FlightRecordPost.sentKeeps post pending atMax after (by omega) marked,
      FlightRecordPost.packetOrigin post after (by omega),
      FlightRecordPost.pending post pending atMax (Nat.le_max_left _ _) ordered.le
        ⟨1, by omega⟩,
      resultWf⟩
  match run with
  | .no_advance .. => exact unwritten
  | .small_text .. => exact unwritten
  | .record_packet (big := big) (fresh := fresh) (rec_ok := native) .. =>
    have long : 16 < plan.text.val := big
    have atMax : row.incarnation.send.max.val ≤ plan.seq.val := fresh
    exact recorded plan.seq plan.text atMax (by omega) (by omega) long (by omega) native
  | .record_overlap (overlap := overlap) (rec_ok := native) .. =>
    have below : plan.seq.val < row.incarnation.send.max.val := Nat.lt_of_not_ge overlap
    match (flight_record_effect eR eM _ _ _ _ _).mp native with
    | .small .. => exact unwritten
    | .kept (min_mss := smallest) (min_ok := minOk) (gt := longer) (record_ok := packet) .. =>
      have least : (16#u64 : U64) = smallest :=
        Library.ok_inj (flight_smallest_mss_eq.symm.trans minOk)
      subst least
      have length := Library.u64_saturating_sub_val dataEnd row.incarnation.send.max
      have long : (16#u64 : U64).val <
          (core.num.U64.saturating_sub dataEnd row.incarnation.send.max).val := longer
      have sixteen : (16#u64 : U64).val = 16 := rfl
      exact recorded row.incarnation.send.max _ (Nat.le_refl _) (by omega) length (by omega)
        (by omega) packet

end TcpLayerPathRetry
