import TcpLayer.Lemmas.PathRetry.Record
import TcpLayer.Lemmas.PathRetry.SentPackets
import TcpLayer.Lemmas.PathRetry.Resent
import TcpLayer.Lemmas.PathRetry.RecordFin
import TcpLayer.Lemmas.Flight.SentTrace
import TcpLayer.Lemmas.Flight.Groups
import TcpLayer.Lemmas.Flight.Repair
import TcpLayer.Lemmas.Flight.Retransmit
import TcpLayer.Effect.Seq.Min64

/-! # The three table writes of a sent segment, one at a time

`Conn::sent` writes the flight table in three stages (`SentFlightTrace`):
the repair or resend of data below SND.MAX, the FIN packet, and the record
of data at or past SND.MAX. For each stage this file gives what the path
retry reads: `SentKeeps`, the origin of every group
(`PacketReplacementOrigin`), the pending mark, the table's
well-formedness and the packets with a send time. `TcpLayer.Lemmas.PathRetry.SentTable` joins them. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpEffect TcpLayerTopInv
open TcpLayerFlight (FlightRecordPost HasPacket PacketReplacementOrigin SentFinWrite mem_flightGroups)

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

/-- The origin of the groups after a recorded packet at or past every stored group. -/
theorem FlightRecordPost.packetOrigin {law : PoolProofs.Lawful eR eM}
    {before after : flight.Flight E} {packet : flight.PacketRun}
    (post : FlightRecordPost law before after packet)
    (ends : ∀ k, k < before.len.val → (flightGroupAt law before k).2.1 ≤ packet.start.val)
    (length : packet.packet_len.val ≤ packet.end.val - packet.start.val) :
    PacketReplacementOrigin law before after packet.start.val packet.end.val := by
  intro i pos present
  dsimp only
  intro low high
  have origin := post.group_origin i present
  dsimp only at origin
  rcases origin with ⟨k, old, same⟩ | ⟨k, old, sameStart, priorEnd, groupEnd, sameLen, isLen⟩ | whole
  · rw [same] at low high ⊢
    have stop := ends k old
    exact Or.inr ⟨by omega, k, old, low, high, Nat.le_refl _⟩
  · by_cases earlier : pos < packet.start.val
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
        row.incarnation.send.max.val textBound ∧
      PacketsKept law row.flight stored plan.seq.val
        (min dataEnd.val row.incarnation.send.max.val) := by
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
      origin_unwritten (fun i pos present _ high => outside pos ?_), pending, wf,
      fun packet => ⟨packet, fun pos _ high => outside pos (high.trans_le (packet.bounds wf).2.2.1)⟩⟩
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
      row.incarnation.send.una plan.seq dataEnd row.incarnation.agreed.send_mss (by omega)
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
    exact ⟨keeps, cut.groups.packetOrigin, pendingAfter, resultWf, PacketsKept.of_once cut.once⟩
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
      maxInRange plan.seq retxEnd row.incarnation.send.una (by omega) (by omega)
      (by omega) (textPastIss positive)
    have sameTable : stored = result := Library.ok_inj (resent.symm.trans actual)
    subst sameTable
    have cut := cutOf (by omega)
    obtain ⟨keeps, pendingAfter⟩ := RetransmittedCut.sentKeeps
      (una := row.incarnation.send.una.val) (mss := row.incarnation.agreed.send_mss.val) cut
      pending (by omega) marked
    exact ⟨keeps, cut.groups.packetOrigin, pendingAfter, resultWf, PacketsKept.of_once cut.once⟩

/-- **The FIN stage.** `at_` is any position: the stage writes no data. With
FIN, no FIN repair is pending afterwards, the stored FIN length is the
packet's or the table has no storage, and `fin_resent` is `again` unless the
table is empty. -/
theorem sent_fin_table {law : PoolProofs.Lawful eR eM} {stored finished : flight.Flight E}
    {plan : output.Plan} {header : Usize} {repairs again : Bool}
    {una mss at_ iss sndUna maxBound textBound : Nat}
    (wf : FlightWf law stored iss sndUna maxBound textBound)
    (pending : PendingWf law stored maxBound)
    (marked : stored.pending_packet_end ≠ 0#u64 → stored.retry_end ≠ 0#u64)
    (write : SentFinWrite eR eM plan header repairs again stored finished) :
    SentKeeps law stored finished una mss at_ at_ ∧
      PacketReplacementOrigin law stored finished at_ at_ ∧
      PendingWf law finished maxBound ∧
      FlightWf law finished iss sndUna maxBound textBound ∧
      (∀ {sentAt : U64} {first last : Nat}, HasPacket law finished sentAt first last →
        HasPacket law stored sentAt first last) ∧
      (sentHasFin plan = 0#u64 → finished = stored) ∧
      (sentHasFin plan ≠ 0#u64 → finished.retry_fin = false ∧
        (finished.fin_resent = again ∨ finished.len.val = 0) ∧
        ∃ packetLen : U64, plan.text + UScalar.cast .U64 header = ok packetLen ∧
          (finished.fin_packet_len = packetLen ∨
            (finished.fin_packet_len = 0#u64 ∧ stored.fin_packet_len = 0#u64))) := by
  match write with
  | .none noFin =>
    exact ⟨.unwritten marked (fun pos _ _ => Nat.lt_or_ge pos at_),
      origin_unwritten (fun _ pos _ _ _ => Nat.lt_or_ge pos at_), pending, wf, id, fun _ => rfl,
      fun hasFin => (hasFin noFin).elim⟩
  | .recorded (packetLen := packetLen) hasFin length run =>
    have table := flight_record_fin_table wf run
    obtain ⟨result, actual, resultWf⟩ :=
      TcpLayerFlight.flight_record_fin_total packetLen repairs again wf
    have sameTable : finished = result := Library.ok_inj (run.symm.trans actual)
    subst sameTable
    refine ⟨table.sentKeeps marked, ?_, table.pending pending, resultWf,
      .of_groups fun i present => ⟨i, table.len ▸ present, table.runs i present⟩,
      fun noFin => (hasFin noFin).elim,
      fun _ => ⟨table.noRepair, table.again, packetLen, length, table.stored⟩⟩
    intro i pos present
    dsimp only
    intro low high
    rw [table.groups i present] at low high ⊢
    exact Or.inr ⟨Nat.lt_or_ge pos at_, i, table.len ▸ present, low, high, Nat.le_refl _⟩

/-- **The record stage.** New data at or past SND.MAX, over
`[max plan.seq SND.MAX, dataEnd)`. -/
theorem sent_record_table {law : PoolProofs.Lawful eR eM} {row mid : conn.Conn B E}
    {plan : output.Plan} {dataEnd endSeq now : U64} {final : flight.Flight E} {textBound mss : Nat}
    (wf : FlightWf law mid.flight row.incarnation.send.iss.val row.incarnation.send.una.val
      row.incarnation.send.max.val textBound)
    (pending : PendingWf law mid.flight row.incarnation.send.max.val)
    (marked : mid.flight.pending_packet_end ≠ 0#u64 → mid.flight.retry_end ≠ 0#u64)
    (added : plan.seq + plan.text = ok dataEnd)
    (fits : plan.text.val ≤ mss)
    (small : plan.text.val ≤ 65535)
    (dataBound : 0 < plan.text.val → dataEnd.val ≤ textBound)
    (textPastIss : 0 < plan.text.val → row.incarnation.send.iss.val < plan.seq.val)
    (run : SentFlightRecordRun eR eM row mid plan dataEnd endSeq now final) :
    SentKeeps law mid.flight final row.incarnation.send.una.val mss
        (max plan.seq.val row.incarnation.send.max.val) dataEnd.val ∧
      PacketReplacementOrigin law mid.flight final
        (max plan.seq.val row.incarnation.send.max.val) dataEnd.val ∧
      PendingWf law final (max row.incarnation.send.max.val dataEnd.val) ∧
      ∀ {sentAt : U64} {first last : Nat}, HasPacket law final sentAt first last →
        HasPacket law mid.flight sentAt first last ∨ NewPacket row plan now sentAt first last := by
  have dataValue : dataEnd.val = plan.seq.val + plan.text.val := Library.add_val added
  have ends : ∀ k, k < mid.flight.len.val →
      (flightGroupAt law mid.flight k).2.1 ≤ row.incarnation.send.max.val := by
    intro k old
    obtain ⟨_, _, _, _, groupEnd, _⟩ := wf.groups_wf k old
    exact groupEnd
  match run with
  | .kept _ =>
    refine ⟨.unwritten marked (fun pos _ selectable => ?_),
      origin_unwritten (fun k pos old _ high => ?_), pending.mono (Nat.le_max_left _ _), .inl⟩
    · have below := selectable.below wf
      omega
    · have stop := ends k old
      omega
  | .recorded _ fresh native =>
    have start := greater_val plan.seq row.incarnation.send.max
    have some_text : (greater plan.seq row.incarnation.send.max).val < dataEnd.val := fresh
    have positive : 0 < plan.text.val := by omega
    have after : ∀ k, k < mid.flight.len.val →
        (flightGroupAt law mid.flight k).2.1 ≤ (greater plan.seq row.incarnation.send.max).val :=
      fun k old => (ends k old).trans (by omega)
    obtain ⟨len, result, length, actual, _, post⟩ := TcpLayerFlight.flight_record_total wf
      (Nat.le_max_left _ dataEnd.val) (Nat.le_refl _) (greater plan.seq row.incarnation.send.max)
      dataEnd mid.incarnation.send.una (sentOnceAt row plan now)
      (fun g held => by
        obtain ⟨k, old, rfl⟩ := mem_flightGroups.mp held
        exact after k old)
      some_text (Nat.le_max_right _ _) (dataBound positive) (by omega)
      (by have := textPastIss positive; omega)
    obtain rfl := Library.ok_inj (native.symm.trans actual)
    rw [← start]
    exact ⟨FlightRecordPost.sentKeeps post pending (by dsimp only; omega) after
        (by dsimp only; omega) marked,
      FlightRecordPost.packetOrigin post after (by dsimp only; omega),
      FlightRecordPost.pending post pending (by dsimp only; omega) (Nat.le_max_left _ _)
        some_text.le ⟨1, by dsimp only; omega⟩,
      FlightRecordPost.newPacket post wf dataValue some_text length⟩

end TcpLayerPathRetry
