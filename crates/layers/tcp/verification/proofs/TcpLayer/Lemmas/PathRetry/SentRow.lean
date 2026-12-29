import TcpLayer.Lemmas.PathRetry.SentTable
import TcpLayer.Lemmas.PathRetry.SentOnce
import TcpLayer.Lemmas.NoHangs.Unsent.SentRetry

/-! # The path retry across `Conn::sent`

`RowPathRetry.after_sent_run`: a row with `RowPathRetry` that runs
`Conn::sent` for the segment just put on the wire has `RowPathRetry` against
the log grown by that segment.

What the theorem reads of the segment on the wire (`packet`): if it occupies
a position it is a send of the stream (`wireSend`), it occupies exactly the positions from `plan.seq` to
the segment's end (`coverage`), and it is as long as its text and headers
(`packetBytes`, `finBytes`). What it reads of the plan: the text is no longer
than the MSS (`fits`), and a segment `Conn::sent` treats as a path repair is
the planner's path retry (`retryPlan`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec
open TcpEffect TcpLayerTopInv
open TcpLayerFlight (sent_flight_trace)
open TcpLayerTopHandshakeIcmpSpecs (FlightAtWireCut flightDataHeaderLen)

set_option autoImplicit false

namespace TcpLayerPathRetry

/-- A segment that occupies a position occupies at least one. -/
theorem segLen_pos_of_occupies {s : Segment} {y : UInt32} (occupied : occupies s y = true) :
    0 < s.segLen := by
  by_contra none
  have empty : s.segLen = 0 := by omega
  have free : occupies s y = false := by
    unfold occupies inRange32
    rw [empty]
    cases SerialArithmetic.distance SerialArithmetic.tcpBits s.header.seq.toNat y.toNat <;> simp
  rw [free] at occupied
  cases occupied

variable {B E Message : Type}
  {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

/-- **`RowPathRetry` across a run of `Conn::sent`.** -/
theorem RowPathRetry.after_sent_run {law : PoolProofs.Lawful eR eM}
    {before after : conn.Conn B E} {built : output.Built} {now : U64}
    {agreed : Agreed} {tr : List (Entry Message)} {packet : Tx} {mark : SendMore}
    {textBound : Nat}
    (retry : RowPathRetry law before agreed tr)
    (wf : FlightWf law before.flight before.send.iss.val before.send.una.val
      before.send.max.val textBound)
    (maxInRange : before.send.max.val < seq.LIMIT.val)
    (room : before.send.max.val - before.send.una.val ≤ 1073741826)
    (seqLe : built.plan.seq.val ≤ before.send.max.val)
    (fits : built.plan.text.val ≤ before.agreed.send_mss.val)
    (small : built.plan.text.val ≤ 65535)
    (dataBound : 0 < built.plan.text.val →
      built.plan.seq.val + built.plan.text.val ≤ textBound)
    (textPastIss : 0 < built.plan.text.val → before.send.iss.val < built.plan.seq.val)
    (retryPlan : sentRepairCond before built.plan = true →
      output.Conn.plan_path_retry bR bM eR eM before = ok (some built.plan))
    (run : output.Conn.sent bR bM eR eM before built now = ok after)
    -- The segment on the wire.
    (time : packet.t = now.val)
    (wireSeq : packet.seg.header.seq = UInt32.ofNat built.plan.seq.val)
    (wireLen : 0 < built.plan.text.val →
      packet.seg.segLen = built.plan.text.val + (sentHasFin built.plan).val)
    (finOne : (sentHasFin built.plan).val ≤ 1)
    (wireSend : 0 < packet.seg.segLen → streamSend agreed (proj tr) packet.seg = true)
    (coverage : ∀ pos, before.send.una.val ≤ pos →
      pos < max before.send.max.val (built.plan.seq.val + built.plan.text.val +
        (sentHasSyn built.plan).val + (sentHasFin built.plan).val) →
      occupies packet.seg (UInt32.ofNat pos) =
        decide (built.plan.seq.val ≤ pos ∧ pos < built.plan.seq.val + built.plan.text.val +
          (sentHasSyn built.plan).val + (sentHasFin built.plan).val))
    (packetBytes : 0 < built.plan.text.val →
      built.plan.text.val + flightDataHeaderLen agreed ≤ packet.bytes.length)
    (finBytes : sentHasFin built.plan ≠ 0#u64 →
      built.plan.text.val + built.header.val = packet.bytes.length)
    -- The log before the segment has the row's SND.UNA and SND.MAX.
    (unaMax : before.send.una.val ≤ before.send.max.val)
    (sync : before.send.iss.val < before.send.max.val →
      (sndState agreed (proj tr)).una = UInt32.ofNat before.send.una.val ∧
      (sndState agreed (proj tr)).nxt = UInt32.ofNat before.send.max.val)
    -- The log after the segment has every position below the new SND.MAX outstanding.
    (outstanding : ∀ pos, after.send.una.val ≤ pos → pos < after.send.max.val →
      TcpProtoSpec.outstanding (sndState agreed (proj (tr ++ [.sent packet mark])))
        (UInt32.ofNat pos) = true)
    -- No stored group holds a SYN or FIN position of the segment at or past SND.UNA.
    (flagsClear : ∀ i pos, i < before.flight.len.val → before.send.una.val ≤ pos →
      (flightGroupAt law before.flight i).1 ≤ pos → pos < (flightGroupAt law before.flight i).2.1 →
      built.plan.seq.val + built.plan.text.val ≤ pos →
      pos < built.plan.seq.val + built.plan.text.val + (sentHasSyn built.plan).val +
        (sentHasFin built.plan).val → False)
    -- A FIN sent before and not acknowledged lies below SND.MAX, and outside a
    -- segment without FIN.
    (finPlace : ∀ at_ : U64, before.send.fin = .Sent at_ → before.send.una.val ≤ at_.val →
      at_.val < before.send.max.val ∧
        (sentHasFin built.plan = 0#u64 → at_.val < built.plan.seq.val ∨
          built.plan.seq.val + built.plan.text.val + (sentHasSyn built.plan).val +
            (sentHasFin built.plan).val ≤ at_.val))
    -- A FIN goes again at its own position.
    (finSame : sentHasFin built.plan ≠ 0#u64 → ∀ at_ : U64, before.send.fin = .Sent at_ →
      before.send.una.val ≤ at_.val → at_.val = built.plan.seq.val + built.plan.text.val) :
    RowPathRetry law after agreed (tr ++ [.sent packet mark]) := by
  have trace := sent_flight_trace bR bM eR eM run
  obtain ⟨dataEnd, endSeq, added, endValue, maxAfter, finAfter, table⟩ :=
    sent_table wf retry.pending retry.marked maxInRange fits small
      dataBound textPastIss retryPlan trace
  have dataValue : dataEnd.val = built.plan.seq.val + built.plan.text.val := Library.add_val added
  have una : after.send.una = before.send.una := trace.una
  have mss : after.agreed.send_mss = before.agreed.send_mss :=
    congrArg conn.Agreed.send_mss trace.agreed
  have maxValue : after.send.max.val = max before.send.max.val endSeq.val := maxAfter
  have groupEnd : ∀ k, k < before.flight.len.val →
      (flightGroupAt law before.flight k).2.1 ≤ before.send.max.val := by
    intro k old
    obtain ⟨_, _, _, _, stop, _⟩ := wf.groups_wf k old
    exact stop
  have covered : ∀ pos, before.send.una.val ≤ pos → built.plan.seq.val ≤ pos →
      pos < endSeq.val → occupies packet.seg (UInt32.ofNat pos) = true := by
    intro pos low from_ to_
    rw [coverage pos low (by omega)]
    exact decide_eq_true ⟨from_, by omega⟩
  have streamOf : ∀ pos, occupies packet.seg (UInt32.ofNat pos) = true →
      streamSend agreed (proj tr) packet.seg = true :=
    fun pos occupied => wireSend (segLen_pos_of_occupies occupied)
  have unoccupied : ∀ pos, before.send.una.val ≤ pos → pos < before.send.max.val →
      (pos < built.plan.seq.val ∨ endSeq.val ≤ pos) →
      occupies packet.seg (UInt32.ofNat pos) = false := by
    intro pos low below outside
    rw [coverage pos low (by omega)]
    exact decide_eq_false (by omega)
  have history : FlightAtWireCut law after agreed (tr ++ [.sent packet mark]) := by
    refine ⟨outstanding, ?_, ?_⟩
    · intro i pos indexed fromUna
      dsimp only
      intro low high
      have current : before.send.una.val ≤ pos := by
        rw [una] at fromUna
        exact fromUna
      rcases table.origin i pos indexed low high with ⟨from_, to_, len⟩ |
        ⟨outside, k, old, oldLow, oldHigh, oldLen⟩
      · refine ⟨packet, ?_, ?_⟩
        · have occupied := covered pos current from_ (by omega)
          rw [lastTxOf_snoc]
          dsimp only
          rw [streamOf pos occupied, occupied]
          rfl
        · have length := packetBytes (by omega)
          omega
      · obtain ⟨latest, last, length⟩ := retry.history.dataLast k pos old current oldLow oldHigh
        have below := groupEnd k old
        have clear : occupies packet.seg (UInt32.ofNat pos) = false := by
          refine unoccupied pos current (by omega) ?_
          rcases outside with earlier | later
          · exact Or.inl earlier
          · by_contra inside
            exact flagsClear k pos old current oldLow oldHigh (by omega) (by omega)
        refine ⟨latest, ?_, by omega⟩
        rw [lastTxOf_snoc]
        dsimp only
        simpa only [clear, Bool.and_false, Bool.false_eq_true, ↓reduceIte] using last
    · intro at_ sent low stored
      have current : before.send.una.val ≤ at_.val := by
        have same := congrArg UScalar.val una
        have least : after.send.una.val ≤ at_.val := low
        omega
      by_cases noFin : sentHasFin built.plan = 0#u64
      · have sentBefore : before.send.fin = .Sent at_ := by
          have read := finAfter.symm.trans sent
          rwa [ite_eq_left noFin] at read
        obtain ⟨below, past⟩ := finPlace at_ sentBefore current
        rw [table.finKept noFin] at stored ⊢
        obtain ⟨latest, last, length⟩ := retry.history.finLast at_ sentBefore
          (show before.send.una.val ≤ at_.val from current) stored
        have clear := unoccupied at_.val current below (by have := past noFin; omega)
        refine ⟨latest, ?_, length⟩
        rw [lastTxOf_snoc]
        dsimp only
        simpa only [clear, Bool.and_false, Bool.false_eq_true, ↓reduceIte] using last
      · have atEnd : at_ = dataEnd := by
          have read := finAfter.symm.trans sent
          rw [ite_eq_right noFin] at read
          exact (conn.Fin.Sent.inj read).symm
        subst atEnd
        have carries : (sentHasFin built.plan).val ≠ 0 :=
          fun none => noFin (UScalar.eq_of_val_eq none)
        refine ⟨packet, ?_, ?_⟩
        · have occupied := covered at_.val current (by omega) (by omega)
          rw [lastTxOf_snoc]
          dsimp only
          rw [streamOf at_.val occupied, occupied]
          rfl
        · rw [table.finStored noFin stored]
          exact finBytes noFin
  have pendingAfter : PendingWf law after.flight after.send.max.val := by
    have sameMax : before.incarnation.send.max.val = before.send.max.val := rfl
    exact table.pending.mono (by omega)
  have once := retry.once.after_sent (mark := mark) wf room seqLe small textPastIss dataValue una
    unaMax finAfter table.packets sync time wireSeq wireLen finOne wireSend
    (fun pos low below outside => unoccupied pos low below (by omega)) flagsClear finPlace finSame
  refine retry.after_sent history table.keeps pendingAfter once
    (TcpLayerNoHangs.sent_retry bR bM eR eM run retryPlan).2.1 una mss ?_ ?_
  · intro pos low outside selectable
    have below := selectable.below wf
    refine unoccupied pos low below ?_
    rcases outside with earlier | later
    · exact Or.inl earlier
    · by_contra inside
      obtain ⟨i, present, groupLow, groupHigh, _⟩ := selectable
      exact flagsClear i pos present low groupLow groupHigh (by omega) (by omega)
  · intro pendingRepair at_ sent low
    obtain ⟨noFin, was⟩ := table.repair pendingRepair
    have sentBefore : before.send.fin = .Sent at_ := by
      have read := finAfter.symm.trans sent
      rwa [ite_eq_left noFin] at read
    obtain ⟨below, past⟩ := finPlace at_ sentBefore low
    exact ⟨was, sentBefore, unoccupied at_.val low below (by have := past noFin; omega)⟩

end TcpLayerPathRetry
