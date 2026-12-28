import TcpLayer.Lemmas.PathRetry.SentRow
import TcpLayer.Lemmas.Timers.Burst.Host.WaitingBackoffPreservesWf
import TcpLayer.Lemmas.Timers.Burst.Host.BuildHeaderLen
import TcpLayer.Lemmas.Timers.Burst.Rows.TickIfNotDeferredBurstLe
import TcpLayer.Lemmas.Segment.Fin.PlanResendFinSpan
import TcpLayer.Lemmas.Data.Proc.Pos

/-! # The path retry across an emitted segment

`RowPathRetry.after_emit`: the row of a prepared plan keeps `RowPathRetry`
across `Conn::sent` of the segment it put on the wire, against the log
grown by that segment. It discharges the premises of
`RowPathRetry.after_sent_run` that are facts of the plan and the segment:

* the flags of the plan as counts (`sentHasSyn_val`, `sentHasFin_val`);
* a segment `Conn::sent` treats as a path repair is the planner's path
  retry (`PreparedRowReady.repair_selected`);
* the segment's positions on the wire (`occupies_of_lifted_window`) and its
  length;
* a segment that occupies a position is no keep-alive (`stream_of_plan`).

What it reads of the row beyond the plan: text goes only after our SYN is
acknowledged (`textAcked`), a FIN of the plan sits at the end of the queued
text (`finQueued`), a FIN sent before sits there and below SND.MAX
(`finSent`). No stored group holds ISS: `FlightWf.groups_past_iss`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec
open TcpEffect TcpLayerTopInv
open TcpLayerTopHandshakeIcmpSpecs (FlightAtWireCut flightDataHeaderLen)
open TcpLayerTopTimersBurstHost (PreparedRowReady)

set_option autoImplicit false

namespace TcpLayerPathRetry

variable {B E Message : Type}
  {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

/-- The SYN of a plan as a count. -/
theorem sentHasSyn_val (plan : output.Plan) :
    (sentHasSyn plan).val = if plan.flags.val.testBit 1 then 1 else 0 := by
  have key : (sentSynFin plan &&& arrive.SYN) = 0#u8 ↔ plan.flags.val.testBit 1 = false := by
    unfold sentSynFin
    have hs : arrive.SYN.val = 2 ^ 1 := arrive.SYN_val
    have hf0 : arrive.FIN.val = 1 := arrive.FIN_val
    have narrow : ((plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.SYN) =
        (plan.flags &&& arrive.SYN) := by
      apply UScalar.eq_of_val_eq
      simp only [UScalar.val_and, UScalar.val_or, hs, hf0]
      apply Nat.eq_of_testBit_eq
      intro k
      simp only [Nat.testBit_and, Nat.testBit_or]
      cases plan.flags.val.testBit k <;> cases (2 ^ 1 : Nat).testBit k <;> cases (1 : Nat).testBit k <;> rfl
    rw [narrow]
    constructor
    · intro zero
      have value := congrArg UScalar.val zero
      rw [UScalar.val_and, hs, Nat.and_two_pow] at value
      cases bit : plan.flags.val.testBit 1
      · rfl
      · rw [bit] at value
        simp at value
    · intro bit
      apply UScalar.eq_of_val_eq
      rw [UScalar.val_and, hs, Nat.and_two_pow, bit]
      rfl
  unfold sentHasSyn
  cases bit : plan.flags.val.testBit 1
  · rw [key.mpr bit]
    rfl
  · have present : (sentSynFin plan &&& arrive.SYN) ≠ 0#u8 := by
      intro zero
      rw [key.mp zero] at bit
      cases bit
    rw [bne_iff_ne.mpr present]
    rfl

/-- The FIN of a plan as a count. -/
theorem sentHasFin_val (plan : output.Plan) :
    (sentHasFin plan).val = if plan.flags.val.testBit 0 then 1 else 0 := by
  have key : (sentSynFin plan &&& arrive.FIN) = 0#u8 ↔ plan.flags.val.testBit 0 = false := by
    unfold sentSynFin
    have hf : arrive.FIN.val = 2 ^ 0 := arrive.FIN_val
    have hs0 : arrive.SYN.val = 2 := arrive.SYN_val
    have hf1 : arrive.FIN.val = 1 := arrive.FIN_val
    have narrow : ((plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.FIN) =
        (plan.flags &&& arrive.FIN) := by
      apply UScalar.eq_of_val_eq
      simp only [UScalar.val_and, UScalar.val_or, hs0, hf1]
      apply Nat.eq_of_testBit_eq
      intro k
      simp only [Nat.testBit_and, Nat.testBit_or]
      cases plan.flags.val.testBit k <;> cases (2 : Nat).testBit k <;> cases (1 : Nat).testBit k <;> rfl
    rw [narrow]
    constructor
    · intro zero
      have value := congrArg UScalar.val zero
      rw [UScalar.val_and, hf, Nat.and_two_pow] at value
      cases bit : plan.flags.val.testBit 0
      · rfl
      · rw [bit] at value
        simp at value
    · intro bit
      apply UScalar.eq_of_val_eq
      rw [UScalar.val_and, hf, Nat.and_two_pow, bit]
      rfl
  unfold sentHasFin
  cases bit : plan.flags.val.testBit 0
  · rw [key.mpr bit]
    rfl
  · have present : (sentSynFin plan &&& arrive.FIN) ≠ 0#u8 := by
      intro zero
      rw [key.mp zero] at bit
      cases bit
    rw [bne_iff_ne.mpr present]
    rfl

/-- A segment `Conn::sent` treats as a path repair is the plan
`Conn::plan_path_retry` gives on the row: the planner made it from a copy
that differs in the congestion window, the controller and the clock only,
and with no resend owed and SND.NXT at SND.MAX a segment below SND.MAX is
the path retry (`plan_owed_origin`). -/
theorem ready_repair_selected {c : conn.Conn B E} {built : output.Built}
    {len : Usize} (ready : PreparedRowReady bR bM eR eM c built len)
    (repair : sentRepairCond c built.plan = true) :
    output.Conn.plan_path_retry bR bM eR eM c = ok (some built.plan) := by
  simp only [sentRepairCond, sentRepairReady, Bool.and_eq_true, decide_eq_true_eq] at repair
  obtain ⟨⟨beforeMax, positiveRaw⟩, ⟨⟨⟨⟨_, atMaxRow⟩, _⟩, noResendRow⟩, _⟩⟩ := repair
  have positive : 0 < built.plan.text.val := positiveRaw
  have noResend : c.incarnation.resend = .No := by
    revert noResendRow
    cases c.incarnation.resend <;> simp
  have occupies : 0 < built.plan.text.val ∨
      (built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) ≠ 0#u8 := Or.inl positive
  obtain ⟨source, rowEq, cwndVal, planned⟩ := ready.plan_source occupies
  have cwndEq : source.congestion.cwnd = c.congestion.cwnd := UScalar.eq_of_val_eq cwndVal
  rw [← cwndEq] at rowEq
  have sendEq : source.incarnation.send = c.incarnation.send := by
    have read := congrArg (fun row : conn.Conn B E => row.incarnation.send) rowEq
    exact read
  have resendEq : source.incarnation.resend = c.incarnation.resend := by
    have read := congrArg (fun row : conn.Conn B E => row.incarnation.resend) rowEq
    exact read
  rcases TcpLayerTopTimersBurstSent.plan_owed_origin bR bM eR eM source built.plan
      (fun _ => by rw [sendEq]; exact ready.iss_una)
      (fun _ => by rw [sendEq]; exact ready.iss_next)
      (fun _ _ => by rw [sendEq, atMaxRow]; exact ready.una_max)
      (fun _ => by rw [sendEq]; exact ready.next_max)
      (fun _ => by rw [sendEq]; exact ready.una_max) planned occupies with
    atNext | ⟨first, _⟩ | ⟨lost, _⟩ | ⟨_, _, chosen⟩
  · have atEnd : built.plan.seq = c.incarnation.send.max :=
      atNext.trans ((congrArg conn.Sending.next sendEq).trans atMaxRow)
    rw [atEnd] at beforeMax
    exact (lt_irrefl _ beforeMax).elim
  · rw [resendEq, noResend] at first
    cases first
  · rw [resendEq, noResend] at lost
    cases lost
  · rw [← rowEq]
    exact (TcpEffect.plan_path_retry_context_eq bR bM eR eM source c.now c.incarnation.cc).trans chosen

/-- Two positions within 2^31 of each other on the same side of the wire
wrap are the same position. -/
private theorem ofNat_inj_near {a b : Nat} (le : a ≤ b) (near : b - a < 4294967296)
    (same : UInt32.ofNat a = UInt32.ofNat b) : a = b := by
  have value := congrArg UInt32.toNat same
  simp only [UInt32.toNat_ofNat'] at value
  omega

/-- A segment of a plan that occupies a position and is no <RST> is a send
of the stream: a keep-alive has SEG.SEQ = SND.NXT - 1 with nothing
outstanding, and an occupying plan starts at or past SND.UNA. -/
theorem stream_of_plan {c : conn.Conn B E} {plan : output.Plan} {agreed : Agreed}
    {tr : List (Entry Message)} {packet : Segment}
    (rst : packet.header.flags.rst = false)
    (seqEq : packet.header.seq = UInt32.ofNat plan.seq.val)
    (dataLen : packet.data.length = plan.text.val)
    (seqLo : 0 < plan.text.val → c.send.una.val ≤ plan.seq.val)
    (seqHi : plan.seq.val ≤ c.send.max.val)
    (room : c.send.max.val - c.send.una.val ≤ 1073741826)
    (unaMax : c.send.una.val ≤ c.send.max.val)
    (sync : c.send.iss.val < c.send.max.val →
      (sndState agreed (proj tr)).una = UInt32.ofNat c.send.una.val ∧
      (sndState agreed (proj tr)).nxt = UInt32.ofNat c.send.max.val)
    (unsentSyn : c.send.max.val ≤ c.send.iss.val → (sndState agreed (proj tr)).synAcked = false)
    (occupying : 0 < packet.segLen) :
    streamSend agreed (proj tr) packet = true := by
  unfold streamSend
  rw [rst]
  cases form : keepAliveForm (sndState agreed (proj tr)) packet
  · rfl
  · exfalso
    unfold keepAliveForm at form
    simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, decide_eq_true_eq] at form
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨acked, unaNxt⟩, _⟩, noSyn⟩, noFin⟩, _⟩, _⟩, atKeepAlive⟩, _⟩ := form
    have text : 0 < plan.text.val := by
      unfold Segment.segLen at occupying
      rw [noSyn, noFin] at occupying
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at occupying
      omega
    by_cases sent : c.send.iss.val < c.send.max.val
    · obtain ⟨una, nxt⟩ := sync sent
      rw [una, nxt] at unaNxt
      have equal := ofNat_inj_near unaMax (by omega) unaNxt
      have low := seqLo text
      have atMax : plan.seq.val = c.send.max.val := by omega
      rw [seqEq, nxt, atMax] at atKeepAlive
      have value := congrArg UInt32.toNat atKeepAlive
      rw [UInt32.toNat_sub] at value
      simp only [UInt32.toNat_ofNat', UInt32.toNat_one] at value
      omega
    · rw [unsentSyn (by omega)] at acked
      cases acked

/-- **`RowPathRetry` across the emit of a prepared plan.** -/
theorem RowPathRetry.after_emit {law : PoolProofs.Lawful eR eM}
    {row after : conn.Conn B E} {built : output.Built} {now : U64} {len : Usize}
    {agreed : Agreed} {tr : List (Entry Message)} {packet : Tx} {mark : SendMore}
    (retry : RowPathRetry law row agreed tr)
    (wf : FlightWf law row.flight row.send.iss.val row.send.una.val row.send.max.val
      (textStart row + row.send_buffer.len.val))
    (ready : PreparedRowReady bR bM eR eM row built len)
    (span : TcpLayerSegmentFin.PlanTextSpan row built.plan)
    (room : row.send.max.val - row.send.una.val ≤ 1073741826)
    (roomAfter : max row.send.max.val (built.plan.seq.val + built.plan.text.val +
      (sentHasSyn built.plan).val + (sentHasFin built.plan).val) - row.send.una.val ≤ 1073741826)
    (fits : built.plan.text.val ≤ row.agreed.send_mss.val)
    (seqLo : (0 < built.plan.text.val ∨ built.plan.flags.val.testBit 1 = true ∨
      built.plan.flags.val.testBit 0 = true) → row.send.una.val ≤ built.plan.seq.val)
    (synAt : built.plan.flags.val.testBit 1 = true → built.plan.seq.val = row.send.iss.val)
    (textAcked : 0 < built.plan.text.val → row.send.iss.val < row.send.una.val)
    (finQueued : built.plan.flags.val.testBit 0 = true →
      textStart row + row.send_buffer.len.val ≤ built.plan.seq.val + built.plan.text.val)
    (finSent : ∀ at_ : U64, row.send.fin = .Sent at_ → row.send.una.val ≤ at_.val →
      at_.val = textStart row + row.send_buffer.len.val ∧ at_.val < row.send.max.val)
    (finSame : built.plan.flags.val.testBit 0 = true → ∀ at_ : U64, row.send.fin = .Sent at_ →
      row.send.una.val ≤ at_.val → at_.val = built.plan.seq.val + built.plan.text.val)
    (run : output.Conn.sent bR bM eR eM row built now = ok after)
    -- The segment on the wire.
    (time : packet.t = now.val)
    (rst : packet.seg.header.flags.rst = false)
    (seqEq : packet.seg.header.seq = UInt32.ofNat built.plan.seq.val)
    (dataLen : packet.seg.data.length = built.plan.text.val)
    (synBit : packet.seg.header.flags.syn = built.plan.flags.val.testBit 1)
    (finBit : packet.seg.header.flags.fin = built.plan.flags.val.testBit 0)
    (bytes : packet.bytes.length = built.header.val + built.plan.text.val)
    (header : 0 < built.plan.text.val → flightDataHeaderLen agreed ≤ built.header.val)
    -- The log before and after.
    (sync : row.send.iss.val < row.send.max.val →
      (sndState agreed (proj tr)).una = UInt32.ofNat row.send.una.val ∧
      (sndState agreed (proj tr)).nxt = UInt32.ofNat row.send.max.val)
    (unsentSyn : row.send.max.val ≤ row.send.iss.val →
      (sndState agreed (proj tr)).synAcked = false)
    (outstanding : ∀ pos, after.send.una.val ≤ pos → pos < after.send.max.val →
      TcpProtoSpec.outstanding (sndState agreed (proj (tr ++ [.sent packet mark])))
        (UInt32.ofNat pos) = true) :
    RowPathRetry law after agreed (tr ++ [.sent packet mark]) := by
  have synVal := sentHasSyn_val built.plan
  have finVal := sentHasFin_val built.plan
  have finZero : sentHasFin built.plan = 0#u64 → built.plan.flags.val.testBit 0 = false := by
    intro none
    have value := congrArg UScalar.val none
    rw [finVal] at value
    cases bit : built.plan.flags.val.testBit 0
    · rfl
    · rw [bit] at value
      cases value
  obtain ⟨_, total, maxLen, _, _⟩ := TcpLayerTopTimersBurstHost.build_header_and_len bR bM eR eM row built.plan built
    ready.cold_tx_sound ready.tx_ok ready.built_ok
  have small : built.plan.text.val ≤ 65535 := by
    by_cases zero : built.plan.text.val = 0
    · omega
    · have positive := Nat.pos_of_ne_zero zero
      have cast : (UScalar.cast UScalarTy.Usize built.plan.text).val = built.plan.text.val := by
        rw [UScalar.cast_val_eq]
        have a := (span positive).1
        have b := (span positive).2.1
        have c := row.send_buffer.len.hBounds
        exact Nat.mod_eq_of_lt (by omega)
      omega
  have unaText : row.send.una.val ≤ textStart row := Nat.le_max_left _ _
  have unaText' : row.incarnation.send.una.val ≤ textStart row := unaText
  have issText : row.send.iss.val + 1 ≤ textStart row := Nat.le_max_right _ _
  have segLen : packet.seg.segLen = built.plan.text.val + (sentHasSyn built.plan).val +
      (sentHasFin built.plan).val := by
    unfold Segment.segLen
    rw [dataLen, synBit, finBit, synVal, finVal]
  refine retry.after_sent_run wf ready.max_lt room ready.plan_facts.seq_le_max fits
    small (fun positive => by have := (span positive).2.1; omega)
    (fun positive => Nat.lt_of_lt_of_le (textAcked positive) (span positive).1)
    (fun repair => ready_repair_selected ready repair) run time seqEq
    (fun positive => ?_) (by rw [finVal]; split <;> omega)
    (stream_of_plan rst seqEq dataLen (fun positive => (span positive).1)
      ready.plan_facts.seq_le_max room ready.una_max sync unsentSyn)
    ?_ (fun positive => by have := header positive; omega) (fun _ => by omega) ready.una_max sync
    outstanding ?_ ?_ (fun hasFin => finSame ?_)
  · have noSyn := (span positive).2.2
    rw [noSyn] at synVal
    simp only [Bool.false_eq_true, ↓reduceIte] at synVal
    omega
  · -- The positions the segment occupies.
    intro pos low high
    by_cases empty : packet.seg.segLen = 0
    · have free : occupies packet.seg (UInt32.ofNat pos) = false := by
        unfold occupies inRange32
        rw [empty]
        cases SerialArithmetic.distance SerialArithmetic.tcpBits packet.seg.header.seq.toNat
          (UInt32.ofNat pos).toNat <;> simp
      rw [free]
      exact (decide_eq_false (by omega)).symm
    · have start : row.send.una.val ≤ built.plan.seq.val := by
        apply seqLo
        cases sb : built.plan.flags.val.testBit 1
        · cases fb : built.plan.flags.val.testBit 0
          · rw [sb] at synVal
            rw [fb] at finVal
            simp only [Bool.false_eq_true, ↓reduceIte] at synVal finVal
            left
            omega
          · exact Or.inr (Or.inr rfl)
        · exact Or.inr (Or.inl rfl)
      exact TcpLayerTopDataProcPos.occupies_of_lifted_window packet.seg (una := row.send.una.val)
        (maxSent := max row.send.max.val (built.plan.seq.val + built.plan.text.val +
          (sentHasSyn built.plan).val + (sentHasFin built.plan).val))
        (endSeq := built.plan.seq.val + built.plan.text.val + (sentHasSyn built.plan).val +
          (sentHasFin built.plan).val)
        seqEq (by omega) roomAfter (by split at synVal <;> split at finVal <;> omega) start
        (Nat.le_trans ready.plan_facts.seq_le_max (Nat.le_max_left _ _)) low high
  · -- No stored group holds the SYN or the FIN of the segment.
    intro i pos present low groupLow groupHigh fromEnd toEnd
    obtain ⟨_, _, _, _, _, belowText⟩ := wf.groups_wf i present
    have clear := wf.groups_past_iss i present
    cases sb : built.plan.flags.val.testBit 1
    · rw [sb] at synVal
      cases fb : built.plan.flags.val.testBit 0
      · rw [fb] at finVal
        simp only [Bool.false_eq_true, ↓reduceIte] at synVal finVal
        omega
      · have queued := finQueued fb
        rw [fb] at finVal
        simp only [Bool.false_eq_true, ↓reduceIte] at synVal finVal
        omega
    · have atIss := synAt sb
      by_cases text : 0 < built.plan.text.val
      · have bit := (span text).2.2
        rw [sb] at bit
        cases bit
      · rw [sb] at synVal
        simp only [↓reduceIte] at synVal
        cases fb : built.plan.flags.val.testBit 0
        · rw [fb] at finVal
          simp only [Bool.false_eq_true, ↓reduceIte] at finVal
          omega
        · have queued := finQueued fb
          omega
  · -- A FIN sent before lies below SND.MAX and outside a segment without FIN.
    intro at_ sent low
    obtain ⟨atEnd, below⟩ := finSent at_ sent low
    refine ⟨below, fun noFin => ?_⟩
    have fb := finZero noFin
    rw [fb] at finVal
    simp only [Bool.false_eq_true, ↓reduceIte] at finVal
    by_cases text : 0 < built.plan.text.val
    · have upto := (span text).2.1
      have bit := (span text).2.2
      rw [bit] at synVal
      simp only [Bool.false_eq_true, ↓reduceIte] at synVal
      omega
    · cases sb : built.plan.flags.val.testBit 1
      · rw [sb] at synVal
        simp only [Bool.false_eq_true, ↓reduceIte] at synVal
        omega
      · have atIss := synAt sb
        rw [sb] at synVal
        simp only [↓reduceIte] at synVal
        omega
  · by_contra noFin
    rw [Bool.not_eq_true] at noFin
    rw [noFin] at finVal
    exact hasFin (UScalar.eq_of_val_eq finVal)

end TcpLayerPathRetry
