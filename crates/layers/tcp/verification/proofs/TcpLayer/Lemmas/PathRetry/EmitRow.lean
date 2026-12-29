import TcpLayer.Lemmas.PathRetry.Emit
import TcpLayer.Lemmas.PathRetry.EmitHeader
import TcpLayer.Inv.PathRetry.RowRetry
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Timers.Row.Emit.Residual.Bits
import TcpLayer.Lemmas.Row.Reads.OpenedPassiveOfListen
import TcpLayer.Lemmas.Segment.Out.PlanOk
import TcpLayer.Lemmas.Timers.Burst.Sent.Sent.Facts.SentCursorTimeout
import TcpLayer.Lemmas.Frame.Reads.KeptTo
import TcpLayer.Lemmas.Cookie.Tag

/-! # The path retry of a row across the emit of its prepared segment

`RowRetry.after_emit_row`: the row `Layer.emit` (or `Layer.unsent`) runs
`Conn::sent` on keeps `RowRetry` against its record grown by the segment.
It is `RowPathRetry.after_emit` with its premises read off the host facts at
an emit:

* the table's bounds (`RowSlotWf.flight`) and the room of the send window
  (`ConnectedRowWf.send_room`), before and after the send;
* the text fits the MSS (`PlanOk`, `TcpLayerSegmentOut.plan_ok`), a SYN goes
  at ISS while SND.UNA is there (`PlanFlagFacts`), a FIN goes at the end of
  the queued text (`FinOk`, and with SND.UNA at ISS an empty queue and a FIN
  past ISS), a FIN sent before sits there and below SND.MAX
  (`ConnectedRowWf.fin_sent`, `RowReads.fin_past_iss`);
* a segment with text has the Timestamps option exactly when Timestamps are
  agreed (`built_header_ge`, `RowMatchesInc.agreed_sync`: no text goes in
  SYN-SENT);
* the log's send state before (`snd_sync`, `unsent_syn_no_syns`) and after
  (`snd_sync` of the emitted row).

* text only after our SYN is acknowledged (`syn_una_iss_sync`,
  `PlanFlagFacts`, `RowMatchesInc.syn_unacked_no_text`,
  `RowReads.closing_no_text`), which with `FlightWf.groups_past_iss` keeps
  every stored group past ISS. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpEffect TcpLayerTopInv
open TcpLayerTopHandshakeIcmpSpecs (flightDataHeaderLen)
open TcpLayerTopTimersBurstHost (PreparedRowReady)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerPathRetry

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : memory.Config} {key : Std.Array U8 32#usize}

/-- The SYN of a plan as `Conn::sent` counts it. -/
theorem sentHasSyn_mask (plan : output.Plan) :
    (sentHasSyn plan).val =
      if (((plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.SYN) != 0#u8) = true
      then 1 else 0 := by
  unfold sentHasSyn sentSynFin
  generalize (((plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.SYN) != 0#u8) = b
  cases b <;> rfl

/-- The FIN of a plan as `Conn::sent` counts it. -/
theorem sentHasFin_mask (plan : output.Plan) :
    (sentHasFin plan).val =
      if (((plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.FIN) != 0#u8) = true
      then 1 else 0 := by
  unfold sentHasFin sentSynFin
  generalize (((plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.FIN) != 0#u8) = b
  cases b <;> rfl

/-- **`RowRetry` across the emit of a prepared row's segment.** -/
theorem RowRetry.after_emit_row
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l l' : List (CallsEv Msg)}
    {at_ : Usize} {nm nm' : Nat} {row after : conn.Conn Bf Rn} {built : output.Built}
    {len : Usize} {now : U64} {init : List (Inc Msg)} {inc : Inc Msg} {tx : Tx}
    {more : SendMore}
    (rows : RowsInv mem laws config key cookieKey deviceMtu s cs l) (slot : SlotSome mem s at_ row)
    (matched : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l nm row inc)
    (reads : TcpLayerTopRowReads.RowReads deviceMtu row inc)
    (flags : TcpLayerTopTimersRowEmitResidual.PlanFlagFacts row built.plan)
    (ready : PreparedRowReady mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row built len)
    (finOk : TcpLayerSegmentFin.FinOk row built.plan)
    (span : TcpLayerSegmentFin.PlanTextSpan row built.plan)
    (run : output.Conn.sent mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row built now = ok after)
    (matchedAfter : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l' nm' after
      (TcpLayerTopFrame.Inc.appendOwn inc [.entry (.sent tx more)]))
    (afterFour : HasFourTuple after.state)
    (afterIssUna : after.send.iss.val ≤ after.send.una.val)
    (afterRoom : after.send.max.val - after.send.una.val ≤ 1073741826)
    (time : tx.t = now.val)
    (rst : tx.seg.header.flags.rst = false)
    (seqEq : tx.seg.header.seq = UInt32.ofNat built.plan.seq.val)
    (dataLen : tx.seg.data.length = built.plan.text.val)
    (synBit : tx.seg.header.flags.syn = built.plan.flags.val.testBit 1)
    (finBit : tx.seg.header.flags.fin = built.plan.flags.val.testBit 0)
    (bytes : tx.bytes.length = built.header.val + built.plan.text.val) :
    RowRetry (runsLaw laws) row (init ++ [inc]) →
      RowRetry (runsLaw laws) after
        (init ++ [TcpLayerTopFrame.Inc.appendOwn inc [.entry (.sent tx more)]]) := by
  intro retry
  apply RowRetry.snoc
  intro _
  have four : HasFourTuple row.state := ready.live
  have old := retry.last four
  have wf := (rows.slot_wf at_ row slot).flight.bounds
  have connected := (rows.slot_wf at_ row slot).connected four
  have issUna := connected.iss_le_una
  have unaNext := connected.una_le_next
  -- Text goes only after our SYN is acknowledged.
  have textAcked : 0 < built.plan.text.val → row.send.iss.val < row.send.una.val := by
    intro hpos
    by_contra hle
    have hu : row.send.una = row.send.iss := UScalar.eq_of_val_eq (by omega)
    obtain ⟨hsu, hse, _⟩ := span hpos
    have hlen0 : row.send_buffer.len.val = 0 := by
      rcases (rows.syn_una_iss_sync at_ row slot four).2 hu with h | h | h | h
      · have h0 := (flags.synSent_only h).1
        rw [h0] at hpos
        simp at hpos
      · have h0 := flags.synRecv_no_text h
        rw [h0] at hpos
        simp at hpos
      · rw [matched.syn_unacked_no_text four hu h]; rfl
      · rw [reads.closing_no_text h hu]; rfl
    omega
  have log : entries (TcpLayerTopFrame.Inc.appendOwn inc [.entry (.sent tx more)]).log =
      entries inc.log ++ [.sent tx more] := by
    rw [TcpLayerTopFrame.appendOwn_entries]
    rfl
  -- The room of the send window before and after the send.
  have room : row.send.max.val - row.send.una.val ≤ 1073741826 := span_of_room connected.send_room
  obtain ⟨endSeq, cursor⟩ := TcpLayerTopTimersBurstSent.sent_cursor _ _ _ _ now row after built run
  have roomAfter : max row.send.max.val (built.plan.seq.val + built.plan.text.val +
      (sentHasSyn built.plan).val + (sentHasFin built.plan).val) - row.send.una.val ≤
      1073741826 := by
    have endVal := cursor.end_val
    rw [← sentHasSyn_mask, ← sentHasFin_mask] at endVal
    have maxVal : after.send.max.val = max endSeq.val row.send.max.val := cursor.max_val
    have unaEq : after.send.una.val = row.send.una.val := congrArg UScalar.val cursor.una
    omega
  -- The text of the plan fits the MSS (`PlanOk`).
  have fits : built.plan.text.val ≤ row.agreed.send_mss.val := by
    by_cases text : 0 < built.plan.text.val
    · obtain ⟨source, sourceEq, _, sourcePlan⟩ := ready.plan_source (Or.inl text)
      have sendEq : source.incarnation.send = row.incarnation.send := by
        have e := congrArg (fun r : conn.Conn Bf Rn => r.incarnation.send) sourceEq
        exact e
      have resendEq : source.incarnation.resend = row.incarnation.resend := by
        have e := congrArg (fun r : conn.Conn Bf Rn => r.incarnation.resend) sourceEq
        exact e
      have sackEq : source.sacked = row.sacked := by
        have e := congrArg (fun r : conn.Conn Bf Rn => r.sacked) sourceEq
        exact e
      have agreedEq : source.incarnation.agreed = row.incarnation.agreed := by
        have e := congrArg (fun r : conn.Conn Bf Rn => r.incarnation.agreed) sourceEq
        exact e
      have lost := TcpLayerTopInv.hlost_of_rowsInv rows slot
      have planOk := TcpLayerSegmentOut.plan_ok _ _ _ _ source built.plan (sendEq ▸ ready.next_max) sourcePlan
        (fun lostOwed => by
          rw [resendEq] at lostOwed
          rw [sackEq, sendEq]
          exact lost lostOwed)
      unfold TcpLayerSegmentOut.PlanOk TcpLayerSegmentOut.LimitedTransmitPlan at planOk
      rw [sendEq, agreedEq] at planOk
      change built.plan.text.val ≤ row.incarnation.agreed.send_mss.val
      rcases planOk with ⟨-, h0 | ⟨-, h1⟩ | ⟨-, -, -, -, -, h1, -⟩⟩ | ⟨-, h0⟩ |
          ⟨-, -, h1, -⟩ | ⟨-, h0, -⟩
      all_goals omega
    · omega
  -- Where a SYN and a FIN of the plan go.
  have synAt : built.plan.flags.val.testBit 1 = true →
      built.plan.seq.val = row.send.iss.val := fun syn =>
    congrArg UScalar.val (flags.syn_at_iss syn).1
  have seqLo : (0 < built.plan.text.val ∨ built.plan.flags.val.testBit 1 = true ∨
      built.plan.flags.val.testBit 0 = true) → row.send.una.val ≤ built.plan.seq.val := by
    rintro (text | syn | fin)
    · exact (span text).1
    · have atIss := synAt syn
      rcases flags.syn_only_at_unacked syn with synSent | nextIss
      · have same := (rows.syn_una_iss_sync at_ row slot four).1 (Or.inl synSent)
        have value := congrArg UScalar.val same
        omega
      · have value := congrArg UScalar.val nextIss
        change row.send.una.val ≤ row.send.next.val at unaNext
        change row.send.next.val = row.send.iss.val at value
        omega
    · exact (finOk fin).2.2.1
  have finQueued : built.plan.flags.val.testBit 0 = true →
      textStart row + row.send_buffer.len.val ≤ built.plan.seq.val + built.plan.text.val := by
    intro fin
    obtain ⟨finSome, _, _, unaEnd, _⟩ := finOk fin
    by_cases acked : row.send.iss.val < row.send.una.val
    · unfold textStart
      change row.send.una.val + row.send_buffer.len.val ≤ _ at unaEnd
      omega
    · have unaIss : row.send.una = row.send.iss := UScalar.eq_of_val_eq (by omega)
      have empty : row.send_buffer.len.val = 0 := by
        rcases (rows.syn_una_iss_sync at_ row slot four).2 unaIss with h | h | h | h
        · have none := (flags.synSent_only h).2.1
          rw [none] at fin
          cases fin
        · rw [flags.synRecv_fin_empty h fin]
          rfl
        · rw [matched.syn_unacked_no_text four unaIss h]
          rfl
        · rw [reads.closing_no_text h unaIss]
          rfl
      have past : row.send.iss.val + 1 ≤ built.plan.seq.val + built.plan.text.val := by
        change row.send.una.val ≤ row.send.next.val at unaNext
        cases sent : row.incarnation.send.fin with
        | None => exact absurd sent finSome
        | Queued =>
          obtain ⟨atNext, moved⟩ := flags.fin_queued_at_next fin sent
          have seqVal := congrArg UScalar.val atNext
          have nextNe : row.send.next.val ≠ row.send.iss.val := fun same =>
            moved (UScalar.eq_of_val_eq same)
          change built.plan.seq.val = row.send.next.val at seqVal
          omega
        | Sent at0 =>
          rcases flags.fin_sent_fresh fin at0 sent with atFin | ⟨atNext, moved⟩
          · have pastIss := (reads.fin_past_iss four at0 sent).1
            omega
          · have seqVal := congrArg UScalar.val atNext
            have nextNe : row.send.next.val ≠ row.send.iss.val := fun same =>
              moved (UScalar.eq_of_val_eq same)
            change built.plan.seq.val = row.send.next.val at seqVal
            omega
      unfold textStart
      omega
  have finSent : ∀ at_ : U64, row.send.fin = .Sent at_ → row.send.una.val ≤ at_.val →
      at_.val = textStart row + row.send_buffer.len.val ∧ at_.val < row.send.max.val :=
    fun at0 sent low => ⟨(connected.fin_sent at0 sent).1 low, (reads.fin_past_iss four at0 sent).2⟩
  -- A FIN that goes again goes at its own position, the end of the queue.
  have finSame : built.plan.flags.val.testBit 0 = true → ∀ at_ : U64, row.send.fin = .Sent at_ →
      row.send.una.val ≤ at_.val → at_.val = built.plan.seq.val + built.plan.text.val := by
    intro fin at0 sent low
    rcases flags.fin_sent_at_ge fin at0 sent with same | past
    · exact same.symm
    rcases flags.fin_sent_fresh fin at0 sent with same | ⟨atNext, _⟩
    · exact same.symm
    have atEnd := (finSent at0 sent low).1
    have queued := finQueued fin
    have seqVal := congrArg UScalar.val atNext
    have start : row.send.una.val ≤ textStart row := Nat.le_max_left _ _
    have last := (finOk fin).2.2.2.2
    change _ → _ ≤ row.send.una.val + _ at last
    omega
  -- A segment with text carries the Timestamps option when Timestamps are agreed.
  have header : 0 < built.plan.text.val → flightDataHeaderLen inc.agreed ≤ built.header.val := by
    intro text
    have notSynSent : row.state ≠ .SynSent := fun synSent => by
      have none := (flags.synSent_only synSent).1
      rw [none] at text
      exact absurd text (by decide)
    obtain ⟨_, _, _, tsOk, _⟩ := matched.agreed_sync four notSynSent
    have least := built_header_ge ready.cold_tx_sound ready.tx_ok ready.built_ok
    unfold flightDataHeaderLen
    cases stamps : row.incarnation.agreed.stamps with
    | On =>
      have agreedTs : inc.agreed.tsOk = true := by
        rw [tsOk]
        change (match row.incarnation.agreed.stamps with | .On => true | .Off => false) = true
        rw [stamps]
      rw [stamps] at least
      simp only [agreedTs, ↓reduceIte]
      exact least
    | Off =>
      have agreedTs : inc.agreed.tsOk = false := by
        rw [tsOk]
        change (match row.incarnation.agreed.stamps with | .On => true | .Off => false) = false
        rw [stamps]
      rw [stamps] at least
      simp only [agreedTs, Bool.false_eq_true, ↓reduceIte]
      exact least
  -- The log's send state before and after the segment.
  have sync : row.send.iss.val < row.send.max.val →
      (sndState inc.agreed (proj (entries inc.log))).una = UInt32.ofNat row.send.una.val ∧
      (sndState inc.agreed (proj (entries inc.log))).nxt = UInt32.ofNat row.send.max.val := by
    intro sent
    obtain ⟨_, una, nxt, _⟩ := matched.snd_sync four sent
    exact ⟨una, nxt⟩
  have unsentSyn : row.send.max.val ≤ row.send.iss.val →
      (sndState inc.agreed (proj (entries inc.log))).synAcked = false := by
    intro unsent
    have unaMax := ready.una_max
    have equal : row.send.max.val = row.send.iss.val := by omega
    exact TcpProtoSpec.sndState_synAcked_false_of_ourSyns_nil _ _
      (matched.unsent_syn_no_syns four equal).1
  have outstanding : ∀ pos, after.send.una.val ≤ pos → pos < after.send.max.val →
      TcpProtoSpec.outstanding
        (sndState inc.agreed (proj (entries inc.log ++ [.sent tx more])))
        (UInt32.ofNat pos) = true := by
    intro pos low high
    have sent : after.send.iss.val < after.send.max.val := by omega
    have state := matchedAfter.snd_sync afterFour sent
    dsimp only at state
    have proto : (TcpLayerTopFrame.Inc.appendOwn inc [.entry (.sent tx more)]).proto =
        proj (entries inc.log ++ [.sent tx more]) := by
      change proj (entries (TcpLayerTopFrame.Inc.appendOwn inc [.entry (.sent tx more)]).log) = _
      rw [log]
    rw [proto] at state
    obtain ⟨iss, una, nxt, _⟩ := state
    exact TcpLayerTopDataProcPos.outstanding_of_lifted iss una nxt (by omega) low high
  rw [log]
  exact old.after_emit wf ready span room roomAfter fits seqLo synAt textAcked finQueued
    finSent finSame run time rst seqEq dataLen synBit finBit bytes header sync unsentSyn outstanding

end TcpLayerPathRetry
