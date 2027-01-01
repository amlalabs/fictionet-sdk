import TcpLayer.Lemmas.Arrive.ArriveRfc.OpenGeneral

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace TcpLayerArrive


open TcpLayerAcceptable (lifted dist at_next in_win layerOk layerOk_eq and_low sub0_spec
  lift_seq_spec acceptable_spec ok_of_spec)

/-- Octets of the translation as the spec's octets. -/
local notation "⟪" l "⟫" => List.map (fun b : U8 => UInt8.ofNat (UScalar.val b)) l

/-- The IP layer of the translation as the spec's. -/
local notation "net⟦" n "⟧" => (match n with
  | fictionet_proto_tcp.segment.Network.V4 s d => TcpProtoSpec.Network.ipv4 (UScalar.bv s) (UScalar.bv d)
  | fictionet_proto_tcp.segment.Network.V6 s d => TcpProtoSpec.Network.ipv6 (UScalar.bv s) (UScalar.bv d))

/-- What `rfc/tcp`'s decoding of the octets and the translation's say of
each other. -/


theorem decode_facts (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8)
    (s : TcpProtoSpec.Segment) (d : fictionet_proto_tcp.segment.Decoded)
    (hdec : TcpProtoSpec.decode net⟦net⟧ ⟪bytes.val⟫ = .ok s)
    (hd : fictionet_proto_tcp.segment.decode net bytes = ok (.Ok d)) :
    s.header.seq = UInt32.ofNat d.fields.sequence.val ∧
      s.header.ack = UInt32.ofNat d.fields.acknowledgment.val ∧
      s.header.flags = TcpProtoSpec.Flags.ofNat d.fields.flags.val ∧
      s.data.length = bytes.length - 4 * d.fields.data_offset.val ∧
      4 * d.fields.data_offset.val ≤ bytes.length ∧ bytes.length ≤ 65535 ∧
      d.options.timestamps.map (fun t => (UInt32.ofNat t.value.val, UInt32.ofNat t.echo.val)) =
        s.tsValues.head? := by
  have hl := decode_ok_len _ _ s hdec
  have hbl : (⟪bytes.val⟫).length = bytes.length := by simp
  obtain ⟨res, hres, hm⟩ := TcpSegmentRfc.decode_rfc net bytes
  rw [hd] at hres
  have hr := ok_inj hres
  subst hr
  revert hm
  cases net <;> dsimp only at hdec ⊢ <;> rw [hdec] <;> intro hm
  all_goals
    obtain ⟨hh, hdata, -, -, -, -, hts, -⟩ := hm
    have hoffv : s.header.dataOffset = d.fields.data_offset.val := by rw [hh]
    refine ⟨by rw [hh], by rw [hh], by rw [hh], by rw [hdata]; simp, ?_, by omega, hts⟩
    rw [← hoffv]; omega

/-- `paws_rejects_fields` on the row `x` and segment flags/timestamps. -/

local macro "resetStateFor(" row:term ")" : term =>
  `(if (match (conn.Conn.incarnation $row).state with | .SynReceived => true | _ => false) &&
         ((match (conn.Conn.incarnation $row).opened with | .Active => false | .Passive => true) &&
          (match (conn.Conn.incarnation $row).send.fin with | .None => true | .Queued | .Sent _ => false))
       then conn.State.Listen else conn.State.Closed)

section resets
variable {B E : Type} (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8)) (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- A reset returns a passive SYN-RECEIVED row to LISTEN while no FIN is queued or sent. -/
def resetStateAfter (c : conn.Conn B E) : conn.State := resetStateFor(c)

private theorem resetStateAfter_eq {B E : Type} (c : conn.Conn B E) :
    resetStateAfter c = ArriveRfcInternal.resetStateAfter c := by
  unfold resetStateAfter ArriveRfcInternal.resetStateAfter
  cases c.incarnation.state <;> cases c.incarnation.opened <;> cases c.incarnation.send.fin <;> rfl

theorem reset_state (y d : conn.Conn B E) (h : arrive.Conn.reset iR iM eR eM y = ok d) :
    d.incarnation.state = resetStateAfter y := by
  rw [resetStateAfter_eq]; exact ArriveRfcInternal.reset_state iR iM eR eM y d h

/-- The second check: a reset at RCV.NXT is taken, one elsewhere is
answered with a challenge ACK. -/
theorem arrive_reset_eq (y d : conn.Conn B E) (seq : U32)
    (hB : 4294967296 ≤ y.incarnation.recv.next.val) (hB2 : y.incarnation.recv.next.val < 2 ^ 62)
    (hW : y.incarnation.recv.edge.val - y.incarnation.recv.next.val ≤ 1073741824)
    (h : arrive.Conn.arrive_reset iR iM eR eM y seq = ok d) :
    let rcvNxt := UInt32.ofNat y.incarnation.recv.next.val
    let rcvWnd := y.incarnation.recv.edge.val - y.incarnation.recv.next.val
    (seq.val = y.incarnation.recv.next.val % 4294967296 →
      d.incarnation.state = resetStateAfter y) ∧
    (seq.val ≠ y.incarnation.recv.next.val % 4294967296 →
      TcpProtoSpec.rstInCurrentWindow 0 rcvWnd ((UInt32.ofNat seq.val - rcvNxt).toNat : Int) →
      ∃ c1, conn.Conn.owe_challenge_ack iR iM eR eM y = ok c1 ∧
        d = if c1.incarnation.ack_owed then { c1 with owes := true } else c1) ∧
    (seq.val ≠ y.incarnation.recv.next.val % 4294967296 →
      ¬ TcpProtoSpec.rstInCurrentWindow 0 rcvWnd ((UInt32.ofNat seq.val - rcvNxt).toNat : Int) →
      d = y) := by
  intro rcvNxt rcvWnd
  simpa only [resetStateAfter_eq] using ArriveRfcInternal.arrive_reset_eq iR iM eR eM y d seq hB hB2 hW h

end resets

theorem arrive_open_general_rfc {B E : Type} (iR : core.convert.AsRef B (Slice U8))
    (iM : core.convert.AsMut B (Slice U8)) (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8)
    (s : TcpProtoSpec.Segment) (d : fictionet_proto_tcp.segment.Decoded) (sg : arrive.Seg)
    (reply : arrive.Reply) (c' : conn.Conn B E)
    (hdec : TcpProtoSpec.decode net⟦net⟧ ⟪bytes.val⟫ = .ok s)
    (hd : fictionet_proto_tcp.segment.decode net bytes = ok (.Ok d))
    (hsg : arrive.seg_of d (Slice.len bytes) = ok sg)
    (hB : 4294967296 ≤ c.incarnation.recv.next.val) (hB2 : c.incarnation.recv.next.val < 2 ^ 62)
    (hW : c.incarnation.recv.edge.val - c.incarnation.recv.next.val ≤ 1073741824)
    (hU : 4294967296 ≤ c.incarnation.send.una.val) (hU2 : c.incarnation.send.una.val < 2 ^ 62)
    (hN : c.incarnation.send.una.val ≤ c.incarnation.send.max.val) (hN2 : c.incarnation.send.max.val ≤ c.incarnation.send.una.val + 1073741824)
    (hM : c.incarnation.send.max_window.val < 1073741824)
    (hsent : c.incarnation.state = .SynReceived → c.incarnation.send.max ≠ c.incarnation.send.iss)
    (hI : c.incarnation.send.iss.val ≤ c.incarnation.send.una.val)
    (hR : c.incarnation.state ≠ .TimeWait → c.incarnation.state ≠ .Closed →
      ∃ octets, iR.as_ref c.recv_buffer.storage = ok octets ∧ octets.length = c.recv_buffer.size.val)
    (h : arrive.Conn.arrive_open_general iR iM eR eM c sg bytes = ok (reply, c')) :
    let rcvNxt := UInt32.ofNat c.incarnation.recv.next.val
    let rcvWnd := c.incarnation.recv.edge.val - c.incarnation.recv.next.val
    let negotiated : Bool := match c.incarnation.agreed.stamps with | .On => true | .Off => false
    let tsVal : Option UInt32 := if negotiated then s.tsValues.head?.map (·.1) else none
    let ts : TcpProtoSpec.TsState :=
      { tsRecent := UInt32.ofNat c.incarnation.ts_recent.val,
        tsRecentValid := decide (c.now.val - c.incarnation.recv_cold.ts_recent_at.val ≤ TcpProtoSpec.tsIdleLimitMs),
        lastAckSent := UInt32.ofNat c.incarnation.last_ack_sent.val }
    let verdict := (TcpProtoSpec.paws ts s tsVal (TcpProtoSpec.acceptableWith true true rcvNxt rcvWnd s)).1
    let f := s.header.flags
    let una := UInt32.ofNat c.incarnation.send.una.val
    let nxt := UInt32.ofNat c.incarnation.send.max.val
    let synReceived : Bool := match c.incarnation.state with | .SynReceived => true | _ => false
    let skip := (rcvNxt - s.firstDataSeq).toNat
    let cap : Nat := if c.early.len ≠ 0#usize ∧ c.incarnation.recv.next.val ≤ c.incarnation.recv_cold.early_fin.val
      then c.incarnation.recv_cold.early_fin.val - c.incarnation.recv.next.val else s.data.length - skip
    let pacedNow : Bool :=
      decide (c.incarnation.recv_cold.invalid_ack_at.val ≤ c.now.val ∧
        c.now.val - c.incarnation.recv_cold.invalid_ack_at.val < conn.INVALID_RATELIMIT_MS.val)
    let synPaced : Bool := match c.incarnation.state with
      | .TimeWait => false
      | _ => true
    let oowPaceable : Bool := (f.syn && synPaced) || (s.data.isEmpty && !f.syn && !f.fin)
    let oowPaced : Bool := oowPaceable && pacedNow
    let cPacedOow : conn.Conn B E :=
      if oowPaceable && !pacedNow then { c with incarnation.recv_cold.invalid_ack_at := c.now } else c
    let challenge : conn.Conn B E :=
      if oowPaced then cPacedOow else { cPacedOow with incarnation.ack_owed := true, owes := true }
    let ackPaceable : Bool := s.data.isEmpty && !f.syn && !f.fin
    let ackPaced : Bool := ackPaceable && pacedNow
    let cPacedAck : conn.Conn B E :=
      if ackPaceable && !pacedNow then { c with incarnation.recv_cold.invalid_ack_at := c.now } else c
    let rejected : Result (conn.Conn B E) :=
      if verdict = .outsideWindow ∧ oowPaced = false ∧
          sg.flags &&& (arrive.SYN ||| arrive.ACK) = (arrive.SYN ||| arrive.ACK) then
        arrive.Conn.crossing_syn_ack_arrived iR iM eR eM challenge sg
      else ok challenge
    let resetState : conn.State := resetStateAfter c
    let restart : Prop := c.incarnation.state = .TimeWait ∧
      ¬ (ts.tsRecentValid = true ∧ ∃ v, tsVal = some v ∧ TcpProtoSpec.lt32 v ts.tsRecent = true) ∧ f.fin = true ∧
      f.syn = false ∧ c.incarnation.recv.fin = true ∧
      s.header.seq + UInt32.ofNat s.data.length + 1 = rcvNxt
    let zwAllow : Prop := rcvWnd = 0 ∧ f.syn = false ∧
      ((s.header.seq = rcvNxt ∧ (f.ack = true ∨ f.urg = true)) ∨
        (s.header.seq = rcvNxt + 1 ∧ f.ack = true)) ∧
      ¬ (ts.tsRecentValid = true ∧ ∃ v, tsVal = some v ∧ TcpProtoSpec.lt32 v ts.tsRecent = true)
    let oldSyn : Prop := f.syn = true ∧ TcpProtoSpec.lt32 s.header.seq rcvNxt = true ∧
      c.incarnation.state = .SynReceived ∧ c.incarnation.opened = .Passive ∧
      c.incarnation.send.fin = .None
    let firstSyn : Prop := f.ack = false ∧
      seq.lift_seq c.incarnation.recv.next sg.seq = ok c.incarnation.recv.irs
    let pastR1 : Bool :=
      decide (conn.R1_RETRANSMISSIONS.val ≤ c.incarnation.retrans.retransmissions.val)
    let heard : Result (conn.Conn B E) := if f.ece && f.cwr then ok c
      else conn.Conn.refresh_cold_mask iR iM eR eM
        { c with incarnation.agreed.ecn := .Off, incarnation.ecn.ece_owed := false }
    let again (row : conn.Conn B E) : conn.Conn B E := { row with
      owes := true
      incarnation.recv_cold.invalid_ack_at := c.now
      incarnation.send.next := c.incarnation.send.iss }
    let synAckAgain : Prop := ∃ row, heard = ok row ∧
      if pacedNow then reply = .None ∧ c' = row
      else reply = (if pastR1 then .Advise else .None) ∧
        ∃ timed, (c.incarnation.idle = .On → alive.Conn.arm_idle iR iM eR eM (again row) = ok timed) ∧
          (c.incarnation.idle = .Off → timed = again row) ∧
        c' = { timed with
          incarnation.retrans.negative_advice_owed :=
            pastR1 || c.incarnation.retrans.negative_advice_owed }
    TcpProtoSpec.PawsTsInput negotiated s tsVal ∧
    (verdict ≠ .accept → f.rst = false → ¬ zwAllow →
      (restart → reply = .None ∧ conn.Conn.enter_time_wait iR iM eR eM challenge c.now = ok c') ∧
      (¬ restart → (reply = .None ∧ rejected = ok c') ∨
        ∃ lifted, seq.lift_seq c.incarnation.recv.next sg.seq = ok lifted ∧
          arrive.Conn.retry_passive_syn iR iM eR eM c sg lifted false false = ok (some reply, c'))) ∧
    (f.rst = true → reply = .None ∧
      (s.header.seq = rcvNxt → c'.incarnation.state = resetState) ∧
      (s.header.seq ≠ rcvNxt →
        TcpProtoSpec.rstInCurrentWindow 0 rcvWnd ((s.header.seq - rcvNxt).toNat : Int) →
        ∃ c1, conn.Conn.owe_challenge_ack iR iM eR eM c = ok c1 ∧
          c' = if c1.incarnation.ack_owed then { c1 with owes := true } else c1) ∧
      (s.header.seq ≠ rcvNxt →
        ¬ TcpProtoSpec.rstInCurrentWindow 0 rcvWnd ((s.header.seq - rcvNxt).toNat : Int) →
        c' = c)) ∧
    (f.rst = false → f.syn = true →
      ¬ (c.incarnation.state = .SynReceived ∧ (c.incarnation.opened = .Passive ∧ c.incarnation.send.fin = .None)) →
      reply = .None ∧
        (verdict ≠ .accept → rejected = ok c') ∧
        (verdict = .accept →
          ∃ c1, conn.Conn.owe_challenge_ack iR iM eR eM c = ok c1 ∧
            (if c1.incarnation.ack_owed then
               (if (TcpProtoSpec.Flags.ofNat sg.flags.val).ack then
                  (do let c2 ← arrive.Conn.crossing_syn_ack_arrived iR iM eR eM c1 sg; ok { c2 with owes := true })
                else ok { c1 with owes := true })
             else ok c1) = ok c')) ∧
    (verdict = .accept → f.rst = false → f.syn = true → c.incarnation.state = .SynReceived →
      (c.incarnation.opened = .Passive ∧ c.incarnation.send.fin = .None) →
      TcpProtoSpec.le32 rcvNxt s.header.seq = true →
      (firstSyn → synAckAgain) ∧
      (¬ firstSyn → reply = .None ∧ c'.incarnation.state = resetState)) ∧
    (verdict = .accept → f.rst = false → f.syn = false → f.ack = false →
      reply = .None ∧ c' = c) ∧
    (verdict = .accept → f.rst = false → oldSyn → f.ack = false →
      (firstSyn → synAckAgain) ∧ (¬ firstSyn → reply = .None ∧ c' = c)) ∧
    (verdict = .accept → f.rst = false → (f.syn = false ∨ oldSyn) → f.ack = true →
      TcpProtoSpec.ackAction true synReceived checkUna⟦c, synReceived⟧ nxt reachOf⟦c, synReceived⟧ s.header.ack = .replyAck →
      reply = .None ∧
        c' = if ackPaced then
          { cPacedAck with owes := cPacedAck.incarnation.ack_owed || cPacedAck.owes }
        else
          { cPacedAck with incarnation.ack_owed := true, owes := true }) ∧
    (verdict = .accept → f.rst = false → (f.syn = false ∨ oldSyn) → f.ack = true →
      c.incarnation.state = .SynReceived →
      TcpProtoSpec.ackAction true true una nxt reachOf⟦c, true⟧ s.header.ack = .replyRst →
      (∃ a, reply = .Reset a ∧ UInt32.ofNat a.val = s.header.ack) ∧
        c' = { c with owes := c.incarnation.ack_owed || c.owes }) ∧
    (verdict = .accept → f.rst = false → (f.syn = false ∨ oldSyn) → f.ack = true →
      (c.incarnation.state = .SynReceived ∨ c.incarnation.state = .Established ∨ c.incarnation.state = .FinWait1 ∨
        c.incarnation.state = .FinWait2) →
      TcpProtoSpec.ackAction true synReceived checkUna⟦c, synReceived⟧ nxt reachOf⟦c, synReceived⟧ s.header.ack = .process →
      TcpProtoSpec.le32 s.header.seq rcvNxt = true → skip < s.data.length →
      ∃ st, iR.as_ref c.recv_buffer.storage = ok st ∧
        ∀ y : U64, y.val = c.incarnation.recv.next.val +
            min (min (min (s.data.length - skip) rcvWnd) (st.length - c.recv_buffer.len.val)) cap →
        let finHere := f.fin = true ∧
          min (min (min (s.data.length - skip) rcvWnd) (st.length - c.recv_buffer.len.val)) cap =
            s.data.length - skip ∧
          y.val < c.incarnation.recv.edge.val
        ∃ en : U64, (c.early.len = 0#usize ∨ finHere → en = y) ∧
          (c.early.len ≠ 0#usize → ¬ finHere →
            ∃ r, assemble.Runs.reached eR eM c.early y = ok (en, r)) ∧
          c'.incarnation.recv.next.val = max en.val y.val +
            (if (finHere ∨ (c.early.len ≠ 0#usize ∧ ¬ finHere ∧ en = c.incarnation.recv_cold.early_fin ∧
                en.val < c.incarnation.recv.edge.val)) ∧ c.incarnation.recv.fin = false then 1 else 0)) := by
  rw [resetStateAfter_eq]
  exact ArriveRfcInternal.arrive_open_general_rfc iR iM eR eM c net bytes s d sg reply c'
    (by cases net <;> exact hdec) hd hsg hB hB2 hW hU hU2 hN hN2 hM hsent hI hR h

/-- RFC 9293 section 3.10.7.4 with RFC 7323 section 5.3 and RFC 5961, for
the octets `bytes` that `rfc/tcp` decodes to the segment `s`, decoded by the
translation (`hd`, `hsg`: the steps `Tcp::take` takes) and taken by a row
`c` in SYN-RECEIVED or a synchronized state (`h`, a step that completes; the
theorem does not prove it never panics). With `verdict` the PAWS and
acceptability verdict of `rfc/tcp` (TS.Recent valid, the TSval the first
Timestamps option when timestamps were agreed, Table 6 at RCV.NXT and
RCV.WND):

* the TSval read is one `PawsTsInput` allows;
* the receive-window refusal owes an ACK and can finish timestamp negotiation
  for a qualifying crossing SYN,ACK. In TIME-WAIT, the peer's FIN again
  (FIN, no SYN, the FIN already taken, and SEG.SEQ + SEG.LEN - 1 just before
  RCV.NXT) restarts the 2 MSL timer if PAWS allows it;
* an accepted reset at RCV.NXT is taken (CLOSED, or LISTEN from a passive
  SYN-RECEIVED the user has not closed); one elsewhere is answered with a challenge ACK; for a reset
  with no text (SEG.LEN = 0) this is RFC 5961 section 3.2 as `rfc/tcp`
  states it, the silent drop outside the current window included;
* a SYN, other than in a passive SYN-RECEIVED the user has not closed, is
  answered with a challenge ACK whatever its sequence number (RFC 5961
  section 4); in a passive SYN-RECEIVED the user has not closed an accepted
  SYN at or past RCV.NXT returns the row to LISTEN;
* an accepted old SYN there (below RCV.NXT) is trimmed (section 3.10.7.4: "including SYN and
  FIN"): without ACK it is dropped, its ACK is judged and its text is taken like any other
  segment's, from one past its SYN;
* the opening SYN again (at IRS, no ACK) turns ECN off unless it carries both ECE and CWR
  (RFC 3168 section 6.1.1.1), and is answered with our SYN,ACK, sent again from ISS at most
  once in the pace of invalid ACKs, its idle timer armed again where the row keeps one, with the
  advice of R1 when it is reached
  (`rfc/tcp/DEVIATIONS.md`, "Early SYN,ACK resend after a duplicate passive SYN");
* an accepted segment without SYN and ACK is dropped;
* in a synchronized state an ACK `ackAction` (with mitigation) answers with
  an ACK is dropped and answered with an ACK; in SYN-RECEIVED one it answers
  with a reset gets `<SEQ=SEG.ACK><CTL=RST>`;
* an ACK `ackAction` processes, in a state that takes text, with text at or
  before RCV.NXT reaching past it: RCV.NXT moves on by the octets taken
  (as many as the text past RCV.NXT, RCV.WND, the receive buffer's room and
  a FIN kept ahead of RCV.NXT allow), over the early text they reach
  (`Runs::reached`), and by one for a FIN when the whole text was taken or
  when RCV.NXT then ends at the kept FIN (RFC 9293 section 3.10.7.4,
  SHLD-31).

Hypotheses, each true of every reachable row: RCV.NXT and SND.UNA are
positions lifted into `[2^32, 2^62)` (`seq.rs`: they start at `CYCLE` plus
the ISN and the row aborts before `LIMIT = 2^62`); RCV.WND is at most
`2^30` and MAX.SND.WND below `2^30` (a window field shifted by at most 14,
RFC 7323 section 2.3); SND.UNA ≤ SND.NXT ≤ SND.UNA + 2^30 (no more than a
window, the SYN and FIN outstanding), SND.NXT being the highest position
sent (`send.max`, rfc/tcp's SND.NXT; `send.next` is where the row resends
from); ISS ≤ SND.UNA (`SlotWf.iss_le_una`), and ISS < SND.UNA in ESTABLISHED,
which a row enters only once its SYN is acknowledged
(`TcpLayerTopDataGeneralPredictedStep.syn_acked_of_rows`, of every row that
calls reach). The statement is false without the last one, for a row no call
makes (`TcpLayerAcceptance.established_unacked_takes_text`).

`hR`, that the storage of `c` is as long as its size says, holds of every row that
calls reach: `TcpLayerAcceptance.arrive_rfc_of_calls` is this theorem without it. -/
theorem arrive_rfc {B E : Type} (iR : core.convert.AsRef B (Slice U8))
    (iM : core.convert.AsMut B (Slice U8)) (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E)
    (hR : c.incarnation.state ≠ .TimeWait → c.incarnation.state ≠ .Closed →
      ∃ octets, iR.as_ref c.recv_buffer.storage = ok octets ∧ octets.length = c.recv_buffer.size.val)
    (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8)
    (s : TcpProtoSpec.Segment) (d : fictionet_proto_tcp.segment.Decoded) (sg : arrive.Seg)
    (reply : arrive.Reply) (c' : conn.Conn B E)
    (hdec : TcpProtoSpec.decode net⟦net⟧ ⟪bytes.val⟫ = .ok s)
    (hd : fictionet_proto_tcp.segment.decode net bytes = ok (.Ok d))
    (hsg : arrive.seg_of d (Slice.len bytes) = ok sg)
    (hB : 4294967296 ≤ c.incarnation.recv.next.val) (hB2 : c.incarnation.recv.next.val < 2 ^ 62)
    (hW : c.incarnation.recv.edge.val - c.incarnation.recv.next.val ≤ 1073741824)
    (hU : 4294967296 ≤ c.incarnation.send.una.val) (hU2 : c.incarnation.send.una.val < 2 ^ 62)
    (hN : c.incarnation.send.una.val ≤ c.incarnation.send.max.val) (hN2 : c.incarnation.send.max.val ≤ c.incarnation.send.una.val + 1073741824)
    (hM : c.incarnation.send.max_window.val < 1073741824)
    (hsent : c.incarnation.state = .SynReceived → c.incarnation.send.max ≠ c.incarnation.send.iss)
    (hI : c.incarnation.send.iss.val ≤ c.incarnation.send.una.val)
    (hE : c.incarnation.state = .Established → c.incarnation.send.iss.val < c.incarnation.send.una.val)
    (h : arrive.Conn.arrive_open iR iM eR eM c sg bytes = ok (reply, c')) :
    let rcvNxt := UInt32.ofNat c.incarnation.recv.next.val
    let rcvWnd := c.incarnation.recv.edge.val - c.incarnation.recv.next.val
    let negotiated : Bool := match c.incarnation.agreed.stamps with | .On => true | .Off => false
    let tsVal : Option UInt32 := if negotiated then s.tsValues.head?.map (·.1) else none
    let ts : TcpProtoSpec.TsState :=
      { tsRecent := UInt32.ofNat c.incarnation.ts_recent.val,
        tsRecentValid := decide (c.now.val - c.incarnation.recv_cold.ts_recent_at.val ≤ TcpProtoSpec.tsIdleLimitMs),
        lastAckSent := UInt32.ofNat c.incarnation.last_ack_sent.val }
    let verdict := (TcpProtoSpec.paws ts s tsVal (TcpProtoSpec.acceptableWith true true rcvNxt rcvWnd s)).1
    let f := s.header.flags
    let una := UInt32.ofNat c.incarnation.send.una.val
    let nxt := UInt32.ofNat c.incarnation.send.max.val
    let synReceived : Bool := match c.incarnation.state with | .SynReceived => true | _ => false
    let skip := (rcvNxt - s.firstDataSeq).toNat
    let cap : Nat := if c.early.len ≠ 0#usize ∧ c.incarnation.recv.next.val ≤ c.incarnation.recv_cold.early_fin.val
      then c.incarnation.recv_cold.early_fin.val - c.incarnation.recv.next.val else s.data.length - skip
    let pacedNow : Bool :=
      decide (c.incarnation.recv_cold.invalid_ack_at.val ≤ c.now.val ∧
        c.now.val - c.incarnation.recv_cold.invalid_ack_at.val < conn.INVALID_RATELIMIT_MS.val)
    let synPaced : Bool := match c.incarnation.state with
      | .TimeWait => false
      | _ => true
    let oowPaceable : Bool := (f.syn && synPaced) || (s.data.isEmpty && !f.syn && !f.fin)
    let oowPaced : Bool := oowPaceable && pacedNow
    let cPacedOow : conn.Conn B E :=
      if oowPaceable && !pacedNow then { c with incarnation.recv_cold.invalid_ack_at := c.now } else c
    let challenge : conn.Conn B E :=
      if oowPaced then cPacedOow else { cPacedOow with incarnation.ack_owed := true, owes := true }
    let ackPaceable : Bool := s.data.isEmpty && !f.syn && !f.fin
    let ackPaced : Bool := ackPaceable && pacedNow
    let cPacedAck : conn.Conn B E :=
      if ackPaceable && !pacedNow then { c with incarnation.recv_cold.invalid_ack_at := c.now } else c
    let rejected : Result (conn.Conn B E) :=
      if verdict = .outsideWindow ∧ oowPaced = false ∧
          sg.flags &&& (arrive.SYN ||| arrive.ACK) = (arrive.SYN ||| arrive.ACK) then
        arrive.Conn.crossing_syn_ack_arrived iR iM eR eM challenge sg
      else ok challenge
    let resetState : conn.State := resetStateFor(c)
    let restart : Prop := c.incarnation.state = .TimeWait ∧
      ¬ (ts.tsRecentValid = true ∧ ∃ v, tsVal = some v ∧ TcpProtoSpec.lt32 v ts.tsRecent = true) ∧ f.fin = true ∧
      f.syn = false ∧ c.incarnation.recv.fin = true ∧
      s.header.seq + UInt32.ofNat s.data.length + 1 = rcvNxt
    let zwAllow : Prop := rcvWnd = 0 ∧ f.syn = false ∧
      ((s.header.seq = rcvNxt ∧ (f.ack = true ∨ f.urg = true)) ∨
        (s.header.seq = rcvNxt + 1 ∧ f.ack = true)) ∧
      ¬ (ts.tsRecentValid = true ∧ ∃ v, tsVal = some v ∧ TcpProtoSpec.lt32 v ts.tsRecent = true)
    let oldSyn : Prop := f.syn = true ∧ TcpProtoSpec.lt32 s.header.seq rcvNxt = true ∧
      c.incarnation.state = .SynReceived ∧ c.incarnation.opened = .Passive ∧
      c.incarnation.send.fin = .None
    let firstSyn : Prop := f.ack = false ∧
      seq.lift_seq c.incarnation.recv.next sg.seq = ok c.incarnation.recv.irs
    let pastR1 : Bool :=
      decide (conn.R1_RETRANSMISSIONS.val ≤ c.incarnation.retrans.retransmissions.val)
    let heard : Result (conn.Conn B E) := if f.ece && f.cwr then ok c
      else conn.Conn.refresh_cold_mask iR iM eR eM
        { c with incarnation.agreed.ecn := .Off, incarnation.ecn.ece_owed := false }
    let again (row : conn.Conn B E) : conn.Conn B E := { row with
      owes := true
      incarnation.recv_cold.invalid_ack_at := c.now
      incarnation.send.next := c.incarnation.send.iss }
    let synAckAgain : Prop := ∃ row, heard = ok row ∧
      if pacedNow then reply = .None ∧ c' = row
      else reply = (if pastR1 then .Advise else .None) ∧
        ∃ timed, (c.incarnation.idle = .On → alive.Conn.arm_idle iR iM eR eM (again row) = ok timed) ∧
          (c.incarnation.idle = .Off → timed = again row) ∧
        c' = { timed with
          incarnation.retrans.negative_advice_owed :=
            pastR1 || c.incarnation.retrans.negative_advice_owed }
    TcpProtoSpec.PawsTsInput negotiated s tsVal ∧
    (verdict ≠ .accept → f.rst = false → ¬ zwAllow →
      (restart → reply = .None ∧ conn.Conn.enter_time_wait iR iM eR eM challenge c.now = ok c') ∧
      (¬ restart → (reply = .None ∧ rejected = ok c') ∨
        ∃ lifted, seq.lift_seq c.incarnation.recv.next sg.seq = ok lifted ∧
          arrive.Conn.retry_passive_syn iR iM eR eM c sg lifted false false = ok (some reply, c'))) ∧
    (f.rst = true → reply = .None ∧
      (s.header.seq = rcvNxt → c'.incarnation.state = resetState) ∧
      (s.header.seq ≠ rcvNxt →
        TcpProtoSpec.rstInCurrentWindow 0 rcvWnd ((s.header.seq - rcvNxt).toNat : Int) →
        ∃ c1, conn.Conn.owe_challenge_ack iR iM eR eM c = ok c1 ∧
          c' = if c1.incarnation.ack_owed then { c1 with owes := true } else c1) ∧
      (s.header.seq ≠ rcvNxt →
        ¬ TcpProtoSpec.rstInCurrentWindow 0 rcvWnd ((s.header.seq - rcvNxt).toNat : Int) →
        c' = c)) ∧
    (f.rst = false → f.syn = true →
      ¬ (c.incarnation.state = .SynReceived ∧ (c.incarnation.opened = .Passive ∧ c.incarnation.send.fin = .None)) →
      reply = .None ∧
        (verdict ≠ .accept → rejected = ok c') ∧
        (verdict = .accept →
          ∃ c1, conn.Conn.owe_challenge_ack iR iM eR eM c = ok c1 ∧
            (if c1.incarnation.ack_owed then
               (if (TcpProtoSpec.Flags.ofNat sg.flags.val).ack then
                  (do let c2 ← arrive.Conn.crossing_syn_ack_arrived iR iM eR eM c1 sg; ok { c2 with owes := true })
                else ok { c1 with owes := true })
             else ok c1) = ok c')) ∧
    (verdict = .accept → f.rst = false → f.syn = true → c.incarnation.state = .SynReceived →
      (c.incarnation.opened = .Passive ∧ c.incarnation.send.fin = .None) →
      TcpProtoSpec.le32 rcvNxt s.header.seq = true →
      (firstSyn → synAckAgain) ∧
      (¬ firstSyn → reply = .None ∧ c'.incarnation.state = resetState)) ∧
    (verdict = .accept → f.rst = false → f.syn = false → f.ack = false →
      reply = .None ∧ c' = c) ∧
    (verdict = .accept → f.rst = false → oldSyn → f.ack = false →
      (firstSyn → synAckAgain) ∧ (¬ firstSyn → reply = .None ∧ c' = c)) ∧
    (verdict = .accept → f.rst = false → (f.syn = false ∨ oldSyn) → f.ack = true →
      TcpProtoSpec.ackAction true synReceived checkUna⟦c, synReceived⟧ nxt reachOf⟦c, synReceived⟧ s.header.ack = .replyAck →
      reply = .None ∧
        c' = if ackPaced then
          { cPacedAck with owes := cPacedAck.incarnation.ack_owed || cPacedAck.owes }
        else
          { cPacedAck with incarnation.ack_owed := true, owes := true }) ∧
    (verdict = .accept → f.rst = false → (f.syn = false ∨ oldSyn) → f.ack = true →
      c.incarnation.state = .SynReceived →
      TcpProtoSpec.ackAction true true una nxt reachOf⟦c, true⟧ s.header.ack = .replyRst →
      (∃ a, reply = .Reset a ∧ UInt32.ofNat a.val = s.header.ack) ∧
        c' = { c with owes := c.incarnation.ack_owed || c.owes }) ∧
    (verdict = .accept → f.rst = false → (f.syn = false ∨ oldSyn) → f.ack = true →
      (c.incarnation.state = .SynReceived ∨ c.incarnation.state = .Established ∨ c.incarnation.state = .FinWait1 ∨
        c.incarnation.state = .FinWait2) →
      TcpProtoSpec.ackAction true synReceived checkUna⟦c, synReceived⟧ nxt reachOf⟦c, synReceived⟧ s.header.ack = .process →
      TcpProtoSpec.le32 s.header.seq rcvNxt = true → skip < s.data.length →
      ∃ st, iR.as_ref c.recv_buffer.storage = ok st ∧
        ∀ y : U64, y.val = c.incarnation.recv.next.val +
            min (min (min (s.data.length - skip) rcvWnd) (st.length - c.recv_buffer.len.val)) cap →
        let finHere := f.fin = true ∧
          min (min (min (s.data.length - skip) rcvWnd) (st.length - c.recv_buffer.len.val)) cap =
            s.data.length - skip ∧
          y.val < c.incarnation.recv.edge.val
        ∃ en : U64, (c.early.len = 0#usize ∨ finHere → en = y) ∧
          (c.early.len ≠ 0#usize → ¬ finHere →
            ∃ r, assemble.Runs.reached eR eM c.early y = ok (en, r)) ∧
          c'.incarnation.recv.next.val = max en.val y.val +
            (if (finHere ∨ (c.early.len ≠ 0#usize ∧ ¬ finHere ∧ en = c.incarnation.recv_cold.early_fin ∧
                en.val < c.incarnation.recv.edge.val)) ∧ c.incarnation.recv.fin = false then 1 else 0)) := by
  intro rcvNxt rcvWnd negotiated tsVal ts verdict f una nxt synReceived skip cap
    pacedNow synPaced oowPaceable oowPaced cPacedOow challenge ackPaceable ackPaced cPacedAck
    rejected resetState restart zwAllow oldSyn firstSyn pastR1 heard again synAckAgain
  unfold arrive.Conn.arrive_open at h
  obtain ⟨⟨s0, b0⟩, hsb0, h⟩ := bind_ok_inv h
  have hs0 : s0 = c.incarnation.state ∧ (b0 = true → c.incarnation.state = .Established) := by
    cases hc : c.incarnation.state <;> simp only [hc] at hsb0 <;>
      (have e := Prod.mk.inj (ok_inj hsb0);
       exact ⟨e.1.symm, fun hb => by first | rfl | exact absurd (e.2.trans hb) (by decide)⟩)
  obtain ⟨rfl, hb0_est⟩ := hs0
  simp only [uncurry_apply_pair, lift, bind_ok] at h
  obtain ⟨i5, hi5, hi5v⟩ := wire_val c.incarnation.recv.next
  rw [hi5, bind_ok] at h
  obtain ⟨⟨f0, b1⟩, hfb1, h⟩ := bind_ok_inv h
  have hf0 : f0 = c.incarnation.send.fin := by
    cases hc : c.incarnation.send.fin <;> simp only [hc] at hfb1 <;>
      exact (Prod.mk.inj (ok_inj hfb1)).1.symm
  obtain rfl := hf0
  simp only [uncurry_apply_pair] at h
  obtain ⟨⟨i6, b2⟩, hi6b2, h⟩ := bind_ok_inv h
  have hi6 : i6 = c.incarnation.idle := by
    cases hc : c.incarnation.idle <;> simp only [hc] at hi6b2 <;>
      exact (Prod.mk.inj (ok_inj hi6b2)).1.symm
  obtain rfl := hi6
  simp only [uncurry_apply_pair] at h
  obtain ⟨⟨s1, b4⟩, hs1b4, h⟩ := bind_ok_inv h
  have hs1_eq : s1 = c.incarnation.agreed.stamps ∧ b4 = negotiated := by
    cases hc : c.incarnation.agreed.stamps <;> simp only [hc] at hs1b4 <;>
      (have e := Prod.mk.inj (ok_inj hs1b4); exact ⟨e.1.symm, by simp [negotiated, hc, e.2]⟩)
  obtain ⟨rfl, rfl⟩ := hs1_eq
  have hrec : ({ c with incarnation.state := c.incarnation.state, incarnation.idle := c.incarnation.idle, incarnation.agreed := { c.incarnation.agreed with stamps := c.incarnation.agreed.stamps }, incarnation.send := { c.incarnation.send with fin := c.incarnation.send.fin } } : conn.Conn B E) = c := rfl
  simp only [uncurry_apply_pair, hrec] at h
  set P0 : Bool := (if (TcpProtoSpec.Flags.ofNat sg.flags.val).rst then false
        else match c.incarnation.agreed.stamps with
          | .Off => false
          | .On => match sg.stamps with
            | none => false
            | some p => TcpProtoSpec.lt32 (UInt32.ofNat p.1.val) (UInt32.ofNat c.incarnation.ts_recent.val) &&
              decide (c.now.val - c.incarnation.recv_cold.ts_recent_at.val ≤ TcpProtoSpec.tsIdleLimitMs))
    with hP0_def
  have hpaws_rf : arrive.Conn.paws_rejects_fields iR iM eR eM c sg.flags sg.stamps = ok P0 := by
    rw [paws_rejects_fields_eq, hP0_def]
    cases (TcpProtoSpec.Flags.ofNat sg.flags.val).rst
    · cases c.incarnation.agreed.stamps
      · rfl
      · cases sg.stamps <;> rfl
    · rfl
  rw [hpaws_rf, bind_ok] at h
  split at h
  · rename_i hpred
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hpred
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hb0_t, hfl_pred⟩, hseq_pred⟩, hearly0⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, hpaws_f⟩ := hpred
    have hst_est : c.incarnation.state = .Established := hb0_est hb0_t
    obtain ⟨hseq, hack, hfl, hdl, -, -, hts⟩ := decode_facts net bytes s d hdec hd
    obtain ⟨gseq, gack, gfl, -, gat, gtext, -, gst⟩ := seg_of_facts d _ sg hsg
    have hbl : (Slice.len bytes).val = bytes.length := by simp
    rw [hbl] at gtext
    rw [← gseq] at hseq
    rw [← gack] at hack
    rw [← gfl] at hfl
    have hdl' : s.data.length = sg.text.val := by rw [hdl, gtext]
    have hts' : sg.stamps.map (fun p => (UInt32.ofNat p.1.val, UInt32.ofNat p.2.val)) = s.tsValues.head? := by
      rw [gst, ← hts, Option.map_map]; rfl
    obtain ⟨hfin0, hsyn0, hrst0, hack1⟩ := predicted_flags_bits sg.flags hfl_pred
    have hf_fin : f.fin = false := by simp only [f, hfl, hfin0]
    have hf_syn : f.syn = false := by simp only [f, hfl, hsyn0]
    have hf_rst : f.rst = false := by simp only [f, hfl, hrst0]
    have hf_ack : f.ack = true := by simp only [f, hfl, hack1]
    have hseq_eq : s.header.seq = rcvNxt := by
      rw [hseq, hseq_pred]
      apply UInt32.toNat_inj.mp
      simp only [rcvNxt, ofNat32, hi5v]
      exact Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide))
    have hskip0 : skip = 0 := by
      have start : s.firstDataSeq = s.header.seq := ite_eq_right (Bool.eq_false_iff.mp hf_syn)
      simp [skip, start, hseq_eq]
    have hpaws_ts : TcpProtoSpec.PawsTsInput negotiated s tsVal := by
      simp only [TcpProtoSpec.PawsTsInput, tsVal]
      cases negotiated
      · simp
      · simp only [↓reduceIte]
        apply TcpSegmentRfc.choice_of_head
        rw [List.head?_map]
    have hpv := paws_value negotiated c.incarnation.ts_recent sg s hfl hts'
    have hno_paws : ¬ (f.rst = false ∧ ts.tsRecentValid = true ∧ ∃ v, tsVal = some v ∧ TcpProtoSpec.lt32 v ts.tsRecent = true) := by
      rintro ⟨hr0, htv, hex⟩
      have h1 : (if (TcpProtoSpec.Flags.ofNat sg.flags.val).rst then false
          else if negotiated then (match sg.stamps with
              | none => false
              | some p => TcpProtoSpec.lt32 (UInt32.ofNat p.1.val) (UInt32.ofNat c.incarnation.ts_recent.val))
            else false) = true := hpv.mpr ⟨hr0, hex⟩
      have h2 : P0 = true := by
        rw [hP0_def]
        cases hr : (TcpProtoSpec.Flags.ofNat sg.flags.val).rst
        · cases hs : c.incarnation.agreed.stamps
          · simp [negotiated, hr, hs] at h1
          · cases hst : sg.stamps
            · simp [negotiated, hr, hs, hst] at h1
            · simp only [negotiated, hr, hs, hst, ↓reduceIte, Bool.false_eq_true] at h1 ⊢
              simpa [ts, h1] using htv
        · simp [hr] at h1
      exact hpaws_f h2
    split at h
    · rename_i htext_pos
      obtain ⟨i7, hi7, hi7v⟩ := wire_val c.incarnation.send.una
      rw [hi7, bind_ok] at h
      obtain ⟨W, hWe, hWv⟩ := receive_window_eq iR iM eR eM c
      rw [hWe, bind_ok] at h
      obtain ⟨rm, hrm, h⟩ := bind_ok_inv h
      obtain ⟨hrmv, hlen⟩ := room_val iR iM eR eM c rm hrm
      split at h
      · rename_i hdata
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hdata
        obtain ⟨⟨⟨hack_eq, huna_le⟩, hle_win⟩, hle_room⟩ := hdata
        have htxt_cast : (UScalar.cast UScalarTy.U64 sg.text).val = sg.text.val := cast_usize_u64 sg.text
        have htxt_pos : 0 < sg.text.val := (uscalar_lt_iff 0#usize sg.text).mp htext_pos
        have htxt_win : sg.text.val ≤ rcvWnd := by
          have := (uscalar_le_iff _ _).mp hle_win
          omega
        have htxt_room : sg.text.val ≤ c.recv_buffer.size.val - c.recv_buffer.len.val := by
          have := (uscalar_le_iff _ _).mp hle_room
          omega
        have hinW : TcpProtoSpec.acceptableWith true true rcvNxt rcvWnd s = true := by
          have hseglen : s.segLen = sg.text.val := by
            have hs0 : s.header.flags.syn = false := hf_syn
            have hf0 : s.header.flags.fin = false := hf_fin
            simp [TcpProtoSpec.Segment.segLen, hdl', hs0, hf0]
          unfold TcpProtoSpec.acceptableWith
          rw [hseglen]
          have hne0 : ¬ sg.text.val = 0 := by omega
          have hwne0 : ¬ rcvWnd = 0 := by omega
          simp only [hne0, hwne0, ↓reduceIte, Bool.or_eq_true]
          left; left
          rw [TcpLayerAcceptable.inRange32_eq, hseq_eq]
          simp only [decide_eq_true_eq]
          omega
        have hverdict : verdict = .accept := (paws_accept_gen ts s tsVal _).mpr ⟨hinW, hno_paws⟩
        have hsr_f : synReceived = false := by simp [synReceived, hst_est]
        have hack_proc : TcpProtoSpec.ackAction true synReceived checkUna⟦c, synReceived⟧ nxt reachOf⟦c, synReceived⟧ s.header.ack = .process := by
          rw [hsr_f]
          have hw : sg.ack.val < 4294967296 := by have := sg.ack.hBounds; simpa using this
          rw [hack, ArriveRfcInternal.ackAction_row c _ hI hU hN hN2 hM hw hsr_f]
          have hlft : lifted c.incarnation.send.una.val sg.ack.val = c.incarnation.send.una.val := by
            have := at_next c.incarnation.send.una.val sg.ack.val hU hw
            exact this.mpr (by rw [hack_eq, hi7v])
          rw [hlft]
          have inside := TcpEffect.AckInside.of_una_le (hE hst_est) (Nat.le_refl _) hN
          simp [inside.low, hN]
        -- Trace the fast-path data execution to get c'.incarnation.recv.next.val = c.incarnation.recv.next.val + sg.text.val.
        obtain ⟨_, _, h⟩ := bind_ok_inv h
        obtain ⟨_, _, h⟩ := bind_ok_inv h
        obtain ⟨c1, hc1, h⟩ := bind_ok_inv h
        obtain ⟨c1r, c1s, -, c1buf⟩ := update_window_frame iR iM eR eM _ _ _ _ _ hc1
        obtain ⟨⟨s2, b6⟩, hs2b6, h⟩ := bind_ok_inv h
        simp only [uncurry_apply_pair] at h
        obtain ⟨⟨_, r_ts, _⟩, hr_ts, h⟩ := bind_ok_inv h
        have hr_ts_eq : r_ts = c.incarnation.recv := by
          split at hr_ts
          · cases hst2 : sg.stamps with
            | none => rw [hst2] at hr_ts; have e := ok_inj hr_ts; rw [← (Prod.mk.inj (Prod.mk.inj e).2).1, c1r]
            | some p =>
              rw [hst2] at hr_ts
              obtain ⟨⟨_, _⟩, _, hr_ts⟩ := bind_ok_inv hr_ts
              have e := ok_inj hr_ts; rw [← (Prod.mk.inj (Prod.mk.inj e).2).1, c1r]
          · have e := ok_inj hr_ts; rw [← (Prod.mk.inj (Prod.mk.inj e).2).1, c1r]
        simp only [uncurry_apply_pair] at h
        obtain ⟨i12, hi12, h⟩ := bind_ok_inv h
        obtain ⟨sl, hsl, h⟩ := bind_ok_inv h
        obtain ⟨hsll, -, -⟩ := index_range_len _ _ _ _ hsl
        rw [add_ok _ _ _ hi12] at hsll
        obtain ⟨⟨taken, r⟩, hwr, h⟩ := bind_ok_inv h
        obtain ⟨st, hst, sized⟩ := hR (by simp [hst_est]) (by simp [hst_est])
        have stored : TcpEffect.RingRead iR c.recv_buffer := fun _ read => ok_inj (hst.symm.trans read) ▸ sized
        have htkv : taken.val = sg.text.val := by
          rw [ring_write_count iR iM _ _ _ _ (c1buf ▸ stored) hwr, c1buf]
          have some_ : c.recv_buffer.size.val ≠ 0 := by omega
          simp only [some_, ↓reduceIte, hsll]
          omega
        obtain ⟨i14, hi14, h⟩ := bind_ok_inv h
        have hi14v : i14.val = c.incarnation.recv.next.val + sg.text.val := by
          rw [add_ok _ _ _ hi14, hr_ts_eq, cast_usize_u64, htkv]
        obtain ⟨c3, hc3, h⟩ := bind_ok_inv h
        obtain ⟨hc3n, -, -, hc3s⟩ := text_taken_frame iR iM eR eM _ _ hc3
        have hc'n : c'.incarnation.recv.next.val = c.incarnation.recv.next.val + sg.text.val := by
          split at h
          · obtain ⟨c4, hc4, h⟩ := bind_ok_inv h
            have e := ok_inj h; simp only [Prod.mk.injEq] at e
            rw [← e.2, reset_next iR iM eR eM _ _ (by rw [hc3s, c1s, hst_est]; simp) hc4, hc3n, hi14v]
          · obtain ⟨_, _, h⟩ := bind_ok_inv h
            obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h
            obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h
            simp only [uncurry_apply_pair] at h
            split at h <;> (have e := ok_inj h; simp only [Prod.mk.injEq] at e; rw [← e.2, hc3n, hi14v])
        refine ⟨hpaws_ts,
          fun hv _ _ => absurd hverdict hv,
          fun hr => absurd hr (by simp [hf_rst]),
          fun _ hs _ => absurd hs (by simp [hf_syn]),
          fun _ _ hs _ _ _ => absurd hs (by simp [hf_syn]),
          fun _ _ _ ha => absurd ha (by simp [hf_ack]),
          fun _ _ old _ => absurd old.1 (by simp [hf_syn]),
          fun _ _ _ _ hact => by rw [hack_proc] at hact; simp at hact,
          fun _ _ _ _ hsr _ => by rw [hst_est] at hsr; simp at hsr,
          fun _ _ _ _ _ _ _ _ => ⟨st, hst, fun y hy => ?_⟩⟩
        have hcap : cap = s.data.length - skip := ite_eq_right_iff.mpr (fun hc => absurd hearly0 hc.1)
        have hy_eq : y.val = c.incarnation.recv.next.val + sg.text.val := by
          rw [hy, hcap, hskip0, hdl', sized]; omega
        refine ⟨y, fun _ => rfl, fun hne => absurd hearly0 hne, ?_⟩
        · simp only [hf_fin, hearly0, Bool.false_eq_true, false_and, ne_eq, not_true_eq_false,
            or_self, ↓reduceIte, Nat.add_zero, max_self]
          rw [hc'n, hy_eq]
      · exact arrive_open_general_rfc iR iM eR eM c net bytes s d sg reply c' hdec hd hsg hB hB2 hW hU hU2 hN hN2 hM hsent hI hR h
    · rename_i htext_zero
      have htxt0 : sg.text.val = 0 := by
        have := mt (uscalar_lt_iff 0#usize sg.text).mpr htext_zero
        change ¬ 0 < sg.text.val at this
        omega
      obtain ⟨ack, hack_lift, hack_val⟩ := ok_of_spec (lift_seq_spec c.incarnation.send.una sg.ack hU2)
      rw [hack_lift, bind_ok] at h
      split at h
      · rename_i hack_ok
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hack_ok
        have huna_lt : c.incarnation.send.una.val < lifted c.incarnation.send.una.val sg.ack.val := by
          rw [← hack_val]; exact (uscalar_lt_iff _ _).mp hack_ok.1
        have hack_le : lifted c.incarnation.send.una.val sg.ack.val ≤ c.incarnation.send.max.val := by
          rw [← hack_val]; exact (uscalar_le_iff _ _).mp hack_ok.2
        have hinW : TcpProtoSpec.acceptableWith true true rcvNxt rcvWnd s = true := by
          have hseglen : s.segLen = 0 := by
            have hs0 : s.header.flags.syn = false := hf_syn
            have hf0 : s.header.flags.fin = false := hf_fin
            simp [TcpProtoSpec.Segment.segLen, hdl', htxt0, hs0, hf0]
          unfold TcpProtoSpec.acceptableWith
          rw [hseglen]
          simp only [↓reduceIte]
          by_cases hw0 : rcvWnd = 0
          · simp [hw0, hseq_eq]
          · simp only [hw0, ↓reduceIte, Bool.or_eq_true, TcpLayerAcceptable.inRange32_eq, hseq_eq,
              decide_eq_true_eq]
            left
            omega
        have hverdict : verdict = .accept := (paws_accept_gen ts s tsVal _).mpr ⟨hinW, hno_paws⟩
        have hsr_f : synReceived = false := by simp [synReceived, hst_est]
        have hack_proc : TcpProtoSpec.ackAction true synReceived checkUna⟦c, synReceived⟧ nxt reachOf⟦c, synReceived⟧ s.header.ack = .process := by
          rw [hsr_f]
          have hw : sg.ack.val < 4294967296 := by have := sg.ack.hBounds; simpa using this
          rw [hack, ArriveRfcInternal.ackAction_row c _ hI hU hN hN2 hM hw hsr_f]
          rw [← hack_val] at huna_lt hack_le ⊢
          have inside := TcpEffect.AckInside.of_una_le (hI.trans_lt huna_lt) huna_lt.le hack_le
          simp [inside.low, hack_le]
        refine ⟨hpaws_ts,
          fun hv _ _ => absurd hverdict hv,
          fun hr => absurd hr (by simp [hf_rst]),
          fun _ hs _ => absurd hs (by simp [hf_syn]),
          fun _ _ hs _ _ _ => absurd hs (by simp [hf_syn]),
          fun _ _ _ ha => absurd ha (by simp [hf_ack]),
          fun _ _ old _ => absurd old.1 (by simp [hf_syn]),
          fun _ _ _ _ hact => by rw [hack_proc] at hact; simp at hact,
          fun _ _ _ _ hsr _ => by rw [hst_est] at hsr; simp at hsr,
          fun _ _ _ _ _ _ _ hsk => by rw [hdl', htxt0] at hsk; omega⟩
      · exact arrive_open_general_rfc iR iM eR eM c net bytes s d sg reply c' hdec hd hsg hB hB2 hW hU hU2 hN hN2 hM hsent hI hR h
  · exact arrive_open_general_rfc iR iM eR eM c net bytes s d sg reply c' hdec hd hsg hB hB2 hW hU hU2 hN hN2 hM hsent hI hR h

end TcpLayerArrive

#print axioms TcpLayerArrive.arrive_rfc
