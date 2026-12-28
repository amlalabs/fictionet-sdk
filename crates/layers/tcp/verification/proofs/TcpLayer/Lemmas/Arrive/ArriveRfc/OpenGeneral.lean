import TcpLayer.Lemmas.Arrive.ArriveRfc.OldSyn
import TcpLayer.Lemmas.Arrive.ArriveRfc.Setup

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace TcpLayerArrive

/-- How far below SND.UNA the row's ACK check reaches (`TcpEffect.ackLow`): MAX.SND.WND, capped at the octets acknowledged
after our SYN, but for a SYN-RECEIVED row (`received`) whose SYN is not acknowledged. Written out by a macro, so the
statements checked by `#rfc_acceptance` name no package definition. -/
local macro "reachOf⟦" c:term ", " received:term "⟧" : term =>
  `(if (conn.Incarnation.send (conn.Conn.incarnation $c)).iss.val <
      (conn.Incarnation.send (conn.Conn.incarnation $c)).una.val
    then min (conn.Incarnation.send (conn.Conn.incarnation $c)).max_window.val
      ((conn.Incarnation.send (conn.Conn.incarnation $c)).una.val -
        ((conn.Incarnation.send (conn.Conn.incarnation $c)).iss.val + 1))
    else if $received then (conn.Incarnation.send (conn.Conn.incarnation $c)).max_window.val
    else 0)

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

local macro "resetStateFor(" row:term ")" : term =>
  `(if (match (conn.Conn.incarnation $row).state with | .SynReceived => true | _ => false) &&
         ((match (conn.Conn.incarnation $row).opened with | .Active => false | .Passive => true) &&
          (match (conn.Conn.incarnation $row).send.fin with | .None => true | .Queued | .Sent _ => false))
       then conn.State.Listen else conn.State.Closed)

namespace ArriveRfcInternal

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
    let syncedNonTw : Bool := match c.incarnation.state with
      | .Established | .FinWait1 | .FinWait2 | .CloseWait | .Closing | .LastAck => true
      | _ => false
    let oowPaceable : Bool := (f.syn && syncedNonTw) || (s.data.isEmpty && !f.syn && !f.fin)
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
      if verdict = .outsideWindow ∧ sg.flags &&& (arrive.SYN ||| arrive.ACK) = (arrive.SYN ||| arrive.ACK) then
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
      TcpProtoSpec.ackAction true synReceived una nxt reachOf⟦c, synReceived⟧ s.header.ack = .replyAck →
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
      TcpProtoSpec.ackAction true synReceived una nxt reachOf⟦c, synReceived⟧ s.header.ack = .process →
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
    pacedNow syncedNonTw oowPaceable oowPaced cPacedOow challenge ackPaceable ackPaced cPacedAck
    rejected resetState restart zwAllow oldSyn firstSyn pastR1 heard again synAckAgain
  -- What the octets are.
  obtain ⟨hseq, hack, hfl, hdl, hoff, hmax, hts⟩ := decode_facts net bytes s d hdec hd
  obtain ⟨gseq, gack, gfl, -, gat, gtext, goff, gst⟩ := seg_of_facts d _ sg hsg
  have hbl : (Slice.len bytes).val = bytes.length := by simp
  rw [hbl] at gtext goff
  rw [← gseq] at hseq
  rw [← gack] at hack
  rw [← gfl] at hfl
  have hdl' : s.data.length = sg.text.val := by rw [hdl, gtext]
  have htext : sg.text.val < 65536 := by omega
  have hts' : sg.stamps.map (fun p => (UInt32.ofNat p.1.val, UInt32.ofNat p.2.val)) = s.tsValues.head? := by
    rw [gst, ← hts, Option.map_map]; rfl
  have hseqn : s.header.seq.toNat = sg.seq.val := by
    rw [hseq]; exact UInt32.toNat_ofNat_of_lt' (by have := sg.seq.hBounds; simpa using this)
  have hrst : f.rst = (TcpProtoSpec.Flags.ofNat sg.flags.val).rst := by simp only [f, hfl]
  have hsyn : f.syn = (TcpProtoSpec.Flags.ofNat sg.flags.val).syn := by simp only [f, hfl]
  have hackb : f.ack = (TcpProtoSpec.Flags.ofNat sg.flags.val).ack := by simp only [f, hfl]
  have hfin : f.fin = (TcpProtoSpec.Flags.ofNat sg.flags.val).fin := by simp only [f, hfl]
  have hurg : f.urg = (TcpProtoSpec.Flags.ofNat sg.flags.val).urg := by simp only [f, hfl]
  have hcwr : f.cwr = (TcpProtoSpec.Flags.ofNat sg.flags.val).cwr := by simp only [f, hfl]
  have hseqeq : s.header.seq = rcvNxt ↔ sg.seq.val = c.incarnation.recv.next.val % 4294967296 := by
    rw [hseq, ofNat32_eq, Nat.mod_eq_of_lt (by have := sg.seq.hBounds; simpa using this)]
  -- The first checks' values.
  obtain ⟨L, hL, hLv⟩ := ok_of_spec (segment_length_spec sg (by omega))
  have hLs : s.segLen = L.val := by
    rw [hLv, TcpProtoSpec.Segment.segLen, hdl', hfl]
  obtain ⟨W, hWe, hWv⟩ := receive_window_eq iR iM eR eM c
  have hLle : L.val ≤ sg.text.val + 2 := by rw [hLv]; split <;> split <;> omega
  have hacc := TcpLayerAcceptable.acceptable_rfc c.incarnation.recv.next W sg.seq L s hB hB2
    (by rw [hWv]; exact hW) (by omega) hseqn hLs
  rw [hWv] at hacc
  obtain ⟨pSeq, hpSeq, hpSeqv⟩ := ok_of_spec (lift_seq_spec c.incarnation.recv.next sg.seq hB2)
  have hsentEq : user.Conn.syn_ack_unsent iR iM eR eM c = ok false :=
    syn_ack_unsent_false iR iM eR eM c (by
      by_cases hs : c.incarnation.state = .SynReceived
      · exact Or.inr (hsent hs)
      · exact Or.inl hs)
  rw [TcpEffect.arrive_open_general_eq] at h
  have run := (TcpEffect.arrive_open_general_with_effect iR iM eR eM c sg bytes _ _ false
    reply c').mp h
  have rstSet (read : arrive.has sg.flags arrive.RST = ok true) : f.rst = true := by
    rw [hrst]; exact ok_inj ((has_rst sg.flags).symm.trans read)
  have rstClear (read : arrive.has sg.flags arrive.RST = ok false) : f.rst = false := by
    rw [hrst]; exact ok_inj ((has_rst sg.flags).symm.trans read)
  -- Unconditional RFC 5961 §3.2 + RFC 9293 §3.4 MUST-66 reset check (runs before PAWS/acceptable).
  have rst_rfc : f.rst = true → reply = .None ∧
      (s.header.seq = rcvNxt → c'.incarnation.state = resetState) ∧
      (s.header.seq ≠ rcvNxt →
        TcpProtoSpec.rstInCurrentWindow 0 rcvWnd ((s.header.seq - rcvNxt).toNat : Int) →
        ∃ c1, conn.Conn.owe_challenge_ack iR iM eR eM c = ok c1 ∧
          c' = if c1.incarnation.ack_owed then { c1 with owes := true } else c1) ∧
      (s.header.seq ≠ rcvNxt →
        ¬ TcpProtoSpec.rstInCurrentWindow 0 rcvWnd ((s.header.seq - rcvNxt).toNat : Int) →
        c' = c) := by
    intro hr
    obtain ⟨hreply, hd1⟩ : reply = .None ∧ arrive.Conn.arrive_reset iR iM eR eM c sg.seq = ok c' := by
      match run with
      | .reset (reset := reset) .. => exact ⟨rfl, reset⟩
      | .unacceptable (checks := checks) ..
      | .passiveRetry (checks := checks) .. => rw [rstClear checks.readRst] at hr; cases hr
      | .syn (checks := checks) .. => rw [rstClear checks.readRst] at hr; cases hr
      | .noAck (checks := checks) .. => rw [rstClear checks.readRst] at hr; cases hr
      | .beforeSynAck (checks := checks) .. => rw [rstClear checks.readRst] at hr; cases hr
      | .stopped (checks := checks) .. => rw [rstClear checks.readRst] at hr; cases hr
      | .go (checks := checks) .. => rw [rstClear checks.readRst] at hr; cases hr
    obtain ⟨a1, a2, a3⟩ := arrive_reset_eq iR iM eR eM c c' sg.seq hB hB2 hW hd1
    rw [← hseq] at a2 a3
    exact ⟨hreply, fun hs => a1 (hseqeq.mp hs), fun hs hw => a2 (fun x => hs (hseqeq.mpr x)) hw,
      fun hs hnw => a3 (fun x => hs (hseqeq.mpr x)) hnw⟩
  have hpv0 := paws_value negotiated c.incarnation.ts_recent sg s hfl hts'
  set P : Bool := (if (TcpProtoSpec.Flags.ofNat sg.flags.val).rst then false
        else match c.incarnation.agreed.stamps with
          | .Off => false
          | .On => match sg.stamps with
            | none => false
            | some p => TcpProtoSpec.lt32 (UInt32.ofNat p.1.val) (UInt32.ofNat c.incarnation.ts_recent.val) &&
              decide (c.now.val - c.incarnation.recv_cold.ts_recent_at.val ≤ TcpProtoSpec.tsIdleLimitMs))
    with hP
  have hpv : P = true ↔ (f.rst = false ∧ ts.tsRecentValid = true ∧
      ∃ v, tsVal = some v ∧ TcpProtoSpec.lt32 v ts.tsRecent = true) := by
    have hP_split : P = ((if (TcpProtoSpec.Flags.ofNat sg.flags.val).rst then false
          else if negotiated then (match sg.stamps with
              | none => false
              | some p => TcpProtoSpec.lt32 (UInt32.ofNat p.1.val) (UInt32.ofNat c.incarnation.ts_recent.val))
            else false) && ts.tsRecentValid) := by
      rw [hP]
      cases (TcpProtoSpec.Flags.ofNat sg.flags.val).rst
      · cases hs : c.incarnation.agreed.stamps
        · simp [negotiated, hs]
        · cases sg.stamps <;> simp [negotiated, hs, ts]
      · simp
    rw [hP_split, Bool.and_eq_true]
    have hpv0' : (if (TcpProtoSpec.Flags.ofNat sg.flags.val).rst then false
          else if negotiated then (match sg.stamps with
              | none => false
              | some p => TcpProtoSpec.lt32 (UInt32.ofNat p.1.val) (UInt32.ofNat c.incarnation.ts_recent.val))
            else false) = true ↔
        f.rst = false ∧ ∃ v, tsVal = some v ∧ TcpProtoSpec.lt32 v ts.tsRecent = true := by
      cases hs : sg.stamps <;> (rw [hs] at hpv0; exact hpv0)
    rw [hpv0']
    exact ⟨fun ⟨⟨h1, h3⟩, h2⟩ => ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h3⟩, h2⟩⟩
  set inW := TcpProtoSpec.acceptableWith true true rcvNxt rcvWnd s with hinW
  have hacc_iff : verdict = .accept ↔ (P || !inW) = false := by
    have e := paws_accept_gen ts s tsVal inW
    simp only [Bool.or_eq_false_iff, Bool.not_eq_false']
    exact bool_logic _ _ _ _ _ hpv e
  have houtside : verdict = .outsideWindow ↔ inW = false ∧ P = false := by
    change (TcpProtoSpec.paws ts s tsVal inW).1 = .outsideWindow ↔ _
    have allowed : P = false ↔ ¬ (f.rst = false ∧ ts.tsRecentValid = true ∧
        ∃ v, tsVal = some v ∧ TcpProtoSpec.lt32 v ts.tsRecent = true) := by
      rw [Bool.eq_false_iff]
      exact not_congr hpv
    rw [paws_outside, allowed]
  set sat1 : U64 := core.num.U64.saturating_add c.incarnation.recv.next 1#u64 with hsat1_def
  have hsat1_val : sat1.val = c.incarnation.recv.next.val + 1 := by
    rw [hsat1_def, core.num.U64.saturating_add_val_eq]
    have hbound : c.incarnation.recv.next.val + 1 ≤ UScalar.max .U64 := by scalar_tac
    have h1 : (1#u64).val = 1 := rfl
    omega
  set zwB : Bool := ((decide (W = 0#u64) && (!f.syn)) &&
      ((decide (pSeq = c.incarnation.recv.next) && (f.ack || f.urg)) ||
       (decide (pSeq = sat1) && f.ack))) with hzwB_def
  have hzwB_iff : f.rst = false → (P = false ∧ zwB = true ↔ zwAllow) := by
    intro hr
    have hW0 : W = 0#u64 ↔ rcvWnd = 0 := by
      constructor
      · intro e; change c.incarnation.recv.edge.val - c.incarnation.recv.next.val = 0; rw [← hWv, e]; rfl
      · intro e; change c.incarnation.recv.edge.val - c.incarnation.recv.next.val = 0 at e
        exact UScalar.eq_of_val_eq (by rw [hWv, e]; rfl)
    have hp_eq : pSeq = c.incarnation.recv.next ↔ s.header.seq = rcvNxt := by
      have hat := at_next c.incarnation.recv.next.val sg.seq.val hB (by have := sg.seq.hBounds; simpa using this)
      rw [← hpSeqv] at hat
      constructor
      · intro e; exact hseqeq.mpr (hat.mp (congrArg UScalar.val e))
      · intro e; exact UScalar.eq_of_val_eq (hat.mpr (hseqeq.mp e))
    have hp_eq1 : pSeq = sat1 ↔ s.header.seq = rcvNxt + 1 := by
      have hsq : sg.seq.val < 4294967296 := by have := sg.seq.hBounds; simpa using this
      constructor
      · intro e
        have hv : pSeq.val = c.incarnation.recv.next.val + 1 := by rw [e, hsat1_val]
        rw [hpSeqv] at hv
        have hm : sg.seq.val = (c.incarnation.recv.next.val + 1) % 4294967296 := by
          unfold lifted TcpLayerAcceptable.dist at hv; split at hv <;> omega
        apply UInt32.toNat_inj.mp
        rw [hseqn, hm]
        simp only [rcvNxt, UInt32.toNat_add, ofNat32, UInt32.toNat_one, Nat.reducePow]
        omega
      · intro e
        have hv : sg.seq.val = (c.incarnation.recv.next.val + 1) % 4294967296 := by
          have := congrArg UInt32.toNat e
          rw [hseqn] at this
          simp only [rcvNxt, UInt32.toNat_add, ofNat32, UInt32.toNat_one, Nat.reducePow] at this
          omega
        apply UScalar.eq_of_val_eq
        rw [hpSeqv, hsat1_val]
        unfold lifted TcpLayerAcceptable.dist
        have hd : (sg.seq.val + 4294967296 - c.incarnation.recv.next.val % 4294967296) % 4294967296 = 1 := by
          rw [hv]; omega
        rw [hd]; simp
    have hP_f : P = false ↔ ¬ (ts.tsRecentValid = true ∧ ∃ v, tsVal = some v ∧ TcpProtoSpec.lt32 v ts.tsRecent = true) := by
      constructor
      · intro hp hx; have := hpv.mpr ⟨hr, hx⟩; rw [hp] at this; cases this
      · intro hnx; cases hp : P with
        | false => rfl
        | true => exact absurd (hpv.mp hp).2 hnx
    simp only [hzwB_def, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true',
      hW0, hp_eq, hp_eq1, hP_f, zwAllow]
    constructor
    · rintro ⟨hp, ⟨hw, hs⟩, hseq_cond⟩
      exact ⟨hw, hs, hseq_cond, hp⟩
    · rintro ⟨hw, hs, hseq_cond, hp⟩
      exact ⟨hp, ⟨hw, hs⟩, hseq_cond⟩
  -- Unpack the non-RST, non-missing-TS path.
  -- What the checks of a run read, in the terms of `rfc/tcp`.
  have readUnsent {r : TcpEffect.OpenReads} (checks : TcpEffect.OpenChecks iR iM eR eM c sg r) :
      r.unsent = false :=
    ok_inj (checks.synAckUnsent.symm.trans hsentEq)
  have readSyn {r : TcpEffect.OpenReads} (checks : TcpEffect.OpenChecks iR iM eR eM c sg r) :
      r.syn = f.syn :=
    (ok_inj (checks.readSyn.symm.trans (has_syn sg.flags))).trans hsyn.symm
  have readAck {r : TcpEffect.OpenReads} (checks : TcpEffect.OpenChecks iR iM eR eM c sg r) :
      r.ack = f.ack :=
    (ok_inj (checks.readAck.symm.trans (has_ack sg.flags))).trans hackb.symm
  have readHit {r : TcpEffect.OpenReads} (checks : TcpEffect.OpenChecks iR iM eR eM c sg r) :
      r.pawsHit = P := by
    have paws : r.paws = P :=
      ok_inj (checks.pawsRejects.symm.trans (paws_rejects_eq iR iM eR eM c sg))
    simp only [TcpEffect.OpenReads.pawsHit, paws, readUnsent checks, Bool.not_false, Bool.and_true]
  have readRejected {r : TcpEffect.OpenReads} (checks : TcpEffect.OpenChecks iR iM eR eM c sg r) :
      r.rejected c.incarnation.recv.next = (P || ((!inW) && (!zwB))) := by
    have length : r.length = L := ok_inj (checks.segmentLength.symm.trans hL)
    have window : r.window = W := ok_inj (checks.receiveWindow.symm.trans hWe)
    have lifted : r.lifted = pSeq := ok_inj (checks.liftSeq.symm.trans hpSeq)
    have acc : r.acceptable = inW := by
      have read := checks.acceptable
      rw [length, window] at read
      exact ok_inj (read.symm.trans hacc)
    have urg : r.urg = f.urg :=
      (ok_inj (checks.readUrg.symm.trans (has_urg sg.flags))).trans hurg.symm
    have zero : r.zeroWindow c.incarnation.recv.next = zwB := by
      simp only [TcpEffect.OpenReads.zeroWindow, window, lifted, readSyn checks, readAck checks, urg,
        hzwB_def, hsat1_def]
    simp only [TcpEffect.OpenReads.rejected, readHit checks, acc, zero]
  have readAcc {r : TcpEffect.OpenReads} (checks : TcpEffect.OpenChecks iR iM eR eM c sg r) :
      r.acceptable = inW := by
    have length : r.length = L := ok_inj (checks.segmentLength.symm.trans hL)
    have window : r.window = W := ok_inj (checks.receiveWindow.symm.trans hWe)
    have read := checks.acceptable
    rw [length, window] at read
    exact ok_inj (read.symm.trans hacc)
  -- Refusal, from the verdict (when non-RST and not zero-window allowance).
  have refused : verdict ≠ .accept → f.rst = false → ¬ zwAllow →
      (restart → reply = .None ∧ conn.Conn.enter_time_wait iR iM eR eM challenge c.now = ok c') ∧
      (¬ restart → (reply = .None ∧ rejected = ok c') ∨
        ∃ lifted, seq.lift_seq c.incarnation.recv.next sg.seq = ok lifted ∧
          arrive.Conn.retry_passive_syn iR iM eR eM c sg lifted false false = ok (some reply, c')) := by
    intro hv hr hnz
    have hG0 : (P || !inW) = true := by
      cases hg : (P || !inW)
      · exact absurd (hacc_iff.mpr hg) hv
      · rfl
    have hG : (P || ((!inW) && (!zwB))) = true := by
      cases hPv : P with
      | true => simp
      | false =>
        rw [hPv, Bool.false_or] at hG0
        have hinF : inW = false := by
          cases hin : inW with
          | false => rfl
          | true => rw [hin] at hG0; cases hG0
        have hzwF : zwB = false := by
          cases hzv : zwB with
          | false => rfl
          | true => exact absurd ((hzwB_iff hr).mp ⟨hPv, hzv⟩) hnz
        simp [hinF, hzwF]
    have turned {r : TcpEffect.OpenReads} (checks : TcpEffect.OpenChecks iR iM eR eM c sg r)
        (accepted : r.rejected c.incarnation.recv.next = false) : False := by
      rw [readRejected checks, hG] at accepted
      cases accepted
    match run with
    | .reset (readRst := readRst) .. => rw [rstSet readRst] at hr; cases hr
    | .passiveRetry (r := r) (checks := checks) (retry := retry) .. =>
      have retryInput := TcpEffect.retry_passive_syn_guard iR iM eR eM retry
      rw [retryInput.clear, readUnsent checks] at retry
      refine ⟨fun again => (nomatch retryInput.state.symm.trans again.1),
        fun _ => Or.inr ⟨r.lifted, checks.liftSeq, retry⟩⟩
    | .unacceptable (r := r) (paced := paced) (row0 := row0) (row1 := row1) (checks := checks)
        (pacing := pacing) (answer := answer) (after := after) .. =>
      have hlen : r.length = L := ok_inj (checks.segmentLength.symm.trans hL)
      have hsyn_r : r.syn = f.syn := readSyn checks
      have hL0 : L.val = 0 ↔ (s.data.isEmpty && !f.syn && !f.fin) = true := by
        rw [← hLs]
        unfold TcpProtoSpec.Segment.segLen
        cases hde : s.data with
        | nil => cases f.syn <;> cases f.fin <;> simp
        | cons _ _ => cases f.syn <;> cases f.fin <;> simp
      have hpl0 : (r.pacedLength c.incarnation.state).val = 0 ↔ oowPaceable = true := by
        unfold TcpEffect.OpenReads.pacedLength
        have hsync : TcpEffect.isSyncedNonTw c.incarnation.state = syncedNonTw := by
          unfold TcpEffect.isSyncedNonTw; rfl
        rw [hsyn_r, hsync, hlen]
        cases hss : (f.syn && syncedNonTw)
        · simp only [oowPaceable, hss, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
          exact hL0
        · simp only [oowPaceable, hss, Bool.true_or, ↓reduceIte]; simp
      rw [TcpEffect.invalid_ack_paced_eq] at pacing
      unfold TcpEffect.invalidAckPacedRow at pacing
      have hrow1_eq : row1 = challenge := by
        have hp_eq : TcpEffect.invalidAckWithinPace c = pacedNow := rfl
        by_cases hpos : r.pacedLength c.incarnation.state > 0#u64
        · have hne0 : (r.pacedLength c.incarnation.state).val ≠ 0 := by
            have : 0 < (r.pacedLength c.incarnation.state).val := hpos; omega
          have hoowF : oowPaceable = false := Bool.eq_false_iff.mpr (fun ht => hne0 (hpl0.mpr ht))
          rw [ite_eq_left hpos] at pacing
          obtain ⟨hpaced_eq, hrow0_eq⟩ := Prod.mk.inj (ok_inj pacing)
          rw [answer, ← hpaced_eq, ← hrow0_eq]
          simp [TcpEffect.ackOwed, challenge, oowPaced, cPacedOow, hoowF]
        · have heq0 : (r.pacedLength c.incarnation.state).val = 0 := by
            have : ¬ 0 < (r.pacedLength c.incarnation.state).val := hpos; omega
          have hoowT : oowPaceable = true := hpl0.mp heq0
          rw [ite_eq_right hpos, hp_eq] at pacing
          cases hpnow : pacedNow
          · simp only [hpnow, Bool.false_eq_true, ↓reduceIte] at pacing
            obtain ⟨hpaced_eq, hrow0_eq⟩ := Prod.mk.inj (ok_inj pacing)
            rw [answer, ← hpaced_eq, ← hrow0_eq]
            simp [TcpEffect.ackOwed, challenge, oowPaced, cPacedOow, hoowT, hpnow]
          · simp only [hpnow, ↓reduceIte] at pacing
            obtain ⟨hpaced_eq, hrow0_eq⟩ := Prod.mk.inj (ok_inj pacing)
            rw [answer, ← hpaced_eq, ← hrow0_eq]
            simp [TcpEffect.ackOwed, challenge, oowPaced, cPacedOow, hoowT, hpnow]
      have hit := readHit checks
      match after with
      | .paws (hit := hit') .. =>
        have hp : P = true := hit.symm.trans hit'
        have hnr : ¬ restart := fun x => x.2.1 (hpv.mp hp).2
        have hnot : verdict ≠ .outsideWindow := fun v => by
          rw [hp] at houtside
          exact Bool.noConfusion (houtside.mp v).2
        refine ⟨fun x => absurd x hnr, fun _ => Or.inl ⟨rfl, ?_⟩⟩
        simp only [rejected, hnot, false_and, ↓reduceIte]
        rw [hrow1_eq]
      | .crossing (row2 := row2) (miss := miss) (synAck := mask) (crossed := crossed)
          (timeWait := timeWait) .. =>
        rw [hrow1_eq] at crossed
        have hpf : P = false := hit.symm.trans miss
        have hinF : inW = false := by
          rw [hpf, Bool.false_or] at hG
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at hG
          exact hG.1
        have hout : verdict = .outsideWindow := houtside.mpr ⟨hinF, hpf⟩
        have syn := syn_on_crossing_mask sg.flags mask
        have synFlag : f.syn = true := hsyn.trans syn
        have hnr : ¬ restart := fun r => Bool.noConfusion (synFlag.symm.trans r.2.2.2.1)
        obtain rfl := ok_inj (timeWait.symm.trans
          (time_wait_again_of_syn iR iM eR eM row2 sg.flags sg.seq sg.text syn))
        refine ⟨fun x => absurd x hnr, fun _ => Or.inl ⟨rfl, ?_⟩⟩
        simp only [rejected, hout, mask, true_and, ↓reduceIte]
        exact crossed
      | .outside (miss := miss) (notSynAck := mask) (timeWait := timeWait) .. =>
        rw [hrow1_eq] at timeWait
        have hpf : P = false := hit.symm.trans miss
        have hinF : inW = false := by
          rw [hpf, Bool.false_or] at hG
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at hG
          exact hG.1
        have hout : verdict = .outsideWindow := houtside.mpr ⟨hinF, hpf⟩
        have hch_recv : challenge.incarnation.recv = c.incarnation.recv := by
          dsimp only [challenge, cPacedOow]; split <;> split <;> rfl
        have hch_st : challenge.incarnation.state = c.incarnation.state := by
          dsimp only [challenge, cPacedOow]; split <;> split <;> rfl
        have hch_now : challenge.now = c.now := by
          dsimp only [challenge, cPacedOow]; split <;> split <;> rfl
        obtain ⟨t1, t2⟩ := time_wait_again_eq iR iM eR eM challenge _ sg.flags sg.seq sg.text
          (by rw [hch_recv]; exact hB2) timeWait
        have hne : ¬ (ts.tsRecentValid = true ∧ ∃ v, tsVal = some v ∧ TcpProtoSpec.lt32 v ts.tsRecent = true) := by
          intro x
          have := hpv.mpr ⟨hr, x⟩
          rw [hpf] at this
          exact absurd this (by simp)
        have hiff : restart ↔ (challenge.state = .TimeWait ∧
            (TcpProtoSpec.Flags.ofNat sg.flags.val).fin = true ∧
            (TcpProtoSpec.Flags.ofNat sg.flags.val).syn = false ∧ challenge.recv.fin = true ∧
            lifted challenge.recv.next.val sg.seq.val + sg.text.val + 1 = challenge.recv.next.val) := by
          dsimp only [conn.Conn.state, conn.Conn.recv]
          rw [hch_st, hch_recv]
          constructor
          · rintro ⟨a, -, b, b2, d, e'⟩
            refine ⟨a, by rw [← hfin]; exact b, by rw [← hsyn]; exact b2, d, ?_⟩
            rw [hseq, hdl'] at e'
            exact (fin_again_iff _ _ _ hB (by have := sg.seq.hBounds; simpa using this) htext).mpr e'
          · rintro ⟨a, b, b2, d, e'⟩
            refine ⟨a, hne, by rw [hfin]; exact b, by rw [hsyn]; exact b2, d, ?_⟩
            rw [hseq, hdl']
            exact (fin_again_iff _ _ _ hB (by have := sg.seq.hBounds; simpa using this) htext).mp e'
        refine ⟨fun hre => ⟨rfl, by rw [← hch_now]; exact t1 (hiff.mp hre)⟩,
          fun hre => Or.inl ⟨rfl, ?_⟩⟩
        simp only [rejected, hout, mask, and_false, ↓reduceIte]
        rw [t2 (fun x => hre (hiff.mpr x))]
    | .syn (checks := checks) (accepted := accepted) .. => exact (turned checks accepted).elim
    | .noAck (checks := checks) (accepted := accepted) .. => exact (turned checks accepted).elim
    | .beforeSynAck (checks := checks) (accepted := accepted) .. => exact (turned checks accepted).elim
    | .stopped (checks := checks) (accepted := accepted) .. => exact (turned checks accepted).elim
    | .go (checks := checks) (accepted := accepted) .. => exact (turned checks accepted).elim
  have accepted_parts : verdict = .accept → P = false ∧ inW = true := by
    intro hv
    have h0 := hacc_iff.mp hv
    simp only [Bool.or_eq_false_iff, Bool.not_eq_false'] at h0
    exact h0
  -- On an accepted segment the run is not turned away.
  have passes (hv : verdict = .accept) {r : TcpEffect.OpenReads}
      (checks : TcpEffect.OpenChecks iR iM eR eM c sg r)
      (rejected : r.rejected c.incarnation.recv.next = true) : False := by
    obtain ⟨hPf, hinT⟩ := accepted_parts hv
    rw [readRejected checks, hPf, hinT] at rejected
    simp at rejected
  have retry_needs_syn {lifted : U64} {paws unsent : Bool}
      (retry : arrive.Conn.retry_passive_syn iR iM eR eM c sg lifted paws unsent = ok (some reply, c'))
      (noSyn : f.syn = false) : False := by
    have syn := ok_inj ((has_syn sg.flags).symm.trans
      (TcpEffect.retry_passive_syn_guard iR iM eR eM retry).readSyn)
    rw [← hsyn, noSyn] at syn; cases syn
  have retry_needs_no_ack {lifted : U64} {paws unsent : Bool}
      (retry : arrive.Conn.retry_passive_syn iR iM eR eM c sg lifted paws unsent = ok (some reply, c'))
      (ack : f.ack = true) : False := by
    have noAck := ok_inj ((has_ack sg.flags).symm.trans
      (TcpEffect.retry_passive_syn_guard iR iM eR eM retry).readNoAck)
    rw [← hackb, ack] at noAck; cases noAck
  -- What the opening SYN again is answered with, and that no other branch has it.
  have retried {r : TcpEffect.OpenReads} (checks : TcpEffect.OpenChecks iR iM eR eM c sg r)
      (retry : arrive.Conn.retry_passive_syn iR iM eR eM c sg r.lifted r.pawsHit r.unsent =
        ok (some reply, c')) : firstSyn ∧ synAckAgain := by
    have retryInput := TcpEffect.retry_passive_syn_guard iR iM eR eM retry
    rw [readUnsent checks] at retry
    obtain ⟨row, ecn, left⟩ := TcpEffect.retry_passive_syn_sent iR iM eR eM retry
    have answer := TcpEffect.retry_passive_syn_sent_reply iR iM eR eM retry
    refine ⟨⟨hackb.trans (ok_inj ((has_ack sg.flags).symm.trans retryInput.readNoAck)),
      retryInput.atIrs ▸ checks.liftSeq⟩, row, ?_, ?_⟩
    · have pair : TcpEffect.ecnSetupPair sg = (f.ece && f.cwr) := by
        rw [TcpEffect.ecnSetupPair_bits]; simp only [f, hfl]; rfl
      rw [← ecn]; unfold TcpEffect.repeatedSynEcn; rw [pair]; rfl
    have paced : TcpEffect.invalidAckWithinPace c = pacedNow := rfl
    have late : (c.incarnation.retrans.retransmissions >= conn.R1_RETRANSMISSIONS) ↔
        pastR1 = true := (decide_eq_true_iff (p := conn.R1_RETRANSMISSIONS.val ≤
          c.incarnation.retrans.retransmissions.val)).symm
    rw [paced] at left answer
    show if pacedNow = true then _ else _
    split
    · rename_i now
      rw [now] at left answer
      exact ⟨answer, left⟩
    · rename_i now
      rw [Bool.eq_false_iff.mpr now] at left answer
      refine ⟨answer.trans ?_, TcpEffect.rearmed (again row), fun on => ?_, fun off => ?_, left.trans ?_⟩ <;>
        obtain ⟨_, rfl⟩ := TcpEffect.repeatedSynEcn_row iR iM eR eM ecn
      · simp only [Bool.false_eq_true, ↓reduceIte, TcpEffect.passiveSynRetryReply, late]
      · rw [TcpEffect.rearmed_on (by change (match c.incarnation.idle with | .Off => false | .On => true) = true; rw [on])]
        exact TcpEffect.arm_idle_eq iR iM eR eM (again _)
      · exact TcpEffect.rearmed_off
          (by change (match c.incarnation.idle with | .Off => false | .On => true) = false; rw [off])
      · simp only [Bool.false_eq_true, ↓reduceIte, TcpEffect.passiveSynRetryRow, TcpEffect.ecnOffIf, late]
        cases pastR1 <;> rfl
  have not_first (hv : verdict = .accept) (hs : f.syn = true)
      (waiting : c.incarnation.state = .SynReceived ∧ c.incarnation.opened = .Passive ∧
        c.incarnation.send.fin = .None)
      {r : TcpEffect.OpenReads} (checks : TcpEffect.OpenChecks iR iM eR eM c sg r)
      (declined : arrive.Conn.retry_passive_syn iR iM eR eM c sg r.lifted r.pawsHit r.unsent =
        ok (none, c)) : ¬ firstSyn := by
    rintro ⟨noAck, atIrs⟩
    have missed := (TcpEffect.retry_passive_syn_effect iR iM eR eM _ _ _ _ _ _).mp declined
    generalize r.unsent = unsent at missed
    cases missed with
    | declined miss =>
      exact miss ⟨(readHit checks).trans (accepted_parts hv).1,
        syn_without_ack_flags (hsyn.symm.trans hs) (hackb.symm.trans noAck),
        ok_inj (checks.liftSeq.symm.trans atIrs), waiting.1, by
          rw [TcpLayerReturnsToListen.returns_to_listen_eq,
            (TcpLayerReturnsToListen.returnsToListen_iff c).mpr waiting.2]⟩
  -- The number a run lifted, in the order of `rfc/tcp`.
  have liftedAt {r : TcpEffect.OpenReads} (checks : TcpEffect.OpenChecks iR iM eR eM c sg r) :
      r.lifted.val = lifted c.incarnation.recv.next.val sg.seq.val := by
    obtain ⟨_, at_, value⟩ := ok_of_spec (lift_seq_spec c.incarnation.recv.next sg.seq hB2)
    rw [ok_inj (checks.liftSeq.symm.trans at_), value]
  have seqWord : sg.seq.val < 4294967296 := by have := sg.seq.hBounds; simpa using this
  have past {r : TcpEffect.OpenReads} (checks : TcpEffect.OpenChecks iR iM eR eM c sg r)
      (goesOn : f.syn = false ∨ oldSyn) : r.synEnds c = false := by
    rcases goesOn with noSyn | ⟨syn, below, state, passive, noFin⟩
    · exact TcpEffect.OpenReads.synEnds_of_no_syn c ((readSyn checks).trans noSyn)
    · refine (TcpEffect.OpenReads.synEnds_false_iff ((readSyn checks).trans syn)).mpr
        ⟨?_, state, (TcpLayerReturnsToListen.returnsToListen_iff c).mpr ⟨passive, noFin⟩⟩
      rw [lt32_nat, hseq] at below
      simp only [rcvNxt, ofNat32, decide_eq_true_eq, Nat.mod_eq_of_lt seqWord] at below
      rw [liftedAt checks]
      unfold lifted TcpLayerAcceptable.dist
      split <;> omega
  have syn_acc : verdict = .accept → f.rst = false → f.syn = true →
      (∀ r, TcpEffect.OpenChecks iR iM eR eM c sg r → r.synEnds c = true) →
      (¬ ∃ r, TcpEffect.OpenChecks iR iM eR eM c sg r ∧
        arrive.Conn.retry_passive_syn iR iM eR eM c sg r.lifted r.pawsHit r.unsent = ok (some reply, c')) →
      ((c.incarnation.state = .SynReceived ∧ (c.incarnation.opened = .Passive ∧ c.incarnation.send.fin = .None)) →
        reply = .None ∧ c'.incarnation.state = resetState) ∧
      (¬ (c.incarnation.state = .SynReceived ∧ (c.incarnation.opened = .Passive ∧ c.incarnation.send.fin = .None)) →
        reply = .None ∧
        ∃ c1, conn.Conn.owe_challenge_ack iR iM eR eM c = ok c1 ∧
          (if c1.incarnation.ack_owed then
             (if (TcpProtoSpec.Flags.ofNat sg.flags.val).ack then
                (do let c2 ← arrive.Conn.crossing_syn_ack_arrived iR iM eR eM c1 sg; ok { c2 with owes := true })
              else ok { c1 with owes := true })
           else ok c1) = ok c') := by
    intro hv hr hs ends noRetry
    have synSet {r : TcpEffect.OpenReads} (checks : TcpEffect.OpenChecks iR iM eR eM c sg r)
        (goesOn : r.synEnds c = false) : False := by
      rw [ends r checks] at goesOn
      cases goesOn
    obtain ⟨rfl, hsh⟩ : reply = .None ∧ arrive.Conn.arrive_open_syn iR iM eR eM c sg = ok c' := by
      match run with
      | .syn (openSyn := openSyn) .. => exact ⟨rfl, openSyn⟩
      | .reset (readRst := readRst) .. => rw [rstSet readRst] at hr; cases hr
      | .unacceptable (checks := checks) (rejected := rejected) .. => exact (passes hv checks rejected).elim
      | .passiveRetry (checks := checks) (retry := retry) .. => exact (noRetry ⟨_, checks, retry⟩).elim
      | .noAck (checks := checks) (goesOn := goesOn) .. => exact (synSet checks goesOn).elim
      | .beforeSynAck (checks := checks) (goesOn := goesOn) .. => exact (synSet checks goesOn).elim
      | .stopped (checks := checks) (goesOn := goesOn) .. => exact (synSet checks goesOn).elim
      | .go (checks := checks) (goesOn := goesOn) .. => exact (synSet checks goesOn).elim
    cases (TcpLayerArriveOpenSyn.arrive_open_syn_effect iR iM eR eM c sg _).mp hsh with
    | listen synRcvd back listen =>
      have returns : TcpLayerReturnsToListen.returnsToListen c = true :=
        Library.ok_inj ((TcpLayerReturnsToListen.returns_to_listen_eq iR iM eR eM c).symm.trans back)
      obtain ⟨passive, noFin⟩ := (TcpLayerReturnsToListen.returnsToListen_iff c).mp returns
      refine ⟨fun _ => ⟨rfl, ?_⟩, fun hn => (hn ⟨synRcvd, passive, noFin⟩).elim⟩
      rw [passive_back_to_listen_state iR iM eR eM _ _ listen]
      change conn.State.Listen = resetStateAfter c
      change conn.State.Listen =
        (if TcpLayerStateRead.synReceived c.incarnation.state && TcpLayerReturnsToListen.returnsToListen c
          then conn.State.Listen else conn.State.Closed)
      simp [synRcvd, TcpLayerStateRead.synReceived, returns]
    | synRcvdChallenge _ stays challenge =>
      have stays' : TcpLayerReturnsToListen.returnsToListen c = false :=
        Library.ok_inj ((TcpLayerReturnsToListen.returns_to_listen_eq iR iM eR eM c).symm.trans stays)
      refine ⟨fun ⟨_, hp⟩ => ?_, fun _ => ⟨rfl, challenge_run iR iM eR eM challenge⟩⟩
      have back := (TcpLayerReturnsToListen.returnsToListen_iff c).mpr hp
      rw [stays'] at back; cases back
    | openChallenge notSynRcvd challenge =>
      exact ⟨fun hp => absurd hp.1 notSynRcvd, fun _ => ⟨rfl, challenge_run iR iM eR eM challenge⟩⟩
  have ack_off : verdict = .accept → f.rst = false → f.syn = false → f.ack = false →
      reply = .None ∧ c' = c := by
    intro hv hr hs ha
    have ackClear {r : TcpEffect.OpenReads} (checks : TcpEffect.OpenChecks iR iM eR eM c sg r)
        (ack : r.ack = true) : False := by
      rw [readAck checks, ha] at ack
      cases ack
    match run with
    | .noAck .. => exact ⟨rfl, rfl⟩
    | .reset (readRst := readRst) .. => rw [rstSet readRst] at hr; cases hr
    | .unacceptable (checks := checks) (rejected := rejected) .. => exact (passes hv checks rejected).elim
    | .passiveRetry (retry := retry) .. => exact (retry_needs_syn retry hs).elim
    | .syn (checks := checks) (syn := syn) .. =>
      rw [TcpEffect.OpenReads.synEnds_of_no_syn c ((readSyn checks).trans hs)] at syn; cases syn
    | .beforeSynAck (checks := checks) (ack := ack) .. => exact (ackClear checks ack).elim
    | .stopped (checks := checks) (ack := ack) .. => exact (ackClear checks ack).elim
    | .go (checks := checks) (ack := ack) .. => exact (ackClear checks ack).elim
  have old_ack_off : verdict = .accept → f.rst = false → oldSyn → f.ack = false →
      (firstSyn → synAckAgain) ∧ (¬ firstSyn → reply = .None ∧ c' = c) := by
    intro hv hr old ha
    have ackClear {r : TcpEffect.OpenReads} (checks : TcpEffect.OpenChecks iR iM eR eM c sg r)
        (ack : r.ack = true) : False := by
      rw [readAck checks, ha] at ack
      cases ack
    match run with
    | .noAck (checks := checks) (retry := declined) .. =>
      exact ⟨fun first => (not_first hv old.1 old.2.2 checks declined first).elim, fun _ => ⟨rfl, rfl⟩⟩
    | .passiveRetry (checks := checks) (retry := retry) .. =>
      have again := retried checks retry
      exact ⟨fun _ => again.2, fun other => (other again.1).elim⟩
    | .reset (readRst := readRst) .. => rw [rstSet readRst] at hr; cases hr
    | .unacceptable (checks := checks) (rejected := rejected) .. => exact (passes hv checks rejected).elim
    | .syn (checks := checks) (syn := syn) .. => rw [past checks (Or.inr old)] at syn; cases syn
    | .beforeSynAck (checks := checks) (ack := ack) .. => exact (ackClear checks ack).elim
    | .stopped (checks := checks) (ack := ack) .. => exact (ackClear checks ack).elim
    | .go (checks := checks) (ack := ack) .. => exact (ackClear checks ack).elim
  have hw : sg.ack.val < 4294967296 := by have := sg.ack.hBounds; simpa using this
  have hsa : s.header.ack = UInt32.ofNat sg.ack.val := hack
  have ack_sync : verdict = .accept → f.rst = false → (f.syn = false ∨ oldSyn) → f.ack = true →
      TcpProtoSpec.ackAction true synReceived una nxt reachOf⟦c, synReceived⟧ s.header.ack = .replyAck →
      reply = .None ∧
        c' = if ackPaced then
          { cPacedAck with owes := cPacedAck.incarnation.ack_owed || cPacedAck.owes }
        else
          { cPacedAck with incarnation.ack_owed := true, owes := true } := by
    intro hv hr hs ha hact
    have hout : ¬ (TcpEffect.ackLow c ≤ lifted c.incarnation.send.una.val sg.ack.val ∧
        lifted c.incarnation.send.una.val sg.ack.val ≤ c.incarnation.send.max.val) := by
      rw [hsa] at hact
      cases hsr : synReceived
      · rw [hsr, ackAction_sync _ _ _ _ hU hN hN2 (reach_lt c hM) hw, una_sub_reach c hU hM hsr.symm] at hact
        intro hin; simp [hin] at hact
      · rw [hsr, ackAction_synReceived _ _ _ _ hU hN hN2 (reach_lt c hM) hw, una_sub_reach c hU hM hsr.symm] at hact
        intro hin; simp [hin] at hact; split at hact <;> simp at hact
    have hhasLen : TcpEffect.segHasLen sg = !ackPaceable := by
      unfold TcpEffect.segHasLen
      simp only [ackPaceable]
      have hsyn_b : ((sg.flags &&& arrive.SYN) != 0#u8) = f.syn := by
        have := has_syn sg.flags; rw [TcpLayerHas.has_eq] at this; exact (ok_inj this).trans hsyn.symm
      have hfin_b : ((sg.flags &&& arrive.FIN) != 0#u8) = f.fin := by
        have := has_fin sg.flags; rw [TcpLayerHas.has_eq] at this; exact (ok_inj this).trans hfin.symm
      have htxt_b : decide (sg.text > 0#usize) = !s.data.isEmpty := by
        have hgt : sg.text > 0#usize ↔ 0 < s.data.length := by
          change 0 < sg.text.val ↔ 0 < s.data.length
          rw [hdl']
        cases hd : s.data with
        | nil => simp [hd] at hgt ⊢; exact hgt
        | cons _ _ => simp [hd] at hgt ⊢; exact hgt
      rw [hsyn_b, hfin_b, htxt_b]
      cases s.data.isEmpty <;> cases f.syn <;> cases f.fin <;> rfl
    have hdrop := arrive_ack_drop iR iM eR eM c sg hU2 hout
    match run with
    | .stopped (ackWith := ackWith) .. =>
      rw [hdrop] at ackWith
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj ackWith)
      refine ⟨rfl, ?_⟩
      unfold TcpEffect.dropBadAckRow
      have hp_eq : TcpEffect.invalidAckWithinPace c = pacedNow := rfl
      rw [hhasLen, hp_eq]
      cases hap : ackPaceable <;> cases hpn : pacedNow <;>
        simp [ackPaced, cPacedAck, hap, hpn]
    | .go (ackWith := ackWith) .. =>
      rw [hdrop] at ackWith
      cases (Prod.mk.inj (ok_inj ackWith)).1
    | .reset (readRst := readRst) .. => rw [rstSet readRst] at hr; cases hr
    | .unacceptable (checks := checks) (rejected := rejected) .. => exact (passes hv checks rejected).elim
    | .passiveRetry (retry := retry) .. => exact (retry_needs_no_ack retry ha).elim
    | .syn (checks := checks) (syn := syn) .. => rw [past checks hs] at syn; cases syn
    | .noAck (checks := checks) (noAck := noAck) .. => rw [readAck checks, ha] at noAck; cases noAck
    | .beforeSynAck (checks := checks) (unsent := unsent) .. => rw [readUnsent checks] at unsent; cases unsent
  have ack_synrcvd : verdict = .accept → f.rst = false → (f.syn = false ∨ oldSyn) → f.ack = true →
      c.incarnation.state = .SynReceived →
      TcpProtoSpec.ackAction true true una nxt reachOf⟦c, true⟧ s.header.ack = .replyRst →
      (∃ a, reply = .Reset a ∧ UInt32.ofNat a.val = s.header.ack) ∧
        c' = { c with owes := c.incarnation.ack_owed || c.owes } := by
    intro hv hr hs ha hst hact
    rw [hsa, ackAction_synReceived _ _ _ _ hU hN hN2 (reach_lt c hM) hw,
      una_sub_reach c hU hM ((TcpEffect.isSynReceived_iff c).mpr hst).symm] at hact
    have hin_out : (TcpEffect.ackLow c ≤ lifted c.incarnation.send.una.val sg.ack.val ∧
        lifted c.incarnation.send.una.val sg.ack.val ≤ c.incarnation.send.max.val) ∧
        ¬ (c.incarnation.send.una.val < lifted c.incarnation.send.una.val sg.ack.val ∧
          lifted c.incarnation.send.una.val sg.ack.val ≤ c.incarnation.send.max.val) := by
      split at hact
      · rename_i h1
        split at hact
        · cases hact
        · rename_i h2; exact ⟨h1, h2⟩
      · cases hact
    have hrs : arrive.Conn.arrive_ack_with iR iM eR eM c sg
        (Array.repeat 4#usize { left := 0#u32, right := 0#u32 }) 0#u8 =
        ok (.Reset (.Reset sg.ack), c) :=
      arrive_ack_reset iR iM eR eM c sg hU2 hst hin_out.1 hin_out.2
    match run with
    | .stopped (ackWith := ackWith) .. =>
      rw [hrs] at ackWith
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj ackWith)
      exact ⟨⟨sg.ack, rfl, hsa.symm⟩, rfl⟩
    | .go (ackWith := ackWith) .. =>
      rw [hrs] at ackWith
      cases (Prod.mk.inj (ok_inj ackWith)).1
    | .reset (readRst := readRst) .. => rw [rstSet readRst] at hr; cases hr
    | .unacceptable (checks := checks) (rejected := rejected) .. => exact (passes hv checks rejected).elim
    | .passiveRetry (retry := retry) .. => exact (retry_needs_no_ack retry ha).elim
    | .syn (checks := checks) (syn := syn) .. => rw [past checks hs] at syn; cases syn
    | .noAck (checks := checks) (noAck := noAck) .. => rw [readAck checks, ha] at noAck; cases noAck
    | .beforeSynAck (checks := checks) (unsent := unsent) .. => rw [readUnsent checks] at unsent; cases unsent
  have text_taken : verdict = .accept → f.rst = false → (f.syn = false ∨ oldSyn) → f.ack = true →
      (c.incarnation.state = .SynReceived ∨ c.incarnation.state = .Established ∨ c.incarnation.state = .FinWait1 ∨
        c.incarnation.state = .FinWait2) →
      TcpProtoSpec.ackAction true synReceived una nxt reachOf⟦c, synReceived⟧ s.header.ack = .process →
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
                en.val < c.incarnation.recv.edge.val)) ∧ c.incarnation.recv.fin = false then 1 else 0) := by
    intro hv hr hs ha hst hact hle hsk
    rw [hsa] at hact
    have hsr : c.incarnation.state = .SynReceived → c.incarnation.send.una.val < lifted c.incarnation.send.una.val sg.ack.val ∧
        lifted c.incarnation.send.una.val sg.ack.val ≤ c.incarnation.send.max.val := by
      intro e
      have hsyn' : synReceived = true := by simp only [synReceived, e]
      rw [hsyn', ackAction_synReceived _ _ _ _ hU hN hN2 (reach_lt c hM) hw, una_sub_reach c hU hM hsyn'.symm] at hact
      split at hact
      · split at hact
        · assumption
        · simp at hact
      · simp at hact
    have hsy : c.incarnation.state ≠ .SynReceived →
        TcpEffect.ackLow c ≤ lifted c.incarnation.send.una.val sg.ack.val ∧
        lifted c.incarnation.send.una.val sg.ack.val ≤ c.incarnation.send.max.val := by
      intro e
      have hsyn' : synReceived = false := by
        show (match c.incarnation.state with | .SynReceived => true | _ => false) = false
        cases hc : c.incarnation.state <;> first | rfl | exact absurd hc e
      rw [hsyn', ackAction_sync _ _ _ _ hU hN hN2 (reach_lt c hM) hw, una_sub_reach c hU hM hsyn'.symm] at hact
      split at hact
      · assumption
      · simp at hact
    obtain ⟨-, hinT⟩ := accepted_parts hv
    have hWndPos : 0 < c.incarnation.recv.edge.val - c.incarnation.recv.next.val := by
      by_contra h0
      have hwz : rcvWnd = 0 := by dsimp [rcvWnd]; omega
      have hsegl_ne : s.segLen ≠ 0 := by
        unfold TcpProtoSpec.Segment.segLen; omega
      have hacc_f : TcpProtoSpec.acceptableWith true true rcvNxt rcvWnd s = false := by
        unfold TcpProtoSpec.acceptableWith
        simp [hsegl_ne, hwz]
      rw [hinW] at hinT
      rw [hacc_f] at hinT
      cases hinT
    -- The `Go` tail of the run from the ACK row `c1`, and in it the text from `c2` to `c3`.
    obtain ⟨st0, c1, r, hc1, tail⟩ :
        ∃ st0 c1, ∃ r : TcpEffect.OpenReads,
          arrive.Conn.arrive_ack_with iR iM eR eM c sg
            (Array.repeat 4#usize { left := 0#u32, right := 0#u32 }) 0#u8 = ok (st0, c1) ∧
          TcpEffect.GoTail iR iM eR eM c1 sg bytes false r.acceptable r.length c' := by
      match run with
      | .go (r := r) (ackWith := ackWith) (tail := tail) .. => exact ⟨_, _, r, ackWith, tail⟩
      | .stopped (ackWith := ackWith) (notGo := notGo) .. =>
        exact absurd (arrive_ack_go iR iM eR eM c sg _ _ hU2 hst hsr hsy ackWith).1 notGo
      | .reset (readRst := readRst) .. => rw [rstSet readRst] at hr; cases hr
      | .unacceptable (checks := checks) (rejected := rejected) .. => exact (passes hv checks rejected).elim
      | .passiveRetry (retry := retry) .. => exact (retry_needs_no_ack retry ha).elim
      | .syn (checks := checks) (syn := syn) .. => rw [past checks hs] at syn; cases syn
      | .noAck (checks := checks) (noAck := noAck) .. => rw [readAck checks, ha] at noAck; cases noAck
      | .beforeSynAck (checks := checks) (unsent := unsent) .. => rw [readUnsent checks] at unsent; cases unsent
    obtain ⟨g1, g2, g3, gBuf, gEarly⟩ := arrive_ack_go iR iM eR eM c sg st0 c1 hU2 hst hsr hsy hc1
    subst g1
    obtain ⟨c2, c3, hc3, hc'recv, -, recv2, state2, ring2, early2, fin2⟩ :=
      go_tail_text iR iM eR eM tail
    have hr2 : c2.incarnation.recv = c.incarnation.recv := recv2.trans g2
    have hs2 : c2.incarnation.state = .Established ∨ c2.incarnation.state = .FinWait1 ∨
        c2.incarnation.state = .FinWait2 := by rw [state2]; exact g3
    have hb2 : c2.recv_buffer = c.recv_buffer := ring2.trans gBuf
    have he2 : c2.early = c.early := early2.trans gEarly
    -- The text starts one past the SYN.
    obtain ⟨startLe, hskv⟩ := text_start hB hseqn hle (fun syn =>
      hs.elim (fun noSyn => (Bool.false_ne_true (noSyn.symm.trans syn)).elim) (·.2.1))
    obtain ⟨start, hstart⟩ : ∃ start, start = lifted c.incarnation.recv.next.val sg.seq.val +
        (if s.header.flags.syn then 1 else 0) := ⟨_, rfl⟩
    rw [← hstart] at startLe hskv
    change skip = _ at hskv
    have hcap : cap = if c.early.len ≠ 0#usize ∧ c.incarnation.recv.next.val ≤ c.incarnation.recv_cold.early_fin.val
        then c.incarnation.recv_cold.early_fin.val - c.incarnation.recv.next.val else s.data.length - skip := rfl
    rw [hcap, hskv, hdl'] at ⊢
    rw [hskv, hdl'] at hsk
    have hef2 : c2.incarnation.recv_cold.early_fin = c.incarnation.recv_cold.early_fin :=
      fin2.trans (arrive_ack_go_ef iR iM eR eM c sg _ c1 hU2 hst hsr hsy hc1)
    obtain ⟨st, hst', hk⟩ := arrive_text_inorder_from iR iM eR eM c2 _ sg bytes hs2
      (by rw [hr2]; exact hB2) start (by rw [hr2, ← hsyn]; exact hstart) (by rw [hr2]; exact startLe)
      (by rw [hr2]; exact hsk) htext (by rw [hr2]; exact hWndPos) hc3
    have hTC : ∀ a b, takenCount c2 a b = takenCount c a b := fun a b =>
      takenCount_congr c2 c a b (by rw [hr2]) (by rw [hr2]) (by rw [he2]) hef2
    simp only [hTC] at hk
    rw [hb2] at hst' hk
    rw [hr2, he2, hef2] at hk
    refine ⟨st, hst', fun y hy => ?_⟩
    obtain ⟨en, he0, he, hn⟩ := hk y hy
    refine ⟨en, ?_, ?_, ?_⟩
    · rw [hfin]; exact he0
    · rw [hfin]; exact he
    · rw [hc'recv, hfin]; exact hn
  -- Only a passive SYN-RECEIVED the user has not closed retries.
  have retry_passive {lifted : U64} {paws unsent : Bool}
      (retry : arrive.Conn.retry_passive_syn iR iM eR eM c sg lifted paws unsent = ok (some reply, c')) :
      c.incarnation.state = .SynReceived ∧
        (c.incarnation.opened = .Passive ∧ c.incarnation.send.fin = .None) := by
    have retryInput := TcpEffect.retry_passive_syn_guard iR iM eR eM retry
    have returns : TcpLayerReturnsToListen.returnsToListen c = true :=
      Library.ok_inj ((TcpLayerReturnsToListen.returns_to_listen_eq iR iM eR eM c).symm.trans retryInput.listener)
    exact ⟨retryInput.state, (TcpLayerReturnsToListen.returnsToListen_iff c).mp returns⟩
  refine ⟨?_, refused, rst_rfc, ?_, fun hv hr hs hst hop ahead => ?_, ack_off, old_ack_off, ack_sync,
    ack_synrcvd, text_taken⟩
  · -- RFC 7323 section 3.2: the TSval PAWS reads.
    simp only [TcpProtoSpec.PawsTsInput, tsVal]
    cases negotiated
    · simp
    · simp only [↓reduceIte]
      apply TcpSegmentRfc.choice_of_head
      rw [List.head?_map]
  · intro hr hs hn
    by_cases hv : verdict = .accept
    · obtain ⟨-, r2⟩ := syn_acc hv hr hs
        (fun r checks => TcpEffect.OpenReads.synEnds_of_syn ((readSyn checks).trans hs) (by
          by_cases state : c.incarnation.state = .SynReceived
          · exact Or.inr (Bool.eq_false_iff.mpr fun back =>
              hn ⟨state, (TcpLayerReturnsToListen.returnsToListen_iff c).mp back⟩)
          · exact Or.inl state)) (fun ⟨_, _, retry⟩ => hn (retry_passive retry))
      obtain ⟨r1, r3⟩ := r2 hn
      exact ⟨r1, fun hv' => absurd hv hv', fun _ => r3⟩
    · have hnz : ¬ zwAllow := fun hz => by dsimp only [zwAllow] at hz; rw [hs] at hz; exact absurd hz.2.1 (by decide)
      obtain ⟨-, r3⟩ := refused hv hr hnz
      have noRestart : ¬ restart := by
        rintro ⟨-, -, -, hsy, -⟩
        rw [hs] at hsy
        exact absurd hsy (by simp)
      rcases r3 noRestart with ⟨r1, rejected⟩ | ⟨_, _, retry⟩
      · exact ⟨r1, fun _ => rejected, fun hv' => absurd hv' hv⟩
      · exact (hn (retry_passive retry)).elim
  · by_cases again : ∃ r, TcpEffect.OpenChecks iR iM eR eM c sg r ∧
        arrive.Conn.retry_passive_syn iR iM eR eM c sg r.lifted r.pawsHit r.unsent = ok (some reply, c')
    · obtain ⟨r, checks, retry⟩ := again
      have again := retried checks retry
      exact ⟨fun _ => again.2, fun other => (other again.1).elim⟩
    · obtain ⟨r1, -⟩ := syn_acc hv hr hs (fun r checks => by
        by_contra goesOn
        have below := ((TcpEffect.OpenReads.synEnds_false_iff ((readSyn checks).trans hs)).mp
          (Bool.eq_false_iff.mpr goesOn)).1
        rw [liftedAt checks] at below
        rw [le32_nat, hseq] at ahead
        simp only [rcvNxt, ofNat32, decide_eq_true_eq, Nat.mod_eq_of_lt seqWord] at ahead
        unfold lifted TcpLayerAcceptable.dist at below
        split at below <;> omega) again
      refine ⟨fun first => (?_ : False).elim, fun _ => r1 ⟨hst, hop⟩⟩
      match run, again with
      | .reset (readRst := readRst) .., _ => rw [rstSet readRst] at hr; cases hr
      | .unacceptable (checks := checks) (rejected := rejected) .., _ =>
        exact passes hv checks rejected
      | .passiveRetry (checks := checks) (retry := retry) .., again => exact again ⟨_, checks, retry⟩
      | .syn (checks := checks) (retry := declined) .., _
      | .noAck (checks := checks) (retry := declined) .., _ =>
        exact not_first hv hs ⟨hst, hop⟩ checks declined first
      | .beforeSynAck (checks := checks) (ack := ack) .., _
      | .stopped (checks := checks) (ack := ack) .., _
      | .go (checks := checks) (ack := ack) .., _ =>
        rw [readAck checks, first.1] at ack; cases ack

end ArriveRfcInternal

end TcpLayerArrive
