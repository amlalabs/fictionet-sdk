import TcpLayer.Lemmas.Row.Reads
import TcpLayer.Lemmas.Handshake.Conn.Ops
import TcpLayer.Lemmas.Close.Arrive.Spec
import TcpLayer.Lemmas.Timers.Row.Emit
/-! # Producers of `RowReads.synrecv_max` (`TcpLayerTopRowReadsSynRecvMax`)

`RowReads.synrecv_max` (`SynRecvMaxLe`): a SYN-RECEIVED row has sent at most
its SYN,ACK, SND.MAX <= ISS + 1 (RFC 9293 section 3.10.7.4: in SYN-RECEIVED
only the SYN,ACK occupies sequence space).

Producers at every entry into SYN-RECEIVED:

* `accept_syn` (the LISTEN accept and, inside it, the TIME-WAIT reopen):
  `start_sending` sets SND.UNA = SND.NXT = SND.MAX = ISS (`synRecvMaxLe_of_accept`);
* the TIME-WAIT reopen (`reopen_from_time_wait`, `synRecvMaxLe_of_reopen`);
* the SYN-SENT crossing SYN: ISS and SND.MAX kept from the SYN-SENT row, whose
  SND.MAX <= ISS + 1 (`RowsInv.pre_sync_clean`; `synRecvMaxLe_of_crossing`).

Frames over the steps a SYN-RECEIVED row takes: a step keeping the state, ISS and
SND.MAX (`synRecvMaxLe_of_same`), and the send (`synRecvMaxLe_after_sent`):
`plan_syn_received` plans no text, its SYN,ACK goes at ISS (`plan_synRecv_shape`),
so `Conn::sent` raises SND.MAX only to ISS + 1; its FIN,ACK moves the row to
FIN-WAIT-1 in the same step (`after_fin_sent`).
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopInv
open TcpLayerTopRowReads

set_option autoImplicit false

namespace TcpLayerTopRowReadsSynRecvMax

section entries
variable {B E : Type}
  (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- **The LISTEN accept.** The row `accept_syn` makes has SND.MAX = ISS. -/
theorem synRecvMaxLe_of_accept (lw : PoolProofs.Lawful bR bM)
    (c c' : conn.Conn B E) (mss : Option U16) (ws : Option U8)
    (sack_perm : fictionet_proto_tcp.segment.Permitted)
    (seg : arrive.Seg) (ends : conn.Ends) (now : U64)
    (run : user.Conn.accept_syn bR bM eR eM c mss ws sack_perm seg ends now = ok c') :
    SynRecvMaxLe c' := by
  obtain ⟨actual, ⟨selected, -, -, -, -, -, -, -, -, -, -, -, -, iss, -, -, smax, -⟩, -⟩ :=
    TcpLayerTopHandshakeConnOps.accept_syn_full_spec bR bM eR eM lw c mss ws sack_perm seg ends now
  rw [run] at selected
  have same : c' = actual := Result.ok_injective selected
  subst same
  refine synRecvMaxLe_of_le ?_
  show c'.incarnation.send.max.val ≤ c'.incarnation.send.iss.val + 1
  rw [iss, smax]
  omega

/-- **The TIME-WAIT reopen.** The row `reopen_from_time_wait` makes has SND.MAX = ISS. -/
theorem synRecvMaxLe_of_reopen (lwB : PoolProofs.Lawful bR bM) (c c' : conn.Conn B E)
    (decoded : fictionet_proto_tcp.segment.Decoded) (seg : arrive.Seg) (ends : conn.Ends) (now : U64)
    (h : arrive.Conn.reopen_from_time_wait bR bM eR eM c decoded seg ends now = ok c') :
    SynRecvMaxLe c' := by
  obtain ⟨d, hd, facts⟩ :=
    TcpLayerTopCloseArriveSpec.reopen_from_time_wait_spec bR bM eR eM lwB c decoded seg ends now
  rw [h] at hd
  obtain rfl := TcpLayerArrive.ok_inj hd
  refine synRecvMaxLe_of_le ?_
  rw [facts.send_max, facts.send_iss]
  omega

end entries

/-- **The SYN-SENT crossing SYN.** The SYN-RECEIVED row `after` keeps the ISS and
SND.MAX of the SYN-SENT row `row`, whose SND.MAX <= ISS + 1 (`pre`,
`RowsInv.pre_sync_clean`'s SYN-SENT conjunct). -/
theorem synRecvMaxLe_of_crossing {Bf Rn : Type} {row after : conn.Conn Bf Rn}
    (pre : row.send.max.val ≤ row.send.iss.val + 1)
    (hiss : after.incarnation.send.iss = row.incarnation.send.iss)
    (hmax : after.incarnation.send.max = row.incarnation.send.max) : SynRecvMaxLe after := by
  refine synRecvMaxLe_of_le ?_
  show after.incarnation.send.max.val ≤ after.incarnation.send.iss.val + 1
  rw [hiss, hmax]
  exact pre

/-! ## The send of a SYN-RECEIVED row -/

section send
variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

private theorem plan_ack_shape {row : conn.Conn B E} {o : Option output.Plan}
    (h : output.Conn.plan_ack iR iM eR eM row = ok o) :
    ∀ q, o = some q → q.text = 0#u64 ∧ q.flags = arrive.ACK := by
  unfold output.Conn.plan_ack at h
  obtain ⟨_, -, h⟩ := TcpLayerScoreboard.bind_ok_inv h
  intro q hq
  split at h
  · rw [← TcpLayerScoreboard.ok_inj h] at hq
    cases hq
    exact ⟨rfl, rfl⟩
  · rw [← TcpLayerScoreboard.ok_inj h] at hq
    cases hq

private theorem ack_no_syn :
    (((arrive.ACK &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.SYN) != 0#u8) = false := by
  unfold arrive.ACK arrive.SYN arrive.FIN; decide

private theorem finAck_no_syn :
    ((((arrive.FIN ||| arrive.ACK) &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.SYN) != 0#u8) =
      false := by
  unfold arrive.ACK arrive.SYN arrive.FIN; decide

private theorem synAck_no_fin :
    ((((arrive.SYN ||| arrive.ACK) &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.FIN) != 0#u8) =
      false := by
  unfold arrive.ACK arrive.SYN arrive.FIN; decide

/-- **What `plan_syn_received` plans** (`layers/tcp/src/output.rs`): the SYN,ACK at ISS
while SND.NXT = ISS, else the queued FIN,ACK at SND.NXT, else an owed ACK at SND.MAX;
none carries text, and only the SYN,ACK carries SYN: it goes only at SND.NXT = ISS
and carries no FIN. -/
theorem plan_synRecv_shape {row : conn.Conn B E} {pl : output.Plan}
    (hst : row.incarnation.state = .SynReceived)
    (h : output.Conn.plan iR iM eR eM row = ok (.Segment pl)) :
    pl.text = 0#u64 ∧
      ((((pl.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.SYN) != 0#u8) = true →
        pl.seq = row.incarnation.send.iss ∧ row.incarnation.send.next = row.incarnation.send.iss ∧
        (((pl.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.FIN) != 0#u8) = false) := by
  unfold output.Conn.plan at h
  rw [hst] at h
  simp only at h
  unfold output.Conn.plan_syn_received at h
  -- an owed ACK alone, through `segment_or_nothing`
  have ackCase : ∀ (r : conn.Conn B E) (o : Option output.Plan),
      output.Conn.plan_ack iR iM eR eM r = ok o → output.segment_or_nothing o = ok (.Segment pl) →
      pl.text = 0#u64 ∧
        ((((pl.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.SYN) != 0#u8) = true →
          pl.seq = row.incarnation.send.iss ∧ row.incarnation.send.next = row.incarnation.send.iss ∧
          (((pl.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.FIN) != 0#u8) = false) := by
    intro r o ho hs
    cases o with
    | none => simp only [output.segment_or_nothing] at hs; cases TcpLayerScoreboard.ok_inj hs
    | some q =>
      simp only [output.segment_or_nothing] at hs
      have hq := output.Planned.Segment.inj (TcpLayerScoreboard.ok_inj hs)
      subst hq
      obtain ⟨text, flags⟩ := plan_ack_shape iR iM eR eM ho q rfl
      refine ⟨text, fun hsyn => ?_⟩
      rw [flags, ack_no_syn] at hsyn
      cases hsyn
  split at h
  · rename_i hnext
    obtain ⟨i, hi, h⟩ := TcpLayerScoreboard.bind_ok_inv h
    have hi' : i = arrive.SYN ||| arrive.ACK :=
      (TcpLayerScoreboard.ok_inj (show (ok (arrive.SYN ||| arrive.ACK) : Result U8) = ok i from hi)).symm
    subst hi'
    obtain ⟨o, ho, h⟩ := TcpLayerScoreboard.bind_ok_inv h
    unfold output.Conn.plan_syn at ho
    rw [ite_eq_left hnext] at ho
    obtain rfl := TcpLayerScoreboard.ok_inj ho
    simp only [output.segment_or_nothing] at h
    have hq := output.Planned.Segment.inj (TcpLayerScoreboard.ok_inj h)
    subst hq
    exact ⟨rfl, fun _ => ⟨rfl, hnext, synAck_no_fin⟩⟩
  · obtain ⟨⟨_, _⟩, -, h⟩ := TcpLayerScoreboard.bind_ok_inv h
    simp only [uncurry_apply_pair] at h
    split at h
    · split at h
      · obtain ⟨i, hi, h⟩ := TcpLayerScoreboard.bind_ok_inv h
        have hq := output.Planned.Segment.inj (TcpLayerScoreboard.ok_inj h)
        subst hq
        have hi' : i = arrive.FIN ||| arrive.ACK :=
          (TcpLayerScoreboard.ok_inj (show (ok (arrive.FIN ||| arrive.ACK) : Result U8) = ok i from hi)).symm
        subst hi'
        refine ⟨rfl, fun hsyn => ?_⟩
        rw [finAck_no_syn] at hsyn
        cases hsyn
      · obtain ⟨o, ho, h⟩ := TcpLayerScoreboard.bind_ok_inv h
        exact ackCase _ o ho h
    · obtain ⟨o, ho, h⟩ := TcpLayerScoreboard.bind_ok_inv h
      exact ackCase _ o ho h

/-- **`synrecv_max` over `output.Conn.sent`.** The send of a SYN-RECEIVED row whose
plan carries no text and puts any SYN at ISS (`plan_synRecv_shape`), with
SEG.SEQ <= SND.MAX (`PlanFacts.seq_le_max`), raises SND.MAX at most to ISS + 1
(`SentCursor.max_val`); a FIN,ACK leaves SYN-RECEIVED in the same step (`leaves`,
`after_fin_sent`: SYN-RECEIVED becomes FIN-WAIT-1). -/
theorem synRecvMaxLe_after_sent {c c1 : conn.Conn B E} {pl : output.Plan} {endSeq : U64}
    (old : SynRecvMaxLe c)
    (cursor : TcpLayerTopTimersBurstSent.SentCursor c pl c1 endSeq)
    (core : TcpLayerTopTimersRowEmit.SentCorePreserved c c1)
    (text : pl.text = 0#u64)
    (syn : (((pl.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.SYN) != 0#u8) = true →
      pl.seq = c.incarnation.send.iss)
    (seqLe : pl.seq.val ≤ c.incarnation.send.max.val)
    (leaves : (((pl.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.FIN) != 0#u8) = true →
      c1.incarnation.state ≠ .SynReceived) :
    SynRecvMaxLe c1 := by
  intro st1
  have st1' : c1.incarnation.state = .SynReceived := st1
  have st0 : c.incarnation.state = .SynReceived := by
    rcases core.state_step with same | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩
    · exact same.symm.trans st1'
    · exact absurd (h.symm.trans st1') (by intro e; cases e)
    · exact absurd (h.symm.trans st1') (by intro e; cases e)
    · exact absurd (h.symm.trans st1') (by intro e; cases e)
  have hold : c.incarnation.send.max.val ≤ c.incarnation.send.iss.val + 1 := old st0
  have hfin : (((pl.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.FIN) != 0#u8) = false := by
    cases hf : (((pl.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.FIN) != 0#u8)
    · rfl
    · exact absurd st1' (leaves hf)
  have hend := cursor.end_val
  simp only [hfin, Bool.false_eq_true, ↓reduceIte, text] at hend
  show c1.incarnation.send.max.val ≤ c1.incarnation.send.iss.val + 1
  rw [cursor.max_val, core.send_iss_eq]
  have hz : (0#u64 : U64).val = 0 := rfl
  by_cases hs : (((pl.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.SYN) != 0#u8) = true
  · rw [ite_eq_left hs] at hend
    have hseq := congrArg UScalar.val (syn hs)
    omega
  · rw [ite_eq_right hs] at hend
    omega

/-- **`synrecv_max` over a run of `output.Conn.sent`**: `synRecvMaxLe_after_sent` with
its `leaves` premise read from the run (`TcpLayerTopTimersBurstSent.sent_fin_leaves_synReceived`:
a FIN sent from SYN-RECEIVED moves the row to FIN-WAIT-1 in the same step). -/
theorem synRecvMaxLe_after_sent_run
    {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {c c1 : conn.Conn B E} {built : output.Built} {now endSeq : U64}
    (old : SynRecvMaxLe c)
    (run : output.Conn.sent iR iM eR eM c built now = ok c1)
    (rtoLower : 1000 ≤ c.incarnation.rtt.rto.val)
    (cursor : TcpLayerTopTimersBurstSent.SentCursor c built.plan c1 endSeq)
    (core : TcpLayerTopTimersRowEmit.SentCorePreserved c c1)
    (text : built.plan.text = 0#u64)
    (syn : (((built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.SYN) != 0#u8) = true →
      built.plan.seq = c.incarnation.send.iss)
    (seqLe : built.plan.seq.val ≤ c.incarnation.send.max.val) :
    SynRecvMaxLe c1 := by
  refine synRecvMaxLe_after_sent old cursor core text syn seqLe (fun finBit st1 => ?_)
  have st0 : c.incarnation.state = .SynReceived := by
    rcases core.state_step with same | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩
    · exact same.symm.trans st1
    · exact absurd (h.symm.trans st1) (by intro e; cases e)
    · exact absurd (h.symm.trans st1) (by intro e; cases e)
    · exact absurd (h.symm.trans st1) (by intro e; cases e)
  rw [TcpLayerTopTimersBurstSent.sent_fin_leaves_synReceived iR iM eR eM now c c1 built run rtoLower
    st0 finBit] at st1
  cases st1

end send

end TcpLayerTopRowReadsSynRecvMax

#print axioms TcpLayerTopRowReadsSynRecvMax.synRecvMaxLe_of_accept
#print axioms TcpLayerTopRowReadsSynRecvMax.synRecvMaxLe_of_reopen
#print axioms TcpLayerTopRowReadsSynRecvMax.synRecvMaxLe_of_crossing
#print axioms TcpLayerTopRowReadsSynRecvMax.plan_synRecv_shape
#print axioms TcpLayerTopRowReadsSynRecvMax.synRecvMaxLe_after_sent
#print axioms TcpLayerTopRowReadsSynRecvMax.synRecvMaxLe_after_sent_run
