import TcpLayer.Lemmas.Close.Arrive.Closing.Go.Timing.CloseGoTimingFields.Stage

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge TcpLayerTopDataGeneralClassify
open TcpLayerTopDataGeneralGoLog
open TcpLayerTopDataGeneralGoAckObs (ReactEntry cwndOnly_proj proto_procInc)
open TcpLayerTopDataProcBurst (optEntry)
open TcpLayerTopFrame (Fld)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopCloseArriveClosingGoTiming


section Fields

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

/-- **`rto_sync` of the processed CLOSING or LAST-ACK row and the estimator
containment** against the record's new last log, once our SYN is acknowledged.
On an ACK of new data the run observes its own sample (`optRtt`, through
`TcpLayerTopDataGeneralGoAdvRtt.advancing_ack_rto_sync`); on an ACK of nothing
new the estimator is the old row's and the run takes no sample
(`w_rtt_stay`), so the RTO state of the established log stays
(`TcpLayerTopDataGeneralGoAckObs.rto_sync_receive_react_no_sample`).
`contained` is the old row's `RowRecovery.rto_est_sync`. -/
theorem close_go_rto_sync (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {l l' : List (CallsEv Msg)} {nm nm' : Nat} {c c2 c' : conn.Conn B E} {inc : Inc Msg}
    {rs : ReceiveState} {arv : Arrival} {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    {reply : arrive.Reply} {x : Rx} {m : RecvMore} {t : Nat} {optRtt : Option Nat}
    {es2 : List (Entry Msg)}
    (env : OpenEnv deviceMtu lwB lwE c inc.agreed inc.proto rs)
    (hm : RowMatchesInc deviceMtu lwB lwE l nm c inc)
    (hst : c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck) (hrfin : c.recv.fin = true)
    (hseg : SegRel sg arv.segment)
    (hrst : arv.segment.header.flags.rst = false) (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true)
    (hverd : rxVerd c arv.segment = .accept ∨
      (rxVerd c arv.segment = .outsideWindow ∧ rxRcvWnd c = 0 ∧
        ((arv.segment.header.seq = rxRcvNxt c ∧
            (arv.segment.header.flags.ack = true ∨ arv.segment.header.flags.urg = true)) ∨
         (arv.segment.header.seq = rxRcvNxt c + 1 ∧ arv.segment.header.flags.ack = true)))) (hxa : x.arrival = arv)
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with iR iM eR eM c sg bytes sack sack_len ce =
      ok (reply, c'))
    (hsa : c.send.iss.val < c.send.una.val)
    (hes2 : ∀ e ∈ es2, ReactEntry e) (hes2_rtt : ∀ e ∈ es2, e.isRtt = false)
    (w_rtt_native : ∀ ack : U64, seq.lift_seq c.send.una sg.ack = ok ack →
      c.send.una.val < ack.val → ∀ tv : U32, conn.Conn.tx_tsval iR iM eR eM c = ok tv →
      optRtt = (TcpLayerTopCloseArriveAckSpec.ackRttSample c sg.stamps ack tv).map
        fun sample => sample.acknowledged_at.val - sample.sent_at.val)
    (w_rtt_stay : ∀ ack : U64, seq.lift_seq c.send.una sg.ack = ok ack →
      ¬ c.send.una.val < ack.val → optRtt = none)
    (config : c.rtt_config =
      { granularity := 1#u64, initial_rto := 1000#u64, minimum := 1000#u64,
        maximum := some 60000#u64 })
    (contained : RttSpec.Precision.ContainsEstimate (RttProofs.tcp c.rtt).estimate
      (rtoAfter tcpEndpointConfig.rto inc.agreed (entries inc.log)).estimate) :
    Fld.rto_sync.holds deviceMtu lwB lwE l' nm' c'
      (procInc inc (.received x m :: (optEntry optRtt (Entry.rtt t) ++ es2))) ∧
    RttSpec.Precision.ContainsEstimate (RttProofs.tcp c'.rtt).estimate
      (rtoAfter tcpEndpointConfig.rto
        (procInc inc (.received x m :: (optEntry optRtt (Entry.rtt t) ++ es2))).agreed
        (entries (procInc inc (.received x m :: (optEntry optRtt (Entry.rtt t) ++ es2))).log)).estimate := by
  have hft : HasFourTuple c.state := by rcases hst with h | h | h <;> rw [h] <;> trivial
  have hno_syn : x.seg.header.flags.syn = false := by
    show x.arrival.segment.header.flags.syn = false
    rw [hxa]; exact hsyn
  have hest_old := established_of_synAcked env hm hft hsa
  have hest_after := established_snoc_rx inc.agreed inc.proto x hno_syn hest_old
  obtain ⟨ack, r, hlift, -, -, s_rtt, -, -, -, -, -, -, -, -, s_same, s_obs, -⟩ :=
    close_go_stage lwB lwE env hst hrfin (TcpLayerTopCloseArriveClosingGoTailAny.closeWait_fin_of_match hm hrfin) hseg hrst hsyn hack hverd hgo hrun
  obtain ⟨tv, htv, -⟩ := TcpLayerTopCloseSpec.tx_tsval_spec iR iM eR eM c
  by_cases hadv : c.send.una.val < ack.val
  · have obs := (s_obs hsa hadv).2
    rw [← s_rtt] at obs
    exact TcpLayerTopDataGeneralGoAdvRtt.advancing_ack_rto_sync hm hft hest_old hest_after hes2
      hes2_rtt obs htv (w_rtt_native ack hlift hadv tv htv) config contained
  · have hnone := w_rtt_stay ack hlift hadv
    subst hnone
    have hsame : c'.rtt = c.rtt := s_rtt.trans (s_same hadv).1
    rw [show optEntry (none : Option Nat) (Entry.rtt (Message := Msg) t) ++ es2 = es2 from rfl]
    exact TcpLayerTopDataGeneralGoAckObs.rto_sync_receive_react_no_sample hm hft hest_old
      hest_after hes2 hes2_rtt hsame contained

#print axioms close_go_rto_sync

/-- **`retrans_timer_ge_lastSend` of the processed CLOSING or LAST-ACK row** once
our SYN is acknowledged. On an ACK of new data the timer is off, restarted at
now plus the RTO (RFC 6298 section 5.3), or the data is all acknowledged
(`TcpLayerTopDataGeneralGoAdvRtt.advancing_ack_retrans_timer`; on entering
TIME-WAIT it is off). On an ACK of nothing new SND.UNA, its last send and the
RTO stay; the timer is the old one (the old row's field), or armed at now
plus the old RTO (`handle_ece`), past the last send (`htime`) plus its RTO
(`last_send_rto` and `rto_sync` of the old row), or saturated at FAR. `hrto` is
the processed row's `rto_sync` (`close_go_rto_sync`). -/
theorem close_go_retrans_timer (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {l l' : List (CallsEv Msg)} {nm nm' : Nat} {c c2 c' : conn.Conn B E} {inc : Inc Msg}
    {rs : ReceiveState} {arv : Arrival} {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    {reply : arrive.Reply} {x : Rx} {m : RecvMore} {t : Nat} {optRtt : Option Nat}
    {es2 : List (Entry Msg)}
    (env : OpenEnv deviceMtu lwB lwE c inc.agreed inc.proto rs)
    (hm : RowMatchesInc deviceMtu lwB lwE l nm c inc)
    (hst : c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck) (hrfin : c.recv.fin = true)
    (hseg : SegRel sg arv.segment)
    (hrst : arv.segment.header.flags.rst = false) (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true)
    (hverd : rxVerd c arv.segment = .accept ∨
      (rxVerd c arv.segment = .outsideWindow ∧ rxRcvWnd c = 0 ∧
        ((arv.segment.header.seq = rxRcvNxt c ∧
            (arv.segment.header.flags.ack = true ∨ arv.segment.header.flags.urg = true)) ∨
         (arv.segment.header.seq = rxRcvNxt c + 1 ∧ arv.segment.header.flags.ack = true)))) (hxa : x.arrival = arv)
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with iR iM eR eM c sg bytes sack sack_len ce =
      ok (reply, c'))
    (hsa : c.send.iss.val < c.send.una.val)
    (hes2 : ∀ e ∈ es2, ReactEntry e) (hes2_rtt : ∀ e ∈ es2, e.isRtt = false)
    (w_rtt_stay : ∀ ack : U64, seq.lift_seq c.send.una sg.ack = ok ack →
      ¬ c.send.una.val < ack.val → optRtt = none)
    (htime : ∀ e ∈ entries inc.log, e.time ≤ c.now.val)
    (hrto : Fld.rto_sync.holds deviceMtu lwB lwE l' nm' c'
      (procInc inc (.received x m :: (optEntry optRtt (Entry.rtt t) ++ es2)))) :
    Fld.retrans_timer_ge_lastSend.holds deviceMtu lwB lwE l' nm' c'
      (procInc inc (.received x m :: (optEntry optRtt (Entry.rtt t) ++ es2))) := by
  have hft : HasFourTuple c.state := by rcases hst with h | h | h <;> rw [h] <;> trivial
  have hno_syn : x.seg.header.flags.syn = false := by
    show x.arrival.segment.header.flags.syn = false
    rw [hxa]; exact hsyn
  have hest_old := established_of_synAcked env hm hft hsa
  have hest_after := established_snoc_rx inc.agreed inc.proto x hno_syn hest_old
  have k := TcpLayerTopCloseArriveClosingGoMatch.close_go_keep_any lwB lwE env hst hrfin (TcpLayerTopCloseArriveClosingGoTailAny.closeWait_fin_of_match hm hrfin) hseg hrst
    hsyn hack hverd hgo hrun
  have hft' : HasFourTuple c'.state := by rcases k.state with h | h | h | h <;> rw [h] <;> trivial
  obtain ⟨ack, r, hlift, -, s_una, s_rtt, -, -, -, -, -, -, -, s_rt, s_same, -, s_adv, -⟩ :=
    close_go_stage lwB lwE env hst hrfin (TcpLayerTopCloseArriveClosingGoTailAny.closeWait_fin_of_match hm hrfin) hseg hrst hsyn hack hverd hgo hrun
  have hiss_max : c.send.iss.val < c.send.max.val := Nat.lt_of_lt_of_le hsa env.una_le_max
  have hss_old := TcpLayerTopDataGeneralGoAckSeq.snd_una_nxt hm hft hiss_max
  have hrto_c : TcpEffect.rtoMs c' = TcpEffect.rtoMs r := by
    simp only [TcpEffect.rtoMs, conn.Conn.rtt] at s_rtt ⊢; rw [s_rtt]
  have hrto1 : (rtoAfter tcpEndpointConfig.rto
      (procInc inc (.received x m :: (optEntry optRtt (Entry.rtt t) ++ es2))).agreed
      (entries (procInc inc (.received x m :: (optEntry optRtt (Entry.rtt t) ++ es2))).log)).rto
      ≤ (c'.rtt.rto.val : Rat) := by
    have h := hrto
    dsimp only [Fld.holds] at h
    exact (h hft').1
  by_cases hadv : c.send.una.val < ack.val
  · obtain ⟨⟨-, -, -, a_rt, -, -⟩, -, -, -⟩ := s_adv hadv
    have k_una : c'.send.una = ack := by rw [s_una]; simp [hadv]
    refine TcpLayerTopDataGeneralGoAdvRtt.advancing_ack_retrans_timer (now := c.now)
      hest_old hest_after hes2 hes2_rtt htime hrto1 ?_ ?_
    · intro _ hlt t0 r0 hls
      rw [k_una] at hls
      rw [k_una, k.max] at hlt
      exact hm.last_send_rto hft hest_old _ t0 r0
        (TcpLayerTopDataGeneralGoAdvRow.outstanding_of_nat _ c.send.una.val c.send.max.val
          ack.val (by rw [hss_old.1]; rfl) hss_old.2.1 hss_old.2.2 (Nat.le_of_lt hadv) hlt
          (Nat.lt_of_le_of_lt env.flight_le (by norm_num))) hls
    · rcases s_rt with same | ⟨-, far⟩
      · rcases a_rt with afar | deadline | ⟨full, -, -, -⟩
        · left; rw [same]; exact afar
        · right; left
          rw [same, hrto_c]
          exact deadline
        · right; right; rw [k_una, k.max, full]
      · left; exact far
  · -- nothing new: SND.UNA, its last send and the RTO are the old row's
    have hnone := w_rtt_stay ack hlift hadv
    subst hnone
    obtain ⟨hrtt, hrt, hge⟩ := s_same hadv
    have k_una : c'.send.una = c.send.una := by rw [s_una]; simp [hadv]
    dsimp only [Fld.holds]
    intro _ running houts t0 r0 last
    have hlog : entries (procInc inc (.received x m :: (optEntry none (Entry.rtt t) ++ es2))).log =
        (entries inc.log ++ [Entry.received x m]) ++ es2 := by
      rw [procInc_entries]; simp [optEntry]
    have hag : (procInc inc (.received x m :: (optEntry none (Entry.rtt t) ++ es2))).agreed =
        inc.agreed := rfl
    rw [hlog, hag, TcpLayerTopDataGeneralGoAdvRtt.lastSend_append_react _ _ _ _ _ hes2 hes2_rtt,
      TcpLayerTopDataProcRetransObs.lastSend_snoc_nonSent_nonRtt tcpEndpointConfig.rto inc.agreed
        (entries inc.log) (Entry.received x m) _ trivial
        (synRtoReinit_false_of_established _ hest_old), k_una] at last
    rw [k_una] at houts
    have hk_max := congrArg UScalar.val k.max
    have hout_old : outstanding (sndState inc.agreed inc.proto) (UInt32.ofNat c.send.una.val) =
        true :=
      TcpLayerTopDataGeneralGoAdvRow.outstanding_of_nat _ c.send.una.val c.send.max.val
        c.send.una.val (by rw [hss_old.1]; rfl) hss_old.2.1 hss_old.2.2 (Nat.le_refl _)
        (by omega) (Nat.lt_of_le_of_lt env.flight_le (by norm_num))
    have hr0 : r0 ≤ (rtoAfter tcpEndpointConfig.rto inc.agreed (entries inc.log)).rto :=
      hm.last_send_rto hft hest_old _ t0 r0 hout_old last
    have hrto_old := ((hm.rto_sync hft).1)
    have hrt' : c'.timers.retransmit = r.timers.retransmit := by
      rcases s_rt with h | ⟨-, h⟩
      · exact h
      · exact absurd h running
    rcases hrt with kept | armed
    · -- the old timer
      have hold : c.timers.retransmit ≠ seq.FAR := by
        rw [← kept, ← hrt']; exact running
      have h0 := hm.retrans_timer_ge_lastSend hft hold
        (by omega) t0 r0 last
      rw [hrt', kept]
      exact h0
    · -- armed at now plus the old RTO, or saturated at FAR
      obtain ⟨e, he, het⟩ := TcpLayerTopDataGeneralGoAdvRtt.lastSend_time _ _ _ _ last
      have sentBy : t0 ≤ c.now.val := het ▸ htime e he
      have deadline : (core.num.U64.saturating_add c.now (TcpEffect.rtoMs c)).val
          = r.timers.retransmit.val := by rw [armed]
      rw [core.num.U64.saturating_add_val_eq, TcpEffect.rtoMs_val]
        at deadline
      have hfar : seq.FAR.val = 18446744073709551615 := by
        simp [seq.FAR_eq, core.num.U64.MAX, U64.rMax]
      have hmax : UScalar.max UScalarTy.U64 = 18446744073709551615 := by
        simp [U64.max, U64.numBits]
      rw [hmax, hfar] at deadline
      have notFar : r.timers.retransmit.val ≠ 18446744073709551615 := by
        intro hv
        apply running
        rw [hrt']
        apply UScalar.eq_of_val_eq
        rw [hv, hfar]
      have restart : t0 + c.rtt.rto.val ≤ r.timers.retransmit.val := by
        have _rtt_2 : c.rtt.rto.val = c.incarnation.rtt.rto.val := rfl
        have _rtt_3 : c'.rtt.rto.val = c'.incarnation.rtt.rto.val := rfl
        have _rtt_4 : r.rtt.rto.val = r.incarnation.rtt.rto.val := rfl
        simp only [conn.Conn.rtt] at *; omega
      have cast : ((t0 + c.rtt.rto.val : Nat) : Rat) ≤ (r.timers.retransmit.val : Rat) :=
        Nat.cast_le.mpr restart
      push_cast at cast
      rw [hrt']
      linarith [hr0, hrto_old]

#print axioms close_go_retrans_timer

/-- **`retrans_sync` of the processed CLOSING or LAST-ACK row after an ACK of new
data** (`ack`, SND.UNA < SEG.ACK), the ACK of our SYN included. On a partial
ACK the run restarts SND.UNA's stall clock at now, clears the R1 advice, with
idle on sets the outstanding time, and with the send window zero clears the
probe time (`AckAdvancingTimers`); the row stays out of TIME-WAIT, as the ACK
stops short of SND.MAX and our FIN is just below it (`hfin_flight`,
`TcpLayerTopDataGeneralGoTakesText.close_fin_flight`). A full ACK leaves
nothing outstanding. -/
theorem close_go_retrans_sync_adv (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {l l' : List (CallsEv Msg)} {nm nm' : Nat} {c c2 c' : conn.Conn B E} {inc : Inc Msg}
    {rs : ReceiveState} {arv : Arrival} {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    {reply : arrive.Reply} {x : Rx} {m : RecvMore} {t : Nat} {optRtt : Option Nat}
    {es2 : List (Entry Msg)} {ack : U64}
    (env : OpenEnv deviceMtu lwB lwE c inc.agreed inc.proto rs)
    (hm : RowMatchesInc deviceMtu lwB lwE l nm c inc)
    (hst : c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck) (hrfin : c.recv.fin = true)
    (hseg : SegRel sg arv.segment)
    (hrst : arv.segment.header.flags.rst = false) (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true)
    (hverd : rxVerd c arv.segment = .accept ∨
      (rxVerd c arv.segment = .outsideWindow ∧ rxRcvWnd c = 0 ∧
        ((arv.segment.header.seq = rxRcvNxt c ∧
            (arv.segment.header.flags.ack = true ∨ arv.segment.header.flags.urg = true)) ∨
         (arv.segment.header.seq = rxRcvNxt c + 1 ∧ arv.segment.header.flags.ack = true)))) (hxa : x.arrival = arv)
    (hact : x.d.action = .process) (hxt : x.t = c.now.val)
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with iR iM eR eM c sg bytes sack sack_len ce =
      ok (reply, c'))
    (hlift : seq.lift_seq c.send.una sg.ack = ok ack) (hadv : c.send.una.val < ack.val)
    (hes2 : ∀ e ∈ es2, ReactEntry e)
    (hfin_flight : ∀ at' : U64, c.send.fin = .Sent at' →
      c.send.una.val ≤ at'.val ∧ at'.val + 1 = c.send.max.val)
    (hsnd : Fld.snd_sync.holds deviceMtu lwB lwE l' nm' c'
      (procInc inc (.received x m :: (optEntry optRtt (Entry.rtt t) ++ es2)))) :
    Fld.retrans_sync.holds deviceMtu lwB lwE l' nm' c'
      (procInc inc (.received x m :: (optEntry optRtt (Entry.rtt t) ++ es2))) := by
  have hft : HasFourTuple c.state := by rcases hst with h | h | h <;> rw [h] <;> trivial
  have k := TcpLayerTopCloseArriveClosingGoMatch.close_go_keep_any lwB lwE env hst hrfin (TcpLayerTopCloseArriveClosingGoTailAny.closeWait_fin_of_match hm hrfin) hseg hrst
    hsyn hack hverd hgo hrun
  have hft' : HasFourTuple c'.state := by rcases k.state with h | h | h | h <;> rw [h] <;> trivial
  obtain ⟨ack', r, hlift', hle, s_una, -, s_retrans, s_os, -, s_send, -, -, s_idle, -, -, -,
    s_adv, -⟩ := close_go_stage lwB lwE env hst hrfin (TcpLayerTopCloseArriveClosingGoTailAny.closeWait_fin_of_match hm hrfin) hseg hrst hsyn hack hverd hgo hrun
  rw [hlift] at hlift'
  obtain rfl := TcpLayerArrive.ok_inj hlift'
  obtain ⟨⟨a_us, -, -, -, a_part, -⟩, -, -, w_probe⟩ := s_adv hadv
  have k_una : c'.send.una = ack := by rw [s_una]; simp [hadv]
  have hiss_max : c.send.iss.val < c.send.max.val :=
    Nat.lt_of_le_of_lt env.iss_le_una (Nat.lt_of_lt_of_le hadv hle)
  by_cases hpart : ack.val < c.send.max.val
  · obtain ⟨-, p_r1, p_os⟩ := a_part hpart
    have p_us : r.retrans.una_since = c.now := a_us.1
    have hold := (hm.snd_sync hft hiss_max).2.1
    have hnew := (hsnd hft' (by rw [k.iss, k.max]; exact hiss_max)).2.1
    rw [TcpLayerTopDataGeneralGoAdvRow.sndState_react inc x m _ (split_react hes2), k_una,
      show (procInc inc [Entry.received x m]).proto = inc.proto ++ [.received x] by
        rw [proto_procInc inc x m []]; exact List.append_nil _] at hnew
    have hnew' : (sndState inc.agreed (inc.proto ++ [.received x])).una =
        UInt32.ofNat ack.val := hnew
    have hmoved : ((sndState inc.agreed inc.proto).una !=
        (sndState inc.agreed (inc.proto ++ [.received x])).una) = true := by
      rw [hold, hnew']
      exact TcpLayerTopDataGeneralGoAdvRow.ofNat32_bne hadv
        (TcpLayerTopDataGeneralGoAdvRow.ack_sub_lt hle env.flight_le)
    have r_iss : c'.send.iss.val < c'.send.una.val := by
      rw [k.iss, k_una]; exact Nat.lt_of_le_of_lt env.iss_le_una hadv
    have r_flight : c'.send.max.val - c'.send.una.val ≤ 1073741826 := by
      rw [k_una, k.max]; exact TcpLayerTopDataGeneralGoAdvRow.flight_after hadv env.flight_le
    have r_tw : c'.state ≠ .TimeWait := by
      intro htw
      obtain ⟨at', hfs⟩ := k.tw_fin_sent htw
      have h1 := (k.fin_acked at' hfs).mpr htw
      have h2 := (hfin_flight at' hfs).2
      rw [k_una] at h1
      omega
    have r_ack : x.seg.header.flags.ack = true := by
      show x.arrival.segment.header.flags.ack = true
      rw [hxa]; exact hack
    have r_since : c'.retrans.una_since.val = x.t := by rw [s_retrans, p_us, hxt]
    have r_r1 : c'.retrans.r1_advised = false := by rw [s_retrans]; exact p_r1
    have r_os : c'.idle = .On → c'.outstanding_since = c'.retrans.una_since := by
      intro hon
      rw [s_os, s_retrans, p_us]
      exact p_os (s_idle.symm.trans hon)
    have r_probe : c'.send.window = 0#u64 → c'.retrans.probe_since = seq.FAR := by
      intro hw
      rw [s_retrans]
      exact w_probe (by rw [← s_send]; exact hw)
    exact TcpLayerTopDataGeneralGoAdvRtt.advancing_ack_retrans_sync (split_react hes2) hsnd hmoved
      r_iss r_flight r_tw r_ack hact r_since r_r1 r_os r_probe
  · intro _ hlt
    rw [k_una, k.max] at hlt
    exact absurd hlt hpart

#print axioms close_go_retrans_sync_adv

/-- A CLOSING or LAST-ACK row preserves its retransmission stall after an ACK
that leaves SND.UNA at ISS. Once the SYN is acknowledged, a zero window
before or after the ACK restarts the stall (RFC 9293 section 3.8.6.1).
The receive tail keeps the ACK stage's timers and send record. SND.UNA
does not pass the local FIN, so the row stays out of TIME-WAIT. -/
theorem close_go_retrans_sync_stay (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {l l' : List (CallsEv Msg)} {nm nm' : Nat} {c c2 c' : conn.Conn B E} {inc : Inc Msg}
    {rs : ReceiveState} {arv : Arrival} {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    {reply : arrive.Reply} {x : Rx} {m : RecvMore} {t : Nat} {optRtt : Option Nat}
    {es2 : List (Entry Msg)} {ack : U64}
    (env : OpenEnv deviceMtu lwB lwE c inc.agreed inc.proto rs)
    (hm : RowMatchesInc deviceMtu lwB lwE l nm c inc)
    (hst : c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck) (hrfin : c.recv.fin = true)
    (hseg : SegRel sg arv.segment)
    (hrst : arv.segment.header.flags.rst = false) (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true)
    (hverd : rxVerd c arv.segment = .accept ∨
      (rxVerd c arv.segment = .outsideWindow ∧ rxRcvWnd c = 0 ∧
        ((arv.segment.header.seq = rxRcvNxt c ∧
            (arv.segment.header.flags.ack = true ∨ arv.segment.header.flags.urg = true)) ∨
         (arv.segment.header.seq = rxRcvNxt c + 1 ∧ arv.segment.header.flags.ack = true))))
    (hxa : x.arrival = arv)
    (hact : x.d.action = .process) (hxt : x.t = c.now.val)
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with iR iM eR eM c sg bytes sack sack_len ce =
      ok (reply, c'))
    (hlift : seq.lift_seq c.send.una sg.ack = ok ack) (hadv : ¬ c.send.una.val < ack.val)
    (hes2 : ∀ e ∈ es2, ReactEntry e)
    (hfin_flight : ∀ at' : U64, c.send.fin = .Sent at' →
      c.send.una.val ≤ at'.val ∧ at'.val + 1 = c.send.max.val)
    (hsnd : Fld.snd_sync.holds deviceMtu lwB lwE l' nm' c'
      (procInc inc (.received x m :: (optEntry optRtt (Entry.rtt t) ++ es2)))) :
    Fld.retrans_sync.holds deviceMtu lwB lwE l' nm' c'
      (procInc inc (.received x m :: (optEntry optRtt (Entry.rtt t) ++ es2))) := by
  dsimp only [Fld.holds]
  intro _ flight
  have hft : HasFourTuple c.state := by rcases hst with h | h | h <;> rw [h] <;> trivial
  have hntw : c.state ≠ .TimeWait := by rcases hst with h | h | h <;> rw [h] <;> intro h' <;> cases h'
  have k := TcpLayerTopCloseArriveClosingGoMatch.close_go_keep_any lwB lwE env hst hrfin (TcpLayerTopCloseArriveClosingGoTailAny.closeWait_fin_of_match hm hrfin) hseg hrst
    hsyn hack hverd hgo hrun
  have hft' : HasFourTuple c'.state := by rcases k.state with h | h | h | h <;> rw [h] <;> trivial
  obtain ⟨ack', _r, hlift', -, s_una, -, -, -, -, -, -, -, s_idle, -, -, -, -⟩ :=
    close_go_stage lwB lwE env hst hrfin (TcpLayerTopCloseArriveClosingGoTailAny.closeWait_fin_of_match hm hrfin) hseg hrst hsyn hack hverd hgo hrun
  rw [hlift] at hlift'
  obtain rfl := TcpLayerArrive.ok_inj hlift'
  have k_una : c'.send.una = c.send.una := by rw [s_una]; simp [hadv]
  -- the receive tail keeps the ACK stage's retransmission state and send record
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hshape, -⟩ :=
    TcpLayerTopCloseArriveClosingGoTailAny.close_tail_any lwB lwE env hst hrfin
      hseg hrst hsyn hack hverd hgo hrun
  have e_retrans : c'.retrans = c2.retrans := by rw [hshape]
  have e_os : c'.outstanding_since = c2.outstanding_since := by rw [hshape]
  have e_send : c'.send = c2.send := by rw [hshape]
  -- the shared same-ACK walk
  have hopen : c.state = .Established ∨ c.state = .FinWait1 ∨ c.state = .FinWait2 ∨
      c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck := by
    rcases hst with h | h | h
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))
  obtain ⟨w_zero, w_nz, w_preSyn⟩ :=
    TcpLayerTopDataArriveQuietResidual.same_ack_retrans_walk lwE env.sacked
      (Nat.lt_of_le_of_lt env.una_le_max env.max_lim) hopen hgo hlift (Nat.le_of_not_lt hadv)
  -- SND.UNA stays below our FIN, so the row stays out of TIME-WAIT
  have r_tw : c'.state ≠ .TimeWait := by
    intro htw
    obtain ⟨at', hfs⟩ := k.tw_fin_sent htw
    have h1 := (k.fin_acked at' hfs).mpr htw
    have h2 := (hfin_flight at' hfs).1
    rw [k_una] at h1
    omega
  -- the log after the receive, from the processed row's `snd_sync`
  have hsnd1 : Fld.snd_sync.holds deviceMtu lwB lwE l' nm' c' (procInc inc [Entry.received x m]) := by
    dsimp only [Fld.holds] at hsnd ⊢
    intro h1 h2
    have h := hsnd h1 h2
    rwa [TcpLayerTopDataGeneralGoAdvRow.sndState_react inc x m _ (split_react hes2),
      TcpLayerTopDataGeneralGoAdvRow.peerSyn_react inc x m _ (split_react hes2)] at h
  have hiu' : c'.send.iss.val ≤ c'.send.una.val := by
    rw [k.iss, k_una]
    exact env.iss_le_una
  have hss1 := hsnd1 hft' (Nat.lt_of_le_of_lt hiu' flight)
  have hp1 : (procInc inc [Entry.received x m]).proto = inc.proto ++ [.received x] := by
    rw [proto_procInc inc x m []]; exact List.append_nil _
  have ha1 : (procInc inc [Entry.received x m]).agreed = inc.agreed := rfl
  rw [hp1, ha1] at hss1
  have hsa1 : (sndState inc.agreed (inc.proto ++ [.received x])).synAcked =
      decide (c.send.iss.val < c.send.una.val) := by
    rw [hss1.2.2.2.1, k.iss, k_una]
  have huna1 : (sndState inc.agreed (inc.proto ++ [.received x])).una =
      UInt32.ofNat c.send.una.val := by
    rw [hss1.2.1, k_una]
  have hzw1 : zeroWindowRegime inc.agreed (inc.proto ++ [.received x]) =
      (decide (c.send.iss.val < c.send.una.val) && decide (c'.send.window = 0#u64)) := by
    by_cases acked : c.send.iss.val < c.send.una.val
    · have afterAcked : c'.send.iss.val < c'.send.una.val := by rwa [k.iss, k_una]
      have adopted := TcpLayerTopDataArriveQuietInputs.adoptedZero_of_snd_sync
        hsnd1 hft' r_tw afterAcked k.una_le
      unfold zeroWindowRegime
      rw [hsa1, decide_eq_true acked, Bool.true_and, Bool.true_and, Bool.eq_iff_iff,
        decide_eq_true_eq]
      exact adopted
    · simp only [zeroWindowRegime, hsa1, decide_eq_false acked, Bool.false_and]
  have hack_x : x.seg.header.flags.ack = true := by
    show x.arrival.segment.header.flags.ack = true; rw [hxa]; exact hack
  have hsyn_x : x.seg.header.flags.syn = false := by
    show x.arrival.segment.header.flags.syn = false; rw [hxa]; exact hsyn
  have synced := TcpLayerTopDataArriveQuietResidual.same_ack_retrans_sync_row
    (l' := l') (nm' := nm') (m := m) (rs := optEntry optRtt (Entry.rtt t) ++ es2) hm hft hntw
    env.iss_le_una env.una_le_max env.flight_le k_una k.max s_idle hsa1 huna1 hzw1
    hack_x hsyn_x hact hxt (split_react (optRtt := optRtt) (t := t) hes2)
    (fun flight acked hz => by
      rw [e_retrans, e_os]
      exact w_zero flight acked (by rwa [e_send] at hz))
    (fun h0 h1 => by
      rw [e_retrans, e_os]
      exact w_nz h0 (by rwa [e_send] at h1))
    (fun flight early => by
      rw [e_retrans, e_os, e_send]
      exact w_preSyn flight early)
  exact synced hft' flight

#print axioms close_go_retrans_sync_stay

/-- **`karn_sync` of the processed CLOSING or LAST-ACK row after an ACK of new
data** (`ack`), the ACK of our SYN included (RFC 6298 section 3). A Karn
marker the run clears with Timestamps off is covered by this ACK
(`w_karn_covered`), so the run takes its sample (`ackRttSample`), the first
reaction entry (`w_rtt_native`), which follows every original send; otherwise
the marker and its history are the old row's
(`TcpLayerTopDataGeneralGo.advancing_ack_karn_received` on `AckAdvancingKarn`). -/
theorem close_go_karn_sync_adv (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {l l' : List (CallsEv Msg)} {nm nm' : Nat} {c c2 c' : conn.Conn B E} {inc : Inc Msg}
    {rs : ReceiveState} {arv : Arrival} {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    {reply : arrive.Reply} {x : Rx} {m : RecvMore} {t : Nat} {optRtt : Option Nat}
    {es2 : List (Entry Msg)} {ack : U64}
    (env : OpenEnv deviceMtu lwB lwE c inc.agreed inc.proto rs)
    (hm : RowMatchesInc deviceMtu lwB lwE l nm c inc)
    (hst : c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck) (hrfin : c.recv.fin = true)
    (hseg : SegRel sg arv.segment)
    (hrst : arv.segment.header.flags.rst = false) (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true)
    (hverd : rxVerd c arv.segment = .accept ∨
      (rxVerd c arv.segment = .outsideWindow ∧ rxRcvWnd c = 0 ∧
        ((arv.segment.header.seq = rxRcvNxt c ∧
            (arv.segment.header.flags.ack = true ∨ arv.segment.header.flags.urg = true)) ∨
         (arv.segment.header.seq = rxRcvNxt c + 1 ∧ arv.segment.header.flags.ack = true))))
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with iR iM eR eM c sg bytes sack sack_len ce =
      ok (reply, c'))
    (hlift : seq.lift_seq c.send.una sg.ack = ok ack) (hadv : c.send.una.val < ack.val)
    (hes2 : ∀ e ∈ es2, ReactEntry e)
    (htime : ∀ e ∈ entries inc.log, e.time ≤ c.now.val)
    (w_rtt_native : ∀ ack : U64, seq.lift_seq c.send.una sg.ack = ok ack →
      c.send.una.val < ack.val → ∀ tv : U32, conn.Conn.tx_tsval iR iM eR eM c = ok tv →
      optRtt = (TcpLayerTopCloseArriveAckSpec.ackRttSample c sg.stamps ack tv).map
        fun sample => sample.acknowledged_at.val - sample.sent_at.val)
    (w_karn_covered : ∀ ack : U64, seq.lift_seq c.send.una sg.ack = ok ack →
      c.send.una.val < ack.val →
      c'.agreed.stamps = .Off → c'.karn.active = false → c.karn.active = true →
      c.karn.seq.val ≤ ack.val) :
    Fld.karn_sync.holds deviceMtu lwB lwE l' nm' c'
      (procInc inc (.received x m :: (optEntry optRtt (Entry.rtt t) ++ es2))) := by
  have hft : HasFourTuple c.state := by rcases hst with h | h | h <;> rw [h] <;> trivial
  have k := TcpLayerTopCloseArriveClosingGoMatch.close_go_keep_any lwB lwE env hst hrfin (TcpLayerTopCloseArriveClosingGoTailAny.closeWait_fin_of_match hm hrfin) hseg hrst
    hsyn hack hverd hgo hrun
  obtain ⟨ack', _r, hlift', hle, s_una, -, -, -, -, -, s_agr, -, -, -, -, -, -⟩ :=
    close_go_stage lwB lwE env hst hrfin (TcpLayerTopCloseArriveClosingGoTailAny.closeWait_fin_of_match hm hrfin) hseg hrst hsyn hack hverd hgo hrun
  rw [hlift] at hlift'
  obtain rfl := TcpLayerArrive.ok_inj hlift'
  have k_una : c'.send.una = ack := by rw [s_una]; simp [hadv]
  -- the ACK stage's Karn marker (the ACK of our SYN included), kept by the receive tail
  have hflight : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
    rw [UScalarTy.Usize_numBits_eq]
    have := env.flight_le
    rcases System.Platform.numBits_eq with hb | hb <;> rw [hb] <;> omega
  obtain ⟨_step2, c2', hrun2, s_karn⟩ :=
    TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_advancing_karn_spec _ _ _ _
      lwB lwE c sg sack sack_len ack hlift (TcpEffect.AckInside.of_una_le hadv.le hle) env.state env.cold env.send_buf env.flight.planning
      env.sacked env.iss_lo
      (by have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega)
      env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
      (by have := env.una_le_max; have := env.max_lim; omega) env.next_lim env.send_shift
      env.cong env.rtt_valid env.rtt_bounded hflight hadv
  rw [hgo] at hrun2
  obtain ⟨-, hc2⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj hrun2)
  rw [← hc2] at s_karn
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hshape, -⟩ :=
    TcpLayerTopCloseArriveClosingGoTailAny.close_tail_any lwB lwE env hst hrfin
      hseg hrst hsyn hack hverd hgo hrun
  have e_karn : c'.karn = c2.karn := by rw [hshape]
  obtain ⟨tv, htv, -⟩ := TcpLayerTopCloseSpec.tx_tsval_spec iR iM eR eM c
  by_cases hcl : c'.agreed.stamps = .Off ∧ c'.karn.active = false ∧ c.karn.active = true
  · have hcov := w_karn_covered ack hlift hadv hcl.1 hcl.2.1 hcl.2.2
    have hoffc : c.agreed.stamps = .Off := by rw [← s_agr]; exact hcl.1
    obtain ⟨-, -, i, s0, n0, -, hent, hst0, -⟩ := (hm.karn_sync hft).1 hcl.2.2
    have hsent : c.karn.sent_at.val ≤ c.now.val := by
      rw [← hst0]; exact htime _ (List.mem_of_getElem? hent)
    have hsome := w_rtt_native ack hlift hadv tv htv
    simp only [TcpLayerTopCloseArriveAckSpec.ackRttSample, hcl.2.2, hcov, hsent, and_self,
      ↓reduceIte, Option.map_some] at hsome
    obtain ⟨d, hd⟩ : ∃ d, optRtt = some d := ⟨_, hsome⟩
    subst hd
    exact TcpLayerTopDataGeneralGo.karn_cleared_by_rtt_reaction lwB lwE hcl.2.1 (split_react hes2)
      (j := 0) (t := t) (delay := d) rfl
  · exact TcpLayerTopDataGeneralGo.advancing_ack_karn_received (l' := l') lwB lwE hm hft
      s_karn e_karn (by rw [k_una]) (Nat.le_of_lt hadv) k.max (by rw [s_agr])
      (fun h1 h2 => by
        cases h3 : c.karn.active
        · rfl
        · exact absurd ⟨h1, h2, h3⟩ hcl)
      (split_react hes2)

#print axioms close_go_karn_sync_adv

/-- **`karn_sync` of the processed CLOSING or LAST-ACK row after an ACK of
nothing new that starts no fast retransmit** (`ack`, SEG.ACK ≤ SND.UNA; RFC
6298 section 3, RFC 5681 section 3.2): the ACK stage's duplicate outcome
(`close_go_stage`, `AckDuplicateOutcome`) keeps the Karn marker unless the
segment is a third duplicate ACK `duplicate` handles (`hquiet`: SEG.ACK =
SND.UNA, no text, no FIN, data in flight and `DuplicateFirstGuard`); the
receive tail keeps the stage's marker, and the receive and its reactions keep
`karn_sync` (`rxQuiet_karn`, `karn_reaction_append_any`). As
`TcpLayerTopDataGeneralGoReact.same_ack_karn_quiet` on ESTABLISHED. -/
theorem close_go_karn_sync_stay (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {l l' : List (CallsEv Msg)} {nm nm' : Nat} {c c2 c' : conn.Conn B E} {inc : Inc Msg}
    {rs : ReceiveState} {arv : Arrival} {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    {reply : arrive.Reply} {x : Rx} {m : RecvMore} {t : Nat} {optRtt : Option Nat}
    {es2 : List (Entry Msg)} {ack : U64}
    (env : OpenEnv deviceMtu lwB lwE c inc.agreed inc.proto rs)
    (hm : RowMatchesInc deviceMtu lwB lwE l nm c inc)
    (hst : c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck) (hrfin : c.recv.fin = true)
    (hseg : SegRel sg arv.segment)
    (hrst : arv.segment.header.flags.rst = false) (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true)
    (hverd : rxVerd c arv.segment = .accept ∨
      (rxVerd c arv.segment = .outsideWindow ∧ rxRcvWnd c = 0 ∧
        ((arv.segment.header.seq = rxRcvNxt c ∧
            (arv.segment.header.flags.ack = true ∨ arv.segment.header.flags.urg = true)) ∨
         (arv.segment.header.seq = rxRcvNxt c + 1 ∧ arv.segment.header.flags.ack = true))))
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with iR iM eR eM c sg bytes sack sack_len ce =
      ok (reply, c'))
    (hlift : seq.lift_seq c.send.una sg.ack = ok ack) (hadv : ¬ c.send.una.val < ack.val)
    (hes2 : ∀ e ∈ es2, ReactEntry e)
    (hquiet : ¬ (ack = c.send.una ∧ sg.text = 0#usize ∧
      ((sg.flags &&& arrive.FIN) != 0#u8) = false ∧ c.send.una.val < c.send.max.val ∧
      TcpLayerTopCloseArriveUnaSpec.DuplicateFirstGuard c sg.window ∧
      c.send.iss.val < c.send.una.val)) :
    Fld.karn_sync.holds deviceMtu lwB lwE l' nm' c'
      (procInc inc (.received x m :: (optEntry optRtt (Entry.rtt t) ++ es2))) := by
  have hft : HasFourTuple c.state := by rcases hst with h | h | h <;> rw [h] <;> trivial
  have k := TcpLayerTopCloseArriveClosingGoMatch.close_go_keep_any lwB lwE env hst hrfin (TcpLayerTopCloseArriveClosingGoTailAny.closeWait_fin_of_match hm hrfin) hseg hrst
    hsyn hack hverd hgo hrun
  obtain ⟨ack', _r, hlift', -, s_una, -, -, -, s_karn, -, s_agr, -, -, -, -, -, -, s_dup⟩ :=
    close_go_stage lwB lwE env hst hrfin (TcpLayerTopCloseArriveClosingGoTailAny.closeWait_fin_of_match hm hrfin) hseg hrst hsyn hack hverd hgo hrun
  rw [hlift] at hlift'
  obtain rfl := TcpLayerArrive.ok_inj hlift'
  have k_una : c'.send.una = c.send.una := by rw [s_una]; simp [hadv]
  obtain ⟨before, hbu, hbm, hbi, hbk, hiff, hout, -⟩ := s_dup hadv
  -- the duplicate stage starts no fast retransmit
  have hnot : (((((ack = before.send.una) && (sg.text = 0#usize)) &&
      (¬ ((sg.flags &&& arrive.FIN) != 0#u8))) && (before.send.max > before.send.una)) &&
      (before.send.una > before.send.iss)) ≠ true ∨
      ¬ TcpLayerTopCloseArriveUnaSpec.DuplicateFirstGuard before sg.window := by
    by_cases hd : (((((ack = before.send.una) && (sg.text = 0#usize)) &&
        (¬ ((sg.flags &&& arrive.FIN) != 0#u8))) && (before.send.max > before.send.una)) &&
        (before.send.una > before.send.iss)) = true
    · right
      intro hg
      apply hquiet
      have hdv := hd
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hdv
      refine ⟨hdv.1.1.1.1.trans hbu, hdv.1.1.1.2, ?_, ?_, hiff.mp hg, ?_⟩
      · cases hx : ((sg.flags &&& arrive.FIN) != 0#u8)
        · rfl
        · simp [hx] at hd
      · have := hdv.1.2; rw [hbm, hbu] at this; exact this
      · have := hdv.2; rw [hbi, hbu] at this; exact this
    · exact Or.inl hd
  obtain ⟨hseq, hsent, hactive, -, -⟩ := hout
  have hka : c'.karn.active = c.karn.active := by rw [s_karn, hactive hnot, hbk]
  have hks : c'.karn.seq = c.karn.seq := by rw [s_karn, hseq, hbk]
  have hkt : c'.karn.sent_at = c.karn.sent_at := by rw [s_karn, hsent, hbk]
  have before_holds : Fld.karn_sync.holds deviceMtu lwB lwE l nm c' inc := by
    dsimp only [Fld.holds]
    intro _
    obtain ⟨activeBefore, inactiveBefore⟩ := hm.karn_sync hft
    rw [hka, hks, hkt, k_una, k.max, s_agr]
    exact ⟨activeBefore, inactiveBefore⟩
  have kept : TcpLayerTopFrame.FieldKept deviceMtu .karn_sync nm l l' inc (procInc inc [.received x m]) :=
    TcpLayerTopFrame.rxQuiet_karn (nm := nm) (l := l) (l' := l') (inc := inc) (x := x) (m := m)
  have received := kept B E iR iM eR eM lwB lwE c' before_holds
  have result := TcpLayerTopDataGeneralGoReact.karn_reaction_append_any lwB lwE
    (es := optEntry optRtt (Entry.rtt t) ++ es2)
    (split_react (optRtt := optRtt) (t := t) hes2) received
  simp only [procInc, List.map_cons, List.map_nil, List.append_assoc,
    List.singleton_append] at result ⊢
  exact result

#print axioms close_go_karn_sync_stay

/-- **`karn_sync` of the processed CLOSING or LAST-ACK row at a third duplicate
ACK** (`hthird`: SEG.ACK = SND.UNA, no text, no FIN, data in flight and
`DuplicateFirstGuard`; RFC 5681 section 3.2, RFC 6298 section 3): the
duplicate stage clears the Karn marker (`close_go_stage`, `AckDuplicateOutcome`),
the receive tail keeps the stage's marker, and every earlier send is followed by
the `.lossDetected` entry of `lossSuffix` (`go_slice_third_duplicate_karn_field`).
As `TcpLayerTopDataGeneralGoReact.same_ack_karn_third` on ESTABLISHED. -/
theorem close_go_karn_sync_third (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {l' : List (CallsEv Msg)} {nm' : Nat} {c c2 c' : conn.Conn B E} {inc : Inc Msg}
    {rs : ReceiveState} {arv : Arrival} {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    {reply : arrive.Reply} {x : Rx} {m : RecvMore} {ack : U64} {optUrg : Option Nat}
    (reduced : Bool)
    (env : OpenEnv deviceMtu lwB lwE c inc.agreed inc.proto rs)
    (hst : c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck) (hrfin : c.recv.fin = true)
    (hcwfin : c.state = .CloseWait → ∀ at' : U64, c.send.fin ≠ .Sent at')
    (hseg : SegRel sg arv.segment)
    (hrst : arv.segment.header.flags.rst = false) (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true)
    (hverd : rxVerd c arv.segment = .accept ∨
      (rxVerd c arv.segment = .outsideWindow ∧ rxRcvWnd c = 0 ∧
        ((arv.segment.header.seq = rxRcvNxt c ∧
            (arv.segment.header.flags.ack = true ∨ arv.segment.header.flags.urg = true)) ∨
         (arv.segment.header.seq = rxRcvNxt c + 1 ∧ arv.segment.header.flags.ack = true))))
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with iR iM eR eM c sg bytes sack sack_len ce =
      ok (reply, c'))
    (hlift : seq.lift_seq c.send.una sg.ack = ok ack) (hadv : ¬ c.send.una.val < ack.val)
    (hthird : ack = c.send.una ∧ sg.text = 0#usize ∧
      ((sg.flags &&& arrive.FIN) != 0#u8) = false ∧ c.send.una.val < c.send.max.val ∧
      TcpLayerTopCloseArriveUnaSpec.DuplicateFirstGuard c sg.window ∧
      c.send.iss.val < c.send.una.val) :
    Fld.karn_sync.holds deviceMtu lwB lwE l' nm' c' (procInc inc (Entry.received x m ::
      (optEntry optUrg (fun n => Entry.report x.t (.urgent n)) ++
        TcpLayerTopDataGeneralGoReact.lossSuffix c c2 x.t reduced))) := by
  obtain ⟨ack', _r, hlift', -, -, -, -, -, s_karn, -, -, -, -, -, -, -, -, s_dup⟩ :=
    close_go_stage lwB lwE env hst hrfin hcwfin hseg hrst hsyn hack hverd hgo hrun
  rw [hlift] at hlift'
  obtain rfl := TcpLayerArrive.ok_inj hlift'
  obtain ⟨before, hbu, hbm, hbi, -, hiff, hout, hcong, -⟩ := s_dup hadv
  obtain ⟨hack_eq, hempty, hnofin, hflight, hguard, issued⟩ := hthird
  have hdup : (((((ack = before.send.una) && (sg.text = 0#usize)) &&
      (¬ ((sg.flags &&& arrive.FIN) != 0#u8))) && (before.send.max > before.send.una)) &&
      (before.send.una > before.send.iss)) = true := by
    have hf : before.send.una.val < before.send.max.val := by rw [hbu, hbm]; exact hflight
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨⟨⟨⟨hack_eq.trans hbu.symm, hempty⟩, by simp [hnofin]⟩, hf⟩, ?_⟩
    rw [hbi, hbu]
    exact issued
  have h := TcpLayerTopDataGeneralGo.go_slice_third_duplicate_karn_field (deviceMtu := deviceMtu) (l := l') (nm := nm')
    (inc := inc) (x := x) (m := m) (urgent := optUrg) (reduced := reduced) lwB lwE hdup
    (hiff.mpr hguard) hout s_karn
  simp only [hbu, ← hcong] at h
  simpa only [TcpLayerTopDataGeneralGoReact.lossSuffix, List.cons_append, List.append_assoc]
    using h

#print axioms close_go_karn_sync_third

end Fields

end TcpLayerTopCloseArriveClosingGoTiming
