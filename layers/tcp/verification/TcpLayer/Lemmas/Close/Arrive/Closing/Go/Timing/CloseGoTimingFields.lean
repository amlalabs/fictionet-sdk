import TcpLayer.Lemmas.Close.Arrive.Closing.Go.Timing.CloseGoTimingFields.Fields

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


section Unestablished

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

/-! ## The fields while our SYN stays unacknowledged

A CLOSING row can still have SND.UNA = ISS (FIN-WAIT-1 entered from
SYN-RECEIVED, `RowsInv.syn_una_iss_sync`). An ACK that does not move SND.UNA
leaves the log unestablished (`snd_sync` of the processed row: our SYN is not
acknowledged), so RFC 6298 section 5.7 does not fire and the RTO state stays. -/

/-- An entry other than an RTT sample, its clearing or a timer expiry keeps the
RTO state when the log after it is not established (RFC 6298 section 5.7 fires
only when the log becomes established). -/
theorem rtoAfter_snoc_unest (p : RtoProfile) (a : Agreed) (tr : List (Entry Msg)) (e : Entry Msg)
    (hkind : (match e with | .rtt _ _ | .rttCleared _ | .timerExpired _ => False | _ => True))
    (hun : established a (proj (tr ++ [e])) = false) :
    rtoAfter p a (tr ++ [e]) = rtoAfter p a tr := by
  unfold rtoAfter
  rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
  unfold rtoStep
  dsimp only
  rw [hun]
  simp only [Bool.and_false, Bool.false_and]
  cases e <;> first | rfl | exact (hkind : False).elim

/-- Entries other than RTT samples, their clearing or timer expiries keep the RTO
state while our SYN is not acknowledged. -/
theorem rtoAfter_append_unest (p : RtoProfile) (a : Agreed) (tr es : List (Entry Msg))
    (hkind : ∀ e ∈ es,
      (match e with | .rtt _ _ | .rttCleared _ | .timerExpired _ => False | _ => True))
    (hsyn : (sndState a (proj (tr ++ es))).synAcked = false) :
    rtoAfter p a (tr ++ es) = rtoAfter p a tr := by
  induction es using List.reverseRecOn with
  | nil => rw [List.append_nil]
  | append_singleton pre e ih =>
    have hpre : ∀ y ∈ pre,
        (match y with | .rtt _ _ | .rttCleared _ | .timerExpired _ => False | _ => True) :=
      fun y hy => hkind y (List.mem_append_left _ hy)
    have hpreSyn : (sndState a (proj (tr ++ pre))).synAcked = false := by
      cases h : (sndState a (proj (tr ++ pre))).synAcked
      · rfl
      · have h2 := TcpProtoSpec.SendStream.sndState_synAcked_append a (proj (tr ++ pre))
          (proj [e]) h
        rw [← TcpProtoSpec.SendStream.proj_append, List.append_assoc] at h2
        rw [h2] at hsyn
        cases hsyn
    have hun : established a (proj ((tr ++ pre) ++ [e])) = false := by
      unfold established
      rw [List.append_assoc, show (sndState a (proj (tr ++ (pre ++ [e])))).synAcked = false from hsyn]
      simp
    rw [← List.append_assoc, rtoAfter_snoc_unest p a _ e
      (hkind e (List.mem_append_right _ List.mem_cons_self)) hun, ih hpre hpreSyn]

#print axioms rtoAfter_snoc_unest
#print axioms rtoAfter_append_unest

/-- **`rto_sync` and the estimator containment of the processed CLOSING row
while our SYN stays unacknowledged** (SND.UNA = ISS and the ACK moves nothing):
the estimator is the old row's, the run takes no sample (`w_rtt_stay`), and
the receive and the reaction keep the RTO state of the unestablished log
(`rtoAfter_append_unest`). `hsnd` is the processed row's `snd_sync`. -/
theorem close_go_rto_sync_syn (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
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
         (arv.segment.header.seq = rxRcvNxt c + 1 ∧ arv.segment.header.flags.ack = true))))
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with iR iM eR eM c sg bytes sack sack_len ce =
      ok (reply, c'))
    (hui : c.send.una = c.send.iss) (hstay : c'.send.una = c.send.una)
    (hiss_max : c.send.iss.val < c.send.max.val)
    (hes2 : ∀ e ∈ es2, ReactEntry e) (hes2_rtt : ∀ e ∈ es2, e.isRtt = false)
    (w_rtt_stay : ∀ ack : U64, seq.lift_seq c.send.una sg.ack = ok ack →
      ¬ c.send.una.val < ack.val → optRtt = none)
    (contained : RttSpec.Precision.ContainsEstimate (RttProofs.tcp c.rtt).estimate
      (rtoAfter tcpEndpointConfig.rto inc.agreed (entries inc.log)).estimate)
    (hsnd : Fld.snd_sync.holds deviceMtu lwB lwE l' nm' c'
      (procInc inc (.received x m :: (optEntry optRtt (Entry.rtt t) ++ es2)))) :
    Fld.rto_sync.holds deviceMtu lwB lwE l' nm' c'
      (procInc inc (.received x m :: (optEntry optRtt (Entry.rtt t) ++ es2))) ∧
    RttSpec.Precision.ContainsEstimate (RttProofs.tcp c'.rtt).estimate
      (rtoAfter tcpEndpointConfig.rto
        (procInc inc (.received x m :: (optEntry optRtt (Entry.rtt t) ++ es2))).agreed
        (entries (procInc inc (.received x m :: (optEntry optRtt (Entry.rtt t) ++ es2))).log)).estimate := by
  have hft : HasFourTuple c.state := by rcases hst with h | h | h <;> rw [h] <;> trivial
  have k := TcpLayerTopCloseArriveClosingGoMatch.close_go_keep_any lwB lwE env hst hrfin (TcpLayerTopCloseArriveClosingGoTailAny.closeWait_fin_of_match hm hrfin) hseg hrst
    hsyn hack hverd hgo hrun
  have hft' : HasFourTuple c'.state := by rcases k.state with h | h | h | h <;> rw [h] <;> trivial
  obtain ⟨ack, r, hlift, -, s_una, s_rtt, -, -, -, -, -, -, -, -, s_same, -, -⟩ :=
    close_go_stage lwB lwE env hst hrfin (TcpLayerTopCloseArriveClosingGoTailAny.closeWait_fin_of_match hm hrfin) hseg hrst hsyn hack hverd hgo hrun
  have hadv : ¬ c.send.una.val < ack.val := by
    intro hadv
    rw [hstay] at s_una
    simp only [hadv, ↓reduceIte] at s_una
    rw [← s_una] at hadv
    exact Nat.lt_irrefl _ hadv
  have hnone := w_rtt_stay ack hlift hadv
  subst hnone
  have hsame : c'.rtt = c.rtt := s_rtt.trans (s_same hadv).1
  have hsyn' := synAcked_false_of_stay hft' k.iss k.max hiss_max (by rw [hstay, hui, k.iss]) hsnd
  have hlog : entries (procInc inc (.received x m :: (optEntry none (Entry.rtt t) ++ es2))).log =
      entries inc.log ++ (Entry.received x m :: es2) := by
    rw [procInc_entries]; simp [optEntry]
  have hag : (procInc inc (.received x m :: (optEntry none (Entry.rtt t) ++ es2))).agreed =
      inc.agreed := rfl
  have hproj : (procInc inc (.received x m :: (optEntry none (Entry.rtt t) ++ es2))).proto =
      proj (entries inc.log ++ (Entry.received x m :: es2)) := by
    rw [← hlog]; rfl
  have hkeep : rtoAfter tcpEndpointConfig.rto inc.agreed (entries inc.log ++ (Entry.received x m :: es2)) =
      rtoAfter tcpEndpointConfig.rto inc.agreed (entries inc.log) := by
    refine rtoAfter_append_unest _ _ _ _ (fun e he => ?_) (by rw [← hproj]; exact hsyn')
    rcases List.mem_cons.mp he with h | h
    · rw [h]; trivial
    · rcases hes2 e h with ⟨t', r', rfl⟩ | ⟨t', n, rfl⟩ | ⟨t', cv, rfl⟩ | ⟨t', rfl⟩ | ⟨t', y, rfl⟩
      · cases hes2_rtt _ h
      all_goals trivial
  refine ⟨?_, ?_⟩
  · dsimp only [Fld.holds]
    intro _
    rw [hlog, hag, hsame]
    refine TcpLayerRtoWhole.stored_kept hkeep (List.forall_mem_cons.mpr ⟨rfl, fun e member => ?_⟩)
      (hm.rto_sync hft)
    rcases hes2 e member with ⟨t', r', rfl⟩ | ⟨t', n, rfl⟩ | ⟨t', cv, rfl⟩ | ⟨t', rfl⟩ | ⟨t', y, rfl⟩
    · cases hes2_rtt _ member
    all_goals rfl
  · rw [hlog, hag, hkeep, hsame]
    exact contained

#print axioms close_go_rto_sync_syn

/-- **`retrans_timer_ge_lastSend` of the processed CLOSING row while our SYN stays
unacknowledged**: SND.UNA and its last send stay; the timer is the old one or
past it (the old row's field), or, from off, armed at now plus the RTO
(`handle_ece`), past the last send (`htime`) plus its RTO (`lastSend_rto_le` and the
old row's `rto_sync`). -/
theorem close_go_retrans_timer_syn (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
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
         (arv.segment.header.seq = rxRcvNxt c + 1 ∧ arv.segment.header.flags.ack = true))))
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with iR iM eR eM c sg bytes sack sack_len ce =
      ok (reply, c'))
    (hui : c.send.una = c.send.iss) (hstay : c'.send.una = c.send.una)
    (hiss_max : c.send.iss.val < c.send.max.val)
    (hes2 : ∀ e ∈ es2, ReactEntry e) (hes2_rtt : ∀ e ∈ es2, e.isRtt = false)
    (w_rtt_stay : ∀ ack : U64, seq.lift_seq c.send.una sg.ack = ok ack →
      ¬ c.send.una.val < ack.val → optRtt = none)
    (hsnd : Fld.snd_sync.holds deviceMtu lwB lwE l' nm' c'
      (procInc inc (.received x m :: (optEntry optRtt (Entry.rtt t) ++ es2))))
    (hshape : ShapeOk (entries inc.log))
    (htime : ∀ e ∈ entries inc.log, e.time ≤ c.now.val) :
    Fld.retrans_timer_ge_lastSend.holds deviceMtu lwB lwE l' nm' c'
      (procInc inc (.received x m :: (optEntry optRtt (Entry.rtt t) ++ es2))) := by
  have hft : HasFourTuple c.state := by rcases hst with h | h | h <;> rw [h] <;> trivial
  have k := TcpLayerTopCloseArriveClosingGoMatch.close_go_keep_any lwB lwE env hst hrfin (TcpLayerTopCloseArriveClosingGoTailAny.closeWait_fin_of_match hm hrfin) hseg hrst
    hsyn hack hverd hgo hrun
  obtain ⟨ack, r, hlift, -, s_una, -, -, -, -, -, -, -, -, s_rt, s_same, -, -⟩ :=
    close_go_stage lwB lwE env hst hrfin (TcpLayerTopCloseArriveClosingGoTailAny.closeWait_fin_of_match hm hrfin) hseg hrst hsyn hack hverd hgo hrun
  have hadv : ¬ c.send.una.val < ack.val := by
    intro hadv
    rw [hstay] at s_una
    simp only [hadv, ↓reduceIte] at s_una
    rw [← s_una] at hadv
    exact Nat.lt_irrefl _ hadv
  have hnone := w_rtt_stay ack hlift hadv
  subst hnone
  obtain ⟨-, hrt, hge⟩ := s_same hadv
  dsimp only [Fld.holds]
  intro _ running houts t0 r0 last
  have hlog : entries (procInc inc (.received x m :: (optEntry none (Entry.rtt t) ++ es2))).log =
      (entries inc.log ++ [Entry.received x m]) ++ es2 := by
    rw [procInc_entries]; simp [optEntry]
  have hag : (procInc inc (.received x m :: (optEntry none (Entry.rtt t) ++ es2))).agreed =
      inc.agreed := rfl
  have hft' : HasFourTuple c'.state := by rcases k.state with h | h | h | h <;> rw [h] <;> trivial
  have hsyn' := synAcked_false_of_stay hft' k.iss k.max hiss_max (by rw [hstay, hui, k.iss]) hsnd
  have hunest : established inc.agreed (proj (entries inc.log ++ [Entry.received x m])) = false := by
    have hproj : (procInc inc (.received x m :: (optEntry none (Entry.rtt t) ++ es2))).proto =
        proj ((entries inc.log ++ [Entry.received x m]) ++ es2) := by
      rw [← hlog]; rfl
    rw [hproj, hag] at hsyn'
    cases h : (sndState inc.agreed (proj (entries inc.log ++ [Entry.received x m]))).synAcked
    · unfold established; rw [h]; simp
    · have h2 := TcpProtoSpec.SendStream.sndState_synAcked_append inc.agreed
        (proj (entries inc.log ++ [Entry.received x m])) (proj es2) h
      rw [← TcpProtoSpec.SendStream.proj_append] at h2
      rw [h2] at hsyn'
      cases hsyn'
  rw [hlog, hag, TcpLayerTopDataGeneralGoAdvRtt.lastSend_append_react _ _ _ _ _ hes2 hes2_rtt,
    TcpLayerTopDataProcRetransObs.lastSend_snoc_nonSent_nonRtt tcpEndpointConfig.rto inc.agreed
      (entries inc.log) (Entry.received x m) _ trivial (synRtoReinit_false_of_unestablished hunest),
    hstay] at last
  rw [hstay] at houts
  have hk_max := congrArg UScalar.val k.max
  have hrt' : c'.timers.retransmit = r.timers.retransmit := by
    rcases s_rt with h | ⟨-, h⟩
    · exact h
    · exact absurd h running
  rw [hrt']
  by_cases hfar : c.timers.retransmit = seq.FAR
  · rcases hrt with kept | armed
    · exact absurd (hrt'.trans (kept.trans hfar)) running
    · -- armed at now plus the old RTO: SND.UNA's last send is at most now, its RTO at
      -- most the old row's (`lastSend_rto_le`, the old row's `rto_sync`)
      have hr0 : r0 ≤ (rtoAfter tcpEndpointConfig.rto inc.agreed (entries inc.log)).rto :=
        lastSend_rto_le _ _ hshape _ t0 r0 last
      have hrto_old := (hm.rto_sync hft).1
      obtain ⟨e, he, het⟩ := TcpLayerTopDataGeneralGoAdvRtt.lastSend_time _ _ _ _ last
      have sentBy : t0 ≤ c.now.val := het ▸ htime e he
      have deadline : (core.num.U64.saturating_add c.now (TcpEffect.rtoMs c)).val
          = r.timers.retransmit.val := by rw [armed]
      rw [core.num.U64.saturating_add_val_eq, TcpEffect.rtoMs_val]
        at deadline
      have hfar' : seq.FAR.val = 18446744073709551615 := by
        simp [seq.FAR_eq, core.num.U64.MAX, U64.rMax]
      have hmax : UScalar.max UScalarTy.U64 = 18446744073709551615 := by
        simp [U64.max, U64.numBits]
      rw [hmax, hfar'] at deadline
      have notFar : r.timers.retransmit.val ≠ 18446744073709551615 := by
        intro hv
        apply running
        rw [hrt']
        apply UScalar.eq_of_val_eq
        rw [hv, hfar']
      have restart : t0 + c.rtt.rto.val ≤ r.timers.retransmit.val := by
        have _rtt_1 : c.rtt.rto.val = c.incarnation.rtt.rto.val := rfl
        simp only [conn.Conn.rtt] at *; omega
      have cast : ((t0 + c.rtt.rto.val : Nat) : Rat) ≤ (r.timers.retransmit.val : Rat) :=
        Nat.cast_le.mpr restart
      push_cast at cast
      linarith [hr0, hrto_old]
  · have h0 := hm.retrans_timer_ge_lastSend hft hfar (by omega) t0 r0 last
    have h1 : (c.timers.retransmit.val : Rat) ≤ (r.timers.retransmit.val : Rat) :=
      Nat.cast_le.mpr (hge hfar)
    linarith

#print axioms close_go_retrans_timer_syn

/-- **`rto_sync` and the estimator containment of the processed CLOSING row whose ACK
acknowledges our SYN** (SND.UNA = ISS < SEG.ACK; RFC 6298 sections 2 and 5.7): the old log
is not established (its `snd_sync`) and the arrival establishes it (the processed row's
`snd_sync`, `hsnd`). The ACK check ends the handshake's RTT state (`begin_data`) and
observes the ACK's sample on that row
(`TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_syn_observation_spec`), which the
receive tail keeps, so `TcpLayerTopHandshakeSynRecvGoRtt.establishing_ack_rto_sync` gives
the field. -/
theorem close_go_rto_sync_synack (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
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
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with iR iM eR eM c sg bytes sack sack_len ce =
      ok (reply, c'))
    (hui : c.send.una = c.send.iss)
    (hlift : seq.lift_seq c.send.una sg.ack = ok ack) (hadv : c.send.una.val < ack.val)
    (hes2 : ∀ e ∈ es2, ReactEntry e) (hes2_rtt : ∀ e ∈ es2, e.isRtt = false)
    (w_rtt_native : ∀ ack : U64, seq.lift_seq c.send.una sg.ack = ok ack →
      c.send.una.val < ack.val → ∀ tv : U32, conn.Conn.tx_tsval iR iM eR eM c = ok tv →
      optRtt = (TcpLayerTopCloseArriveAckSpec.ackRttSample c sg.stamps ack tv).map
        fun sample => sample.acknowledged_at.val - sample.sent_at.val)
    (config : c.rtt_config =
      { granularity := 1#u64, initial_rto := 1000#u64, minimum := 1000#u64,
        maximum := some 60000#u64 })
    (contained : RttSpec.Precision.ContainsEstimate (RttProofs.tcp c.rtt).estimate
      (rtoAfter tcpEndpointConfig.rto inc.agreed (entries inc.log)).estimate)
    (hsnd : Fld.snd_sync.holds deviceMtu lwB lwE l' nm' c'
      (procInc inc (.received x m :: (optEntry optRtt (Entry.rtt t) ++ es2)))) :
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
  have k := TcpLayerTopCloseArriveClosingGoMatch.close_go_keep_any lwB lwE env hst hrfin (TcpLayerTopCloseArriveClosingGoTailAny.closeWait_fin_of_match hm hrfin) hseg hrst
    hsyn hack hverd hgo hrun
  have hft' : HasFourTuple c'.state := by rcases k.state with h | h | h | h <;> rw [h] <;> trivial
  obtain ⟨ack', _r, hlift', hle, s_una, -, -, -, -, -, -, -, -, -, -, -, -⟩ :=
    close_go_stage lwB lwE env hst hrfin (TcpLayerTopCloseArriveClosingGoTailAny.closeWait_fin_of_match hm hrfin) hseg hrst hsyn hack hverd hgo hrun
  rw [hlift] at hlift'
  obtain rfl := TcpLayerArrive.ok_inj hlift'
  have hiss_max : c.send.iss.val < c.send.max.val :=
    Nat.lt_of_le_of_lt env.iss_le_una (Nat.lt_of_lt_of_le hadv hle)
  -- the old log is not established: our SYN is not acknowledged (SND.UNA = ISS)
  have hnest : established inc.agreed inc.proto = false := by
    have hsa := (hm.snd_sync hft hiss_max).2.2.2.1
    unfold established
    rw [hsa, hui]
    simp
  -- the arrival establishes it: the processed row's SND.UNA is past ISS
  have hes := split_react (optRtt := optRtt) (t := t) hes2
  have hest : established inc.agreed (inc.proto ++ [.received x]) = true := by
    have hws := cwndOnly_proj hes
    have hk_una : c'.send.una = ack := by rw [s_una]; simp [hadv]
    have hacked : c'.send.iss.val < c'.send.una.val := by
      rw [k.iss, hk_una]; exact Nat.lt_of_le_of_lt env.iss_le_una hadv
    have hsa' : (sndState inc.agreed (inc.proto ++ [.received x])).synAcked = true := by
      have h := (hsnd hft' (by rw [k.iss, k.max]; exact hiss_max)).2.2.2.1
      rw [proto_procInc, TcpLayerTopDataGeneralGoAckObs.sndState_cwnd _ _ _ hws] at h
      exact h.trans (decide_eq_true hacked)
    unfold established
    rw [(TcpLayerTopDataProcSnd.nonSyn_observers_snoc_rx inc.agreed inc.proto x hno_syn).1,
      env.peer_syn, hsa']
    rfl
  -- the native RTT state: `begin_data`, then the ACK's sample, kept by the receive tail
  have hflight : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
    rw [UScalarTy.Usize_numBits_eq]
    have := env.flight_le
    rcases System.Platform.numBits_eq with hb | hb <;> rw [hb] <;> omega
  obtain ⟨_step2, c2', hrun2, syn⟩ :=
    TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_syn_observation_spec _ _ _ _
      lwB lwE c sg sack sack_len ack hlift (TcpEffect.AckInside.of_una_le hadv.le hle) env.state env.cold env.send_buf env.flight.planning
      env.sacked env.iss_lo
      (by have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega)
      env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
      (by have := env.una_le_max; have := env.max_lim; omega) env.next_lim env.send_shift
      env.cong env.rtt_valid env.rtt_bounded hflight
  rw [hgo] at hrun2
  obtain ⟨-, hc2⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj hrun2)
  obtain ⟨xr, valid, cfg, began, obs, xnow, xkarn, xagr, xoff⟩ := syn hui hadv
  rw [← hc2] at obs
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hshape, -⟩ :=
    TcpLayerTopCloseArriveClosingGoTailAny.close_tail_any lwB lwE env hst hrfin
      hseg hrst hsyn hack hverd hgo hrun
  have e_rtt : c'.incarnation.rtt = c2.incarnation.rtt := by rw [hshape]
  rw [← e_rtt] at obs
  obtain ⟨tv, htv, -⟩ := TcpLayerTopCloseSpec.tx_tsval_spec iR iM eR eM c
  have htvx : conn.Conn.tx_tsval iR iM eR eM xr = ok tv := by
    rw [TcpLayerTopHandshakeSynRecvGoRtt.tx_tsval_congr _ _ _ _ xnow xoff]; exact htv
  have hnative : optRtt = (TcpLayerTopCloseArriveAckSpec.ackRttSample xr sg.stamps ack tv).map
      fun sample => sample.acknowledged_at.val - sample.sent_at.val := by
    rw [TcpLayerTopHandshakeSynRecvGoRtt.ackRttSample_congr sg.stamps ack tv xnow xkarn xagr]
    exact w_rtt_native ack hlift hadv tv htv
  exact TcpLayerTopHandshakeSynRecvGoRtt.establishing_ack_rto_sync hm.butKarn hft hnest hest hes2 hes2_rtt
    began cfg obs htvx hnative config contained

#print axioms close_go_rto_sync_synack

/-- **`retrans_timer_ge_lastSend` of the processed CLOSING row whose ACK acknowledges our
SYN** (SND.UNA = ISS < SEG.ACK; RFC 6298 section 5.3): the run restarts the timer at now
plus the RTO, turns it off, or leaves nothing outstanding (`AckAdvancingTimers`). SND.UNA's
last send is an old send (`lastSend_time_keep`), at most now (`htime`), and its RTO is at
most the RTO now (`lastSend_rto_le`), which is at most the row's (`hrto`, the processed
row's `rto_sync`). -/
theorem close_go_retrans_timer_synack (lwB : PoolProofs.Lawful iR iM)
    (lwE : PoolProofs.Lawful eR eM)
    {l' : List (CallsEv Msg)} {nm' : Nat} {c c2 c' : conn.Conn B E} {inc : Inc Msg}
    {rs : ReceiveState} {arv : Arrival} {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    {reply : arrive.Reply} {x : Rx} {m : RecvMore} {t : Nat} {optRtt : Option Nat}
    {es2 : List (Entry Msg)} {ack : U64}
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
    (hlift : seq.lift_seq c.send.una sg.ack = ok ack) (hadv : c.send.una.val < ack.val)
    (hes2 : ∀ e ∈ es2, ReactEntry e)
    (hshape : ShapeOk (entries inc.log))
    (htime : ∀ e ∈ entries inc.log, e.time ≤ c.now.val)
    (hrto : Fld.rto_sync.holds deviceMtu lwB lwE l' nm' c'
      (procInc inc (.received x m :: (optEntry optRtt (Entry.rtt t) ++ es2)))) :
    Fld.retrans_timer_ge_lastSend.holds deviceMtu lwB lwE l' nm' c'
      (procInc inc (.received x m :: (optEntry optRtt (Entry.rtt t) ++ es2))) := by
  have k := TcpLayerTopCloseArriveClosingGoMatch.close_go_keep_any lwB lwE env hst hrfin hcwfin hseg hrst
    hsyn hack hverd hgo hrun
  have hft' : HasFourTuple c'.state := by rcases k.state with h | h | h | h <;> rw [h] <;> trivial
  obtain ⟨ack', r, hlift', -, s_una, s_rtt, -, -, -, -, -, -, -, s_rt, -, -, s_adv, -⟩ :=
    close_go_stage lwB lwE env hst hrfin hcwfin hseg hrst hsyn hack hverd hgo hrun
  rw [hlift] at hlift'
  obtain rfl := TcpLayerArrive.ok_inj hlift'
  obtain ⟨⟨-, -, -, a_rt, -, -⟩, -, -, -⟩ := s_adv hadv
  have k_una : c'.send.una = ack := by rw [s_una]; simp [hadv]
  have hrto1 : (rtoAfter tcpEndpointConfig.rto
      (procInc inc (.received x m :: (optEntry optRtt (Entry.rtt t) ++ es2))).agreed
      (entries (procInc inc (.received x m :: (optEntry optRtt (Entry.rtt t) ++ es2))).log)).rto
      ≤ (c'.rtt.rto.val : Rat) := by
    have h := hrto
    dsimp only [Fld.holds] at h
    exact (h hft').1
  have hlog : entries (procInc inc (.received x m :: (optEntry optRtt (Entry.rtt t) ++ es2))).log =
      entries inc.log ++ Entry.received x m :: (optEntry optRtt (Entry.rtt t) ++ es2) := by
    rw [procInc_entries]
  have hshape' : ShapeOk
      (entries (procInc inc (.received x m :: (optEntry optRtt (Entry.rtt t) ++ es2))).log) := by
    rw [hlog]; exact shapeOk_receive_react _ x m t optRtt es2 hshape hes2
  have hnosent : ∀ e ∈ Entry.received x m :: (optEntry optRtt (Entry.rtt (Message := Msg) t) ++ es2),
      ∀ x' n', e ≠ .sent x' n' := by
    intro e he x' n' heq
    subst heq
    rcases List.mem_cons.mp he with h | h
    · cases h
    · rcases List.mem_append.mp h with h | h
      · cases optRtt <;> simp [optEntry] at h
      · rcases hes2 _ h with ⟨_, _, h'⟩ | ⟨_, _, h'⟩ | ⟨_, _, h'⟩ | ⟨_, h'⟩ | ⟨_, _, h'⟩ <;>
          cases h'
  dsimp only [Fld.holds]
  intro _ running houts t0 r0 last
  -- the RTO the last send recorded is at most the row's
  have hr0 := lastSend_rto_le _ _ hshape' _ t0 r0 last
  have hrr : r0 ≤ (c'.rtt.rto.val : Rat) := hr0.trans hrto1
  -- the last send is an old send, at most now
  rw [hlog] at last
  obtain ⟨_r1, h1⟩ := lastSend_time_keep _ _ _ _ t0 _ hnosent r0 last
  obtain ⟨e, he, het⟩ := TcpLayerTopDataGeneralGoAdvRtt.lastSend_time _ _ _ _ h1
  have sentBy : t0 ≤ c.now.val := het ▸ htime e he
  have hrt' : c'.timers.retransmit = r.timers.retransmit := by
    rcases s_rt with h | ⟨-, h⟩
    · exact h
    · exact absurd h running
  rcases a_rt with afar | deadline | ⟨full, -, -, -⟩
  · exact absurd (hrt'.trans afar) running
  · rw [core.num.U64.saturating_add_val_eq, TcpEffect.rtoMs_val]
      at deadline
    have hfar : seq.FAR.val = 18446744073709551615 := by
      simp [seq.FAR_eq, core.num.U64.MAX, U64.rMax]
    have hmax : UScalar.max UScalarTy.U64 = 18446744073709551615 := by
      simp [U64.max, U64.numBits]
    rw [hmax, hfar] at deadline
    have below : r.timers.retransmit.val < 18446744073709551616 := by
      have := UScalar.hmax r.timers.retransmit
      rw [UScalarTy.U64_numBits_eq] at this
      exact this
    have notFar : r.timers.retransmit.val ≠ 18446744073709551615 := by
      intro hv
      apply running
      rw [hrt']
      apply UScalar.eq_of_val_eq
      rw [hv, hfar]
    have hrtt : c'.incarnation.rtt.rto.val = r.incarnation.rtt.rto.val := by
      rw [show c'.incarnation.rtt = r.incarnation.rtt from s_rtt]
    have hrt_def : r.incarnation.timers.retransmit.val = r.timers.retransmit.val := rfl
    have restart : t0 + c'.rtt.rto.val ≤ r.timers.retransmit.val := by
      have _rtt_1 : c'.rtt.rto.val = c'.incarnation.rtt.rto.val := rfl
      omega
    have cast : ((t0 + c'.rtt.rto.val : Nat) : Rat) ≤ (r.timers.retransmit.val : Rat) :=
      Nat.cast_le.mpr restart
    push_cast at cast
    rw [hrt']
    linarith
  · rw [k_una, k.max, full] at houts
    exact absurd houts (Nat.lt_irrefl _)

#print axioms close_go_retrans_timer_synack

end Unestablished

section Bundle

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

/-! ## The six fields together -/

/-- **The RTT, retransmission and timestamp fields of the processed CLOSING or
LAST-ACK row** against the record's new last log
`procInc inc (.received x m :: (optEntry optRtt (.rtt t) ++ es2))`, `x` the
arrival's processed decision, our SYN acknowledged before the ACK (ISS <
SND.UNA), by it (SND.UNA = ISS < SEG.ACK, a CLOSING row entered from SYN-RECEIVED), or not
yet: `ts_sync` (`close_go_ts_sync`), `rto_sync` and the estimator containment
(`close_go_rto_sync`, `close_go_rto_sync_synack`, `close_go_rto_sync_syn`),
`last_send_rto` (`close_go_last_send_rto`), `retrans_timer_ge_lastSend`
(`close_go_retrans_timer`, `close_go_retrans_timer_synack`, `close_go_retrans_timer_syn`),
after an ACK of new data `retrans_sync` (`close_go_retrans_sync_adv`) and `karn_sync`
(`close_go_karn_sync_adv`), and after an ACK of nothing new `retrans_sync`
(`close_go_retrans_sync_stay`) and `karn_sync` (`close_go_karn_sync_stay`, at a
third duplicate ACK `close_go_karn_sync_third`). `hshape` is the old log's `ShapeOk` (its endpoint trace),
`hiss_max` the old row's ISS < SND.MAX. Named inputs as `goStep_adv_procRowOk` takes them
(the run's sample `w_rtt_native` / `w_rtt_stay`, `w_karn_covered`, `htime`,
the old row's containment `contained` = `RowRecovery.rto_est_sync`).
At a third duplicate ACK the reaction entries `es2` are the urgent report and
`lossSuffix` (`hes2_third`, the loss reaction `karn_sync` reads through
`close_go_karn_sync_third`). `hsnd` is the processed row's
`snd_sync`, `hfin_flight` the old row's `close_fin_flight`. -/
theorem close_go_timing_fields (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {l l' : List (CallsEv Msg)} {nm nm' : Nat} {c c2 c' : conn.Conn B E} {inc : Inc Msg}
    {rs : ReceiveState} {bts : Bytes} {arv : Arrival} {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    {reply : arrive.Reply} {x : Rx} {m : RecvMore} {t : Nat} {optRtt : Option Nat}
    {es2 : List (Entry Msg)} {ceHon : Bool} {q : List UInt32} {samp : Option UInt32}
    (env : OpenEnv deviceMtu lwB lwE c inc.agreed inc.proto rs)
    (hm : RowMatchesInc deviceMtu lwB lwE l nm c inc)
    (hst : c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck) (hrfin : c.recv.fin = true)
    (hle : c.recv.next.val ≤ c.recv.edge.val)
    (hseg : SegRel sg arv.segment)
    (hrst : arv.segment.header.flags.rst = false) (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true)
    (hverd : rxVerd c arv.segment = .accept ∨
      (rxVerd c arv.segment = .outsideWindow ∧ rxRcvWnd c = 0 ∧
        ((arv.segment.header.seq = rxRcvNxt c ∧
            (arv.segment.header.flags.ack = true ∨ arv.segment.header.flags.urg = true)) ∨
         (arv.segment.header.seq = rxRcvNxt c + 1 ∧ arv.segment.header.flags.ack = true))))
    (hx : x = openRx c c.now.val bts arv .process ceHon q samp)
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with iR iM eR eM c sg bytes sack sack_len ce =
      ok (reply, c'))
    (hiss_max : c.send.iss.val < c.send.max.val)
    (hshape : ShapeOk (entries inc.log))
    (hes2 : ∀ e ∈ es2, ReactEntry e) (hes2_rtt : ∀ e ∈ es2, e.isRtt = false)
    (hfin_flight : ∀ at' : U64, c.send.fin = .Sent at' →
      c.send.una.val ≤ at'.val ∧ at'.val + 1 = c.send.max.val)
    (htime : ∀ e ∈ entries inc.log, e.time ≤ c.now.val)
    (w_rtt_native : ∀ ack : U64, seq.lift_seq c.send.una sg.ack = ok ack →
      c.send.una.val < ack.val → ∀ tv : U32, conn.Conn.tx_tsval iR iM eR eM c = ok tv →
      optRtt = (TcpLayerTopCloseArriveAckSpec.ackRttSample c sg.stamps ack tv).map
        fun sample => sample.acknowledged_at.val - sample.sent_at.val)
    (w_rtt_stay : ∀ ack : U64, seq.lift_seq c.send.una sg.ack = ok ack →
      ¬ c.send.una.val < ack.val → optRtt = none)
    (w_karn_covered : ∀ ack : U64, seq.lift_seq c.send.una sg.ack = ok ack →
      c.send.una.val < ack.val →
      c'.agreed.stamps = .Off → c'.karn.active = false → c.karn.active = true →
      c.karn.seq.val ≤ ack.val)
    (config : c.rtt_config =
      { granularity := 1#u64, initial_rto := 1000#u64, minimum := 1000#u64,
        maximum := some 60000#u64 })
    (contained : RttSpec.Precision.ContainsEstimate (RttProofs.tcp c.rtt).estimate
      (rtoAfter tcpEndpointConfig.rto inc.agreed (entries inc.log)).estimate)
    (hsnd : Fld.snd_sync.holds deviceMtu lwB lwE l' nm' c'
      (procInc inc (.received x m :: (optEntry optRtt (Entry.rtt t) ++ es2))))
    (hes2_third : ∀ ack : U64, seq.lift_seq c.send.una sg.ack = ok ack →
      ¬ c.send.una.val < ack.val → c.send.iss.val < c.send.una.val →
      (ack = c.send.una ∧ sg.text = 0#usize ∧ ((sg.flags &&& arrive.FIN) != 0#u8) = false ∧
        c.send.una.val < c.send.max.val ∧
        TcpLayerTopCloseArriveUnaSpec.DuplicateFirstGuard c sg.window) →
      ∃ (optUrg : Option Nat) (reduced : Bool),
        es2 = optEntry optUrg (fun n => Entry.report c.now.val (.urgent n)) ++
          TcpLayerTopDataGeneralGoReact.lossSuffix c c2 c.now.val reduced) :
    Fld.ts_sync.holds deviceMtu lwB lwE l' nm' c'
      (procInc inc (.received x m :: (optEntry optRtt (Entry.rtt t) ++ es2))) ∧
    Fld.rto_sync.holds deviceMtu lwB lwE l' nm' c'
      (procInc inc (.received x m :: (optEntry optRtt (Entry.rtt t) ++ es2))) ∧
    Fld.last_send_rto.holds deviceMtu lwB lwE l' nm' c'
      (procInc inc (.received x m :: (optEntry optRtt (Entry.rtt t) ++ es2))) ∧
    Fld.retrans_timer_ge_lastSend.holds deviceMtu lwB lwE l' nm' c'
      (procInc inc (.received x m :: (optEntry optRtt (Entry.rtt t) ++ es2))) ∧
    Fld.retrans_sync.holds deviceMtu lwB lwE l' nm' c'
      (procInc inc (.received x m :: (optEntry optRtt (Entry.rtt t) ++ es2))) ∧
    Fld.karn_sync.holds deviceMtu lwB lwE l' nm' c'
      (procInc inc (.received x m :: (optEntry optRtt (Entry.rtt t) ++ es2))) ∧
    RttSpec.Precision.ContainsEstimate (RttProofs.tcp c'.rtt).estimate
      (rtoAfter tcpEndpointConfig.rto
        (procInc inc (.received x m :: (optEntry optRtt (Entry.rtt t) ++ es2))).agreed
        (entries (procInc inc (.received x m :: (optEntry optRtt (Entry.rtt t) ++ es2))).log)).estimate := by
  subst hx
  have hxa : (openRx c c.now.val bts arv .process ceHon q samp).arrival = arv := rfl
  have hact : (openRx c c.now.val bts arv .process ceHon q samp).d.action = .process := rfl
  have hxt : (openRx c c.now.val bts arv .process ceHon q samp).t = c.now.val := rfl
  obtain ⟨ack, _r, hlift, -, s_una, -⟩ :=
    close_go_stage lwB lwE env hst hrfin (TcpLayerTopCloseArriveClosingGoTailAny.closeWait_fin_of_match hm hrfin) hseg hrst hsyn hack hverd hgo hrun
  have hui_of : ¬ c.send.iss.val < c.send.una.val → c.send.una = c.send.iss := fun hsa =>
    UScalar.eq_of_val_eq (by have := env.iss_le_una; omega)
  have hstay_of : ¬ c.send.una.val < ack.val → c'.send.una = c.send.una := fun hadv => by
    rw [s_una]; simp [hadv]
  have hrto : Fld.rto_sync.holds deviceMtu lwB lwE l' nm' c'
        (procInc inc (.received (openRx c c.now.val bts arv .process ceHon q samp) m ::
          (optEntry optRtt (Entry.rtt t) ++ es2))) ∧
      RttSpec.Precision.ContainsEstimate (RttProofs.tcp c'.rtt).estimate
        (rtoAfter tcpEndpointConfig.rto
          (procInc inc (.received (openRx c c.now.val bts arv .process ceHon q samp) m ::
            (optEntry optRtt (Entry.rtt t) ++ es2))).agreed
          (entries (procInc inc (.received (openRx c c.now.val bts arv .process ceHon q samp) m ::
            (optEntry optRtt (Entry.rtt t) ++ es2))).log)).estimate := by
    by_cases hsa : c.send.iss.val < c.send.una.val
    · exact close_go_rto_sync lwB lwE (l := l) (l' := l') (nm := nm) (nm' := nm') (t := t)
        (m := m) env hm hst hrfin hseg hrst hsyn hack hverd hxa hgo hrun hsa hes2 hes2_rtt
        w_rtt_native w_rtt_stay config contained
    · by_cases hadv : c.send.una.val < ack.val
      · exact close_go_rto_sync_synack lwB lwE env hm hst hrfin hseg hrst hsyn hack hverd
          hxa hgo hrun (hui_of hsa) hlift hadv hes2 hes2_rtt w_rtt_native config contained hsnd
      · exact close_go_rto_sync_syn lwB lwE env hm hst hrfin hseg hrst hsyn hack hverd hgo
          hrun (hui_of hsa) (hstay_of hadv) hiss_max hes2 hes2_rtt w_rtt_stay contained hsnd
  have htimer : Fld.retrans_timer_ge_lastSend.holds deviceMtu lwB lwE l' nm' c'
      (procInc inc (.received (openRx c c.now.val bts arv .process ceHon q samp) m ::
        (optEntry optRtt (Entry.rtt t) ++ es2))) := by
    by_cases hsa : c.send.iss.val < c.send.una.val
    · exact close_go_retrans_timer lwB lwE env hm hst hrfin hseg hrst hsyn hack hverd hxa
        hgo hrun hsa hes2 hes2_rtt w_rtt_stay htime hrto.1
    · by_cases hadv : c.send.una.val < ack.val
      · exact close_go_retrans_timer_synack lwB lwE env hst hrfin
          (TcpLayerTopCloseArriveClosingGoTailAny.closeWait_fin_of_match hm hrfin) hseg hrst hsyn hack
          hverd hgo hrun hlift hadv hes2 hshape htime hrto.1
      · exact close_go_retrans_timer_syn lwB lwE env hm hst hrfin hseg hrst hsyn hack hverd
          hgo hrun (hui_of hsa) (hstay_of hadv) hiss_max hes2 hes2_rtt w_rtt_stay hsnd hshape
          htime
  refine ⟨close_go_ts_sync lwB lwE env hm hst hrfin hle hseg hrst hsyn hack hverd hgo
      hrun ceHon q samp m (split_react hes2), hrto.1, close_go_last_send_rto lwB lwE hshape hes2,
    htimer, ?_, ?_, hrto.2⟩
  · by_cases hadv : c.send.una.val < ack.val
    · exact close_go_retrans_sync_adv lwB lwE env hm hst hrfin hseg hrst hsyn hack hverd
        hxa hact hxt hgo hrun hlift hadv hes2 hfin_flight hsnd
    · exact close_go_retrans_sync_stay lwB lwE env hm hst hrfin hseg hrst hsyn hack hverd hxa
        hact hxt hgo hrun hlift hadv hes2 hfin_flight hsnd
  · by_cases hadv : c.send.una.val < ack.val
    · exact close_go_karn_sync_adv lwB lwE env hm hst hrfin hseg hrst hsyn hack hverd hgo
        hrun hlift hadv hes2 htime w_rtt_native w_karn_covered
    · by_cases hthird : ack = c.send.una ∧ sg.text = 0#usize ∧
          ((sg.flags &&& arrive.FIN) != 0#u8) = false ∧ c.send.una.val < c.send.max.val ∧
          TcpLayerTopCloseArriveUnaSpec.DuplicateFirstGuard c sg.window ∧
          c.send.iss.val < c.send.una.val
      · obtain ⟨atUna, empty, noFin, flight, guard, hiu_t⟩ := hthird
        obtain ⟨optUrg, reduced, hes⟩ := hes2_third ack hlift hadv hiu_t ⟨atUna, empty, noFin, flight, guard⟩
        rw [w_rtt_stay ack hlift hadv, hes]
        exact close_go_karn_sync_third lwB lwE reduced env hst hrfin
          (TcpLayerTopCloseArriveClosingGoTailAny.closeWait_fin_of_match hm hrfin) hseg hrst hsyn hack
          hverd hgo hrun hlift hadv ⟨atUna, empty, noFin, flight, guard, hiu_t⟩
      · exact close_go_karn_sync_stay lwB lwE env hm hst hrfin hseg hrst hsyn hack hverd
          hgo hrun hlift hadv hes2 hthird

#print axioms close_go_timing_fields

end Bundle
end TcpLayerTopCloseArriveClosingGoTiming
