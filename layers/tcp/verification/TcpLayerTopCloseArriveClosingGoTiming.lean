import TcpLayerTopCloseArriveClosingGoRest

/-! # The RTT and retransmission fields of the processed CLOSING or LAST-ACK row (`TcpLayerTopCloseArriveClosingGoTiming`)

RFC 9293 section 3.10.7.4, fifth check, CLOSING STATE: "In addition to the
processing for the ESTABLISHED state, if the ACK acknowledges our FIN, then
enter the TIME-WAIT state; otherwise, ignore the segment"; LAST-ACK STATE:
"The only thing that can arrive in this state is an acknowledgment of our
FIN." RFC 6298 sections 2, 3 and 5: the RTT sample of an ACK of new data,
Karn's rule, and the restart of the retransmission timer.

On a CLOSING or LAST-ACK row whose ACK check answered `Go` with the row `c2`,
the processed row `c'` keeps the RTT estimator, the retransmission state, the
Karn marker and the send side of the ACK stage's row `r`
(`TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_stage_detail_spec`), and
its retransmission timer is `r`'s or, on entering TIME-WAIT, off
(`close_go_stage`). The record's new last log is
`procInc inc (.received x m :: (optEntry optRtt (.rtt t) ++ es2))`: the
arrival, the run's own RTT sample (`optRtt`, none when the run takes none),
then reaction entries without a sample.

The fields of `RowMatchesInc` for `c'` once our SYN is acknowledged (ISS <
SND.UNA, so the old log is established):

* `close_go_rto_sync`: `rto_sync` and the estimator containment
  (`RowRecovery.rto_est_sync` of the new row) from the old row's containment.
* `close_go_last_send_rto`: `last_send_rto`; positions outstanding after the
  ACK were outstanding before.
* `close_go_retrans_timer`: `retrans_timer_ge_lastSend`; the timer is off,
  kept, or restarted at now plus the RTO (RFC 6298 section 5.3).
* `close_go_retrans_sync_adv`: `retrans_sync` after an ACK of new data.
* `close_go_karn_sync_adv`: `karn_sync` after an ACK of new data.
-/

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

namespace TcpLayerTopCloseArriveClosingGoTiming

private theorem bool_cases {b : Bool} {P : Prop} (h0 : b = false → P) (h1 : b = true → P) : P := by
  cases b
  · exact h0 rfl
  · exact h1 rfl

section Stage

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

/-- **The ACK stage's row behind the processed CLOSING or LAST-ACK row.** The
ACK `ack` the ACK check lifts is in range; `c'` has the RTT estimator, the
retransmission state, the outstanding time, the Karn marker and the send side
of the ACK stage's row `r`, the old row's Agreed, clock and idle state, and
`r`'s retransmission timer or, entering TIME-WAIT, none. On an ACK of nothing
new `r` keeps the estimator and keeps or arms the timer at now plus the RTO;
on an ACK of new data `r` is `AckAdvancingTimers`, and once our SYN is
acknowledged `AckAdvancingKarn` and the run's `AckRttObservation`. -/
theorem close_go_stage (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {c c2 c' : conn.Conn B E} {a : Agreed} {p : List Event} {rs : ReceiveState}
    (env : OpenEnv lwB lwE c a p rs)
    (hst : c.state = .Closing ∨ c.state = .LastAck) (hrfin : c.recv.fin = true)
    {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    {s : Segment} {reply : arrive.Reply} (hseg : SegRel sg s)
    (hrst : s.header.flags.rst = false) (hsyn : s.header.flags.syn = false)
    (hack : s.header.flags.ack = true)
    (hverd : rxVerd c s = .accept)
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with iR iM eR eM c sg bytes sack sack_len ce =
      ok (reply, c'))
    (hnotw : s.header.flags.fin = false ∨ c2.state ≠ .TimeWait) :
    ∃ (ack : U64) (r : conn.Conn B E),
      seq.lift_seq c.send.una sg.ack = ok ack ∧
      ack.val ≤ c.send.max.val ∧
      c'.send.una = (if c.send.una.val < ack.val then ack else c.send.una) ∧
      c'.rtt = r.rtt ∧ c'.retrans = r.retrans ∧ c'.outstanding_since = r.outstanding_since ∧
      c'.karn = r.karn ∧ c'.send = r.send ∧ c'.agreed = c.agreed ∧ c'.now = c.now ∧
      c'.idle = c.idle ∧
      (c'.timers.retransmit = r.timers.retransmit ∨ c'.timers.retransmit = seq.FAR) ∧
      (¬ c.send.una.val < ack.val →
        r.rtt = c.rtt ∧
        ((r.timers.retransmit = c.timers.retransmit ∨
           r.timers.retransmit =
             core.num.U64.saturating_add c.now (TcpLayerTopCloseSpec.connRtoU64 c)) ∧
          (c.timers.retransmit ≠ seq.FAR →
            c.timers.retransmit.val ≤ r.timers.retransmit.val))) ∧
      (c.send.iss.val < c.send.una.val → c.send.una.val < ack.val →
        TcpLayerTopCloseArriveAckSyncSpec.AckAdvancingKarn c r ack ∧
        TcpLayerTopCloseArriveAckSpec.AckRttObservation iR iM eR eM c sg.stamps ack r.rtt
          env.rtt_valid) ∧
      (c.send.una.val < ack.val →
        TcpLayerTopCloseArriveAckSyncSpec.AckAdvancingTimers c r ack
          ((match c.agreed.ecn with | .Off => false | .On => true) &&
            ((sg.flags &&& arrive.ECE) != 0#u8))) := by
  obtain ⟨-, -, -, hshape, -, -, hrt', -⟩ :=
    TcpLayerTopCloseArriveClosingGoTail.close_tail_keep lwB lwE env hst hrfin
      hseg hrst hsyn hack hverd hgo hrun hnotw
  have hflight : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
    rw [UScalarTy.Usize_numBits_eq]
    have := env.flight_le
    rcases System.Platform.numBits_eq with hb | hb <;> rw [hb] <;> omega
  obtain ⟨ack, step', c2', hstep', hlift, hout, hin2, -⟩ :=
    TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_sync_total_detail_spec _ _ _ _
      lwB lwE c sg sack sack_len env.state env.cold env.send_buf env.sacked env.iss_lo
      (by have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega)
      env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
      (by have := env.una_le_max; have := env.max_lim; omega) env.next_lim env.send_shift
      env.cong env.rtt_valid env.rtt_bounded hflight
  rw [hgo] at hstep'
  obtain ⟨hs1, hs2⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj hstep')
  subst hs1 hs2
  have hrange : c.send.una.val - c.send.max_window.val ≤ ack.val ∧ ack.val ≤ c.send.max.val := by
    by_contra hn
    have h1 := (hout (by omega)).1
    cases h1
  obtain ⟨-, -, -, -, -, -, -, -, -, -, a_una, -, -, -, -, a_now, -, a_agreed, -, -, -,
    a_idle, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, a_fa⟩ := hin2 hrange
  obtain ⟨step3, c3, r, hrun3, -, -, -, -, -, -, -, -, -, -, r_same, -, r_obs, -, r_adv,
      r_after⟩ :=
    TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_stage_detail_spec _ _ _ _
      lwB lwE c sg sack sack_len ack hlift hrange env.state env.cold
      env.send_buf env.sacked env.iss_lo
      (by have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega)
      env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
      (by have := env.una_le_max; have := env.max_lim; omega) env.next_lim env.send_shift
      env.cong env.rtt_valid env.rtt_bounded hflight
  rw [hgo] at hrun3
  obtain ⟨hs3, hs4⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj hrun3)
  subst hs3 hs4
  -- `c2` is `r`, or `r` moved to TIME-WAIT (CLOSING, our FIN acknowledged).
  have hcase : c2 = r ∨
      (∃ tm : conn.Timers,
        c2 = { r with
          incarnation.state := .TimeWait, changed := true, incarnation.timers := tm,
          incarnation.keep_alive_at := seq.FAR, incarnation.user_timeout_at := seq.FAR,
          incarnation.tw_at_far := decide (r.now.val + 2 * TcpProtoSpec.mslMs = seq.FAR.val) } ∧
        tm.retransmit = seq.FAR) := by
    refine bool_cases (b := match c.send.fin with
      | .Sent at' => decide ((if c.send.una.val < ack.val then ack.val else c.send.una.val) > at'.val)
      | _ => false) (fun h => Or.inl (r_after.1 h).2) (fun h => ?_)
    rcases hst with h' | h'
    · obtain ⟨-, tm, htm, hrtF, -⟩ := r_after.2.2 h h'
      exact Or.inr ⟨tm, htm, hrtF⟩
    · obtain ⟨-, hT⟩ := a_fa
      obtain ⟨hdrop, -⟩ := (hT h).2.2.1 h'
      cases hdrop
  have hc2 : c2.rtt = r.rtt ∧ c2.retrans = r.retrans ∧ c2.outstanding_since = r.outstanding_since ∧
      c2.karn = r.karn ∧ c2.send = r.send ∧
      (c2.timers.retransmit = r.timers.retransmit ∨ c2.timers.retransmit = seq.FAR) := by
    rcases hcase with h | ⟨tm, h, hrtF⟩ <;> rw [h]
    · exact ⟨rfl, rfl, rfl, rfl, rfl, Or.inl rfl⟩
    · exact ⟨rfl, rfl, rfl, rfl, rfl, Or.inr hrtF⟩
  have e_rtt : c'.rtt = c2.rtt := by rw [hshape]
  have e_retrans : c'.retrans = c2.retrans := by rw [hshape]
  have e_os : c'.outstanding_since = c2.outstanding_since := by rw [hshape]
  have e_karn : c'.karn = c2.karn := by rw [hshape]
  have e_send : c'.send = c2.send := by rw [hshape]
  have e_agreed : c'.agreed = c2.agreed := by rw [hshape]
  have e_now : c'.now = c2.now := by rw [hshape]
  have e_idle : c'.idle = c2.idle := by rw [hshape]
  refine ⟨ack, r, hlift, hrange.2, by rw [e_send]; exact a_una, e_rtt.trans hc2.1,
    e_retrans.trans hc2.2.1, e_os.trans hc2.2.2.1, e_karn.trans hc2.2.2.2.1,
    e_send.trans hc2.2.2.2.2.1, e_agreed.trans a_agreed, e_now.trans a_now,
    e_idle.trans a_idle, ?_, fun hadv => ?_, fun hsa hadv => r_obs hsa hadv,
    fun hadv => r_adv hadv⟩
  · rw [hrt']; exact hc2.2.2.2.2.2
  · obtain ⟨hrtt, -, -, hrt, -⟩ := r_same hadv
    exact ⟨hrtt, hrt⟩

#print axioms close_go_stage

end Stage

/-! ## The fields once our SYN is acknowledged -/

section Fields

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

/-- An established log stays established after a received segment without
SYN (the event is latched). -/
theorem established_snoc_rx (a : Agreed) (p : List Event) (x : Rx)
    (hno_syn : x.seg.header.flags.syn = false) (h : established a p = true) :
    established a (p ++ [.received x]) = true := by
  have hps := (TcpLayerTopDataProcSnd.nonSyn_observers_snoc_rx a p x hno_syn).1
  unfold established at h ⊢
  rw [hps]
  simp only [Bool.and_eq_true] at h ⊢
  exact ⟨h.1, TcpProtoSpec.SendStream.sndState_synAcked_append _ _ _ h.2⟩

/-- The log of a CLOSING or LAST-ACK row whose SYN is acknowledged is
established. -/
theorem established_of_synAcked {lwB : PoolProofs.Lawful iR iM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {c : conn.Conn B E} {inc : Inc Msg} {rs : ReceiveState}
    (env : OpenEnv lwB lwE c inc.agreed inc.proto rs)
    (hm : RowMatchesInc lwB lwE l nm c inc) (hft : HasFourTuple c.state)
    (hsa : c.send.iss.val < c.send.una.val) :
    established inc.agreed inc.proto = true := by
  have hs := (hm.snd_sync hft (Nat.lt_of_lt_of_le hsa env.una_le_max)).2.2.2.1
  unfold established
  rw [env.peer_syn, hs, decide_eq_true hsa]
  rfl

/-- The entries of the run's own sample are reaction entries. -/
theorem optRtt_react (optRtt : Option Nat) (t : Nat) :
    ∀ e ∈ optEntry optRtt (Entry.rtt (Message := Msg) t), ReactEntry e := by
  intro e he
  cases optRtt with
  | none => cases he
  | some r =>
    rw [show optEntry (some r) (Entry.rtt (Message := Msg) t) = [Entry.rtt t r] from rfl,
      List.mem_singleton] at he
    exact Or.inl ⟨t, r, he⟩

theorem split_react {optRtt : Option Nat} {t : Nat} {es2 : List (Entry Msg)}
    (hes2 : ∀ e ∈ es2, ReactEntry e) :
    ∀ e ∈ optEntry optRtt (Entry.rtt (Message := Msg) t) ++ es2, ReactEntry e := by
  intro e he
  rcases List.mem_append.mp he with h | h
  · exact optRtt_react optRtt t e h
  · exact hes2 e h

#print axioms established_snoc_rx
#print axioms established_of_synAcked
#print axioms optRtt_react
#print axioms split_react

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
    (env : OpenEnv lwB lwE c inc.agreed inc.proto rs)
    (hm : RowMatchesInc lwB lwE l nm c inc)
    (hst : c.state = .Closing ∨ c.state = .LastAck) (hrfin : c.recv.fin = true)
    (hseg : SegRel sg arv.segment)
    (hrst : arv.segment.header.flags.rst = false) (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true)
    (hverd : rxVerd c arv.segment = .accept) (hxa : x.arrival = arv)
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with iR iM eR eM c sg bytes sack sack_len ce =
      ok (reply, c'))
    (hnotw : arv.segment.header.flags.fin = false ∨ c2.state ≠ .TimeWait)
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
    Fld.rto_sync.holds lwB lwE l' nm' c'
      (procInc inc (.received x m :: (optEntry optRtt (Entry.rtt t) ++ es2))) ∧
    RttSpec.Precision.ContainsEstimate (RttProofs.tcp c'.rtt).estimate
      (rtoAfter tcpEndpointConfig.rto
        (procInc inc (.received x m :: (optEntry optRtt (Entry.rtt t) ++ es2))).agreed
        (entries (procInc inc (.received x m :: (optEntry optRtt (Entry.rtt t) ++ es2))).log)).estimate := by
  have hft : HasFourTuple c.state := by rcases hst with h | h <;> rw [h] <;> trivial
  have hno_syn : x.seg.header.flags.syn = false := by
    show x.arrival.segment.header.flags.syn = false
    rw [hxa]; exact hsyn
  have hest_old := established_of_synAcked env hm hft hsa
  have hest_after := established_snoc_rx inc.agreed inc.proto x hno_syn hest_old
  obtain ⟨ack, r, hlift, -, -, s_rtt, -, -, -, -, -, -, -, -, s_same, s_obs, -⟩ :=
    close_go_stage lwB lwE env hst hrfin hseg hrst hsyn hack hverd hgo hrun hnotw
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

/-- **`last_send_rto` of the processed CLOSING or LAST-ACK row** once our SYN is
acknowledged: the ACK moves SND.UNA up to SEG.ACK, at most SND.MAX, so every
position outstanding after it was outstanding before
(`TcpLayerTopDataGeneralGoAdvRow.outstanding_shrinks`), and the receive, the
run's sample and the reaction keep `lastSend` against the RTO
(`TcpLayerTopDataGeneralGoAdvRtt.advancing_ack_last_send_rto`). `hsnd` is the
processed row's `snd_sync`. -/
theorem close_go_last_send_rto (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {l l' : List (CallsEv Msg)} {nm nm' : Nat} {c c2 c' : conn.Conn B E} {inc : Inc Msg}
    {rs : ReceiveState} {arv : Arrival} {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    {reply : arrive.Reply} {x : Rx} {m : RecvMore} {t : Nat} {optRtt : Option Nat}
    {es2 : List (Entry Msg)}
    (env : OpenEnv lwB lwE c inc.agreed inc.proto rs)
    (hm : RowMatchesInc lwB lwE l nm c inc)
    (hst : c.state = .Closing ∨ c.state = .LastAck) (hrfin : c.recv.fin = true)
    (hseg : SegRel sg arv.segment)
    (hrst : arv.segment.header.flags.rst = false) (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true)
    (hverd : rxVerd c arv.segment = .accept) (hxa : x.arrival = arv)
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with iR iM eR eM c sg bytes sack sack_len ce =
      ok (reply, c'))
    (hnotw : arv.segment.header.flags.fin = false ∨ c2.state ≠ .TimeWait)
    (hsa : c.send.iss.val < c.send.una.val)
    (hes2 : ∀ e ∈ es2, ReactEntry e) (hes2_rtt : ∀ e ∈ es2, e.isRtt = false)
    (hsnd : Fld.snd_sync.holds lwB lwE l' nm' c'
      (procInc inc (.received x m :: (optEntry optRtt (Entry.rtt t) ++ es2)))) :
    Fld.last_send_rto.holds lwB lwE l' nm' c'
      (procInc inc (.received x m :: (optEntry optRtt (Entry.rtt t) ++ es2))) := by
  have hft : HasFourTuple c.state := by rcases hst with h | h <;> rw [h] <;> trivial
  have hno_syn : x.seg.header.flags.syn = false := by
    show x.arrival.segment.header.flags.syn = false
    rw [hxa]; exact hsyn
  have hest_old := established_of_synAcked env hm hft hsa
  have hest_after := established_snoc_rx inc.agreed inc.proto x hno_syn hest_old
  have k := TcpLayerTopCloseArriveClosingGoMatch.close_go_keep lwB lwE env hst hrfin hseg hrst
    hsyn hack hverd hgo hrun hnotw
  have hft' : HasFourTuple c'.state := by rcases k.state with h | h | h <;> rw [h] <;> trivial
  have hiss_max : c.send.iss.val < c.send.max.val := Nat.lt_of_lt_of_le hsa env.una_le_max
  have hss_old := TcpLayerTopDataGeneralGoAckSeq.snd_una_nxt hm hft hiss_max
  have hn := hsnd hft' (by rw [k.iss, k.max]; exact hiss_max)
  have hnu := hn.2.1
  have hnn := hn.2.2.1
  rw [k.max] at hnn
  refine TcpLayerTopDataGeneralGoAdvRtt.advancing_ack_last_send_rto hest_old hest_after hes2
    hes2_rtt (hm.last_send_rto hft hest_old) ?_
  have hmax1 := congrArg UScalar.val k.max
  exact TcpLayerTopDataGeneralGoAdvRow.outstanding_shrinks (by rw [hss_old.1]; rfl) hss_old.2.1
    hss_old.2.2 hnu hnn k.una_ge (by have := k.una_le; omega)
    (Nat.lt_of_le_of_lt env.flight_le (by norm_num))

#print axioms close_go_last_send_rto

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
    (env : OpenEnv lwB lwE c inc.agreed inc.proto rs)
    (hm : RowMatchesInc lwB lwE l nm c inc)
    (hst : c.state = .Closing ∨ c.state = .LastAck) (hrfin : c.recv.fin = true)
    (hseg : SegRel sg arv.segment)
    (hrst : arv.segment.header.flags.rst = false) (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true)
    (hverd : rxVerd c arv.segment = .accept) (hxa : x.arrival = arv)
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with iR iM eR eM c sg bytes sack sack_len ce =
      ok (reply, c'))
    (hnotw : arv.segment.header.flags.fin = false ∨ c2.state ≠ .TimeWait)
    (hsa : c.send.iss.val < c.send.una.val)
    (hes2 : ∀ e ∈ es2, ReactEntry e) (hes2_rtt : ∀ e ∈ es2, e.isRtt = false)
    (w_rtt_stay : ∀ ack : U64, seq.lift_seq c.send.una sg.ack = ok ack →
      ¬ c.send.una.val < ack.val → optRtt = none)
    (htime : ∀ e ∈ entries inc.log, e.time ≤ c.now.val)
    (hrto : Fld.rto_sync.holds lwB lwE l' nm' c'
      (procInc inc (.received x m :: (optEntry optRtt (Entry.rtt t) ++ es2)))) :
    Fld.retrans_timer_ge_lastSend.holds lwB lwE l' nm' c'
      (procInc inc (.received x m :: (optEntry optRtt (Entry.rtt t) ++ es2))) := by
  have hft : HasFourTuple c.state := by rcases hst with h | h <;> rw [h] <;> trivial
  have hno_syn : x.seg.header.flags.syn = false := by
    show x.arrival.segment.header.flags.syn = false
    rw [hxa]; exact hsyn
  have hest_old := established_of_synAcked env hm hft hsa
  have hest_after := established_snoc_rx inc.agreed inc.proto x hno_syn hest_old
  have k := TcpLayerTopCloseArriveClosingGoMatch.close_go_keep lwB lwE env hst hrfin hseg hrst
    hsyn hack hverd hgo hrun hnotw
  have hft' : HasFourTuple c'.state := by rcases k.state with h | h | h <;> rw [h] <;> trivial
  obtain ⟨ack, r, hlift, -, s_una, s_rtt, -, -, -, -, -, -, -, s_rt, s_same, -, s_adv⟩ :=
    close_go_stage lwB lwE env hst hrfin hseg hrst hsyn hack hverd hgo hrun hnotw
  have hiss_max : c.send.iss.val < c.send.max.val := Nat.lt_of_lt_of_le hsa env.una_le_max
  have hss_old := TcpLayerTopDataGeneralGoAckSeq.snd_una_nxt hm hft hiss_max
  have hrto_c : TcpLayerTopCloseSpec.connRtoU64 c' = TcpLayerTopCloseSpec.connRtoU64 r := by
    unfold TcpLayerTopCloseSpec.connRtoU64; rw [s_rtt]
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
    · rcases s_rt with same | far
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
      rcases s_rt with h | h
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
      have deadline : (core.num.U64.saturating_add c.now (TcpLayerTopCloseSpec.connRtoU64 c)).val
          = r.timers.retransmit.val := by rw [armed]
      rw [core.num.U64.saturating_add_val_eq, TcpLayerTopDataGeneralGo.connRtoU64_val_far]
        at deadline
      have hfar : seq.FAR.val = 18446744073709551615 := by
        simp [seq.FAR, core.num.U64.MAX, U64.rMax]
      have hmax : UScalar.max UScalarTy.U64 = 18446744073709551615 := by
        simp [U64.max, U64.numBits]
      rw [hmax, hfar] at deadline
      have notFar : r.timers.retransmit.val ≠ 18446744073709551615 := by
        intro hv
        apply running
        rw [hrt']
        apply UScalar.eq_of_val_eq
        rw [hv, hfar]
      have restart : t0 + c.rtt.rto.val ≤ r.timers.retransmit.val := by omega
      have cast : ((t0 + c.rtt.rto.val : Nat) : Rat) ≤ (r.timers.retransmit.val : Rat) :=
        Nat.cast_le.mpr restart
      push_cast at cast
      rw [hrt']
      linarith [hr0, hrto_old]

#print axioms close_go_retrans_timer

/-- **`retrans_sync` of the processed CLOSING or LAST-ACK row after an ACK of new
data** (`ack`, SND.UNA < SEG.ACK), once our SYN is acknowledged. On a partial
ACK the run restarts SND.UNA's stall clock at now, clears the R1 advice, with
idle on sets the outstanding time, and with the send window zero clears the
probe time (`AckAdvancingTimers`); the row stays out of TIME-WAIT, as the ACK
stops short of SND.MAX and our FIN is just below it (`hfin_flight`,
`TcpLayerTopCloseArriveClosingGoRest.close_fin_flight`). A full ACK leaves
nothing outstanding. -/
theorem close_go_retrans_sync_adv (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {l l' : List (CallsEv Msg)} {nm nm' : Nat} {c c2 c' : conn.Conn B E} {inc : Inc Msg}
    {rs : ReceiveState} {arv : Arrival} {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    {reply : arrive.Reply} {x : Rx} {m : RecvMore} {t : Nat} {optRtt : Option Nat}
    {es2 : List (Entry Msg)} {ack : U64}
    (env : OpenEnv lwB lwE c inc.agreed inc.proto rs)
    (hm : RowMatchesInc lwB lwE l nm c inc)
    (hst : c.state = .Closing ∨ c.state = .LastAck) (hrfin : c.recv.fin = true)
    (hseg : SegRel sg arv.segment)
    (hrst : arv.segment.header.flags.rst = false) (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true)
    (hverd : rxVerd c arv.segment = .accept) (hxa : x.arrival = arv)
    (hact : x.d.action = .process) (hxt : x.t = c.now.val)
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with iR iM eR eM c sg bytes sack sack_len ce =
      ok (reply, c'))
    (hnotw : arv.segment.header.flags.fin = false ∨ c2.state ≠ .TimeWait)
    (hsa : c.send.iss.val < c.send.una.val)
    (hlift : seq.lift_seq c.send.una sg.ack = ok ack) (hadv : c.send.una.val < ack.val)
    (hes2 : ∀ e ∈ es2, ReactEntry e)
    (hfin_flight : ∀ at' : U64, c.send.fin = .Sent at' →
      c.send.una.val ≤ at'.val ∧ at'.val + 1 = c.send.max.val)
    (hsnd : Fld.snd_sync.holds lwB lwE l' nm' c'
      (procInc inc (.received x m :: (optEntry optRtt (Entry.rtt t) ++ es2)))) :
    Fld.retrans_sync.holds lwB lwE l' nm' c'
      (procInc inc (.received x m :: (optEntry optRtt (Entry.rtt t) ++ es2))) := by
  have hft : HasFourTuple c.state := by rcases hst with h | h <;> rw [h] <;> trivial
  have k := TcpLayerTopCloseArriveClosingGoMatch.close_go_keep lwB lwE env hst hrfin hseg hrst
    hsyn hack hverd hgo hrun hnotw
  have hft' : HasFourTuple c'.state := by rcases k.state with h | h | h <;> rw [h] <;> trivial
  obtain ⟨ack', r, hlift', hle, s_una, -, s_retrans, s_os, -, s_send, -, -, s_idle, -, -, -,
    s_adv⟩ := close_go_stage lwB lwE env hst hrfin hseg hrst hsyn hack hverd hgo hrun hnotw
  rw [hlift] at hlift'
  obtain rfl := TcpLayerArrive.ok_inj hlift'
  obtain ⟨⟨-, -, -, -, a_part, -⟩, -, -, w_probe⟩ := s_adv hadv
  have k_una : c'.send.una = ack := by rw [s_una]; simp [hadv]
  have hiss_max : c.send.iss.val < c.send.max.val := Nat.lt_of_lt_of_le hsa env.una_le_max
  by_cases hpart : ack.val < c.send.max.val
  · obtain ⟨p_us, p_r1, p_os⟩ := a_part hpart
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
      rw [k.iss, k_una]; exact Nat.lt_trans hsa hadv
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

/-- **`karn_sync` of the processed CLOSING or LAST-ACK row after an ACK of new
data** (`ack`), once our SYN is acknowledged (RFC 6298 section 3). A Karn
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
    (env : OpenEnv lwB lwE c inc.agreed inc.proto rs)
    (hm : RowMatchesInc lwB lwE l nm c inc)
    (hst : c.state = .Closing ∨ c.state = .LastAck) (hrfin : c.recv.fin = true)
    (hseg : SegRel sg arv.segment)
    (hrst : arv.segment.header.flags.rst = false) (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true)
    (hverd : rxVerd c arv.segment = .accept)
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with iR iM eR eM c sg bytes sack sack_len ce =
      ok (reply, c'))
    (hnotw : arv.segment.header.flags.fin = false ∨ c2.state ≠ .TimeWait)
    (hsa : c.send.iss.val < c.send.una.val)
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
    Fld.karn_sync.holds lwB lwE l' nm' c'
      (procInc inc (.received x m :: (optEntry optRtt (Entry.rtt t) ++ es2))) := by
  have hft : HasFourTuple c.state := by rcases hst with h | h <;> rw [h] <;> trivial
  have k := TcpLayerTopCloseArriveClosingGoMatch.close_go_keep lwB lwE env hst hrfin hseg hrst
    hsyn hack hverd hgo hrun hnotw
  obtain ⟨ack', r, hlift', -, s_una, -, -, -, s_karn, -, s_agr, -, -, -, -, s_obs, -⟩ :=
    close_go_stage lwB lwE env hst hrfin hseg hrst hsyn hack hverd hgo hrun hnotw
  rw [hlift] at hlift'
  obtain rfl := TcpLayerArrive.ok_inj hlift'
  have k_una : c'.send.una = ack := by rw [s_una]; simp [hadv]
  obtain ⟨tv, htv, -⟩ := TcpLayerTopCloseSpec.tx_tsval_spec iR iM eR eM c
  by_cases hcl : c'.agreed.stamps = .Off ∧ c'.karn.active = false ∧ c.karn.active = true
  · have hcov := w_karn_covered ack hlift hadv hcl.1 hcl.2.1 hcl.2.2
    have hoffc : c.agreed.stamps = .Off := by rw [← s_agr]; exact hcl.1
    obtain ⟨-, -, i, s0, n0, -, hent, hst0, -⟩ := (hm.karn_sync hft).1 hcl.2.2
    have hsent : c.karn.sent_at.val ≤ c.now.val := by
      rw [← hst0]; exact htime _ (List.mem_of_getElem? hent)
    have hsome := w_rtt_native ack hlift hadv tv htv
    simp only [TcpLayerTopCloseArriveAckSpec.ackRttSample, hoffc, hcl.2.2, hcov, hsent, and_self,
      ↓reduceIte, Option.map_some] at hsome
    obtain ⟨d, hd⟩ : ∃ d, optRtt = some d := ⟨_, hsome⟩
    subst hd
    exact TcpLayerTopDataGeneralGo.karn_cleared_by_rtt_reaction lwB lwE hcl.2.1 (split_react hes2)
      (j := 0) (t := t) (delay := d) rfl
  · exact TcpLayerTopDataGeneralGo.advancing_ack_karn_received (l' := l') lwB lwE hm hft
      (s_obs hsa hadv).1
      s_karn (by rw [k_una]) (Nat.le_of_lt hadv) k.max (by rw [s_agr])
      (fun h1 h2 => by
        cases h3 : c.karn.active
        · rfl
        · exact absurd ⟨h1, h2, h3⟩ hcl)
      (split_react hes2)

#print axioms close_go_karn_sync_adv

end Fields

/-! ## The fields while our SYN stays unacknowledged

A CLOSING row can still have SND.UNA = ISS (FIN-WAIT-1 entered from
SYN-RECEIVED, `RowsInv.syn_una_iss_sync`). An ACK that does not move SND.UNA
leaves the log unestablished (`snd_sync` of the processed row: our SYN is not
acknowledged), so RFC 6298 section 5.7 does not fire and the RTO state stays. -/

section Unestablished

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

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

/-- The log after the receive and its reaction is not established while the
processed row's SND.UNA is ISS (its `snd_sync`). -/
theorem synAcked_false_of_stay {lwB : PoolProofs.Lawful iR iM} {lwE : PoolProofs.Lawful eR eM}
    {l' : List (CallsEv Msg)} {nm' : Nat} {c c' : conn.Conn B E} {inc' : Inc Msg}
    (hft' : HasFourTuple c'.state)
    (hiss : c'.send.iss = c.send.iss) (hmax : c'.send.max = c.send.max)
    (hiss_max : c.send.iss.val < c.send.max.val)
    (hui : c'.send.una = c'.send.iss)
    (hsnd : Fld.snd_sync.holds lwB lwE l' nm' c' inc') :
    (sndState inc'.agreed inc'.proto).synAcked = false := by
  have h := (hsnd hft' (by rw [hiss, hmax]; exact hiss_max)).2.2.2.1
  rw [h, hui]
  simp

#print axioms synAcked_false_of_stay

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
    (env : OpenEnv lwB lwE c inc.agreed inc.proto rs)
    (hm : RowMatchesInc lwB lwE l nm c inc)
    (hst : c.state = .Closing ∨ c.state = .LastAck) (hrfin : c.recv.fin = true)
    (hseg : SegRel sg arv.segment)
    (hrst : arv.segment.header.flags.rst = false) (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true)
    (hverd : rxVerd c arv.segment = .accept)
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with iR iM eR eM c sg bytes sack sack_len ce =
      ok (reply, c'))
    (hnotw : arv.segment.header.flags.fin = false ∨ c2.state ≠ .TimeWait)
    (hui : c.send.una = c.send.iss) (hstay : c'.send.una = c.send.una)
    (hiss_max : c.send.iss.val < c.send.max.val)
    (hes2 : ∀ e ∈ es2, ReactEntry e) (hes2_rtt : ∀ e ∈ es2, e.isRtt = false)
    (w_rtt_stay : ∀ ack : U64, seq.lift_seq c.send.una sg.ack = ok ack →
      ¬ c.send.una.val < ack.val → optRtt = none)
    (contained : RttSpec.Precision.ContainsEstimate (RttProofs.tcp c.rtt).estimate
      (rtoAfter tcpEndpointConfig.rto inc.agreed (entries inc.log)).estimate)
    (hsnd : Fld.snd_sync.holds lwB lwE l' nm' c'
      (procInc inc (.received x m :: (optEntry optRtt (Entry.rtt t) ++ es2)))) :
    Fld.rto_sync.holds lwB lwE l' nm' c'
      (procInc inc (.received x m :: (optEntry optRtt (Entry.rtt t) ++ es2))) ∧
    RttSpec.Precision.ContainsEstimate (RttProofs.tcp c'.rtt).estimate
      (rtoAfter tcpEndpointConfig.rto
        (procInc inc (.received x m :: (optEntry optRtt (Entry.rtt t) ++ es2))).agreed
        (entries (procInc inc (.received x m :: (optEntry optRtt (Entry.rtt t) ++ es2))).log)).estimate := by
  have hft : HasFourTuple c.state := by rcases hst with h | h <;> rw [h] <;> trivial
  have k := TcpLayerTopCloseArriveClosingGoMatch.close_go_keep lwB lwE env hst hrfin hseg hrst
    hsyn hack hverd hgo hrun hnotw
  have hft' : HasFourTuple c'.state := by rcases k.state with h | h | h <;> rw [h] <;> trivial
  obtain ⟨ack, r, hlift, -, s_una, s_rtt, -, -, -, -, -, -, -, -, s_same, -, -⟩ :=
    close_go_stage lwB lwE env hst hrfin hseg hrst hsyn hack hverd hgo hrun hnotw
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
    rw [hlog, hag, hkeep, hsame]
    exact hm.rto_sync hft
  · rw [hlog, hag, hkeep, hsame]
    exact contained

#print axioms close_go_rto_sync_syn

/-- **`last_send_rto` of the processed CLOSING row while our SYN stays
unacknowledged**: the new log is not established. -/
theorem close_go_last_send_rto_syn (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {l' : List (CallsEv Msg)} {nm' : Nat} {c c' : conn.Conn B E} {inc' : Inc Msg}
    (hiss : c'.send.iss = c.send.iss) (hmax : c'.send.max = c.send.max)
    (hiss_max : c.send.iss.val < c.send.max.val)
    (hui : c'.send.una = c'.send.iss)
    (hsnd : Fld.snd_sync.holds lwB lwE l' nm' c' inc') :
    Fld.last_send_rto.holds lwB lwE l' nm' c' inc' := by
  dsimp only [Fld.holds]
  intro hft' hest
  have h := synAcked_false_of_stay hft' hiss hmax hiss_max hui hsnd
  unfold established at hest
  rw [h] at hest
  simp at hest

#print axioms close_go_last_send_rto_syn

/-- **`retrans_timer_ge_lastSend` of the processed CLOSING row while our SYN stays
unacknowledged**: SND.UNA and its last send stay; the timer is the old one or
past it (the old row's field), or, from off, armed at now plus the RTO
(`handle_ece`), where `hrtimer_armed` (as on ESTABLISHED,
`TcpLayerTopDataGeneralGoSameAckFields`) bounds the last send. -/
theorem close_go_retrans_timer_syn (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {l l' : List (CallsEv Msg)} {nm nm' : Nat} {c c2 c' : conn.Conn B E} {inc : Inc Msg}
    {rs : ReceiveState} {arv : Arrival} {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    {reply : arrive.Reply} {x : Rx} {m : RecvMore} {t : Nat} {optRtt : Option Nat}
    {es2 : List (Entry Msg)}
    (env : OpenEnv lwB lwE c inc.agreed inc.proto rs)
    (hm : RowMatchesInc lwB lwE l nm c inc)
    (hst : c.state = .Closing ∨ c.state = .LastAck) (hrfin : c.recv.fin = true)
    (hseg : SegRel sg arv.segment)
    (hrst : arv.segment.header.flags.rst = false) (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true)
    (hverd : rxVerd c arv.segment = .accept)
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with iR iM eR eM c sg bytes sack sack_len ce =
      ok (reply, c'))
    (hnotw : arv.segment.header.flags.fin = false ∨ c2.state ≠ .TimeWait)
    (hui : c.send.una = c.send.iss) (hstay : c'.send.una = c.send.una)
    (hiss_max : c.send.iss.val < c.send.max.val)
    (hes2 : ∀ e ∈ es2, ReactEntry e) (hes2_rtt : ∀ e ∈ es2, e.isRtt = false)
    (w_rtt_stay : ∀ ack : U64, seq.lift_seq c.send.una sg.ack = ok ack →
      ¬ c.send.una.val < ack.val → optRtt = none)
    (hsnd : Fld.snd_sync.holds lwB lwE l' nm' c'
      (procInc inc (.received x m :: (optEntry optRtt (Entry.rtt t) ++ es2))))
    (hrtimer_armed : c.timers.retransmit = seq.FAR → c.send.una.val < c.send.max.val →
      ∀ t0 r0, lastSend tcpEndpointConfig.rto inc.agreed (entries inc.log)
          (UInt32.ofNat c.send.una.val) = some (t0, r0) →
        (t0 : Rat) + r0 ≤
          ((core.num.U64.saturating_add c.now (TcpLayerTopCloseSpec.connRtoU64 c)).val : Rat)) :
    Fld.retrans_timer_ge_lastSend.holds lwB lwE l' nm' c'
      (procInc inc (.received x m :: (optEntry optRtt (Entry.rtt t) ++ es2))) := by
  have hft : HasFourTuple c.state := by rcases hst with h | h <;> rw [h] <;> trivial
  have k := TcpLayerTopCloseArriveClosingGoMatch.close_go_keep lwB lwE env hst hrfin hseg hrst
    hsyn hack hverd hgo hrun hnotw
  obtain ⟨ack, r, hlift, -, s_una, -, -, -, -, -, -, -, -, s_rt, s_same, -, -⟩ :=
    close_go_stage lwB lwE env hst hrfin hseg hrst hsyn hack hverd hgo hrun hnotw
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
  have hft' : HasFourTuple c'.state := by rcases k.state with h | h | h <;> rw [h] <;> trivial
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
    rcases s_rt with h | h
    · exact h
    · exact absurd h running
  rw [hrt']
  by_cases hfar : c.timers.retransmit = seq.FAR
  · rcases hrt with kept | armed
    · exact absurd (hrt'.trans (kept.trans hfar)) running
    · rw [armed]
      exact hrtimer_armed hfar (by omega) t0 r0 last
  · have h0 := hm.retrans_timer_ge_lastSend hft hfar (by omega) t0 r0 last
    have h1 : (c.timers.retransmit.val : Rat) ≤ (r.timers.retransmit.val : Rat) :=
      Nat.cast_le.mpr (hge hfar)
    linarith

#print axioms close_go_retrans_timer_syn

end Unestablished

/-! ## The timestamp state (`ts_sync`) -/

section Ts

open TcpLayerTopDataGeneralOpenBranch (pawsRejects missingStamp ChecksPass)
open TcpLayerTopDataGeneralGo (tailEcn tailOwes)

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

/-- **`ts_sync` of the processed CLOSING or LAST-ACK row against the arrival
alone** (RFC 7323 sections 4.3 and 5.3), the counterpart of
`TcpLayerTopDataGeneralGo.go_slice_ts_sync`: the ACK check and `heard` keep the
timestamp fields, the clock, RCV.NXT and the octets-sent fields;
`note_timestamp` records TS.Recent exactly as the log's processed decision
does (`TcpLayerTopDataGeneralGo.tsSync_snoc_open_take`); the ECN steps, the
text stage of a CLOSING or LAST-ACK row (which takes no text,
`TcpLayerTopCloseArriveClosingGoTail.arrive_text_closing`) and the final
`owes` keep them. -/
theorem close_go_ts_rx (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {l l' : List (CallsEv Msg)} {nm nm' : Nat} {c c2 c' : conn.Conn B E} {inc : Inc Msg}
    {rs : ReceiveState} {bts : Bytes} {arv : Arrival} {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    {reply : arrive.Reply}
    (env : OpenEnv lwB lwE c inc.agreed inc.proto rs)
    (hm : RowMatchesInc lwB lwE l nm c inc)
    (hst : c.state = .Closing ∨ c.state = .LastAck) (hrfin : c.recv.fin = true)
    (hle : c.recv.next.val ≤ c.recv.edge.val)
    (hseg : SegRel sg arv.segment)
    (hrst : arv.segment.header.flags.rst = false) (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true)
    (hverd : rxVerd c arv.segment = .accept)
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with iR iM eR eM c sg bytes sack sack_len ce =
      ok (reply, c'))
    (hnotw : arv.segment.header.flags.fin = false ∨ c2.state ≠ .TimeWait)
    (ceHon : Bool) (q : List UInt32) (samp : Option UInt32) (m : RecvMore) :
    Fld.holds lwB lwE l' nm' c'
      (procInc inc [.received (openRx c c.now.val bts arv .process ceHon q samp) m]) .ts_sync := by
  have hB2 : c.recv.next.val < 2 ^ 62 := by
    have := env.next_lim; rw [show seq.LIMIT.val = 2 ^ 62 by unfold seq.LIMIT; decide] at this
    exact this
  have hfl : arv.segment.header.flags = Flags.ofNat sg.flags.val := hseg.flags
  have hr' : (Flags.ofNat sg.flags.val).rst = false := by rw [← hfl]; exact hrst
  have hsyn' : (Flags.ofNat sg.flags.val).syn = false := by rw [← hfl]; exact hsyn
  have hack' : (Flags.ofNat sg.flags.val).ack = true := by rw [← hfl]; exact hack
  have hmiss : rxMissing c arv.segment = false := by
    cases h0 : rxMissing c arv.segment
    · rfl
    · simp [rxVerd, h0] at hverd
  have hrej : rxPawsRej c arv.segment = false := by
    cases h0 : rxPawsRej c arv.segment
    · rfl
    · simp [rxVerd, hmiss, h0] at hverd
  have hin : rxInWin c arv.segment = true := by
    cases h0 : rxInWin c arv.segment
    · simp [rxVerd, hmiss, hrej, h0] at hverd
    · rfl
  have hm' : missingStamp c sg = false := by rw [missingStamp_eq c hseg hrst]; exact hmiss
  have hp' : pawsRejects c sg = false := by rw [pawsRejects_eq c hseg]; exact hrej
  have hacc_true : ∀ L W isAcc, arrive.segment_length sg = ok L →
      conn.Conn.receive_window iR iM eR eM c = ok W →
      arrive.acceptable c.recv.next W sg.seq L = ok isAcc → isAcc = true := by
    intro L W isAcc hL hW hacc
    obtain ⟨W', hW', hWv⟩ := TcpLayerArrive.receive_window_eq iR iM eR eM c
    rw [hW] at hW'
    obtain rfl := TcpLayerArrive.ok_inj hW'
    rw [acceptable_eq c hseg env.next_lo hB2 env.wnd_le L W isAcc hL hWv hacc]
    exact hin
  have hpass : ChecksPass iR iM eR eM c sg :=
    ⟨hp', fun L W isAcc _ hL hW hacc _ => Or.inl (hacc_true L W isAcc hL hW hacc)⟩
  obtain ⟨L, W, isAcc, c3, c4, c5, c6, hL, hW, hacc, hc3, hc4a, hc4b, hc5a, hc5b, hc6, htail⟩ :=
    TcpLayerTopDataGeneralGo.aogw_go_tail iR iM eR eM c sg bytes sack sack_len ce reply c' c2 hrun
      hr' hm' hpass hsyn' hack' hgo
  have hA : isAcc = true := hacc_true L W isAcc hL hW hacc
  -- The ACK check keeps the timestamp fields.
  have hflight : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
    rw [UScalarTy.Usize_numBits_eq]
    have := env.flight_le
    rcases System.Platform.numBits_eq with hb | hb <;> rw [hb] <;> omega
  obtain ⟨ack, step', c2', hstep', -, hout, hin2⟩ :=
    TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_sync_total_spec iR iM eR eM lwB lwE
      c sg sack sack_len env.state env.cold env.send_buf env.sacked env.iss_lo
      (by have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega)
      env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
      (by have := env.una_le_max; have := env.max_lim; omega) env.next_lim env.send_shift
      env.cong env.rtt_valid env.rtt_bounded hflight
  rw [hgo] at hstep'
  obtain ⟨hs1, hs2⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj hstep')
  subst hs1 hs2
  have hrange : c.send.una.val - c.send.max_window.val ≤ ack.val ∧ ack.val ≤ c.send.max.val := by
    by_contra hn
    have h1 := (hout (by omega)).1
    cases h1
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, h2recv, h2now, -, h2agr, -, -, -, -, h2rec,
    h2las, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h2rc, -, -, -, -, -, -, -, -, -,
    h2tsat, h2tsb, -⟩ := hin2 hrange
  -- `heard` keeps them.
  obtain ⟨c3', hc3', hc3eq, -⟩ := TcpLayerTopDataArriveAck.alive_heard_spec iR iM eR eM c2 c2.now
  rw [hc3] at hc3'
  obtain rfl := TcpLayerArrive.ok_inj hc3'
  have h3rec : c3.ts_recent = c.ts_recent := by rw [hc3eq]; exact h2rec
  have h3las : c3.last_ack_sent = c.last_ack_sent := by rw [hc3eq]; exact h2las
  have h3at : c3.recv_cold.ts_recent_at = c.recv_cold.ts_recent_at := by rw [hc3eq, h2rc]
  have h3now : c3.now = c.now := by rw [hc3eq]; exact h2now
  have h3nxt : c3.recv.next = c.recv.next := by rw [hc3eq, h2recv]
  have h3agr : c3.agreed = c.agreed := by rw [hc3eq]; exact h2agr
  have h3tsb : c3.send_cold.ts_bytes = c.send_cold.ts_bytes := by rw [hc3eq]; exact h2tsb
  have h3tsat : c3.send_cold.ts_bytes_at = c.send_cold.ts_bytes_at := by rw [hc3eq]; exact h2tsat
  have h3recv : c3.recv = c.recv := by rw [hc3eq, h2recv]
  -- The ECN steps keep what `note_timestamp` left.
  have h54 : c5.ts_recent = c4.ts_recent ∧ c5.last_ack_sent = c4.last_ack_sent ∧
      c5.recv_cold = c4.recv_cold ∧ c5.send_cold = c4.send_cold ∧ c5.now = c4.now ∧
      c5.recv = c4.recv ∧ c5.agreed = c4.agreed := by
    by_cases hce : ce = true ∧ c4.agreed.ecn = .On
    · obtain ⟨mask, hm5, -⟩ := TcpLayerTopTimersTickRow.refresh_cold_mask_spec iR iM eR eM
        { c4 with incarnation.ecn := { tailEcn c4 sg with ece_owed := true } }
      rw [hc5a hA hce.1 hce.2] at hm5
      obtain rfl := TcpLayerArrive.ok_inj hm5
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · have hoff : ce = true → c4.agreed.ecn = .Off := by
        intro hc
        cases he : c4.agreed.ecn
        · rfl
        · exact absurd ⟨hc, he⟩ hce
      rw [hc5b hoff]
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  -- `note_timestamp` keeps the octets-sent fields, the clock, the receive side and the Agreed.
  have h43 : c4.send_cold = c3.send_cold ∧ c4.now = c3.now ∧ c4.recv = c3.recv ∧
      c4.agreed = c3.agreed ∧ c4.state = c3.state := by
    cases hs : c3.agreed.stamps
    · rw [hc4b (fun _ => hs)]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    · obtain ⟨c4', hc4', hform⟩ :=
        TcpLayerTopCloseArriveSyncSpec.note_timestamp_spec (iR := iR) (iM := iM) (eR := eR)
          (eM := eM) c3 sg (by rw [h3nxt]; exact env.next_lim)
      rw [hc4a hA hs] at hc4'
      obtain rfl := TcpLayerArrive.ok_inj hc4'
      revert hform
      cases sg.stamps with
      | none => intro hform; rw [hform]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
      | some q0 =>
        rcases q0 with ⟨v, e⟩
        rintro ⟨pos, -, hform⟩
        rw [hform]
        split <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  -- The state of the ACK check's row: CLOSING, LAST-ACK, or TIME-WAIT.
  obtain ⟨-, hst2, -⟩ := TcpLayerTopCloseArriveClosingGoTail.close_tail_keep lwB lwE env hst hrfin
    hseg hrst hsyn hack hverd hgo hrun hnotw
  have h5st : c5.state = c2.state := by
    have e5 : c5.state = c4.state := by
      by_cases hce : ce = true ∧ c4.agreed.ecn = .On
      · obtain ⟨mask, hm5, -⟩ := TcpLayerTopTimersTickRow.refresh_cold_mask_spec iR iM eR eM
          { c4 with incarnation.ecn := { tailEcn c4 sg with ece_owed := true } }
        rw [hc5a hA hce.1 hce.2] at hm5
        obtain rfl := TcpLayerArrive.ok_inj hm5
        rfl
      · have hoff : ce = true → c4.agreed.ecn = .Off := by
          intro hc
          cases he : c4.agreed.ecn
          · rfl
          · exact absurd ⟨hc, he⟩ hce
        rw [hc5b hoff]
    rw [e5, h43.2.2.2.2, hc3eq]
  have h5recv : c5.recv = c.recv := by rw [h54.2.2.2.2.2.1, h43.2.2.1, h3recv]
  -- The text stage takes no text.
  have hfin0 : (sg.flags &&& arrive.FIN) = 0#u8 ∨ c5.state ≠ .TimeWait := by
    rcases hnotw with h | h
    · exact Or.inl (TcpLayerTopDataGeneralGoTextSpec.and_zero_of_flag
        (TcpLayerArrive.has_fin sg.flags) (by rw [← hfl]; exact h))
    · exact Or.inr (by rw [h5st]; exact h)
  obtain ⟨final, hrun6, h6⟩ := TcpLayerTopCloseArriveClosingGoTail.arrive_text_closing
    (iR := iR) (iM := iM) (eR := eR) (eM := eM) c5 sg bytes (by rw [h5st]; exact hst2)
    (by rw [h5recv]; exact hrfin) (by rw [h5recv]; exact env.next_lim) hfin0
  rw [hc6] at hrun6
  obtain rfl := TcpLayerArrive.ok_inj hrun6
  have h6 : c6.ts_recent = c5.ts_recent ∧ c6.last_ack_sent = c5.last_ack_sent ∧
      c6.recv_cold = c5.recv_cold ∧ c6.send_cold = c5.send_cold ∧ c6.now = c5.now ∧
      c6.recv = c5.recv ∧ c6.agreed = c5.agreed ∧ c6.state = c5.state := by
    rcases h6 with h | h <;> rw [h] <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hnc6 : c6.state ≠ .Closed := by
    rw [h6.2.2.2.2.2.2.2, h5st]; rcases hst2 with h | h | h <;> rw [h] <;> intro h' <;> cases h'
  obtain ⟨-, -, hfinal⟩ := htail hA
  obtain ⟨u, -, hc'⟩ := hfinal hnc6
  -- The fields of `c'`, against `c` and `c4`.
  have e_rec : c'.ts_recent = c4.ts_recent := by rw [hc']; exact h6.1.trans h54.1
  have e_las : c'.last_ack_sent = c4.last_ack_sent := by
    rw [hc']; exact h6.2.1.trans h54.2.1
  have e_rc : c'.recv_cold = c4.recv_cold := by rw [hc']; exact h6.2.2.1.trans h54.2.2.1
  have e_sc : c'.send_cold = c3.send_cold := by
    rw [hc']; exact (h6.2.2.2.1.trans h54.2.2.2.1).trans h43.1
  have e_now : c'.now = c.now := by
    rw [hc']; exact ((h6.2.2.2.2.1.trans h54.2.2.2.2.1).trans h43.2.1).trans h3now
  have e_recv : c'.recv = c.recv := by rw [hc']; exact h6.2.2.2.2.2.1.trans h5recv
  have e_agr : c'.agreed = c.agreed := by
    rw [hc']; exact ((h6.2.2.2.2.2.2.1.trans h54.2.2.2.2.2.2).trans h43.2.2.2.1).trans h3agr
  have hctsb : c'.send_cold.ts_bytes = c.send_cold.ts_bytes := by rw [e_sc]; exact h3tsb
  have hctsat : c'.send_cold.ts_bytes_at = c.send_cold.ts_bytes_at := by rw [e_sc]; exact h3tsat
  -- The log.
  have hproto : (procInc inc [.received (openRx c c.now.val bts arv .process ceHon q samp) m]).proto =
      inc.proto ++ [.received (openRx c c.now.val bts arv .process ceHon q samp)] := by
    rw [TcpLayerTopDataGeneralGoAckObs.proto_procInc]; simp [proj]
  have hagr : (procInc inc [.received (openRx c c.now.val bts arv .process ceHon q samp) m]).agreed =
      inc.agreed := rfl
  have hft : HasFourTuple c.state := by rcases hst with h | h <;> rw [h] <;> trivial
  intro _ hon
  show (_ → _) ∧ _
  rw [hproto, hagr]
  have hon_c : c.agreed.stamps = .On := by rw [← e_agr]; exact hon
  have hon' : rxTsOn c = true := by simp [rxTsOn, hon_c]
  obtain ⟨-, o2, o3, o4, o5, o6, -⟩ := hm.ts_sync hft hon_c
  -- The timestamp state after the arrival.
  have htsSome := env.ts_some hon'
  obtain ⟨tc, htc⟩ : ∃ tc, tsState inc.agreed inc.proto = some tc := by
    cases h0 : tsState inc.agreed inc.proto with
    | none => rw [h0] at htsSome; cases htsSome
    | some tc => exact ⟨tc, rfl⟩
  have hsync := env.ts_sync hon' tc htc
  obtain ⟨-, -, -, -, h7, h8⟩ := (hm.ts_sync hft hon_c).2.2.2.2.2.2 tc htc
  have h3on : c3.agreed.stamps = .On := by rw [h3agr]; exact hon_c
  obtain ⟨tc', htc', hsync', h4las, h4now⟩ :=
    TcpLayerTopDataGeneralGo.tsSync_snoc_open_take inc.agreed inc.proto env.peer_syn env.paws hon'
      (x := openRx c c.now.val bts arv .process ceHon q samp)
      (by rw [env.ts_now]; exact hon') htc hsync hseg hsyn hack hrst rfl rfl rfl rfl hin hmiss rfl
      env.next_lo env.next_lim env.wnd_le
      (by
        show arv.segment.segLen ≤ 65537
        have h1 := hseg.text
        have h2 := hseg.text_le
        cases hf : arv.segment.header.flags.fin <;>
          simp only [Segment.segLen, hsyn, hf, Bool.false_eq_true, ↓reduceIte] <;> omega)
      hle h7 h8 h3rec h3las h3at h3now h3nxt (hc4a hA h3on)
  obtain ⟨s1, s2, s3, s4⟩ := hsync'
  simp only [TcpLayerTopDataArriveRfcCore.bytesSent_snoc_rx]
  refine ⟨fun _ => by rw [htc']; rfl, ?_, ?_, o4, ?_, ?_, ?_⟩
  · rw [hctsb]; exact o2
  · rw [hctsat, e_now]; exact o3
  · rw [hctsat, hctsb]; exact o5
  · intro t ht
    rw [hctsat] at ht
    exact o6 t ht
  · intro tc2 htc2
    rw [htc'] at htc2
    obtain rfl := Option.some.inj htc2
    have e4 : c'.now = c4.now := by rw [e_now, h4now]
    rw [e_rec, e_las, show c'.recv_cold.ts_recent_at = c4.recv_cold.ts_recent_at by rw [e_rc],
      e4, e_recv]
    refine ⟨s1, s2, s3, s4, ?_, ?_⟩
    · rw [h4las]; omega
    · rw [h4las]; exact h8

#print axioms close_go_ts_rx

/-- **`ts_sync` of the processed CLOSING or LAST-ACK row** against the record's
new last log, the arrival and its reaction: `close_go_ts_rx`, and the reaction's
entries leave `tsState` and the octets sent as they are
(`TcpLayerTopDataGeneralGoAdvRow.ts_sync_react`). -/
theorem close_go_ts_sync (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {l l' : List (CallsEv Msg)} {nm nm' : Nat} {c c2 c' : conn.Conn B E} {inc : Inc Msg}
    {rs : ReceiveState} {bts : Bytes} {arv : Arrival} {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    {reply : arrive.Reply} {es : List (Entry Msg)}
    (env : OpenEnv lwB lwE c inc.agreed inc.proto rs)
    (hm : RowMatchesInc lwB lwE l nm c inc)
    (hst : c.state = .Closing ∨ c.state = .LastAck) (hrfin : c.recv.fin = true)
    (hle : c.recv.next.val ≤ c.recv.edge.val)
    (hseg : SegRel sg arv.segment)
    (hrst : arv.segment.header.flags.rst = false) (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true)
    (hverd : rxVerd c arv.segment = .accept)
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with iR iM eR eM c sg bytes sack sack_len ce =
      ok (reply, c'))
    (hnotw : arv.segment.header.flags.fin = false ∨ c2.state ≠ .TimeWait)
    (ceHon : Bool) (q : List UInt32) (samp : Option UInt32) (m : RecvMore)
    (hes : ∀ e ∈ es, ReactEntry e) :
    Fld.ts_sync.holds lwB lwE l' nm' c'
      (procInc inc (.received (openRx c c.now.val bts arv .process ceHon q samp) m :: es)) :=
  TcpLayerTopDataGeneralGoAdvRow.ts_sync_react (l := l') (nm := nm') hes
    (close_go_ts_rx lwB lwE (l := l) (l' := l') (nm := nm) (nm' := nm') (bts := bts) env hm hst
      hrfin hle hseg hrst hsyn hack hverd hgo hrun hnotw ceHon q samp m)

#print axioms close_go_ts_sync

end Ts

/-! ## The six fields together -/

section Bundle

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

/-- **The RTT, retransmission and timestamp fields of the processed CLOSING or
LAST-ACK row** against the record's new last log
`procInc inc (.received x m :: (optEntry optRtt (.rtt t) ++ es2))`, `x` the
arrival's processed decision, once our SYN is acknowledged (`hsa`; on a row
that took the peer's FIN always so, `TcpLayerTopRowPeerFinSynAcked.iss_lt_una_of_peerFin`):
`ts_sync` (`close_go_ts_sync`), `rto_sync` and the estimator containment
(`close_go_rto_sync`), `last_send_rto` (`close_go_last_send_rto`),
`retrans_timer_ge_lastSend` (`close_go_retrans_timer`), and after an ACK of
new data `retrans_sync` (`close_go_retrans_sync_adv`) and `karn_sync`
(`close_go_karn_sync_adv`). Named inputs as `goStep_adv_procRowOk` takes them
(the run's sample `w_rtt_native` / `w_rtt_stay`, `w_karn_covered`, `htime`,
the old row's containment `contained` = `RowRecovery.rto_est_sync`), and on an
ACK of nothing new `retrans_sync` and `karn_sync` (`hretransStay`,
`hkarnStay`, named on ESTABLISHED too). `hsnd` is the processed row's
`snd_sync`, `hfin_flight` the old row's `close_fin_flight`. -/
theorem close_go_timing_fields (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {l l' : List (CallsEv Msg)} {nm nm' : Nat} {c c2 c' : conn.Conn B E} {inc : Inc Msg}
    {rs : ReceiveState} {bts : Bytes} {arv : Arrival} {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    {reply : arrive.Reply} {x : Rx} {m : RecvMore} {t : Nat} {optRtt : Option Nat}
    {es2 : List (Entry Msg)} {ceHon : Bool} {q : List UInt32} {samp : Option UInt32}
    (env : OpenEnv lwB lwE c inc.agreed inc.proto rs)
    (hm : RowMatchesInc lwB lwE l nm c inc)
    (hst : c.state = .Closing ∨ c.state = .LastAck) (hrfin : c.recv.fin = true)
    (hle : c.recv.next.val ≤ c.recv.edge.val)
    (hseg : SegRel sg arv.segment)
    (hrst : arv.segment.header.flags.rst = false) (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true)
    (hverd : rxVerd c arv.segment = .accept)
    (hx : x = openRx c c.now.val bts arv .process ceHon q samp)
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with iR iM eR eM c sg bytes sack sack_len ce =
      ok (reply, c'))
    (hnotw : arv.segment.header.flags.fin = false ∨ c2.state ≠ .TimeWait)
    (hsa : c.send.iss.val < c.send.una.val)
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
    (hsnd : Fld.snd_sync.holds lwB lwE l' nm' c'
      (procInc inc (.received x m :: (optEntry optRtt (Entry.rtt t) ++ es2))))
    (hretransStay : ∀ ack : U64, seq.lift_seq c.send.una sg.ack = ok ack →
      ¬ c.send.una.val < ack.val →
      Fld.retrans_sync.holds lwB lwE l' nm' c'
        (procInc inc (.received x m :: (optEntry optRtt (Entry.rtt t) ++ es2))))
    (hkarnStay : ∀ ack : U64, seq.lift_seq c.send.una sg.ack = ok ack →
      ¬ c.send.una.val < ack.val →
      Fld.karn_sync.holds lwB lwE l' nm' c'
        (procInc inc (.received x m :: (optEntry optRtt (Entry.rtt t) ++ es2)))) :
    Fld.ts_sync.holds lwB lwE l' nm' c'
      (procInc inc (.received x m :: (optEntry optRtt (Entry.rtt t) ++ es2))) ∧
    Fld.rto_sync.holds lwB lwE l' nm' c'
      (procInc inc (.received x m :: (optEntry optRtt (Entry.rtt t) ++ es2))) ∧
    Fld.last_send_rto.holds lwB lwE l' nm' c'
      (procInc inc (.received x m :: (optEntry optRtt (Entry.rtt t) ++ es2))) ∧
    Fld.retrans_timer_ge_lastSend.holds lwB lwE l' nm' c'
      (procInc inc (.received x m :: (optEntry optRtt (Entry.rtt t) ++ es2))) ∧
    Fld.retrans_sync.holds lwB lwE l' nm' c'
      (procInc inc (.received x m :: (optEntry optRtt (Entry.rtt t) ++ es2))) ∧
    Fld.karn_sync.holds lwB lwE l' nm' c'
      (procInc inc (.received x m :: (optEntry optRtt (Entry.rtt t) ++ es2))) ∧
    RttSpec.Precision.ContainsEstimate (RttProofs.tcp c'.rtt).estimate
      (rtoAfter tcpEndpointConfig.rto
        (procInc inc (.received x m :: (optEntry optRtt (Entry.rtt t) ++ es2))).agreed
        (entries (procInc inc (.received x m :: (optEntry optRtt (Entry.rtt t) ++ es2))).log)).estimate := by
  subst hx
  have hxa : (openRx c c.now.val bts arv .process ceHon q samp).arrival = arv := rfl
  have hact : (openRx c c.now.val bts arv .process ceHon q samp).d.action = .process := rfl
  have hxt : (openRx c c.now.val bts arv .process ceHon q samp).t = c.now.val := rfl
  have hrto := close_go_rto_sync lwB lwE (l := l) (l' := l') (nm := nm) (nm' := nm') (t := t) (m := m)
    env hm hst hrfin hseg hrst hsyn hack hverd hxa hgo hrun hnotw hsa hes2 hes2_rtt w_rtt_native
    w_rtt_stay config contained
  obtain ⟨ack, _r, hlift, -⟩ :=
    close_go_stage lwB lwE env hst hrfin hseg hrst hsyn hack hverd hgo hrun hnotw
  refine ⟨close_go_ts_sync lwB lwE env hm hst hrfin hle hseg hrst hsyn hack hverd hgo hrun hnotw
      ceHon q samp m (split_react hes2), hrto.1,
    close_go_last_send_rto lwB lwE env hm hst hrfin hseg hrst hsyn hack hverd hxa hgo hrun hnotw hsa
      hes2 hes2_rtt hsnd,
    close_go_retrans_timer lwB lwE env hm hst hrfin hseg hrst hsyn hack hverd hxa hgo hrun hnotw hsa
      hes2 hes2_rtt w_rtt_stay htime hrto.1, ?_, ?_, hrto.2⟩
  · by_cases hadv : c.send.una.val < ack.val
    · exact close_go_retrans_sync_adv lwB lwE env hm hst hrfin hseg hrst hsyn hack hverd hxa hact
        hxt hgo hrun hnotw hsa hlift hadv hes2 hfin_flight hsnd
    · exact hretransStay ack hlift hadv
  · by_cases hadv : c.send.una.val < ack.val
    · exact close_go_karn_sync_adv lwB lwE env hm hst hrfin hseg hrst hsyn hack hverd hgo hrun hnotw
        hsa hlift hadv hes2 htime w_rtt_native w_karn_covered
    · exact hkarnStay ack hlift hadv

#print axioms close_go_timing_fields

end Bundle

end TcpLayerTopCloseArriveClosingGoTiming
