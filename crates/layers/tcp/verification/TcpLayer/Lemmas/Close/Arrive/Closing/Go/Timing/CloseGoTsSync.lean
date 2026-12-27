import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.SendStream
import TcpProtoSpec.Cubic
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Endpoints
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.DeferredRtoOriginSnocReceivedNp
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Calls.MatchesRowOk
import TcpLayer.Lemmas.Close.Arrive.Ack.Spec.HandleEceRearmHeld
import TcpLayer.Lemmas.Close.Arrive.AckSyncSpec.Retransmit
import TcpLayer.Lemmas.Close.Arrive.AckSyncSpec.Sync
import TcpLayer.Lemmas.Close.Arrive.Closing.Go.TailAny.ArriveTextClosingAny
import TcpLayer.Lemmas.Close.Arrive.Closing.Go.TailAny.CloseTailAny
import TcpLayer.Lemmas.Close.Arrive.LastSend
import TcpLayer.Lemmas.Close.Arrive.SyncSpec.ArriveOpenGeneralWithSyncSpec
import TcpLayer.Lemmas.Close.Spec.HostAbortSpec
import TcpLayer.Lemmas.Data.Arrive.Ack.ArriveResetCheckSyncSpec
import TcpLayer.Lemmas.Data.Arrive.RfcCore.NonProcess
import TcpLayer.Lemmas.Data.General.Classify
import TcpLayer.Lemmas.Data.General.Go.Ack.Obs
import TcpLayer.Lemmas.Data.General.Go.Adv.Row.AckAllowanceSyncReact
import TcpLayer.Lemmas.Data.General.Go.Idle
import TcpLayer.Lemmas.Data.General.Go.Log
import TcpLayer.Lemmas.Data.General.Go.RtoArmed
import TcpLayer.Lemmas.Data.General.Go.Stage
import TcpLayer.Lemmas.Data.General.Go.Ts.Sync
import TcpLayer.Lemmas.Data.General.OpenBranch.AogwAck
import TcpLayer.Lemmas.Data.General.OpenBranch.AogwGoTailShapeFull
import TcpLayer.Lemmas.Data.General.OpenBranch.TimestampTimerFrame
import TcpLayer.Lemmas.Data.General.Rx
import TcpLayer.Lemmas.Data.General.Rx.Bridge
import TcpLayer.Lemmas.Data.Proc.Burst.DuplicateLossObservations
import TcpLayer.Lemmas.Data.Proc.Snd.ConnectionLiveSnocProcessOpen
import TcpLayer.Lemmas.Frame.Fields
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Tick.Row.RefreshColdMaskSpec
import TcpLayer.Effect.Seq.Constants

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
* `close_go_retrans_sync_stay`: `retrans_sync` after an ACK of nothing new, our SYN
  acknowledged, over the shared same-ACK walk.
* `close_go_karn_sync_adv`: `karn_sync` after an ACK of new data.
* `close_go_karn_sync_stay`: `karn_sync` after an ACK of nothing new that starts no fast
  retransmit.
-/

theorem bool_cases {b : Bool} {P : Prop} (h0 : b = false → P) (h1 : b = true → P) : P := by
  cases b
  · exact h0 rfl
  · exact h1 rfl

section Stage

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

/-- **`EcnHoldClock` of the processed CLOSE-WAIT, CLOSING or LAST-ACK row**
(the `ecn_hold_clock` clause of `ProcRowOk`). Entering TIME-WAIT stops the
timer. Otherwise the ACK stage's row `c2` is live, so a held, saturated
retransmission deadline of `c2` was held and saturated on the old row or
allocated saturated (`AckHoldSource`,
`TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_sync_hold_source`); the
receive tail keeps the clock, the RTT state, the hold and the retransmission
timer (`close_tail_any`), and `TcpLayerTopDataGeneralGo.ack_hold_source_at_host`
puts the host clock in the upper half of its range. `hprior` is the old row's
clause at the old clock `clk`, `hrto` and `hrto'` the old and the processed
row's RTO bounds. -/
theorem close_go_ecn_hold_clock (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {c c2 c' : conn.Conn B E} {a : Agreed} {p : List Event} {rs : ReceiveState}
    (env : OpenEnv deviceMtu lwB lwE c a p rs)
    (hst : c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck)
    (hrfin : c.recv.fin = true)
    {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    {s : Segment} {reply : arrive.Reply} (hseg : SegRel sg s)
    (hrst : s.header.flags.rst = false) (hsyn : s.header.flags.syn = false)
    (hack : s.header.flags.ack = true)
    (hverd : rxVerd c s = .accept ∨
      (rxVerd c s = .outsideWindow ∧ rxRcvWnd c = 0 ∧
        ((s.header.seq = rxRcvNxt c ∧ (s.header.flags.ack = true ∨ s.header.flags.urg = true)) ∨
         (s.header.seq = rxRcvNxt c + 1 ∧ s.header.flags.ack = true))))
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with iR iM eR eM c sg bytes sack sack_len ce =
      ok (reply, c'))
    {clk clk' : U64}
    (hprior : EcnHoldClock c clk) (hrto : c.rtt.rto.val ≤ 60000) (hrto' : c'.rtt.rto.val ≤ 60000)
    (hleast : 1000 ≤ c.rtt.rto.val) (hleast' : 1000 ≤ c'.rtt.rto.val)
    (hclk : clk.val ≤ clk'.val) (hnow : c.now.val ≤ clk'.val) :
    EcnHoldClock c' clk' := by
  obtain ⟨-, h2st, k_st, k_now, k_rtt, -, -, -, -, -, -, -, -, -, -, htm, -, -, -, k_ecn, -⟩ :=
    TcpLayerTopCloseArriveClosingGoTailAny.close_tail_any lwB lwE env hst hrfin hseg hrst hsyn hack
      hverd hgo hrun
  by_cases htw : c2.state = .TimeWait
  · exact EcnHoldClock.of_time_wait (k_st.trans htw)
  have h2nc : c2.state ≠ .Closed := by
    rcases h2st with h | h | h | h <;> rw [h] <;> intro h' <;> cases h'
  have k_rt : c'.timers.retransmit = c2.timers.retransmit := by
    rcases htm with ⟨h, -⟩ | ⟨h, -⟩
    · exact h
    · exact absurd h htw
  have hflight : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
    rw [UScalarTy.Usize_numBits_eq]
    have := env.flight_le
    rcases System.Platform.numBits_eq with hb | hb <;> rw [hb] <;> omega
  obtain ⟨ack, step', c2', hstep', hlift, hout, hin2⟩ :=
    TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_sync_total_spec _ _ _ _
      lwB lwE c sg sack sack_len env.state env.cold env.send_buf env.flight.planning env.sacked env.iss_lo
      (by have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega)
      env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
      (by have := env.una_le_max; have := env.max_lim; omega) env.next_lim env.send_shift
      env.cong env.rtt_valid env.rtt_bounded hflight
  rw [hgo] at hstep'
  obtain ⟨hs1, hs2⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj hstep')
  subst hs1 hs2
  have hrangeInside : TcpEffect.AckInside c ack :=
    TcpEffect.AckInside.of_out hout (by intro h; cases h)
  obtain ⟨step2, c2'', hstep2, hold2⟩ :=
    TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_sync_hold_source _ _ _ _
      lwB lwE c sg sack sack_len ack hlift hrangeInside env.state env.cold env.send_buf env.flight.planning env.sacked
      env.iss_lo (by have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega)
      env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
      (by have := env.una_le_max; have := env.max_lim; omega) env.next_lim env.send_shift
      env.cong env.rtt_valid env.rtt_bounded hflight
  rw [hgo] at hstep2
  obtain ⟨hs3, hs4⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj hstep2)
  subst hs3 hs4
  have hsource : TcpLayerTopCloseArriveAckSpec.AckHoldSource c c' := by
    have actual := hold2 h2nc htw
    have k_hold : c'.ecn.timer_hold = c2.ecn.timer_hold := by rw [k_ecn]
    exact actual.of_same k_rt k_now k_rtt k_hold (by rw [k_ecn])
  have hft : HasFourTuple c.state := by rcases hst with h | h | h <;> rw [h] <;> trivial
  have hntw : c.state ≠ .TimeWait := by
    rcases hst with h | h | h <;> rw [h] <;> intro h' <;> cases h'
  have hnow2 : c2.now = c.now := by
    have a_now := (hin2 hrangeInside).clock_kept
    exact a_now
  exact TcpLayerTopDataGeneralGo.ack_hold_source_at_host hsource hprior hft hntw hrto hrto' hleast hleast' hclk
    hnow (k_now.trans hnow2) (by rw [k_st]; rcases h2st with h | h | h | h <;> rw [h] <;> nofun)

#print axioms close_go_ecn_hold_clock

end Stage

section Fields

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

/-! ## The fields once our SYN is acknowledged -/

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
    (env : OpenEnv deviceMtu lwB lwE c inc.agreed inc.proto rs)
    (hm : RowMatchesInc deviceMtu lwB lwE l nm c inc) (hft : HasFourTuple c.state)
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

/-- **`last_send_rto` of the processed CLOSING or LAST-ACK row**, our SYN acknowledged
before the ACK, by it, or not yet: every last send's RTO is at most the RTO now on the
record's new last log (`lastSend_rto_le`), which the receive, the run's sample and the
reaction keep entered with its values (`shapeOk_receive_react`). -/
theorem close_go_last_send_rto (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {l' : List (CallsEv Msg)} {nm' : Nat} {c' : conn.Conn B E} {inc : Inc Msg}
    {x : Rx} {m : RecvMore} {t : Nat} {optRtt : Option Nat} {es2 : List (Entry Msg)}
    (hshape : ShapeOk (entries inc.log)) (hes2 : ∀ e ∈ es2, ReactEntry e) :
    Fld.last_send_rto.holds deviceMtu lwB lwE l' nm' c'
      (procInc inc (.received x m :: (optEntry optRtt (Entry.rtt t) ++ es2))) := by
  have hlog : entries (procInc inc (.received x m :: (optEntry optRtt (Entry.rtt t) ++ es2))).log =
      entries inc.log ++ Entry.received x m :: (optEntry optRtt (Entry.rtt t) ++ es2) := by
    rw [procInc_entries]
  dsimp only [Fld.holds]
  intro _ _ y t0 r0 _ hls
  rw [hlog] at hls ⊢
  exact lastSend_rto_le _ _ (shapeOk_receive_react _ x m t optRtt es2 hshape hes2) y t0 r0 hls

#print axioms close_go_last_send_rto

end Fields

section Unestablished

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

/-- The log after the receive and its reaction is not established while the
processed row's SND.UNA is ISS (its `snd_sync`). -/
theorem synAcked_false_of_stay {lwB : PoolProofs.Lawful iR iM} {lwE : PoolProofs.Lawful eR eM}
    {l' : List (CallsEv Msg)} {nm' : Nat} {c c' : conn.Conn B E} {inc' : Inc Msg}
    (hft' : HasFourTuple c'.state)
    (hiss : c'.send.iss = c.send.iss) (hmax : c'.send.max = c.send.max)
    (hiss_max : c.send.iss.val < c.send.max.val)
    (hui : c'.send.una = c'.send.iss)
    (hsnd : Fld.snd_sync.holds deviceMtu lwB lwE l' nm' c' inc') :
    (sndState inc'.agreed inc'.proto).synAcked = false := by
  have h := (hsnd hft' (by rw [hiss, hmax]; exact hiss_max)).2.2.2.1
  rw [h, hui]
  simp

#print axioms synAcked_false_of_stay

end Unestablished

section Ts

open TcpLayerTopDataGeneralOpenBranch (pawsRejects ChecksPass)
open TcpLayerTopDataGeneralGo (tailEcn tailOwes)

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

/-! ## The timestamp state (`ts_sync`) -/

/-- **`ts_sync` of the processed CLOSING or LAST-ACK row against the arrival
alone** (RFC 7323 sections 4.3 and 5.3), the counterpart of
`TcpLayerTopDataGeneralGo.go_slice_ts_sync`: the ACK check and `heard` keep the
timestamp fields, the clock, RCV.NXT and the octets-sent fields;
on a segment the receive test accepts `note_timestamp` records TS.Recent exactly as the log's
processed decision does (`TcpLayerTopDataGeneralGo.tsSync_snoc_open_take`); on one outside
the window (the zero-window allowance) neither runs nor records
(`TcpLayerTopDataGeneralGo.tsSync_snoc_open_untaken`); the ECN steps, the
text stage of a CLOSING or LAST-ACK row (which takes no text,
`TcpLayerTopCloseArriveClosingGoTailAny.arrive_text_closing_any`) and the final
`owes` keep them. -/
theorem close_go_ts_rx (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {l l' : List (CallsEv Msg)} {nm nm' : Nat} {c c2 c' : conn.Conn B E} {inc : Inc Msg}
    {rs : ReceiveState} {bts : Bytes} {arv : Arrival} {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    {reply : arrive.Reply}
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
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with iR iM eR eM c sg bytes sack sack_len ce =
      ok (reply, c'))
    (ceHon : Bool) (q : List UInt32) (samp : Option UInt32) (m : RecvMore) :
    Fld.holds deviceMtu lwB lwE l' nm' c'
      (procInc inc [.received (openRx c c.now.val bts arv .process ceHon q samp) m]) .ts_sync := by
  have hB2 : c.recv.next.val < 2 ^ 62 := by
    have := env.next_lim; rw [show seq.LIMIT.val = 2 ^ 62 by rewrite [seq.LIMIT_eq]; decide] at this
    exact this
  have hfl : arv.segment.header.flags = Flags.ofNat sg.flags.val := hseg.flags
  have hr' : (Flags.ofNat sg.flags.val).rst = false := by rw [← hfl]; exact hrst
  have hsyn' : (Flags.ofNat sg.flags.val).syn = false := by rw [← hfl]; exact hsyn
  have hack' : (Flags.ofNat sg.flags.val).ack = true := by rw [← hfl]; exact hack
  obtain ⟨-, hpass⟩ :=
    TcpLayerTopCloseArriveClosingGoTailAny.close_checks_any lwB lwE env hseg hsyn hverd
  obtain ⟨L, W, isAcc, c3, c4, c5, c6, hL, hW, hacc, hc3, hc4a, hc4b, hc5a, hc5b, hc6, htail⟩ :=
    TcpLayerTopDataGeneralGo.aogw_go_tail_shape iR iM eR eM c sg bytes sack sack_len
      ce reply c' c2 hrun hr' hpass hsyn' hack' hgo
  have hAcc : isAcc = rxInWin c arv.segment := by
    obtain ⟨W', hW', hWv⟩ := TcpLayerArrive.receive_window_eq iR iM eR eM c
    rw [hW] at hW'
    obtain rfl := TcpLayerArrive.ok_inj hW'
    exact acceptable_eq c hseg env.next_lo hB2 env.wnd_le L W isAcc hL hWv hacc
  -- The ACK check keeps the timestamp fields.
  have hflight : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
    rw [UScalarTy.Usize_numBits_eq]
    have := env.flight_le
    rcases System.Platform.numBits_eq with hb | hb <;> rw [hb] <;> omega
  obtain ⟨ack, step', c2', hstep', -, hout, hin2⟩ :=
    TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_sync_total_spec iR iM eR eM lwB lwE
      c sg sack sack_len env.state env.cold env.send_buf env.flight.planning env.sacked env.iss_lo
      (by have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega)
      env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
      (by have := env.una_le_max; have := env.max_lim; omega) env.next_lim env.send_shift
      env.cong env.rtt_valid env.rtt_bounded hflight
  rw [hgo] at hstep'
  obtain ⟨hs1, hs2⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj hstep')
  subst hs1 hs2
  have hrangeInside : TcpEffect.AckInside c ack :=
    TcpEffect.AckInside.of_out hout (by intro h; cases h)
  have inRangeFacts := hin2 hrangeInside
  have h2recv := inRangeFacts.recv_kept
  have h2now := inRangeFacts.clock_kept
  have h2agr := inRangeFacts.agreed_kept
  have h2rec := inRangeFacts.ts_recent_kept
  have h2las := inRangeFacts.last_ack_sent_kept
  have h2rc := inRangeFacts.recv_cold_kept
  have h2tsat := inRangeFacts.ts_bytes_at_kept
  have h2tsb := inRangeFacts.ts_bytes_kept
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
    by_cases hce : isAcc = true ∧ ce = true ∧ c4.agreed.ecn = .On
    · obtain ⟨mask, hm5, -⟩ := TcpLayerTopTimersTickRow.refresh_cold_mask_spec iR iM eR eM
        { c4 with incarnation.ecn := { tailEcn c4 sg with ece_owed := true } }
      rw [hc5a hce.1 hce.2.1 hce.2.2] at hm5
      obtain rfl := TcpLayerArrive.ok_inj hm5
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · have hoff : isAcc = true → ce = true → c4.agreed.ecn = .Off := by
        intro hA hc
        cases he : c4.agreed.ecn
        · rfl
        · exact absurd ⟨hA, hc, he⟩ hce
      rw [hc5b hoff]
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  -- `note_timestamp` keeps the octets-sent fields, the clock, the receive side and the Agreed.
  have h43 : c4.send_cold = c3.send_cold ∧ c4.now = c3.now ∧ c4.recv = c3.recv ∧
      c4.agreed = c3.agreed ∧ c4.state = c3.state := by
    by_cases hA : isAcc = true
    swap
    · rw [hc4b (fun h => absurd h hA)]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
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
  obtain ⟨-, hst2, -⟩ := TcpLayerTopCloseArriveClosingGoTailAny.close_tail_any lwB lwE env hst
    hrfin hseg hrst hsyn hack hverd hgo hrun
  have h5st : c5.state = c2.state := by
    have e5 : c5.state = c4.state := by
      by_cases hce : isAcc = true ∧ ce = true ∧ c4.agreed.ecn = .On
      · obtain ⟨mask, hm5, -⟩ := TcpLayerTopTimersTickRow.refresh_cold_mask_spec iR iM eR eM
          { c4 with incarnation.ecn := { tailEcn c4 sg with ece_owed := true } }
        rw [hc5a hce.1 hce.2.1 hce.2.2] at hm5
        obtain rfl := TcpLayerArrive.ok_inj hm5
        rfl
      · have hoff : isAcc = true → ce = true → c4.agreed.ecn = .Off := by
          intro hA hc
          cases he : c4.agreed.ecn
          · rfl
          · exact absurd ⟨hA, hc, he⟩ hce
        rw [hc5b hoff]
    rw [e5, h43.2.2.2.2, hc3eq]
  have h5recv : c5.recv = c.recv := by rw [h54.2.2.2.2.2.1, h43.2.2.1, h3recv]
  -- The text stage takes no text (a FIN in TIME-WAIT re-enters it).
  obtain ⟨final, hrun6, h6⟩ := TcpLayerTopCloseArriveClosingGoTailAny.arrive_text_closing_any
    (iR := iR) (iM := iM) (eR := eR) (eM := eM) c5 sg bytes (by rw [h5st]; exact hst2)
    (by rw [h5recv]; exact hrfin) (by rw [h5recv]; exact env.next_lim)
  rw [hc6] at hrun6
  obtain rfl := TcpLayerArrive.ok_inj hrun6
  have h6 : c6.ts_recent = c5.ts_recent ∧ c6.last_ack_sent = c5.last_ack_sent ∧
      c6.recv_cold = c5.recv_cold ∧ c6.send_cold = c5.send_cold ∧ c6.now = c5.now ∧
      c6.recv = c5.recv ∧ c6.agreed = c5.agreed ∧ c6.state = c5.state := by
    rcases h6 with h | h | ⟨htw, tm, h, -⟩ <;> rw [h]
    · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, htw.symm⟩
  have hnc6 : c6.state ≠ .Closed := by
    rw [h6.2.2.2.2.2.2.2, h5st]; rcases hst2 with h | h | h | h <;> rw [h] <;> intro h' <;> cases h'
  obtain ⟨-, hc', -⟩ := htail hnc6
  -- The fields of `c'`, against `c` and `c4`.
  have e_rec : c'.ts_recent = c4.ts_recent := by rw [hc']; exact h6.1.trans h54.1
  have e_las : c'.last_ack_sent = c4.last_ack_sent := by
    rw [hc']; exact h6.2.1.trans h54.2.1
  have e_rc : c'.recv_cold.ts_recent_at = c4.recv_cold.ts_recent_at := by
    have kept := congrArg conn.RecvCold.ts_recent_at (h6.2.2.1.trans h54.2.2.1)
    rw [hc']
    exact kept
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
  have hft : HasFourTuple c.state := by rcases hst with h | h | h <;> rw [h] <;> trivial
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
  have hts4 : ∃ tc', tsState inc.agreed
        (inc.proto ++ [.received (openRx c c.now.val bts arv .process ceHon q samp)]) = some tc' ∧
      TsSync c4 tc' ∧ c4.last_ack_sent = c.last_ack_sent ∧ c4.now = c.now := by
    by_cases hA : isAcc = true
    · -- acceptable: `note_timestamp` records as the log does
      have hin : rxInWin c arv.segment = true := by rw [← hAcc]; exact hA
      exact TcpLayerTopDataGeneralGo.tsSync_snoc_open_take inc.agreed inc.proto env.peer_syn
        env.paws hon' (x := openRx c c.now.val bts arv .process ceHon q samp)
        (by rw [env.ts_now]; exact hon') htc hsync hseg hack hrst rfl rfl rfl rfl hin rfl
        env.next_lo env.next_lim env.wnd_le
        (by
          show arv.segment.segLen ≤ 65537
          have h1 := hseg.text
          have h2 := hseg.text_le
          cases hf : arv.segment.header.flags.fin <;>
            simp only [Segment.segLen, hsyn, hf, Bool.false_eq_true, ↓reduceIte] <;> omega)
        hle h7 h8 h3rec h3las h3at h3now h3nxt (hc4a hA h3on)
    · -- outside the window: nothing runs and nothing is recorded
      have hout : rxInWin c arv.segment = false := by rw [← hAcc]; simpa using hA
      have e4 : c4 = c3 := hc4b (fun h => absurd h hA)
      obtain ⟨tc', htc', hs'⟩ := TcpLayerTopDataGeneralGo.tsSync_snoc_open_untaken inc.agreed
        inc.proto env.peer_syn env.paws hon' (x := openRx c c.now.val bts arv .process ceHon q samp)
        (by rw [env.ts_now]; exact hon') htc hsync hrst rfl rfl hout rfl
        h3rec h3las h3at h3now
      rw [e4]
      exact ⟨tc', htc', hs', h3las, h3now⟩
  obtain ⟨tc', htc', hsync', h4las, h4now⟩ := hts4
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
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with iR iM eR eM c sg bytes sack sack_len ce =
      ok (reply, c'))
    (ceHon : Bool) (q : List UInt32) (samp : Option UInt32) (m : RecvMore)
    (hes : ∀ e ∈ es, ReactEntry e) :
    Fld.ts_sync.holds deviceMtu lwB lwE l' nm' c'
      (procInc inc (.received (openRx c c.now.val bts arv .process ceHon q samp) m :: es)) :=
  TcpLayerTopDataGeneralGoAdvRow.ts_sync_react (l := l') (nm := nm') hes
    (close_go_ts_rx lwB lwE (l := l) (l' := l') (nm := nm) (nm' := nm') (bts := bts) env hm hst
      hrfin hle hseg hrst hsyn hack hverd hgo hrun ceHon q samp m)

#print axioms close_go_ts_sync

end Ts
end TcpLayerTopCloseArriveClosingGoTiming
