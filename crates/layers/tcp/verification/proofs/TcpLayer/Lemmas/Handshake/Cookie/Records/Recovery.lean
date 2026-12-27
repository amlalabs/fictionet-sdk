import TcpLayer.Lemmas.Row.Recovery.Base.HoldAgreed
import TcpLayer.Lemmas.Handshake.Cookie.Records.Ctx
import TcpLayer.Lemmas.Handshake.Cookie.Records.RecoveryLog
import TcpLayer.Lemmas.Handshake.Cookie.Records.Karn
import TcpLayer.Lemmas.Handshake.Cookie.Seated.Reads.LogClauses
import TcpLayer.Lemmas.Handshake.Cookie.Seated.Match.Ctx
import TcpLayer.Lemmas.RowsInvPlus.Arrive.SynRecv.Go.Recovery
import TcpLayer.Lemmas.Handshake.SynRecv.Go.Cong.SynRecvGoCongNative
import TcpLayer.Lemmas.Handshake.SynRecv.Go.Match.SynRecvGoSentBefore
import TcpLayer.Lemmas.Handshake.SynRecv.Go.React
import TcpLayer.Lemmas.Data.General.Proc.Row
import TcpLayer.Lemmas.Row.Recovery.RtoSyncReceived
import TcpLayer.Lemmas.Row.Recovery.R1.Rx
import TcpLayer.Lemmas.Row.Iw.Count
import TcpLayer.Lemmas.Stream.CwndBnd.Row
import TcpLayer.Lemmas.Data.Proc.RetransObs.RetransObsSnocReceived
import TcpLayer.Lemmas.OpenGo.RowRecords.DeferredRtoOriginProbeTime
import TcpLayer.Lemmas.Close.Arrive.Open.FinRfc.StalledSinceSnocReceived
import TcpLayer.Lemmas.RowsInvPlus.TwRecords.SavedEstTwReopen

/-!
# The final row's loss-recovery record after a seated cookie confirmation

RFC 4987 section 3.6, RFC 9293 section 3.10.7.4: the seated row
`c = cookieSynAckSent seatedRow sent` (SYN-RECEIVED, SND.UNA = ISS,
SND.NXT = SND.MAX = ISS + 1, the cleared state `accept_syn` leaves) takes the
confirming <ACK> `y` on the SYN-RECEIVED go path to the final row `c'`, and
the record's last log becomes `openInc ..`: the listener's log, the rebuilt
<SYN> `r`, the rebuilt <SYN,ACK> `s`, `y` and its reaction entries `es`.

After the <ACK> SND.UNA = SND.MAX = ISS + 1, so `c'` meets `RowRecovery`
through `RowRecovery.of_idle`, as the SYN-RECEIVED producer
(`TcpLayerTopRowsInvPlusArriveSynRecvGoRecovery.goRowRecovery`) proves it for
an ordinary SYN-RECEIVED row. The seated row before the <ACK> holds no record
state worth keeping (fresh accept: no hand-off, no Limited Transmit credit,
no timer-resent end, `recover` at the ISS, no retransmission), so where the
producer reads the old row's record this proof reads the cleared fields and
the log:

* the native side is the go path's (`synRecv_go_recovery_native`,
  `synRecv_go_cong_native`, `SynRecvGoKeep`): the hand-off marker, the
  timer-resent end and `last_send` kept, the retransmission timer off without
  the ECN hold, Limited Transmit's credit 0 and its mask, the IW bit, the
  probe clock off on a zero window, `recover` kept at the ISS, no fast
  recovery;
* the log side: NewReno's end is ISS + 1 from the rebuilt <SYN,ACK> on
  (`newRenoRecoveryEnd_seated`, RFC 6582 section 3.2) and the <ACK> at
  SND.MAX keeps it; no timeout, so no RecoveryPoint (`rtoRecoveryPoint_none_of`)
  and no timer-resent position; no hand-off held below, so no deferred origin
  (`deferredRtoOrigin_none_of`); the <ACK> acknowledges new data, so Limited
  Transmit's and the duplicate count restart (RFC 5681 sections 2, 3.2); no
  text sent, so no last text send; the <SYN,ACK> was sent once (`synLost`).

Taken as named hypotheses, as the parts give them: the final row's
`ProcRowOk` (`hok`, part (e1) `seated_final_procRowOk`: its match against
`openInc ..`), the go step's named fields (`named`, the hypothesis of
`seated_final_procRowOk` of that name: its `rto_est`), and Karn's clause
(`karn`), which reads the record's pending RTT obligation
(`seated_final_karnUnsampled` gives it from `npo`).

Native check (`cookie_seat_fact.rs`, 210,698 seated
confirmations): on every final row no hand-off, no retransmission counted,
the timer-resent end 0, `recover` = ISS, no recovery, no duplicate ACK, Karn
off, no Limited Transmit credit or octets, the IW bit set, `last_send` 0, the
retransmission timer off (no ECN hold on any), the probe clock off on a zero
window (52,803), no RTT estimate.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge
open TcpLayerCookieSeatedPremises TcpLayerCookieShape
open TcpLayerTopRowRecovery
open TcpLayerTopDataGeneralGoAckObs (ReactEntry)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerCookieRecords

/-- Every entry of the opened log is a listener entry, one of the three, or
a reaction entry. -/
theorem openInc_mem {inc : Inc Msg} {p : Pair Address} {a : Agreed} {r : Rx} {rm : RecvMore}
    {s : Tx} {sm : SendMore} {y : Rx} {ym : RecvMore} {es : List (Entry Msg)} {e : Entry Msg}
    (he : e ∈ entries (openInc inc p a r rm s sm y ym es).log) :
    e ∈ entries inc.log ∨ e = .received r rm ∨ e = .sent s sm ∨ e = .received y ym ∨ e ∈ es := by
  rw [openInc_entries] at he
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with (h | h | h) | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr h)))

variable {M Bf Rn Rw Ow : Type}
variable {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem} {config : memory.Config}
  {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32} {s0 : Tcp M Bf Rn Rw Ow}
  {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
  {at_ : Usize} {row : conn.Conn Bf Rn} {eff : U64} {sg : arrive.Seg} {ends : conn.Ends}
  {peerMss : U16} {peerIsn : U32} {accepted : conn.Conn Bf Rn} {free : U64} {seatedRow c' : conn.Conn Bf Rn}
  {sent : U64} {nm : Nat} {inc : Inc Msg} {net : Network} {tag : Cookie.Tag} {localMss : Nat}
  {p : Pair Address} {a : Agreed} {r : Rx} {rm : RecvMore} {s : Tx} {sm : SendMore} {y : Rx}
  {bytes : Slice U8} {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sackLen : U8}
  {ce : Bool} {reply : arrive.Reply}

/-- **The final row's loss-recovery record** with Karn's clause given (see the
module comment). -/
theorem seated_final_rowRecovery_of_karn
    (run : Run mem laws config key cookieKey deviceMtu s0 cs l at_ row eff sg ends peerMss peerIsn accepted
      (TcpEffect.cookieAckOwed accepted free) seatedRow sent)
    (op : Opening deviceMtu laws config key l nm row inc eff sg ends peerMss peerIsn net tag localMss p a r rm s sm y)
    (bits : TcpEffect.confirmBits sg.flags = arrive.ACK)
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length)
    (hrun : arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst (TcpEffect.cookieSynAckSent seatedRow sent eff) sg
      bytes sack sackLen ce = ok (reply, c'))
    {ym : RecvMore} {es : List (Entry Msg)} (hes : ∀ e ∈ es, ReactEntry e)
    {s' : Tcp M Bf Rn Rw Ow} {l' : List (CallsEv Msg)} {at' : Usize}
    (hok : TcpLayerTopDataGeneralProcRow.ProcRowOk mem laws config key cookieKey deviceMtu s' l' at' c'
      (openInc inc p a r rm s sm y ym es))
    {l2 : List (CallsEv Msg)} {nm2 : Nat}
    (named : TcpLayerTopHandshakeSynRecvGoMatch.SynRecvGoOpenFields deviceMtu (bufLaw laws) (runsLaw laws)
      l2 nm2 c' (TcpLayerTopDataGeneralGoLog.procInc (seatInc inc p a r rm s sm)
        (.received y ym :: es)))
    (karn : KarnUnsampled c' (openInc inc p a r rm s sm y ym es)) :
    RowRecovery c' (openInc inc p a r rm s sm y ym es) := by
  obtain ⟨c2, g⟩ := seated_go run op bits hbytes hrun
  -- the seated row: the state `accept_syn` cleared
  obtain ⟨start, hstart, hsent, hc⟩ := run.closed
  have acc := run.acceptedFacts
  have cold : (TcpEffect.cookieSynAckSent seatedRow sent eff).send_cold = conn.SendCold.EMPTY := by rw [hc]; exact run.acceptedCold
  have none0 : (TcpEffect.cookieSynAckSent seatedRow sent eff).retrans.first_handoff = .None := by rw [hc]; exact acc.firstHandoff
  have sackOff : (TcpEffect.cookieSynAckSent seatedRow sent eff).agreed.sack = .Off := by rw [hc]; exact acc.sack
  have issStart : (TcpEffect.cookieSynAckSent seatedRow sent eff).send.iss.val = start.val := by rw [hc]; rfl
  set c := TcpEffect.cookieSynAckSent seatedRow sent eff with hcdef
  set inc' := openInc inc p a r rm s sm y ym es with hinc'
  have k := g.keep
  have f := g.facts
  obtain ⟨heqUM, hu1, hmax', hiss', hmx⟩ := g.una_max
  have hUMv : c'.send.una.val = c'.send.max.val := congrArg UScalar.val heqUM
  have hissv : c'.send.iss.val = c.send.iss.val := congrArg UScalar.val hiss'
  have hmaxv : c'.send.max.val = c.send.max.val := congrArg UScalar.val hmax'
  have clean := op.listenClean
  have sh := op.shape
  set tr0 := entries inc.log with htr0
  have hft : HasFourTuple c.state := by rw [show c.state = .SynReceived from g.state]; trivial
  have four' : HasFourTuple c'.state := by
    rcases k.live_state with e | e | e | e | e <;> rw [e] <;> trivial
  have notFast : c.congestion.recovery ≠ .Fast := by rw [f.recovery]; intro h; cases h
  have cg := TcpLayerTopHandshakeSynRecvGoCong.synRecv_go_cong_native g.state g.wf g.recv.hlo
    g.recv.hwnd g.recv.hruns g.recv.hroom g.recv.hnot op.ackSeg g.rst (TcpLayerOldSyn.past_of_no_syn g.syn) g.ack g.goVerdict
    g.recv.hrfin g.recv.hnoKept hbytes g.go hrun notFast f.prevLoss f.una (Nat.le_of_eq f.max)
  have oldL : TcpLayerTopAckStageGate.LimitedMask c := fun credit => by
    rw [cold] at credit
    simp [conn.SendCold.EMPTY_eq] at credit
  obtain ⟨handoffN, resentN, -, farN, limN, creditZero, firstBit, zeroN, heldN⟩ :=
    TcpLayerTopRowsInvPlusArriveSynRecvGoRecovery.synRecv_go_recovery_native g.state g.wf
      g.recv.hlo g.recv.hwnd g.recv.hruns g.recv.hroom g.recv.hnot op.ackSeg g.rst (TcpLayerOldSyn.past_of_no_syn g.syn) g.ack
      (fun _ => g.recv.hfin0) g.goVerdict g.recv.hrfin g.recv.hnoKept hbytes g.go hrun f.una
      (Nat.le_of_eq f.max) (fun ne => absurd g.next ne) oldL notFast cg.not_fast k.max
  have hnone' : c'.retrans.first_handoff = .None := handoffN.trans none0
  have idle : c'.send.max.val ≤ c'.send.una.val := Nat.le_of_eq (congrArg UScalar.val heqUM).symm
  -- the record's log
  have react : ∀ e ∈ es, Reaction e := fun e he => reaction_of_react (hes e he)
  have hagr : inc'.agreed = a := rfl
  have hlog : entries inc'.log = entries (seatInc inc p a r rm s sm).log ++ .received y ym :: es :=
    TcpLayerTopDataGeneralGoLog.procInc_entries (seatInc inc p a r rm s sm) (.received y ym :: es)
  have trB : entries (seatInc inc p a r rm s sm).log = tr0 ++ [.received r rm, .sent s sm] :=
    seatInc_entries inc p a r rm s sm
  have hlog' : entries inc'.log = ((tr0 ++ [.received r rm, .sent s sm]) ++ [.received y ym]) ++ es := by
    rw [hlog, trB]; simp
  have projB : proj (tr0 ++ [Entry.received r rm, .sent s sm]) = [.received r, .sent s] := by
    rw [TcpLayerCookieTrace.proj_listen_append clean]; rfl
  have projBY : proj ((tr0 ++ [Entry.received r rm, .sent s sm]) ++ [.received y ym]) =
      [.received r, .sent s, .received y] := by
    rw [TcpLayerTopCloseArriveOpenFinRfc.proj_snoc_received, projB]; rfl
  -- the send state before and after the <ACK>
  set q := s.seg.header.seq with hq
  have hissq : UInt32.ofNat c.send.iss.val = q := by
    rw [issStart, hq, sh.s_seq, hstart, op.ackSeg.ack]
    exact u32_lift _ sg.ack.hBounds _ rfl
  have hmaxq : UInt32.ofNat c.send.max.val = q + 1 := by
    rw [hmx, issStart, hq, sh.s_seq, hstart, op.ackSeg.ack, u32_lift_succ _ sg.ack.hBounds _ rfl]
    simp
  obtain ⟨hissRS, hunaRS, hnxtRS, -⟩ := TcpLayerCookieTrace.sndState_rs a sh
  have hunaRSY := sndState_rsy_una a sh op.ackTaken
  have hlt : lt32 q (q + 1) = true := by
    have h := TcpLayerCookieTrace.lt32_pred (q + 1)
    rwa [show q + 1 - 1 = q by simp] at h
  have hackE : acksNew a (proj (tr0 ++ [Entry.received r rm, .sent s sm])) y = true := by
    unfold acksNew
    rw [projB, show [Event.received r, .sent s] ++ [.received y] =
      [.received r, .sent s, .received y] from rfl, hunaRS, hunaRSY]
    exact hlt
  have hm' := ((hok.slot_wf.connected four').matched).1
  have hissMax' : c'.send.iss.val < c'.send.max.val := by
    rw [hiss', hmax']; omega
  obtain ⟨-, huN, hnxtN, -⟩ := hm'.snd_sync four' hissMax'
  have hsndNew : sndState inc'.agreed inc'.proto =
      sndState a [.received r, .sent s, .received y] := by
    show sndState a (proj (entries inc'.log)) = _
    rw [hlog', TcpLayerTopOpenGoRowRecords.sndState_append_reaction _ _ _ react, projBY]
  have hnxtY : (sndState a [.received r, .sent s, .received y]).nxt = q + 1 := by
    rw [← hsndNew, hnxtN, hmax', hmaxq]
  -- no timeout and no hand-off held below in the log
  have noTimer : ∀ e ∈ entries inc'.log, ∀ t, e ≠ .timerExpired t := by
    intro e he t heq
    subst heq
    rcases openInc_mem he with h | h | h | h | h
    · have hl := clean _ h
      simp [TcpLayerCookieTrace.ListenEntry] at hl
    · cases h
    · cases h
    · cases h
    · rcases hes _ h with ⟨_, _, h'⟩ | ⟨_, _, h'⟩ | ⟨_, _, h'⟩ | ⟨_, h'⟩ | ⟨_, _, h'⟩ <;> cases h'
  have noLow : ∀ e ∈ entries inc'.log, ∀ t q b, e ≠ .lowerDeferred t q b := by
    intro e he t q b heq
    subst heq
    rcases openInc_mem he with h | h | h | h | h
    · have hl := clean _ h
      simp [TcpLayerCookieTrace.ListenEntry] at hl
    · cases h
    · cases h
    · cases h
    · rcases hes _ h with ⟨_, _, h'⟩ | ⟨_, _, h'⟩ | ⟨_, _, h'⟩ | ⟨_, h'⟩ | ⟨_, _, h'⟩ <;> cases h'
  have originNone : deferredRtoOrigin inc'.agreed (entries inc'.log) = none :=
    deferredRtoOrigin_none_of _ _ noLow
  have flightNew : earliestOutstanding inc'.agreed (proj (entries inc'.log)) = none := by
    apply TcpLayerTopRowsInvPlusClose.earliestOutstanding_none_of_idle
    show (sndState inc'.agreed inc'.proto).una = (sndState inc'.agreed inc'.proto).nxt
    rw [huN, hnxtN, heqUM]
  -- `recover` is the ISS
  have hrec : c'.congestion.recover.val = c.send.iss.val := by
    rw [cg.recover]; exact congrArg UScalar.val f.recover
  have hrecq : UInt32.ofNat (c'.congestion.recover.val + 1) = q + 1 := by
    rw [hrec, ← hmx, hmaxq]
  -- NewReno's end: ISS + 1
  have hN1 : newRenoRecoveryEnd a ((tr0 ++ [Entry.received r rm, .sent s sm]) ++ [.received y ym]) =
      some (q + 1) := by
    rw [newRenoRecoveryEnd_snoc_received, newRenoRecoveryEnd_seated a clean sh rm sm]
    have hackE' : acksNew a [Event.received r, .sent s] y = true := by rw [← projB]; exact hackE
    simp only [projB, hackE', ↓reduceIte]
    rw [show [Event.received r, .sent s] ++ [.received y] =
      [.received r, .sent s, .received y] from rfl, hunaRSY,
      TcpLayerTopHandshakePreEstRxTrace.lt32_self_false]
    rfl
  have hN : newRenoRecoveryEnd inc'.agreed (entries inc'.log) = some (q + 1) := by
    show newRenoRecoveryEnd a (entries inc'.log) = _
    rw [hlog']
    rcases newRenoRecoveryEnd_append_reaction a _ es react with h | ⟨-, h⟩
    · rw [h, hN1]
    · rw [h, projBY, hnxtY]
  -- the duplicate count and the timer-resent bit restart at the ACK of new data
  have lostBefore : synLost inc'.proto = false := by
    change synLost (proj (entries inc'.log)) = false
    rw [hlog', append_of_snoc Silent (fun tr => synLost (proj tr)) synLost_snoc_silent _ es
      (fun e he => by
        rcases react e he with silent | ⟨_, _, rfl⟩
        · exact silent.silent
        · exact Or.inl rfl), projBY,
      show [Event.received r, .sent s, .received y] = [.received r, .sent s] ++ [.received y] from rfl,
      TcpLayerTopHandshakeSynRecvGoReact.synLost_snoc_nonsyn _ _ sh.y_syn]
    exact SeatedFacts.synLost_rs sh
  refine RowRecovery.of_idle idle
    { newreno_sync := fun _ _ => ⟨fun e he => ?_, fun he => ?_⟩
      limited_sync := fun _ _ _ _ => ?_
      rto_sync := fun _ _ rp hrp => ?_
      handoff_sync := fun _ _ =>
        ⟨fun hd => (by rw [hnone'] at hd; cases hd), fun _ => originNone⟩
      syn_resent_timeout := fun st => ?_
      karn_unsampled := karn
      rto_est_sync := named.rto_est
      last_send_sync := ?_
      deferred_origin := fun _ =>
        { unheld_deferred := fun _ _ _ _ armed free => absurd (farN free) armed
          flight_no_handoff := fun h => absurd h (by omega)
          non_live_no_handoff := fun _ => hnone'
          fin_acked_no_handoff := fun _ => hnone'
          syn_prefix_sync := fun pre hpre o ho => by
            rw [deferredRtoOrigin_none_of _ pre
              (fun e he => noLow e (hpre.sublist.subset he))] at ho
            cases ho
          idle_probe_sync := fun _ _ hd => by rw [hnone'] at hd; cases hd
          idle_probe_far := fun _ _ hcase => by
            rcases hcase with ⟨w0, -⟩ | atIss
            · exact zeroN w0
            · have := congrArg UScalar.val atIss
              omega }
      timer_start := .of_idle idle hnone'
      hold_start := .of_free (fun _ => by
          rw [hlog, trB]
          refine (TcpLayerEcnEcho.EchoesCounted.first_processed (by rw [TcpLayerCookieTrace.proj_listen clean]; exact fun _ member => nomatch member) (by simp)).arrival
            (fun _ _ member => (react _ member).not_received _ _ rfl) fun echo =>
              absurd echo (TcpLayerEcnEcho.not_echo_of_no_window (TcpLayerCookieTrace.congestionNow_none _ ?_ ?_))
          all_goals
            intro _ _ member
            rcases List.mem_append.mp member with h | h
            · exact absurd (clean _ h) (by simp [TcpLayerCookieTrace.ListenEntry])
            · simp at h) (heldN f.timerHold) fun put => nomatch hnone'.symm.trans put
      una_since_far := fun _ hc _ => ?_
      resent_sync := ?_
      dup_idle := ?_
      fast_gate := ?_
      spec_round := fun _ _ _ fast => (cg.not_fast fast).elim
      r1 := fun _ => TcpLayerTopRowRecovery.R1Row.of_idle idle hnone' flightNew originNone
      iw_count := ?_
      lt_credit := TcpLayerTopRowIwCount.LtCredit.of_zero creditZero }
  · -- NewReno: the end is ISS + 1 = `recover` + 1 = SND.MAX
    rw [hN] at he
    cases he
    refine ⟨hrecq.symm, by omega, Or.inl (by omega)⟩
  · rw [hN] at he; cases he
  · -- Limited Transmit: the ACK of new data restarts the count
    have hls : limitedSent a (entries inc'.log) =
        limitedSent a ((tr0 ++ [Entry.received r rm, .sent s sm]) ++ [.received y ym]) := by
      rw [hlog', append_reaction_of_snoc _ (limitedSent_snoc_reaction a) _ _ react]
    show limitedSent a (entries inc'.log) ≤ _
    rw [hls]
    unfold limitedSent
    rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
    simp [hackE]
  · rw [rtoRecoveryPoint_none_of _ _ noTimer] at hrp
    cases hrp
  · rcases k.live_state with e | e | e | e | e <;> rw [e] at st <;> cases st
  · -- no text sent
    refine lastSendLe_of_none ?_
    rw [hlog', lastTextSendAt_append_reaction _ _ react]
    unfold lastTextSendAt
    rw [projBY]
    simp [txs, Event.tx?, sh.s_data]
  · rcases hc with h | h
    · exact absurd h (by omega)
    · rw [hnone'] at h; cases h
  · refine ResentSync.of_idle idle ?_ (fun hm0 => absurd (congrArg UScalar.val hm0) (by omega)) ?_
      (by rw [cg.recovery_none]; intro h; cases h)
    · rw [resentN, cold]
      simp [conn.SendCold.EMPTY_eq, assemble.Run.EMPTY]
    · rw [hlog']
      refine timerResentPosition_bit_append_reaction a 0 _ es react ?_
      rw [TcpLayerTopDataProcRetransObs.timerResentPosition_snoc_received]
      simp [hackE]
  · -- no duplicate ACK counted: the ACK of new data restarts the count
    have hfl : c.send.una ≠ c.send.max := by
      intro h
      have := congrArg UScalar.val h
      have := congrArg UScalar.val f.una
      omega
    refine DupIdle.received (row := c) (inc := seatInc inc p a r rm s sm) (dupIdle_of_flight hfl)
      (fun _ => hft) ?_ ?_ ?_ hmax' (fun hno => ?_) rfl hlog react
    · show (sndState a (proj (entries (seatInc inc p a r rm s sm).log))).una = _
      rw [trB, projB, hunaRS, f.una, hissq]
    · show (sndState a (proj (entries (seatInc inc p a r rm s sm).log))).nxt = _
      rw [trB, projB, hnxtRS, hmaxq]
    · show (sndState a (proj (entries (seatInc inc p a r rm s sm).log) ++ [.received y])).una = _
      rw [trB, projB, ← huN, hsndNew]; rfl
    · have h' : acksNew a (proj (entries (seatInc inc p a r rm s sm).log)) y = true := by
        rw [trB]; exact hackE
      exact absurd (h'.symm.trans hno) (by decide)
  · intro _
    have unaNxt' := (hok.slot_wf.connected four').una_le_next
    have nxtMax' := (hok.slot_wf.connected four').next_le_max
    have hmv := congrArg UScalar.val heqUM
    refine ⟨fun ne => absurd (UScalar.eq_of_val_eq (by omega) : c'.send.next = c'.send.max) ne,
      fun _ on => ?_, limN, fun fa => absurd fa cg.not_fast⟩
    have off := on.symm.trans ((congrArg conn.Agreed.sack k.agreed).trans sackOff)
    cases off
  · intro live _ _ _ _ _
    refine ⟨?_, by omega, ?_, fun lost => ?_⟩
    · change TcpLayerTopAckStageGate.iwBit c' ≠ 0
      rw [firstBit live]
      rewrite [conn.COLD_IW_eq]
      decide
    · rw [TcpLayerTopStreamCwndBndRow.iwSends_eq_zero_of_idle hm' live heqUM.symm (by omega)]
      exact Nat.zero_le _
    · rw [lostBefore] at lost
      cases lost

#print axioms openInc_mem
#print axioms seated_final_rowRecovery_of_karn

end TcpLayerCookieRecords
