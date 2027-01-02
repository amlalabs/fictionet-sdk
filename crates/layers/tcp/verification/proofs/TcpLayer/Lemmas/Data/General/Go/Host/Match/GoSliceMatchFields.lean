import TcpLayer.Lemmas.Data.General.Go.WindowOffered
import TcpLayer.Lemmas.OurSynsWs
import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.SendStream
import TcpProtoSpec.Cubic
import AddressOctets
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.DeferredRtoOriginSnocReceivedNp
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Arrive.ArriveAckWithGoSenderKept
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Calls.MatchesRowOk
import TcpLayer.Lemmas.Calls.TakeSegSpec
import TcpLayer.Lemmas.Data.Arrive.RfcCore.NonProcess
import TcpLayer.Lemmas.Data.General.Classify
import TcpLayer.Lemmas.Data.General.Go.Ack.Obs
import TcpLayer.Lemmas.Data.General.Go.Ack.Snd.TakeWindowGoFacts
import TcpLayer.Lemmas.Data.General.Go.Adv.Tail
import TcpLayer.Lemmas.Data.General.Go.Duplicate
import TcpLayer.Lemmas.Data.General.Go.EarlyLast
import TcpLayer.Lemmas.Data.General.Go.Host.Ack.View
import TcpLayer.Lemmas.Data.General.Go.Host.Match.HoldsOfUntouched
import TcpLayer.Lemmas.Data.General.Go.Host.SameAckFields
import TcpLayer.Lemmas.Data.General.Go.Host.Slot.GoSliceSlotWf
import TcpLayer.Lemmas.Data.General.Go.Host.Slot.GoSliceTailOwes
import TcpLayer.Lemmas.Data.General.Go.Idle
import TcpLayer.Lemmas.Data.General.Go.Log
import TcpLayer.Lemmas.Data.General.Go.Out
import TcpLayer.Lemmas.Data.General.Go.Recv.GoSliceKeepsNoFin
import TcpLayer.Lemmas.Data.General.Go.Recv.Host
import TcpLayer.Lemmas.Data.General.Go.SameAck.Fields.Tail
import TcpLayer.Lemmas.Data.General.Go.Stage
import TcpLayer.Lemmas.Data.General.Go.TakesText.FinWait2UnaEqMax
import TcpLayer.Lemmas.Data.General.Go.Text.GoTextStageFinUntaken
import TcpLayer.Lemmas.Data.General.Go.Text.Open.ReceiveFromPendingFinPrefix
import TcpLayer.Lemmas.Data.General.Go.Text.Recv.RxPayloadProcInc
import TcpLayer.Lemmas.Data.General.Go.Text.Spec.NeZeroOfFlag
import TcpLayer.Lemmas.Data.General.Go.Text.Urg
import TcpLayer.Lemmas.Data.General.Go.Urgent
import TcpLayer.Lemmas.Data.General.OpenBranch.AogwGoTailShapeFull
import TcpLayer.Lemmas.Data.General.Proc.Evs
import TcpLayer.Lemmas.Data.Arrive.RfcCore.Endpoint
import TcpLayer.Lemmas.Handshake.Host.Log.WireCloseOrigin
import TcpLayer.Lemmas.Data.General.Rx
import TcpLayer.Lemmas.Data.Proc.RetransObs.RetransObsSnocReceived
import TcpLayer.Lemmas.Data.Proc.Snd.ConnectionLiveSnocProcessOpen
import TcpLayer.Lemmas.Data.Proc.Text.TakeTextNofinEarlyNonemptySpec
import TcpLayer.Lemmas.Data.Rfc.Rx.ValidTraceUntimedSnocReceived
import TcpLayer.Lemmas.Data.Runs.Mem.AssembleRunsReachesStoredFin
import TcpLayer.Lemmas.Data.User.Helpers.RetransRtoSnocDataUser
import TcpLayer.Lemmas.Frame.Fields
import TcpLayer.Lemmas.Frame.Outer.OpenGeneralKeepsBinding
import TcpLayer.Lemmas.Frame.Reads.KeptTo
import TcpLayer.Lemmas.Frame.RowBoundsOfRowsInv
import TcpLayer.Lemmas.Frame.Trans
import TcpLayer.Lemmas.Recoverable.Host.Lists
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.User.SetTimestampsPreservesUnsettledSynOffer
import TcpLayer.Lemmas.Log.ReleasedIn
import TcpLayer.Lemmas.Cookie.Tag
import TcpLayer.Lemmas.Frame.SmssLeSendMss
import TcpLayer.Lemmas.Data.General.Go.Paced

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopDataHostBurst
open TcpLayerTopDataGeneralProcEvs TcpLayerTopDataGeneralProcRow
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge TcpLayerTopDataGeneralClassify
open TcpLayerTopDataGeneralGoTextRecv (ecnOn)
set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataGeneralGoHost

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}
open TcpLayerArrive (ok_inj)

variable {M Bf Rn Rw Ow : Type}

open TcpLayerTopDataGeneralGo in
open TcpLayerTopDataGeneralGoLog (procInc) in
open TcpLayerTopDataGeneralGoTextSpec (RcvSyncAt RecvBufAt RecvEarlyAt) in
open TcpLayerSackInv (boardOf) in
open TcpLayerTopDataRunsMem (boardSeqs) in
open TcpLayerTopFrame (Fld) in
/-- The fields of `RowMatchesInc` that follow from the run and the old row for
the processed row of the same-ACK slice, against the record's log with the
arrival appended: every field except `ts_sync`, `ack_timer_unacked` and
`snd_sync` (the processed row's `ProcRowOk` proves them), `no_pending_obl`
(the step's endpoint rules give it) and the eight proved field by field
(`cong_sync`, `ecn_sync`, `owed_sync`, `alive_sync`, `ack_allowance_sync`,
`retrans_sync`, `karn_sync`, `retrans_timer_ge_lastSend`) and `cubic_sync`, which
reads the reaction log. The premises are
the same-ACK take path's. -/
theorem go_slice_match_fields
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : TcpHostConfig} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {netR : fictionet_proto_tcp.segment.Network} {bytes : Slice U8}
    {decoded : fictionet_proto_tcp.segment.Decoded} {sg : arrive.Seg}
    {at_ : Usize} {c c2 c' : conn.Conn Bf Rn}
    {inc : Inc Msg} {rs : ReceiveState} {arv : Arrival}
    {x : Rx} {inc' : Inc Msg} {l' : List (CallsEv Msg)}
    {Secret : Type} {cfgOf : Secret → LocalConfig} {secret : Secret} {traceNet : Network}
    {tolPpm : Nat}
    (hRows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (hdec : fictionet_proto_tcp.segment.decode_received netR bytes = ok (.Ok decoded))
    (hsg : arrive.seg_of decoded (Slice.len bytes) = ok sg)
    (hslot : SlotSome mem s at_ c)
    (hest : TcpLayerTopDataGeneralGoTakesText.TakesText c.state) (hkf1 : TcpLayerTopDataGeneralGoTakesText.TextAckKept c sg)
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce' : Bool}
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes sack sack_len ce' =
        ok (arrive.Reply.None, c'))
    (hmatch0 : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (env : OpenEnv deviceMtu (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs)
    (harv : arv.segment = takeSeg hdec)
    (hdisc : (discardsSyn arv ||
      (arv.segment.header.flags.syn && (TcpSegmentRfc.netOf netR).localGroup)) = false)
    (hce : ce' = true → arv.ce = true)
    (hrst : arv.segment.header.flags.rst = false) (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true)
    (hrfin : c.recv.fin = false)
    (hgeometry : TailGeometry (runsLaw laws) c sg)
    (history : TcpLayerArrive.KeptFin c →
      ValidTraceUntimed cfgOf secret traceNet tolPpm inc.agreed inc.proto)
    (hfin : TcpLayerTopDataGeneralGoTakesText.FinUntaken c c' arv.segment) (hverd : TcpLayerTopDataGeneralRx.AcceptOrZeroWindow c arv.segment ce')
    (hnoadv : lt32 (UInt32.ofNat c.send.una.val) arv.segment.header.ack = false)
    (hce_back : arv.ce = true → rxVerd c arv.segment = .accept → c.agreed.ecn = .On → ce' = true)
    (m : RecvMore)
    (samp : Option UInt32)
    (hsamp : ∀ q sample, samp = some sample →
      tsOkNow inc.agreed inc.proto = true ∧
      acksNew inc.agreed inc.proto
        (openRx c c.now.val (tcpOcts bytes.val) arv .process (ce' && ecnOn c) q samp) = true ∧
      ∃ v ∈ arv.segment.tsValues, rxTsVal c arv.segment = some v.1 ∧
        sample = (tcpLocalConfigOf (config.receive_bytes (slotRecordId at_ c')) deviceMtu key).tsValue (TcpSegmentRfc.netOf netR)
          arv.segment.header.dstPort arv.segment.header.srcPort c.now.val - v.2)
    (hx : x = openRx c c.now.val (tcpOcts bytes.val) arv .process (ce' && ecnOn c)
        (boardSeqs (boardOf ((runsLaw laws).view c'.early.rows) c'.early.len) ++
          (keptPeerFin c').toList) samp)
    (hinc' : inc' = procInc inc [Entry.received x m])
    (hl' : l' = l ++ [procEv (slotRecordId at_ c) inc.pair x m])
    -- our SYN is acknowledged outside ESTABLISHED, or SND.UNA = ISS (the FIN-WAIT-1 row a CLOSE in
    -- SYN-RECEIVED left) with the processed row's probe unanswered (`syn_probe_unanswered`)
    (hkiss : TcpLayerTopDataGeneralGoTakesText.TextIss c ∨ (c.send.una = c.send.iss ∧
      c.send.iss.val < c.send.max.val ∧ (HasFourTuple c'.state → c'.send.una = c'.send.iss → c'.probe_answered = conn.Answered.No))) :
    ∀ f : Fld, f ≠ .ts_sync → f ≠ .ack_timer_unacked → f ≠ .snd_sync → f ≠ .edge_sync →
      f ≠ .no_pending_obl → f ≠ .cong_sync → f ≠ .ecn_sync → f ≠ .owed_sync →
      f ≠ .alive_sync → f ≠ .ack_allowance_sync → f ≠ .retrans_sync → f ≠ .karn_sync →
      f ≠ .retrans_timer_ge_lastSend → f ≠ .cubic_sync → f ≠ .stream_closed → f ≠ .ka_owed_rxs_due →
      f ≠ .window_probe_sync →
      f.holds deviceMtu (bufLaw laws) (runsLaw laws) l' (slotRecordId at_ c') c' inc' := by
  obtain ⟨hrecv0, hrep0⟩ := takeSeg_spec hdec
  rw [← harv] at hrecv0 hrep0
  obtain ⟨hseg, hbytes, hdata, hurgp⟩ := segRel_of_take hdec hsg hrecv0 hrep0
  have hbytes0 := hbytes
  obtain ⟨-, t_st, t_agr, -, -, -, -, t_ends, -, t_gen, -,
    -, -, t_un, t_nm, t_now, t_fin_eq, t_has, t_window, t_iss, t_una, t_max, t_send_buf,
    t_rtt, t_settings, t_urg, t_rcv, t_buf, t_early, t_est'⟩ :=
    go_slice_tail_owes (config := config) (key := key)
    hRows hslot hmatch0 env hrecv0 hseg hdisc hce hrst hsyn hack hgo hrun hest hkf1 hrfin hgeometry history hfin hverd hnoadv
    hce_back hbytes hdata samp hsamp
  have hproto : inc'.proto = inc.proto ++ [.received x] := by
    rw [hinc', TcpLayerTopDataGeneralGoAckObs.proto_procInc]; simp [proj]
  have hentries : entries inc'.log = entries inc.log ++ [Entry.received x m] := by
    rw [hinc', TcpLayerTopDataGeneralGoLog.procInc_entries]
  have hagreed : inc'.agreed = inc.agreed := by rw [hinc']; rfl
  have hdelivered : receivedStream (entries inc'.log) = receivedStream (entries inc.log) := by
    rw [hentries]
    exact TcpLayerTopDataGeneralGoTextRecv.receivedStream_burst (entries inc.log) [] x m
      (fun _ h => by cases h)
  have hphase : phase inc.agreed inc.proto = .synchronized := by
    rw [hmatch0.phase_eq]; unfold rowPhase; rcases hest with e | e | e <;> rw [e]
  have hact : x.d.action = .process := by rw [hx]; rfl
  have hno_syn : x.seg.header.flags.syn = false := by rw [hx]; exact hsyn
  have hsame_una := sndState_una_snoc_rx_at_una inc.agreed inc.proto x
    (by rw [hx, env.snd_una]; exact hnoadv)
  obtain ⟨hpeer1, hpeer_syns, hcrossing, hours, hfin_seq, -⟩ :=
    TcpLayerTopDataProcSnd.nonSyn_observers_snoc_rx inc.agreed inc.proto x hno_syn
  obtain ⟨-, -, -, -, -, -, -, -, -, hlistening, hclose_call, habort_call⟩ :=
    TcpLayerTopDataProcSnd.settings_observers_snoc_process_open inc.agreed tcpEndpointConfig
      (entries inc.log) x m hact hno_syn hmatch0.not_ended
  -- the arrival owes no <RST>: accepted, the owed replies are kept; outside the window, an ACK
  -- is owed (`ended_and_owed_snoc_process_outside`)
  obtain ⟨hended, hawaiting, habort, howed⟩ : ended (inc.proto ++ [.received x]) = false ∧
      awaitingRstClose (inc.proto ++ [.received x]) = false ∧
      pendingAbort inc.agreed (inc.proto ++ [.received x]) = false ∧
      ∀ o, TcpProtoSpec.Reply.rst o ∉ TcpProtoSpec.owedReplies inc.agreed (inc.proto ++ [.received x]) := by
    rcases hverd with hacc | ⟨hout, -⟩
    · obtain ⟨a1, a2, a3, a4⟩ := TcpLayerTopDataProcSnd.ended_and_owed_snoc_process_open
        inc.agreed inc.proto x hact (by rw [hx]; exact hacc) hphase hmatch0.not_ended
      exact ⟨a1, a2, a3, by rw [a4]; exact hmatch0.no_owed_rst⟩
    · obtain ⟨a1, a2, a3, a4⟩ := TcpLayerTopDataProcSnd.ended_and_owed_snoc_process_outside
        inc.agreed inc.proto x hact (by rw [hx]; exact hout) hphase hmatch0.not_ended
      refine ⟨a1, a2, a3, fun o ho => ?_⟩
      rw [a4, List.mem_append] at ho
      rcases ho with ho | ho
      · exact hmatch0.no_owed_rst o ho
      · simp at ho
  have hft : HasFourTuple c.state := TcpLayerTopDataGeneralGoTakesText.TakesText.hasFourTuple hest
  have hnoadvP : lt32 (sndState inc.agreed inc.proto).una x.seg.header.ack = false := by
    rw [hx, env.snd_una]; exact hnoadv
  -- Our SYN acknowledged (both logs established), or SND.UNA = ISS (neither is).
  have hiss_or : (c'.send.una ≠ c'.send.iss ∧ c'.send.max.val ≠ c'.send.iss.val ∧
        established inc.agreed inc.proto = true ∧
        established inc.agreed (inc.proto ++ [.received x]) = true) ∨
      (c'.send.una = c'.send.iss ∧
        (HasFourTuple c'.state → c'.send.una = c'.send.iss → c'.probe_answered = conn.Answered.No) ∧
        established inc.agreed inc.proto = false ∧
        established inc.agreed (inc.proto ++ [.received x]) = false) := by
    rcases hkiss with k | ⟨hui, -, hpa⟩
    · refine Or.inl ?_
      have hsyn_acked : c'.send.una ≠ c'.send.iss := by
        intro he
        rw [t_una, t_iss] at he
        by_cases hE : c.state = .Established
        · rcases (hRows.syn_una_iss_sync at_ c hslot hft).2 he with hs | hs | hs | hs <;>
            rw [hE] at hs <;> cases hs
        · have hlt := k hE
          rw [he] at hlt
          exact Nat.lt_irrefl _ hlt
      have hmax_ne_iss : c'.send.max.val ≠ c'.send.iss.val := by
        have hle : c'.send.iss.val ≤ c'.send.una.val := by rw [t_iss, t_una]; exact env.iss_le_una
        intro h
        exact hsyn_acked (UScalar.eq_of_val_eq (by omega))
      have hest_old : established inc.agreed inc.proto = true := by
        have hne : c.send.iss.val ≠ c.send.una.val := by
          intro h
          apply hsyn_acked
          rw [t_una, t_iss]
          exact UScalar.eq_of_val_eq h.symm
        have hlt := Nat.lt_of_le_of_ne env.iss_le_una hne
        have hs := (hmatch0.snd_sync hft (Nat.lt_of_lt_of_le hlt env.una_le_max)).2.2.2.1
        unfold established
        rw [env.peer_syn, hs, decide_eq_true hlt]
        rfl
      exact ⟨hsyn_acked, hmax_ne_iss, hest_old, by rw [hx]; exact t_est' k⟩
    · have hold : established inc.agreed inc.proto = false := una_iss_not_established hmatch0 env hft hui
      refine Or.inr ⟨by rw [t_una, t_iss]; exact hui, hpa, hold, ?_⟩
      rw [TcpLayerTopDataProcRetransObs.established_snoc_rx_noadv inc.agreed inc.proto x hno_syn
        hnoadvP]
      exact hold
  have hphase_after : phase inc.agreed (inc.proto ++ [.received x]) = .synchronized :=
    TcpLayerTopDataGeneralGoTextOpen.phase_after_of_takesText hmatch0 hest env.peer_syn x
  have hnss : c.state ≠ .SynSent := by rcases hest with e | e | e <;> rw [e] <;> intro impossible <;> cases impossible
  -- the receive run (`goStep_slice_recv_tail`): its text stage, the urgent part and the frame
  obtain ⟨c5, text, htext, stage, _, textFacts, tailIn, tailOut⟩ :=
    goStep_slice_recv_tail hRows hslot hmatch0 env hrecv0 hseg hdisc hce hrst hsyn hack hgo hrun
      hest hkf1 hrfin hgeometry history hfin hverd hce_back hbytes hdata samp hsamp
  obtain ⟨_, _, _, _, _, _, urgentPost, frame⟩ := textFacts
  obtain ⟨shape, _, _, backed, mark6⟩ := frame
  have stateText : TcpLayerTopDataGeneralGoTakesText.AckMove c.state text.state := by
    rw [shape]
    exact stage.2.2.2.1
  have rowEq := tail_any_frame tailIn tailOut
  have finalSettings : c'.settings = c.settings := by
    rw [rowEq]
    change text.settings = c.settings
    rw [shape]
    exact stage.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have finalRepair : c'.congestion.repair = c.congestion.repair := by
    rw [rowEq]
    change text.congestion.repair = c.congestion.repair
    rw [shape]
    exact stage.repair
  -- RCV.UP and the urgent signal of the processed row against the log after the arrival
  -- (`go_slice_text_urgent`, with or without URG)
  have hwf := hRows.slot_wf at_ c hslot
  have hle := (hwf.connected hft).next_le_edge
  have hedge := (hwf.connected hft).edge_lt_limit
  have hroom := (hwf.connected hft).window_storage
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, ackTail, _, _, storageFrame, _⟩ :=
    TcpLayerTopDataGeneralGoAdvTail.go_tail_keep (bufLaw laws) (runsLaw laws) env hmatch0 hwf.recv_wf
      hwf.early_runs hroom hle (by have := hedge; omega) hseg hrst hsyn hack hgo hrun hest
      hkf1 hrfin hgeometry hfin hverd hbytes
  have paced := TcpLayerGoPaced.paced_fields (bufLaw laws) (runsLaw laws) (x := x) env
    hmatch0.not_ended (by rw [hx]; exact hseg) (by rw [hx]; exact hverd) (by rw [hx]; exact hrst)
    (by rw [hx]; exact hsyn) (by rw [hx]; exact hack) hgo hrun
    (by rw [t_st]; rcases hest with e | e | e <;> rw [e] <;> nofun)
    (by rw [t_st]; rcases hest with e | e | e <;> rw [e] <;> nofun)
    (by rw [hx]; rfl) hact (by rw [hx]; rfl) (by rw [hx]; rfl) m (es := []) (fun _ h => by cases h)
  -- the run keeps the row's listener port and bound address (only OPEN, the SYN-cookie seat and
  -- `reset_closed_in_place` write them)
  obtain ⟨finalListenerPort, finalBound⟩ := TcpLayerOuter.open_general_keeps_binding hrun
  obtain ⟨⟨owner, sameEnd, _⟩, release⟩ :=
    TcpLayerTopDataGeneralGoAdvTail.orphan_release_after_open_ack (l' := l') (nm' := slotRecordId at_ c')
      env hmatch0 hft hgo ackTail hentries
  have urgentAfter :
      TcpLayerTopDataGeneralGoTextSpec.RxUrgentAt c' inc.agreed (inc.proto ++ [.received x])
        (receivedStream (entries inc.log)).length ∧
      c'.recv.irs.val + 1 ≤ c'.recv.urgent.val ∧
      (c'.recv_cold.urgent_signaled = false →
        ∀ v, rcvUpOffset inc.agreed (inc.proto ++ [.received x]) = some v →
          v ≤ (receivedStream (entries inc.log)).length) := by
    obtain ⟨-, -, -, -, hur, hlo, hsignal⟩ :=
      go_slice_text_urgent (bufLaw laws) (runsLaw laws) (c' := c') (x := x) env hmatch0 hest hrfin
        stage urgentPost (by rw [hx]; exact hseg) (by rw [hx]; exact hurgp) hact
        (by rw [hx]; exact TcpLayerTopDataGeneralGoTextOpen.phase_after_of_takesText hmatch0 hest env.peer_syn _) (by rw [hx]; rfl)
        (fun _ => tail_any_frame tailIn tailOut)
    exact ⟨hur, hlo, hsignal⟩
  have urgentObserver : rcvUpOffset inc'.agreed inc'.proto =
      rcvUpOffset inc.agreed (inc.proto ++ [.received x]) := by
    rw [hagreed, hproto]
  have h_rx_urgent_sync : Fld.rx_urgent_sync.holds deviceMtu (bufLaw laws) (runsLaw laws)
      l' (slotRecordId at_ c') c' inc' := by
    intro _ _ _
    dsimp only
    rw [urgentObserver, hdelivered]
    exact urgentAfter.1
  have h_rx_urgent_floor : Fld.rx_urgent_floor.holds deviceMtu (bufLaw laws) (runsLaw laws)
      l' (slotRecordId at_ c') c' inc' := by
    intro _ _ _
    rw [urgentObserver, hdelivered]
    exact urgentAfter.2
  obtain ⟨h_no_recv_fin, h_early_above, -, h_slot_wf⟩ :=
    go_slice_slot_wf (config := config) (key := key) hRows hslot hmatch0 env
    hrecv0 hseg hdisc hce hrst hsyn hack hgo hrun hest hkf1 hrfin hgeometry history hfin hverd hce_back hbytes hdata
    samp hsamp l' inc'
  have hsend_fields := same_ack_send_fields (l' := l') (nm' := slotRecordId at_ c')
    (x := x) (m := m) hmatch0 hft (by rw [hx, env.snd_una]; exact hnoadv)
    t_iss t_una t_max t_send_buf t_fin_eq
  have hagreed_rto := same_ack_agreed_rto_fields (l' := l') (nm' := slotRecordId at_ c')
    (m := m) hmatch0 hft (by rcases hest with e | e | e <;> rw [e] <;> intro h <;> cases h)
    (hiss_or.imp (fun h => h.2.2.1) (fun h => h.2.2.2)) hno_syn t_agr t_ends t_rtt
  intro f hts hack_timer hsnd hedge_f hobl hcong_f hecn_f howed_f halive_f hallow_f hretrans_f hkarn_f hrtimer_f hcubic hsclosed hka_rxs
    hwindowProbe
  -- the frame (`rowMatchesInc_frame`'s per-field step): a field that reads only the parts the
  -- run keeps and the record names or bytes sent is carried from the old match
  cases htouched : f.Touched goSliceChanged goSliceKept
  · have hlog : ∀ o ∈ goSliceKept, o.Kept deviceMtu (slotRecordId at_ c) l inc l'
        ([Entry.received x m].map Ev.entry) := by
      intro o ho
      simp only [goSliceKept, List.mem_cons, List.mem_nil_iff, or_false] at ho
      rcases ho with rfl | rfl
      · intro n hn
        rw [hl', toHostLog_append, TcpLayerTopRecoverable.names_append, List.mem_append]
        exact Or.inl hn
      · intro t
        change bytesSent (procInc inc [Entry.received x m]).proto t = bytesSent inc.proto t
        rw [← hinc', hproto, TcpLayerTopDataArriveRfcCore.bytesSent_snoc_rx]
    have hid : slotRecordId at_ c' = slotRecordId at_ c := by
      unfold slotRecordId
      rw [t_gen]
    rw [hid, hinc']
    exact holds_of_untouched f hmatch0 (TcpLayerTopFrame.rowBounds_of_rowsInv hRows hslot)
      goSliceChanged (goSlice_parts_same t_st t_ends t_now t_agr t_iss t_max
        t_fin_eq finalSettings owner finalRepair finalListenerPort sameEnd) goSliceKept hlog htouched
  by_cases hsmss : f = .smss_le_send_mss
  · subst f
    -- the steps before the text keep the SMSS (`StageKeep.mss`), and the text and the tail
    -- keep the congestion state
    have finalMss : c'.congestion.mss = c.congestion.mss := by
      rw [rowEq]
      change text.congestion.mss = c.congestion.mss
      rw [shape]
      exact stage.mss
    exact TcpLayerTopFrame.smss_le_send_mss_of_mss hmatch0.smss_le_send_mss (fun _ => hft)
      t_agr finalMss
  by_cases hr : f = .no_owed_rst
  · subst f
    change ∀ o, TcpProtoSpec.Reply.rst o ∉ TcpProtoSpec.owedReplies inc'.agreed inc'.proto
    rw [hproto, hagreed]
    exact howed
  by_cases he : f = .not_ended
  · subst f
    change ended inc'.proto = false
    rw [hproto]
    exact hended
  by_cases hw : f = .not_awaiting_rst
  · subst f
    change awaitingRstClose inc'.proto = false
    rw [hproto]
    exact hawaiting
  by_cases ha : f = .not_pending_abort
  · subst f
    change pendingAbort inc'.agreed inc'.proto = false
    rw [hproto, hagreed]
    exact habort
  by_cases hc : f = .no_abort_call
  · subst f
    change (entries inc'.log).any TcpProtoSpec.Entry.abortCall = false
    rw [hentries, habort_call]
    exact hmatch0.no_abort_call
  by_cases hs : f = .rcv_sync
  · subst f
    change HasFourTuple c'.state → c'.state ≠ .SynSent →
      RcvSyncAt (runsLaw laws) c' inc'.agreed inc'.proto
    intro _ _
    rw [hproto, hagreed, hx]
    exact t_rcv
  by_cases hwo : f = .window_offered
  · subst f
    obtain ⟨-, -, -, ⟨up, -, edge⟩, -⟩ := TcpLayerTopDataGeneralGoSameAckFields.go_slice_ecn_tail (bufLaw laws)
      (runsLaw laws) env hmatch0 hwf.recv_wf hwf.early_runs hroom hle (by have := hedge; omega) hseg hrst hsyn hack
      hgo hrun hest hkf1 hrfin hgeometry hfin hverd hbytes
    exact TcpLayerTopDataGeneralGoAckObs.window_offered_arrival hmatch0.window_offered hmatch0.rcv_sync hft hnss hinc'
      (fun _ h => by cases h) env.peer_syn (by rw [hx]; rfl)
      (fun _ _ => by
        rw [hproto, hagreed, hx]
        obtain ⟨q, is, at_, -⟩ := t_rcv
        exact ⟨q, is, at_⟩) up edge env.wnd_le
  by_cases hb : f = .recv_buf_bytes
  · subst f
    refine fun _ _ => RecvBufAt.clause (lwB := bufLaw laws) ?_
    rw [hproto, hagreed, hdelivered, hx]
    exact t_buf
  by_cases hy : f = .recv_early_bytes
  · subst f
    change HasFourTuple c'.state → c'.state ≠ .SynSent →
      RecvEarlyAt (bufLaw laws) (runsLaw laws) c' inc'.agreed inc'.proto
    intro _ _
    rw [hproto, hagreed, hx]
    exact t_early
  by_cases hl : f = .listening_eq
  · subst f
    change listening (entries inc'.log) =
      (match c'.state with | .Listen => true | _ => false)
    rw [hentries, hlistening, hmatch0.listening_eq, t_st]
    rcases hest with e | e | e <;> rw [e]
  by_cases hg : f = .agreed_scaling_sync
  · subst f
    change HasFourTuple c'.state → c'.state ≠ .SynSent →
      (c'.agreed.scaling = conn.Scaling.On ↔
        TcpLayerTopInv.peerWsOffered (TcpProtoSpec.peerSyns inc'.proto) = true) ∧
      (c'.agreed.scaling = conn.Scaling.On →
        ∃ ps ∈ TcpProtoSpec.peerSyns inc'.proto,
          (∀ s, (TcpProtoSpec.peerSyns inc'.proto).find? (·.isInitialSyn) = some s → ps = s) ∧
          ∃ sc ∈ ps.wsValues, c'.agreed.send_shift.val = TcpProtoSpec.effectiveShift sc) ∧
      (c'.agreed.stamps = conn.Stamps.On →
        (TcpProtoSpec.peerSyns inc'.proto).any (fun s => !s.tsValues.isEmpty) = true)
    intro _ _
    rw [t_agr, hproto, hpeer_syns]
    exact hmatch0.agreed_scaling_sync hft (by rcases hest with e | e | e <;> rw [e] <;> intro h <;> cases h)
  by_cases hgs : f = .agreed_sack_sync
  · subst f
    change HasFourTuple c'.state → c'.state ≠ .SynSent → c'.state ≠ .TimeWait →
      (c'.agreed.sack = conn.Sack.On ↔
        (TcpProtoSpec.peerSyn inc'.proto).any (fun r => r.seg.hasSackPermitted) = true) ∧
      (c'.agreed.sack = conn.Sack.On → TcpProtoSpec.ourSyns inc'.proto ≠ [] →
        (TcpProtoSpec.ourSyns inc'.proto).any (·.hasSackPermitted) = true)
    intro _ _ _
    rw [t_agr, hproto, hpeer1, hours]
    exact hmatch0.agreed_sack_sync hft (by rcases hest with e | e | e <;> rw [e] <;> intro h <;> cases h)
      (by rcases hest with e | e | e <;> rw [e] <;> intro h <;> cases h)
  by_cases hfc : f = .fin_called_iff
  · subst f
    change HasFourTuple c'.state →
      (c'.send.fin ≠ conn.Fin.None ↔ List.any (entries inc'.log) TcpProtoSpec.Entry.closeCall = true)
    intro _
    rw [t_fin_eq, hentries, hclose_call]
    exact hmatch0.fin_called_iff hft
  by_cases hfs : f = .fin_sent_iff
  · subst f
    change HasFourTuple c'.state →
      (∀ at' : U64, c'.send.fin = conn.Fin.Sent at' →
        ourFinSeq inc'.proto = some (UInt32.ofNat at'.val)) ∧
      ((c'.send.fin = conn.Fin.None ∨ c'.send.fin = conn.Fin.Queued) →
        ourFinSeq inc'.proto = none)
    intro _
    rw [t_fin_eq, hproto, hfin_seq]
    exact hmatch0.fin_sent_iff hft
  by_cases hph : f = .phase_eq
  · subst f
    change phase inc'.agreed inc'.proto = rowPhase c'
    rw [hproto, hagreed, hphase_after]
    unfold rowPhase
    rw [t_st]
    rcases hest with e | e | e <;> rw [e]
  by_cases hv : f = .live_sync
  · subst f
    change HasFourTuple c'.state →
      connectionLive inc'.agreed (entries inc'.log) inc'.start.isReopened = true ∧
        (c'.state = .SynSent → listens inc'.log = false)
    intro _
    refine ⟨?_, fun h => absurd (t_st.symm.trans h)
      (TcpLayerTopDataGeneralGoTakesText.TakesText.ne_synSent hest)⟩
    have hstart : inc'.start = inc.start := by rw [hinc']; rfl
    rw [hentries, hagreed, hstart,
      TcpLayerTopDataProcSnd.connectionLive_snoc_process_open inc.agreed (entries inc.log)
        x m inc.start.isReopened hact hphase hphase_after hmatch0.not_ended]
    exact (hmatch0.live_sync hft).1
  by_cases hba : f = .early_above_next
  · subst f
    exact fun _ => h_early_above
  by_cases hst : f = .state_sync
  · subst f
    change HasFourTuple c'.state →
      timeWait inc'.agreed inc'.proto = (match c'.state with | .TimeWait => true | _ => false) ∧
      closing inc'.agreed inc'.proto = (match c'.state with | .Closing => true | _ => false) ∧
      lastAck inc'.agreed inc'.proto = (match c'.state with | .LastAck => true | _ => false) ∧
      ourFinAcked inc'.agreed inc'.proto =
        (match c'.state with | .FinWait2 | .TimeWait => true | _ => false)
    intro _
    have hnss : c.state ≠ .SynSent := by rcases hest with e | e | e <;> rw [e] <;> intro h <;> cases h
    obtain ⟨-, -, -, -, -, hpeer, -⟩ := hmatch0.rcv_sync hft hnss
    obtain ⟨-, -, -, -, -, hpeer_new, -⟩ := t_rcv
    rw [hrfin] at hpeer
    have hxText := hx
    unfold tcpOcts at hxText
    rw [h_no_recv_fin, ← hxText] at hpeer_new
    have hpeer_eq : peerFinSeq inc.agreed (inc.proto ++ [.received x]) =
        peerFinSeq inc.agreed inc.proto := by
      have eq_none (peer : Option UInt32) (h : peer.isSome = false) : peer = none := by
        cases peer with
        | none => rfl
        | some _ => cases h
      exact (eq_none _ hpeer_new).trans (eq_none _ hpeer).symm
    obtain ⟨hfin_acked, hlast, hwait, hclosing⟩ :=
      TcpLayerTopDataProcSnd.state_flags_snoc_process_open_nofin inc.agreed inc.proto x hpeer_eq
    obtain ⟨-, -, hlast_old, hfin_acked_old⟩ := hmatch0.state_sync hft
    rw [hproto, hagreed, t_st]
    rcases hest with e | e | e <;> rw [e] at hlast_old hfin_acked_old ⊢ <;>
      exact ⟨by rw [hwait, hpeer]; simp, by rw [hclosing, hpeer]; simp, hlast.trans hlast_old,
        by rw [hfin_acked, hsame_una]; exact hfin_acked_old⟩
  by_cases hwin : f = .rx_ack_window_sync
  · subst f
    change HasFourTuple c'.state →
      (if c'.has_rx_ack_window then some (UInt16.ofNat c'.last_rx_ack_window.val) else none) =
        ((rxs inc'.proto).filter (fun r => r.d.action == .process && r.seg.header.flags.ack)).getLast?.map
          (·.seg.header.window)
    rw [hinc']
    exact TcpLayerTopDataGeneralGoAckSnd.rx_ack_window_go (es := [])
      (fun _ h => by cases h) hact (by rw [hx]; exact hack)
      t_has t_window (by rw [hx]; exact hseg.window)
  by_cases hus : f = .rx_urgent_sync
  · subst f
    exact h_rx_urgent_sync
  by_cases huf : f = .rx_urgent_floor
  · subst f
    exact h_rx_urgent_floor
  by_cases hsent : f = .sent_before
  · subst f
    rw [hinc']
    exact hsend_fields.1
  by_cases hwritten : f = .written_eq
  · subst f
    rw [hinc']
    exact hsend_fields.2.1
  by_cases hbytes : f = .send_buf_bytes
  · subst f
    rw [hinc']
    exact hsend_fields.2.2
  by_cases hlisten : f = .listen_sync
  · subst f
    intro state
    rw [t_st] at state
    rcases hest with e | e | e <;> rw [e] at state <;> cases state
  by_cases hsyn_sent : f = .syn_sent_syns
  · subst f
    intro state
    rw [t_st] at state
    rcases hest with e | e | e <;> rw [e] at state <;> cases state
  by_cases hpassive : f = .syn_recv_passive
  · subst f
    intro state
    rw [t_st] at state
    rcases hest with e | e | e <;> rw [e] at state <;> cases state
  by_cases hreopened : f = .syn_recv_reopened
  · subst f
    intro state
    rw [t_st] at state
    rcases hest with e | e | e <;> rw [e] at state <;> cases state
  by_cases hreopenLog : f = .syn_recv_reopen_log
  · subst f
    intro state
    rw [t_st] at state
    rcases hest with e | e | e <;> rw [e] at state <;> cases state
  by_cases hresumed : f = .syn_recv_not_resumed
  · subst f
    intro state
    rw [t_st] at state
    rcases hest with e | e | e <;> rw [e] at state <;> cases state
  by_cases hcarried : f = .syn_recv_listen_carried
  · subst f
    intro state
    rw [t_st] at state
    rcases hest with e | e | e <;> rw [e] at state <;> cases state
  by_cases hsyn_text : f = .syn_unacked_no_text
  · subst f
    intro _ h hfw
    rcases hiss_or with ⟨hsa, -⟩ | ⟨hui', -⟩
    · exact (hsa h).elim
    · rw [t_send_buf]
      exact hmatch0.syn_unacked_no_text hft (by rw [← t_una, ← t_iss]; exact hui')
        (by rw [← t_st]; exact hfw)
  by_cases hsyn_fin : f = .syn_unacked_fin_sent
  · subst f
    intro _ h hfw
    rcases hiss_or with ⟨hsa, -⟩ | ⟨hui', -⟩
    · exact (hsa h).elim
    · rw [t_fin_eq]
      exact hmatch0.syn_unacked_fin_sent hft (by rw [← t_una, ← t_iss]; exact hui')
        (by rw [← t_st]; exact hfw)
  by_cases hefin : f = .early_fin_below_edge
  · subst f
    intro _ hrf
    obtain ⟨s_recv, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, s_fin, -⟩ := stage
    have e6 : text.recv.edge = c.recv.edge := by
      rw [shape]; dsimp only; rw [s_recv]
    have f6 : text.recv.fin = c.recv.fin := by
      rw [shape]; dsimp only; rw [s_recv]
    rw [rowEq] at hrf ⊢
    change text.recv.fin = false at hrf
    change text.recv_cold.early_fin = seq.FAR ∨
      (text.state ≠ .SynSent ∧ text.recv_cold.early_fin.val < text.recv.edge.val)
    rw [f6] at hrf
    rcases mark6 with (m | m) | m
    · rw [m, s_fin]
      rcases hmatch0.early_fin_below_edge hft hrf with h | ⟨_, h⟩
      · exact Or.inl h
      · exact Or.inr ⟨(stateText.takesText hest).ne_synSent, (by rw [e6]; exact h)⟩
    · exact Or.inl m
    · exact Or.inr ⟨(stateText.takesText hest).ne_synSent, m⟩
  by_cases hsyn_acks : f = .syn_unacked_syn_acks
  · subst f
    intro _ h hns hcr
    rcases hiss_or with ⟨hsa, -⟩ | ⟨hui', -⟩
    · exact (hsa h).elim
    · rw [hproto, hours, t_agr]
      rw [hproto, hcrossing] at hcr
      exact hmatch0.syn_unacked_syn_acks hft (by rw [← t_una, ← t_iss]; exact hui')
        (by rw [← t_st]; exact hns) hcr
  by_cases hsats : f = .syn_ack_ts_stamps
  · subst f
    exact TcpLayerTopInv.syn_ack_ts_stamps_of_same hmatch0 t_st (by rw [t_agr])
      (by rw [hproto, hours])
  by_cases hsyn_peer : f = .syn_ack_peer_sync
  · subst f
    intro _ hsr _
    rw [t_st] at hsr
    rcases hest with e | e | e <;> rw [e] at hsr <;> cases hsr
  by_cases hurx : f = .unacked_rx_le
  · subst f
    change UnackedRxLe c'.state c'.recv.next.val c'.recv.edge.val inc'.agreed inc'.proto
    have hwf := hRows.slot_wf at_ c hslot
    have hle := (hwf.connected hft).next_le_edge
    have hedge := (hwf.connected hft).edge_lt_limit
    have hroom := (hwf.connected hft).window_storage
    have hrcv : RcvSyncAt (runsLaw laws) c' inc.agreed (inc.proto ++ [.received x]) := by
      rw [hx]; exact t_rcv
    obtain ⟨rs', h1, h2, -⟩ := hrcv
    rw [hproto, hagreed, ← List.append_nil (inc.proto ++ [TcpProtoSpec.Event.received x])]
    exact TcpLayerTopDataGeneralGoSameAckFields.go_slice_unacked_rx_le (bufLaw laws) (runsLaw laws)
      env hmatch0 hwf.recv_wf hwf.early_runs hroom hle (by have := hedge; omega) hseg hrst hsyn hack
      hgo hrun hest hkf1 hrfin hgeometry hfin hverd hbytes0 (fun _ h => by cases h)
      ⟨rs', by rw [List.append_nil]; exact h1, h2⟩ (fun h => absurd (t_st ▸ h) hnss)
  by_cases hsato : f = .syn_ack_ts_offer
  · subst f
    exact TcpLayerTopInv.syn_ack_ts_offer_of_append' hmatch0 (fun _ => hft)
      (fun _ => TcpLayerTopDataGeneralGoTakesText.TakesText.ne_synSent hest)
      (by rw [t_agr]) t_una t_iss
      (by rw [hproto, hours])
      (TcpLayerTopInv.peerInitialSyn_of_peerSyns_eq (by rw [hproto, hpeer_syns]))
      ⟨[Entry.received x m], hentries⟩
  by_cases hsse : f = .syn_sent_edge
  · subst f
    intro state
    rw [t_st] at state
    rcases hest with e | e | e <;> rw [e] at state <;> cases state
  by_cases htw : f = .tw_una_max
  · subst f
    intro state
    rw [t_st] at state
    rcases hest with e | e | e <;> rw [e] at state <;> cases state
  by_cases hno_syns : f = .unsent_syn_no_syns
  · subst f
    intro _ h
    rcases hkiss with k | ⟨-, hmax, -⟩
    · rcases hiss_or with ⟨-, hmx, -⟩ | ⟨hui', -⟩
      · exact (hmx h).elim
      · exfalso
        rw [t_una, t_iss] at hui'
        have := (TcpLayerTopDataGeneralGoTakesText.TextIss.not_una_iss k (fun hE => by
          rcases (hRows.syn_una_iss_sync at_ c hslot hft).2 hui' with hs | hs | hs | hs <;>
            rw [hE] at hs <;> cases hs) hui')
        exact this
    · -- SND.UNA = ISS on a row that takes text: our SYN was sent (SND.MAX past ISS).
      exfalso
      rw [t_max, t_iss] at h
      omega
  by_cases hecn_syn : f = .ecn_setup_syn_ack
  · subst f
    intro _ hecn h
    rcases hiss_or with ⟨hsa, -⟩ | -
    · exact (hsa h).elim
    · rw [hproto, hpeer_syns]
      exact hmatch0.ecn_setup_syn_ack hft (by rw [← t_agr]; exact hecn)
        (by rw [← t_una, ← t_iss]; exact h)
  by_cases hsyn_probe : f = .syn_probe_unanswered
  · subst f
    intro hft' h
    rcases hiss_or with ⟨hsa, -⟩ | ⟨-, hpa, -⟩
    · exact (hsa h).elim
    · exact hpa hft' h
  by_cases hroom : f = .path_room
  · subst f
    dsimp only [Fld.holds]
    rw [hproto]
    intro e he t n hmtu
    rcases List.mem_append.mp he with hn | hn
    · exact hmatch0.path_room e hn t n hmtu
    · rw [List.mem_singleton] at hn
      subst e
      rcases hmtu with hm | hm <;> cases hm
  by_cases hsyn_ws : f = .our_syns_ws
  · subst f
    dsimp only [Fld.holds]
    rw [hproto]
    exact hmatch0.our_syns_ws.append hours
  by_cases hag : f = .agreed_sync
  · subst f
    rw [hinc']
    exact hagreed_rto.1
  by_cases hrt : f = .rto_sync
  · subst f
    rw [hinc']
    exact hagreed_rto.2.1
  by_cases hset : f = .settings_sync
  · subst f
    rw [hinc']
    exact received_settings_field hmatch0 hact hno_syn t_settings
  by_cases hsend_urgent : f = .urgent_sync
  · subst f
    have hoff : ackedStreamOffset inc.agreed (inc.proto ++ [.received x]) =
        ackedStreamOffset inc.agreed inc.proto := by
      conv_lhs => unfold ackedStreamOffset
      rw [TcpLayerTopDataRfcRx.withPrefix_snoc, List.foldl_append, List.foldl_cons,
        List.foldl_nil]
      dsimp only
      rw [← TcpLayerTopDataUserHelpers.sndState_snoc, hsame_una,
        TcpProtoSpec.SendStream.lt32_self, Bool.and_false]
      rfl
    dsimp only [Fld.holds]
    intro _
    rw [hentries, TcpLayerTopDataArriveRfcCore.urgentEndOffset_snoc_rx, hagreed, hproto,
      hoff, t_iss, t_urg.1, t_urg.2]
    exact hmatch0.urgent_sync hft
  by_cases hlast_rto : f = .last_send_rto
  · subst f
    exact same_ack_last_send_rto_slice hest hmatch0 env hentries hagreed hproto
      (by rw [hx]; exact hnoadv) hno_syn
  by_cases hkept : f = .kept_fin_backed
  · subst f
    intro _ present
    rw [rowEq] at present ⊢
    exact backed present
  by_cases htw_retransmit : f = .tw_retransmit_clear
  · subst f
    intro state
    rw [t_st] at state
    rcases hest with e | e | e <;> rw [e] at state <;> cases state
  by_cases hsettings_reads : f = .settings_reads
  · subst f
    dsimp only [Fld.holds]
    have reopened : inc'.start.isReopened = inc.start.isReopened := by rw [hinc']; rfl
    obtain ⟨offer, limit, interval, fin, listener⟩ := settingsReads_append_noSettings inc.agreed inc.agreed
      inc.start.isReopened inc.start.isReopened (entries inc.log) [.received x m]
      (by simp [Entry.setting])
    rw [hentries, hagreed, reopened, offer, limit, interval, listener, finalSettings]
    obtain ⟨offerRead, limitRead, intervalRead, finRead, listenerRead⟩ := hmatch0.settings_reads
    exact ⟨offerRead, limitRead, intervalRead, finRead.trans fin.symm, listenerRead⟩
  by_cases hcross : f = .crossing_offers
  · subst f
    intro _ e
    rcases hiss_or with ⟨-, -, -, hnew⟩ | ⟨-, -, hold, -⟩
    · rw [hagreed, hproto] at e
      rw [hnew] at e
      cases e
    · intro hcr hset
      rw [hproto] at hcr hset
      rw [hproto, hours, hpeer_syns, t_agr]
      rw [hcrossing] at hcr
      have hset0 : crossingOptionsSettled inc.proto = false := by
        cases h0 : crossingOptionsSettled inc.proto
        · rfl
        · exfalso
          unfold crossingOptionsSettled at h0 hset
          rw [hours, hpeer_syns] at hset
          simp only [Bool.or_eq_true] at h0
          rcases h0 with h1 | h1
          · rw [TcpProtoSpec.Progress.crossingAckSeen_mono_snoc _ _ h1] at hset
            simp at hset
          · rw [h1, Bool.or_true] at hset
            cases hset
      exact hmatch0.crossing_offers hft hold hcr hset0
  by_cases hsrco : f = .syn_recv_crossing_offer
  · subst f
    intro state
    rw [t_st] at state
    rcases hest with e | e | e <;> rw [e] at state <;> cases state
  by_cases haor : f = .ack_owed_read
  · subst f
    rw [hinc']
    exact paced.ack_owed_read l (slotRecordId at_ c) hmatch0.ack_owed_read
  by_cases hiak : f = .invalid_ack_sync
  · subst f
    rw [hinc']
    exact paced.invalid_ack_sync _ _
  by_cases helnew : f = .early_last_newest
  · subst f
    have hwf := hRows.slot_wf at_ c hslot
    obtain ⟨krecv, -, -, kmove, -, -, -, -, -, -, -, -, -, -, -, -, -, kbuf, kearly, kfin, -⟩ :=
      id stage
    obtain ⟨rs1, hrs1, -, -, hkept, -, hsa, -⟩ := hmatch0.rcv_sync hft hnss
    exact TcpLayerTopDataGeneralGoEarlyLast.earlyLastNewest_of_text (bufLaw laws) (runsLaw laws)
      htext krecv kbuf kearly kfin (kmove.takesText hest) hrfin (by rw [hx]; exact hseg) hno_syn
      hwf.recv_wf hwf.early_runs (hwf.connected hft).window_storage env.next_lo
      (hwf.connected hft).next_le_edge (by have := (hwf.connected hft).edge_lt_limit; omega)
      env.wnd_le (by rw [hx]; rfl) (by rw [hx]; rfl) env.peer_syn hrs1 (hkept hrfin) hsa
      (by rw [hproto, List.append_nil]) hagreed (fun _ he => by simp at he)
      (by rw [rowEq]) (by rw [rowEq]) ((congrArg keptPeerFin rowEq).trans rfl) (by rw [hx]; rfl)
  by_cases same : f = .orphan_release
  · subst f
    exact release
  -- the row keeps its listener port and its bound address, the record its OPEN: the passive
  -- binding of the row is the old one (`passive_binding_sync`)
  by_cases hpbs : f = .passive_binding_sync
  · subst f
    have hid : slotRecordId at_ c' = slotRecordId at_ c := by
      unfold slotRecordId
      rw [t_gen]
    have hlistens : listens inc'.log = listens inc.log := by
      rw [hinc']
      show listens (inc.carried ++ (inc.own ++ [Entry.received x m].map Ev.entry)) = _
      rw [← List.append_assoc]
      exact TcpLayerTopDataArriveRfcCore.listens_snoc_rx _ x m
    have haw : awaitsAt (slotRecordId at_ c) (toHostLog l') =
        awaitsAt (slotRecordId at_ c) (toHostLog l) := by
      rw [hl', toHostLog_append]
      exact TcpLayerTopHandshakeHostLog.awaitsAt_snoc_non_open _ _ _ rfl
    show (listens inc'.log = true → ∃ p, c'.listener_port = some p ∧
        awaitsAt (slotRecordId at_ c') (toHostLog l') =
          some ⟨boundToAddr c'.bound, UInt16.ofNat p.val, none⟩) ∧
      (listens inc'.log = false → c'.listener_port = none)
    rw [hid, haw, hlistens, finalListenerPort, finalBound]
    exact hmatch0.passive_binding_sync
  -- the received segment is no RELEASE and the row keeps its released flag
  by_cases hro : f = .release_orphaned
  · subst f
    have hrel : releasedIn inc'.log = releasedIn inc.log := by
      rw [hinc']
      show releasedIn (inc.carried ++ (inc.own ++ [Entry.received x m].map Ev.entry)) = _
      rw [← List.append_assoc]
      exact TcpLayerLogReleased.releasedIn_snoc_entry _ _ (fun _ h => by cases h)
    show (releasedIn inc'.log = true → c'.orphaned = true) ∧ c'.incarnation.ended = none
    rw [hrel, owner, sameEnd]
    exact hmatch0.release_orphaned
  exact (goSlice_fld_exhaust f htouched hts hack_timer hsnd hedge_f hobl hcong_f hecn_f howed_f halive_f
    hallow_f hretrans_f hkarn_f hrtimer_f hr he hw ha hc hs hwo hb hy hl hg hgs hfc hfs hph hv hba hst
    hwin hus huf hsent hwritten hbytes hlisten hsyn_sent hpassive hreopened hreopenLog hresumed hcarried
    hsyn_text hsyn_peer htw hno_syns hecn_syn hsyn_probe hroom hsyn_ws hag hrt
    hset hsend_urgent hlast_rto hkept htw_retransmit hsettings_reads hcross hsrco hcubic hsyn_fin hefin hsyn_acks hsats hsse hsato hurx haor hsclosed helnew same hka_rxs hpbs hro hsmss hiak
    hwindowProbe).elim

#print axioms go_slice_match_fields

end TcpLayerTopDataGeneralGoHost
