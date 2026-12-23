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
import TcpLayer.Inv.TopInv.RowCongestionHistory
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Calls.MatchesRowOk
import TcpLayer.Lemmas.Close.Arrive.Closing.Go.Match.CloseGoAckArmed
import TcpLayer.Lemmas.Close.Arrive.Closing.Go.Match.CloseGoRecvFields
import TcpLayer.Lemmas.Close.Arrive.Closing.Go.Rest.CloseGoReceivedSender
import TcpLayer.Lemmas.Close.Arrive.Closing.Go.TailAny.ArriveTextClosingAny
import TcpLayer.Lemmas.Close.Arrive.Closing.Go.TailAny.CloseTailAny
import TcpLayer.Lemmas.Cubic.CubicDuplicateAckRfc
import TcpLayer.Lemmas.Cubic.Sync
import TcpLayer.Lemmas.Data.General.Classify
import TcpLayer.Lemmas.Data.General.Go.Ack.Buf
import TcpLayer.Lemmas.Data.General.Go.Ack.Obs
import TcpLayer.Lemmas.Data.General.Go.Adv.Cong.Cc.AdvAvoidQuiet
import TcpLayer.Lemmas.Data.General.Go.Adv.Cong.Recovery.AdvCongSyncSliceFast
import TcpLayer.Lemmas.Data.General.Go.Adv.Rtt
import TcpLayer.Lemmas.Data.General.Go.Idle
import TcpLayer.Lemmas.Data.General.Go.Log
import TcpLayer.Lemmas.Data.General.Go.SameAck.Cong.SameAckRoundCold
import TcpLayer.Lemmas.Data.General.OpenBranch.TimestampTimerFrame
import TcpLayer.Lemmas.Data.General.Rx
import TcpLayer.Lemmas.Data.Proc.Pos
import TcpLayer.Lemmas.Data.Proc.Snd.ConnectionLiveSnocProcessOpen
import TcpLayer.Lemmas.Frame.Fields
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Effect.Seq.Constants

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge TcpLayerTopDataGeneralClassify
open TcpLayerTopDataGeneralGoLog
open TcpLayerTopDataGeneralGoAckObs (ReactEntry cwndOnly_proj proto_procInc CwndOnly)
open TcpLayerTopFrame (Fld Part Obs RowBounds)
open TcpLayerTopCloseArriveClosingGoMatch (CloseGoKeep AckArmed)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopCloseArriveClosingGoRest

section Cover

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

/-- **`ack_deadline_armed` of the processed CLOSING or LAST-ACK row for the
arrival alone**, `close_go_ack_armed` with its `hcover` from `close_hcover`. -/
theorem close_go_ack_armed_owed (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {l l0 l' : List (CallsEv Msg)} {nm nm0 : Nat} {clock clock' : Nat}
    {c c2 c' : conn.Conn B E} {inc : Inc Msg}
    {rs : ReceiveState} {arv : Arrival} {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    {reply : arrive.Reply} {x : Rx}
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
    (hsub : ∀ e ∈ l0, e ∈ l') (hclk : clock ≤ clock')
    (hold : AckArmed c inc.agreed inc.proto l0 nm0 clock)
    (hfinAck : c.timers.ack ≠ seq.FAR → c.ack_owed = true) :
    AckArmed c' inc.agreed (inc.proto ++ [.received x]) l' nm0 clock' :=
  TcpLayerTopCloseArriveClosingGoMatch.close_go_ack_armed lwB lwE env hm hst hrfin hseg hrst hsyn
    hack hverd hgo hrun hsub hclk hold (fun _ => close_hcover hold hfinAck)

#print axioms close_go_ack_armed_owed

end Cover

section Assemble

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

/-- CUBIC synchronization after a close-side ACK that follows our SYN's
acknowledgment. With an active epoch the ACK records at most one window. -/
theorem close_go_cubic_sync (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {l l' : List (CallsEv Msg)} {nm nm' : Nat} {c c2 c' : conn.Conn B E} {inc : Inc Msg}
    {rs : ReceiveState} {arv : Arrival} {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    {reply : arrive.Reply} {x : Rx} {m : RecvMore} {es : List (Entry Msg)}
    (env : OpenEnv deviceMtu lwB lwE c inc.agreed inc.proto rs)
    (matched : RowMatchesInc deviceMtu lwB lwE l nm c inc)
    (state : c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck)
    (fin : c.recv.fin = true)
    (issued : c.send.iss.val < c.send.una.val ∨
      (c'.state ≠ .TimeWait → c'.cc.cubic.epoch_active = false))
    (shift : sndShiftNow inc.agreed inc.proto = c.agreed.send_shift.val)
    (seg : SegRel sg arv.segment)
    (rst : arv.segment.header.flags.rst = false) (syn : arv.segment.header.flags.syn = false)
    (ackFlag : arv.segment.header.flags.ack = true)
    (verdict : rxVerd c arv.segment = .accept ∨
      (rxVerd c arv.segment = .outsideWindow ∧ rxRcvWnd c = 0 ∧
        ((arv.segment.header.seq = rxRcvNxt c ∧
            (arv.segment.header.flags.ack = true ∨ arv.segment.header.flags.urg = true)) ∨
         (arv.segment.header.seq = rxRcvNxt c + 1 ∧ arv.segment.header.flags.ack = true))))
    (arrival : x.arrival = arv) (process : x.d.action = .process)
    (go : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2))
    (run : arrive.Conn.arrive_open_general_with iR iM eR eM c sg bytes sack sack_len ce =
      ok (reply, c'))
    (reactions : ∀ e ∈ es, ReactEntry e)
    (single : c'.cc.cubic.epoch_active = true → (es.filter Entry.isCongestion).length ≤ 1)
    (saved : c.congestion.recovery = .Fast → c.send_cold.loss_flight.val ≤ 1073741821)
    (recorded : Fld.cong_sync.holds deviceMtu lwB lwE l' nm' c' (procInc inc (Entry.received x m :: es))) :
    Fld.cubic_sync.holds deviceMtu lwB lwE l' nm' c' (procInc inc (Entry.received x m :: es)) := by
  intro four' live' active
  obtain issued : c.send.iss.val < c.send.una.val := by
    rcases issued with h | inactive
    · exact h
    · rw [inactive live'] at active
      cases active
  have four : HasFourTuple c.state := by rcases state with h | h | h <;> rw [h] <;> trivial
  have live : c.state ≠ .TimeWait := by rcases state with h | h | h <;> rw [h] <;> exact nofun
  have notSynReceived : c.state ≠ .SynReceived := by
    rcases state with h | h | h <;> rw [h] <;> exact nofun
  have stateOpen : c.state = .Established ∨ c.state = .FinWait1 ∨ c.state = .FinWait2 ∨
      c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck :=
    Or.inr (Or.inr (Or.inr state))
  have oldIssMax := issued.trans_le env.una_le_max
  have keep := TcpLayerTopCloseArriveClosingGoMatch.close_go_keep_any lwB lwE env state fin
    (TcpLayerTopCloseArriveClosingGoTailAny.closeWait_fin_of_match matched fin)
    seg rst syn ackFlag verdict go run
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, shape, -⟩ :=
    TcpLayerTopCloseArriveClosingGoTailAny.close_tail_any lwB lwE env state fin
      seg rst syn ackFlag verdict go run
  have cc : c'.cc = c2.cc := by rw [shape]
  have congestionEq : c'.congestion = c2.congestion := by rw [shape]
  have c2Active : c2.cc.cubic.epoch_active = true := by rwa [cc] at active
  have algorithm := congrArg (·.algorithm) keep.settings
  have oldEstablished : established inc.agreed inc.proto = true := by
    unfold established
    rw [env.peer_syn, (matched.snd_sync four oldIssMax).2.2.2.1, decide_eq_true issued]
    rfl
  have newIssMax : c'.send.iss.val < c'.send.max.val := by rw [keep.iss, keep.max]; exact oldIssMax
  obtain ⟨unaRx, establishedRx⟩ := close_go_received_sender
    (l' := l') (nm' := nm') (m := m) lwB lwE env matched state fin issued shift seg rst syn ackFlag verdict
    arrival process go run reactions four' newIssMax keep.iss keep.una_ge
  let inc' := procInc inc (Entry.received x m :: es)
  have log : entries inc'.log = (entries inc.log ++ [Entry.received x m]) ++ es := by
    dsimp only [inc']
    rw [procInc_entries]
    simp
  have established' : established inc'.agreed inc'.proto = true := by
    change established inc.agreed (proj (entries inc'.log)) = true
    rw [log]
    apply TcpLayerTopDataGeneralGoAdvRtt.established_append_react _ _ _ reactions
    rw [TcpProtoSpec.SendStream.proj_append]
    exact establishedRx
  obtain ⟨⟨prior, priorRecord, priorCwnd, priorThreshold, priorMss⟩, _, _, _, _, fastIff, _⟩ :=
    matched.cong_sync four oldEstablished
  obtain ⟨⟨final, finalRecord, finalCwnd, _, _⟩, _⟩ := recorded four' established'
  have baseRecord : congestionNow (entries inc.log ++ [Entry.received x m]) = some prior := by
    rw [TcpLayerTopDataProcSnd.congestionNow_snoc_rx]
    exact priorRecord
  have tail (cw : c.congestion.cwnd.val ≤ c'.congestion.cwnd.val) :
      (cubicCaBounds inc.agreed (entries inc.log ++ [Entry.received x m])).2 ≤
        (cubicCaBounds inc.agreed (entries inc'.log)).2 := by
    have noDrop : prior.cwnd ≤ final.cwnd := by rwa [priorCwnd, finalCwnd]
    rw [log] at finalRecord ⊢
    rw [cubic_bounds_close_reaction _ _ _ _ _ baseRecord finalRecord noDrop reactions (single active)]
  have old (epoch : c.cc.cubic.epoch_active = true) :
      c.settings.algorithm = .Cubic ∧ c.congestion.recovery ≠ .Fast :=
    ⟨(matched.cubic_sync four live epoch).2.1, (matched.cubic_sync four live epoch).2.2.1⟩
  have keepEpoch (epoch : TcpLayerCubic.EpochKept c.cc.cubic c2.cc.cubic)
      (window : c2.congestion.cwnd = c.congestion.cwnd) (notFast : c2.congestion.recovery ≠ .Fast) :
      rowCubicSync c' inc' := by
    have cc' : TcpLayerCubic.EpochKept c.cc.cubic c'.cc.cubic := by rw [cc]; exact epoch
    have cw' := (congrArg (·.cwnd) congestionEq).trans window
    apply TcpLayerTopCubicSync.rowCubicSync_keep matched.cubic_sync cc' (fun _ => four) (fun _ => live)
    intro _ _
    refine ⟨established', algorithm, by rwa [congestionEq], keep.iss, keep.una_ge,
      by rw [cw'], ?_⟩
    exact (TcpLayerTopCubicSync.cubicCaBounds_snoc_received_mono _ _ x m).trans (tail (by rw [cw']))
  obtain ⟨ack, within, _, _, una, _, lifted⟩ := close_go_send_after lwB lwE env state fin
    seg rst syn ackFlag verdict go run
  by_cases advances : c.send.una.val < ack.val
  · rw [ite_eq_left advances] at una
    have sum (fast : c.congestion.recovery = .Fast) :
        ack.val + max c.send_cold.loss_flight.val 1 < 2 ^ 64 := by
      have limit : seq.LIMIT.val = 2 ^ 62 := seq.LIMIT_val
      have maximum := env.max_lim
      rw [limit] at maximum
      have bounded := saved fast
      omega
    obtain ⟨nonFast, quiet, kept | ⟨count, cubic, bounded, ack', rtt, now, app, call⟩⟩ :=
      TcpLayerTopDataGeneralGoAdvCongCc.adv_active_epoch lwE env.sacked
        (env.una_le_max.trans_lt env.max_lim) env.cong notSynReceived live env.next_lim env.send_shift
        issued go lifted advances within env.cold old sum c2Active
    · exact keepEpoch kept.1 kept.2 quiet four' live' active
    · have noLoss := fun h => nonFast (fastIff.mpr h)
      have noRecovery : inRecovery inc.agreed (entries inc.log) = false := by
        cases h : inRecovery inc.agreed (entries inc.log)
        · rfl
        · exact (noLoss (Or.inl h)).elim
      have noEpisode : (lossEpisode inc.agreed (entries inc.log)).1 = none := by
        cases h : (lossEpisode inc.agreed (entries inc.log)).1
        · rfl
        · exact (noLoss (Or.inr (by rw [h]; rfl))).elim
      have enabled := matched.settings_sync.2.1
      rw [cubic] at enabled
      have acknowledged : ((sndState inc.agreed (inc.proto ++ [.received x])).una -
          (sndState inc.agreed inc.proto).una).toNat = ack.val - c.send.una.val := by
        rw [unaRx, env.snd_una, una]
        exact TcpLayerTopDataProcPos.ofNat32_sub_toNat advances.le (by have := env.flight_le; omega)
      have newAck : acksNew inc.agreed inc.proto x = true := by
        unfold acksNew
        rw [← TcpProtoSpec.SerialEquivalence.lt32_eq]
        simp only [TcpProtoSpec.Before.lt32, acknowledged, Bool.and_eq_true, decide_eq_true_eq]
        have := env.flight_le
        constructor <;> omega
      have native : congestion.cubic_new_ack c.congestion c.cc.cubic count ack' rtt now app =
          ok (c'.congestion, c'.cc.cubic) := by rw [congestionEq, cc]; exact call
      have grows := TcpLayerCubic.cubic_new_ack_active_window_mono _ _ _ _ _ _ _ _ _
        native nonFast active
      have countLog : count.val ≤ ((sndState inc.agreed (inc.proto ++ [.received x])).una -
          (sndState inc.agreed inc.proto).una).toNat := acknowledged.symm ▸ bounded
      have afterIss : c.send.iss.val + 1 < c'.send.una.val := by rw [una]; omega
      have sync := TcpLayerTopCubicSync.rowCubicSync_ca_ack (inc' := inc') (es := [])
        (m := m) matched.cubic_sync four live nonFast priorRecord priorCwnd priorThreshold priorMss
        enabled cubic newAck noRecovery noEpisode (by simp) native countLog rfl (tail grows)
        established' algorithm keep.iss afterIss
      exact sync four' live' active
  · obtain ⟨epoch, window, recovery⟩ :=
      TcpLayerTopDataGeneralGoSameAckCong.same_or_older_ack_epoch env matched stateOpen issued
        go lifted (Nat.le_of_not_gt advances) c2Active
    rw [epoch] at c2Active
    exact keepEpoch (.of_eq epoch) window (by rw [recovery]; exact (old c2Active).2) four' live' active

end Assemble
end TcpLayerTopCloseArriveClosingGoRest
