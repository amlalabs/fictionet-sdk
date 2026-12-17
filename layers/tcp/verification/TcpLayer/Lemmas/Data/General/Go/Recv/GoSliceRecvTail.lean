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
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Calls.MatchesRowOk
import TcpLayer.Lemmas.Close.Arrive.Fin.Take.ArriveFinOpenUnack
import TcpLayer.Lemmas.Data.EarlyAbove
import TcpLayer.Lemmas.Data.General.Classify
import TcpLayer.Lemmas.Data.General.Go.Recv.GoSliceRecvTailAccept
import TcpLayer.Lemmas.Data.General.Go.Stage
import TcpLayer.Lemmas.Data.General.Go.TakesText.FinWait2UnaEqMax
import TcpLayer.Lemmas.Data.General.Go.Text.Fin.TextFinZeroQueue
import TcpLayer.Lemmas.Data.General.Go.Text.GoTextStageAny
import TcpLayer.Lemmas.Data.General.Go.Text.GoTextStageFinUntaken
import TcpLayer.Lemmas.Data.General.Go.Text.Open.ReceiveFromPendingFinPrefix
import TcpLayer.Lemmas.Data.General.Go.Text.Recv.RxPayloadProcInc
import TcpLayer.Lemmas.Data.General.Go.Text.Spec.NeZeroOfFlag
import TcpLayer.Lemmas.Data.General.Go.Text.Urg
import TcpLayer.Lemmas.Data.General.Go.Text.Zero
import TcpLayer.Lemmas.Data.General.OpenBranch.AogwAck
import TcpLayer.Lemmas.Data.General.OpenBranch.AogwGoTailShapeFull
import TcpLayer.Lemmas.Data.General.OpenBranch.TimestampTimerFrame
import TcpLayer.Lemmas.Data.General.Rx
import TcpLayer.Lemmas.Data.General.Rx.Action
import TcpLayer.Lemmas.Data.General.Rx.Bridge
import TcpLayer.Lemmas.Data.Proc.Text.ArriveTextNofinOpenBytesSpec
import TcpLayer.Lemmas.Data.Proc.Text.TakeTextNofinEarlyNonemptySpec
import TcpLayer.Lemmas.Data.General.Go.Reply
import TcpLayer.Lemmas.Data.General.Rx.PacedLog
import TcpLayer.Lemmas.Data.Runs.Mem.AssembleRunsReachesStoredFin
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Tier1.SynSentSynWouldOweResetSpec
import TcpLayer.Effect.Seq.Constants

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge TcpLayerTopDataGeneralClassify
set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopDataGeneralGo

section Slice
open TcpProtoSpec.SackRecovery
open TcpLayerTopDataProcText
open TcpLayerTopDataGeneralRxAction TcpLayerTopDataGeneralRxRecv TcpLayerTopDataGeneralOpenBranch
open TcpLayerTopDataGeneralGoTextSpec TcpLayerTopDataGeneralGoTextRecv
open TcpLayerSackInv (boardOf RunsInv)
open TcpLayerTopDataRunsMem (inBoard boardSeqs)
variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

/-- `go_slice_recv_tail_accept` for both verdicts that reach the text stage
(`AcceptOrZeroWindow`): an acceptable segment as there, or one outside the window with the
zero-window allowance (RFC 9293 section 3.10.7.4, first check). Outside the window the run skips
`note_timestamp` and the CE mark (RFC 3168 section 6.1.5), the text stage takes nothing
(`TcpLayerTopDataGeneralGoTextZero.text_open_zero_window`), and the final row is the text
stage's row with an ACK owed and `owes` raised (`aogw_go_tail_shape`). A zero window holds no
retained FIN. -/
theorem go_slice_recv_tail (rb : Usize) (key : Std.Array U8 32#usize) (net : Network)
    (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {l : List (CallsEv Msg)} {nm : Nat} {c c2 c' : conn.Conn B E} {inc : Inc Msg}
    {rs : ReceiveState} {bts : Bytes} {arv : Arrival} {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    {reply : arrive.Reply}
    {Secret : Type} {cfgOf : Secret → LocalConfig} {secret : Secret} {traceNet : Network}
    {tolPpm : Nat}
    (env : OpenEnv deviceMtu lwB lwE c inc.agreed inc.proto rs)
    (hm : RowMatchesInc deviceMtu lwB lwE l nm c inc)
    (hwf : RingWf lwB c.recv_buffer)
    (hruns : RunsInv lwE c.early c.recv.next.val
      (min c.recv.edge.val
        (c.recv.next.val + ((lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val))))
    (hroom : c.recv.edge.val - c.recv.next.val ≤
      (lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val)
    (hle : c.recv.next.val ≤ c.recv.edge.val) (hedge : c.recv.edge.val < seq.LIMIT.val)
    (hrecv : Received net bts (.accept arv.segment)) (hseg : SegRel sg arv.segment)
    (hdisc : (discardsSyn arv || (arv.segment.header.flags.syn && net.localGroup)) = false)
    (hce : ce = true → arv.ce = true)
    (hce_back : arv.ce = true → rxVerd c arv.segment = .accept → c.agreed.ecn = .On → ce = true)
    (hrst : arv.segment.header.flags.rst = false) (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true)
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with iR iM eR eM c sg bytes sack sack_len ce =
      ok (reply, c'))
    -- the slice
    (hsui : c.send.una = c.send.iss →
      c.state = .SynSent ∨ c.state = .SynReceived ∨ c.state = .FinWait1 ∨ c.state = .Closing)
    (hest : TcpLayerTopDataGeneralGoTakesText.TakesText c.state) (hkf1 : TcpLayerTopDataGeneralGoTakesText.TextAckKept c sg) (hrfin : c.recv.fin = false)
    (hgeometry : TailGeometry lwB lwE c sg)
    (history : TcpLayerArrive.KeptFin c →
      ValidTraceUntimed cfgOf secret traceNet tolPpm inc.agreed inc.proto)
    (hfin : TcpLayerTopDataGeneralGoTakesText.FinUntaken c c' arv.segment) (hverd : AcceptOrZeroWindow c arv.segment ce)
    -- the segment's octets
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length)
    (hdata : ∀ i, i < sg.text.val →
      arv.segment.data.getD i 0 = UInt8.ofNat (bytes.val.getD (sg.at.val + i) 0#u8).val)
    (samp : Option UInt32)
    (hsamp : ∀ q sample, samp = some sample →
      tsOkNow inc.agreed inc.proto = true ∧
      acksNew inc.agreed inc.proto (openRx c c.now.val bts arv .process (ce && ecnOn c) q samp) = true ∧
      ∃ v ∈ arv.segment.tsValues, rxTsVal c arv.segment = some v.1 ∧
        sample = (tcpLocalConfigOf rb deviceMtu key).tsValue net arv.segment.header.dstPort
          arv.segment.header.srcPort c.now.val - v.2) :
    ∃ c5 c6, arrive.Conn.arrive_text iR iM eR eM c5 sg bytes = ok c6 ∧
      StageKeep c c5 ∧
      (c5.has_rx_ack_window = true ∧ c5.last_rx_ack_window = sg.window ∧
        receiveSettings c5 = receiveSettings c) ∧
      (let x := openRx c c.now.val bts arv .process (ce && ecnOn c)
          (boardSeqs (boardOf (lwE.view c6.early.rows) c6.early.len) ++ (keptPeerFin c6).toList)
          samp;
        RecvOk net (tcpLocalConfigOf rb deviceMtu key) inc.agreed inc.proto x ∧
        RcvSyncAt lwE c6 inc.agreed (inc.proto ++ [.received x]) ∧
        RecvBufAt lwB c6 inc.agreed (inc.proto ++ [.received x])
          (receivedStream (entries inc.log)).length ∧
        RecvEarlyAt lwB lwE c6 inc.agreed (inc.proto ++ [.received x]) ∧
        (TcpLayerTopDataGeneralGoTakesText.TextIss c →
          established inc.agreed (inc.proto ++ [.received x]) = true) ∧
        (¬ TcpLayerArrive.KeptFin c → arv.segment.header.flags.fin = false →
          ArriveTextOpenPost lwB lwE c5 c6 sg bytes) ∧
        TcpLayerTopDataGeneralGoTextUrg.ArriveTextUrgentPost c5 c6 sg ∧
        TextStageFrame lwB lwE c5 c6) ∧
      reply = .None ∧
      (rxInWin c arv.segment = true →
        (c6.state = .Closed → c' = c6) ∧
        (c6.state ≠ .Closed → ∃ u, conn.Conn.unsent iR iM eR eM c6 = ok u ∧
          c' = { c6 with owes := c6.owes || tailOwes c6 u })) ∧
      (rxInWin c arv.segment = false →
        TcpLayerGoReply.AnsweredOutside c arv.segment c6 c') := by
  rcases hverd with hacc | ⟨hverd, -, hzw⟩
  · have hin := rxInWin_of_accept hacc
    obtain ⟨c5, c6, hc6, hkeep, hwindow, hx, hrep, hcl, hncl⟩ :=
      go_slice_recv_tail_accept rb key net lwB lwE env hm hwf hruns hroom hle hedge hrecv hseg hdisc
        hce (fun h0 => hce_back h0 hacc) hrst hsyn hack hgo hrun hsui hest hkf1 hrfin hgeometry
        history hfin hacc hbytes hdata samp hsamp
    exact ⟨c5, c6, hc6, hkeep, hwindow, hx, hrep, fun _ => ⟨hcl, hncl⟩,
      fun (h0 : rxInWin c arv.segment = false) => absurd (hin.symm.trans h0) (by decide)⟩
  have hB2 : c.recv.next.val < 2 ^ 62 := by have := env.next_lim; rw [seq.LIMIT_val] at this; exact this
  have hfl : arv.segment.header.flags = Flags.ofNat sg.flags.val := hseg.flags
  have hr' : (Flags.ofNat sg.flags.val).rst = false := by rw [← hfl]; exact hrst
  have hsyn' : (Flags.ofNat sg.flags.val).syn = false := by rw [← hfl]; exact hsyn
  have hack' : (Flags.ofNat sg.flags.val).ack = true := by rw [← hfl]; exact hack
  -- The verdict `.outsideWindow`: no PAWS rejection, outside the window.
  have hrej : rxPawsRej c arv.segment = false := by
    cases h0 : rxPawsRej c arv.segment
    · rfl
    · simp [rxVerd, h0] at hverd
  have hout : rxInWin c arv.segment = false := rxInWin_of_outside hverd
  have hv1 : rxVerd c arv.segment ≠ .rejectSendAck := by rw [hverd]; intro hh; cases hh
  have hv2 : rxVerd c arv.segment ≠ .dropMissingTs := by rw [hverd]; intro hh; cases hh
  have hp' : pawsRejects c sg = false := by rw [pawsRejects_eq c hseg]; exact hrej
  have hacc_false : ∀ L W isAcc, arrive.segment_length sg = ok L →
      conn.Conn.receive_window iR iM eR eM c = ok W →
      arrive.acceptable c.recv.next W sg.seq L = ok isAcc → isAcc = false := by
    intro L W isAcc hL hW hacc
    obtain ⟨W', hW', hWv⟩ := TcpLayerArrive.receive_window_eq iR iM eR eM c
    rw [hW] at hW'
    obtain rfl := TcpLayerArrive.ok_inj hW'
    rw [acceptable_eq c hseg env.next_lo hB2 env.wnd_le L W isAcc hL hWv hacc]
    exact hout
  have hpass : ChecksPass iR iM eR eM c sg := by
    refine ⟨hp', fun L W isAcc ls _ hW _ hls => Or.inr ?_⟩
    obtain ⟨W', hW', hWv⟩ := TcpLayerArrive.receive_window_eq iR iM eR eM c
    rw [hW] at hW'
    obtain rfl := TcpLayerArrive.ok_inj hW'
    exact (zeroWindowAllow_iff c hseg env.next_lo hB2 W ls hWv hls).mpr ⟨hzw.1, hsyn, hzw.2⟩
  -- The run after the ACK check: no `note_timestamp`, no CE mark.
  obtain ⟨L, W, isAcc, c3, c4, c5, c6, hL, hW, hacc, hc3, -, hc4b, -, hc5b, hc6, htail⟩ :=
    aogw_go_tail_shape iR iM eR eM c sg bytes sack sack_len ce reply c' c2 hrun hr' hpass
      hsyn' hack' hgo
  have hA : isAcc = false := hacc_false L W isAcc hL hW hacc
  have hc43 : c4 = c3 := hc4b (fun h => by rw [hA] at h; cases h)
  subst hc43
  have hc5 : c5 = { c4 with incarnation.ecn := tailEcn c4 sg } :=
    hc5b (fun h => by rw [hA] at h; cases h)
  obtain ⟨hkeep, hseen, hwin, hset, -, -, -⟩ :=
    go_stage_rx_untaken lwB lwE env hest hgo hkf1 hc3 hc5
  have stageMask := go_stage_mask_untaken lwB lwE env hgo hc3 hc5
  have ⟨h5recv, h5us, h5cons, h5st, _⟩ := hkeep
  have ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, stageRing, stageRuns, stageFin, _⟩ := hkeep
  -- A zero window holds no retained FIN.
  have hzero : c.recv.edge.val = c.recv.next.val := by
    have h := hzw.1
    unfold rxRcvWnd at h
    omega
  have hnoKept : ¬ TcpLayerArrive.KeptFin c := by
    change ¬ (c.recv.next.val ≤ c.recv_cold.early_fin.val ∧ c.recv_cold.early_fin.val < c.recv.edge.val)
    omega
  have noKept : ¬ TcpLayerArrive.KeptFin c5 := by
    change ¬ (c5.recv.next.val ≤ c5.recv_cold.early_fin.val ∧ c5.recv_cold.early_fin.val < c5.recv.edge.val)
    rw [h5recv, stageFin]
    exact hnoKept
  have hmin : min c.recv.edge.val
      (c.recv.next.val + ((lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val)) =
      c.recv.edge.val := by omega
  rw [hmin] at hruns
  have hft : HasFourTuple c.state := TcpLayerTopDataGeneralGoTakesText.TakesText.hasFourTuple hest
  have hnss : c.state ≠ .SynSent := by rcases hest with e | e | e <;> rw [e] <;> intro hh <;> cases hh
  have hnot : ¬ inBoard (boardOf (lwE.view c.early.rows) c.early.len) c.recv.next.val :=
    TcpLayerTopDataEarlyAbove.not_inBoard_of_runs (hm.early_above_next hft)
  have hsyn0 : (sg.flags &&& arrive.SYN) = 0#u8 :=
    and_zero_of_flag (TcpLayerArrive.has_syn sg.flags) hsyn'
  have htext : sg.text.val < 2 ^ 62 := Nat.lt_of_le_of_lt hseg.text_le (by omega)
  -- A FIN the allowance lets through stays untaken: the window is empty (`fin_zero_untaken`).
  have hfinZ : (sg.flags &&& arrive.FIN) = 0#u8 ∨
      (c6.recv.fin = false ∧ ¬ TcpLayerArrive.KeptFin c ∧ sg.text.val < 2 ^ 62) := by
    by_cases hff : (Flags.ofNat sg.flags.val).fin = true
    · exact Or.inr ⟨TcpLayerTopDataGeneralGoTextFin.fin_zero_untaken lwB lwE (h5st.takesText hest)
        (by rw [h5recv]; exact hrfin) hff hsyn' hbytes htext (by rw [h5recv]; exact hzero)
        stageMask (by rw [stageRing]; exact hwf) (by rw [stageRuns, h5recv]; exact hruns)
        (by rw [stageRing, h5recv]; exact hroom) (by rw [h5recv]; exact hle)
        (by rw [h5recv]; exact hedge) (by rw [stageRuns, h5recv]; exact hnot) noKept hc6,
        hnoKept, htext⟩
    · exact Or.inl (and_zero_of_flag (TcpLayerArrive.has_fin sg.flags) (by simpa using hff))
  obtain ⟨frame6, ge6, le6, edge6, -, -, -, -, -, -, -, -, deferred6, geometry6, backed6, -, mark6⟩ :=
    go_text_stage_any lwB lwE hm hest h5recv (h5st.takesText hest) stageRing stageRuns stageFin
      stageMask hwf hruns hroom hle hedge hrfin hsyn0 (hfinZ.imp_right Or.inl) hbytes hgeometry hc6
  have noFinKept6 : keptPeerFin c6 = none :=
    (keptPeerFin_none_iff c6).mpr (fun h => by
      have := h.2.2; rw [edge6] at this; have := h.2.1; omega)
  have hcl6 : c6.state ≠ .Closed := by
    have hst6 : TcpLayerTopDataGeneralGoTakesText.AckMove c.state c6.state := by
      rw [frame6]; exact h5st
    rcases hst6.takesText hest with e | e | e <;> rw [e] <;> intro hh <;> cases hh
  have hls6 : c6.state ≠ .Listen := by
    have hst6 : TcpLayerTopDataGeneralGoTakesText.AckMove c.state c6.state := by
      rw [frame6]; exact h5st
    rcases hst6.takesText hest with e | e | e <;> rw [e] <;> intro hh <;> cases hh
  obtain ⟨hrep, hc'eq, hkeptOwed, hfinOwes, -, hunsentOwes⟩ := htail hcl6
  have hc' : TcpLayerGoReply.AnsweredOutside c arv.segment c6 c' :=
    TcpLayerGoReplyOpen.go_answered_outside lwB lwE env hseg (ce' := false)
      (Or.inr ⟨hverd, rfl, hzw⟩) hrst hsyn hack hgo hrun hcl6 hls6 hout hc'eq hkeptOwed hfinOwes
      hunsentOwes
  refine ⟨c5, c6, hc6, hkeep, ⟨hseen, hwin, hset⟩, ?_, hrep,
    fun (h0 : rxInWin c arv.segment = true) => absurd (h0.symm.trans hout) (by decide),
    fun _ => hc'⟩
  intro x
  have hcg := rx_clauses_congr lwB lwE h5recv h5us h5cons stageFin stageRing stageRuns
    inc.agreed inc.proto (receivedStream (entries inc.log)).length
  have hrcv5 : RcvSyncAt lwE c5 inc.agreed inc.proto := hcg.1.mpr (hm.rcv_sync hft hnss)
  have hbuf5 : RecvBufAt lwB c5 inc.agreed inc.proto (receivedStream (entries inc.log)).length :=
    hcg.2.1.mpr (hm.recv_buf_bytes hft hnss)
  have hestL : TcpLayerTopDataGeneralGoTakesText.TextIss c →
      established inc.agreed (inc.proto ++ [.received x]) = true := by
    intro hkiss
    have hiu : c.send.iss.val < c.send.una.val := by
      have h1 := env.iss_le_una
      rcases Nat.lt_or_ge c.send.iss.val c.send.una.val with h | h
      · exact h
      · by_cases he : c.state = .Established
        · have heq : c.send.una = c.send.iss := UScalar.eq_of_val_eq (by omega)
          rcases hsui heq with h0 | h0 | h0 | h0 <;> rw [he] at h0 <;> cases h0
        · exact absurd (hkiss he) (by omega)
    have hsynA : (sndState inc.agreed inc.proto).synAcked = true := by
      have hss := hm.snd_sync hft (by have := env.una_le_max; omega)
      rw [hss.2.2.2.1]; exact decide_eq_true hiu
    unfold established
    obtain ⟨ps, hps⟩ := Option.isSome_iff_exists.mp env.peer_syn
    rw [TcpProtoSpec.Handshake.peerSyn_append hps, TcpProtoSpec.SendStream.sndState_synAcked_append _ _ _ hsynA]
    rfl
  have hzero5 : c5.recv.edge.val = c5.recv.next.val := by rw [h5recv]; exact hzero
  obtain ⟨hrq, hrcv6, hbuf6, hearly6, hpostF, hurg6⟩ : ReceiveQueueOk inc.agreed inc.proto x ∧
      RcvSyncAt lwE c6 inc.agreed (inc.proto ++ [.received x]) ∧
      RecvBufAt lwB c6 inc.agreed (inc.proto ++ [.received x])
        (receivedStream (entries inc.log)).length ∧
      RecvEarlyAt lwB lwE c6 inc.agreed (inc.proto ++ [.received x]) ∧
      (¬ TcpLayerArrive.KeptFin c → arv.segment.header.flags.fin = false →
        ArriveTextOpenPost lwB lwE c5 c6 sg bytes) ∧
      TcpLayerTopDataGeneralGoTextUrg.ArriveTextUrgentPost c5 c6 sg := by
    by_cases hff : arv.segment.header.flags.fin = true
    · -- the FIN untaken: the FIN-free run's row up to the ACK bit (`text_fin_zero`)
      have hfF : (Flags.ofNat sg.flags.val).fin = true := by rw [← hfl]; exact hff
      have hu6 : c6.recv.fin = false := by
        rcases hfinZ with h | h
        · rw [flag_false_of_and_zero (TcpLayerArrive.has_fin sg.flags) h] at hfF
          cases hfF
        · exact h.1
      obtain ⟨c0, -, post0, -, -, -, st0, -, rc0, -, -, rp0, us0⟩ :=
        arrive_text_untaken_twin lwB lwE (h5st.takesText hest) (by rw [h5recv]; exact hrfin)
          stageMask (by rw [stageRing]; exact hwf) (by rw [stageRuns, h5recv]; exact hruns)
          (by rw [stageRing, h5recv]; exact hroom) (by rw [h5recv]; exact hle)
          (by rw [h5recv]; exact hedge) (by rw [stageRuns, h5recv]; exact hnot) hsyn0 hbytes htext
          noKept hfF hc6 hu6
      have hq6 : x.d.queued = boardSeqs (boardOf (lwE.view c6.early.rows) c6.early.len) ++
          (keptPeerFin c6).toList := rfl
      have hnv : x.d.verdict ≠ .accept := by
        show rxVerd c arv.segment ≠ .accept; rw [hverd]; intro hh; cases hh
      have hrq := TcpLayerTopDataGeneralGoTextFin.text_fin_zero_queue lwB lwE (c := c5) (c' := c6)
        (x := x) (h5st.takesText hest) (by rw [h5recv]; exact hrfin) hseg hbytes hsyn hff hnv hq6
        hzero5 stageMask (by rw [stageRing]; exact hwf) (by rw [stageRuns, h5recv]; exact hruns)
        (by rw [stageRing, h5recv]; exact hroom) (by rw [h5recv]; exact hle)
        (by rw [h5recv]; exact hedge) (by rw [stageRuns, h5recv]; exact hnot) hrcv5 noKept hc6
      obtain ⟨r1, r2, r3⟩ := TcpLayerTopDataGeneralGoTextFin.text_fin_zero lwB lwE (c := c5)
        (c' := c6) (x := x) (h5st.takesText hest) (by rw [h5recv]; exact hrfin) hseg hbytes hsyn hff
        hnv (by show rxRcvNxt c = _; rw [h5recv]; rfl) hq6 env.peer_syn hzero5 stageMask
        (by rw [stageRing]; exact hwf) (by rw [stageRuns, h5recv]; exact hruns)
        (by rw [stageRing, h5recv]; exact hroom) (by rw [h5recv]; exact hle)
        (by rw [h5recv]; exact hedge) (by rw [stageRuns, h5recv]; exact hnot) hrcv5 hbuf5 noKept hc6
      exact ⟨hrq, r1, r2, r3, (fun _ h => by rw [hff] at h; cases h),
        urgentPost_of_twin (TcpLayerTopDataGeneralGoTextUrg.urgentPost_of_open post0) st0 rc0 us0
          rp0⟩
    have hff' : (Flags.ofNat sg.flags.val).fin = false := by rw [← hfl]; simpa using hff
    have hfin0 : (sg.flags &&& arrive.FIN) = 0#u8 :=
      and_zero_of_flag (TcpLayerArrive.has_fin sg.flags) hff'
    obtain ⟨c6', hc6', hpost, -⟩ := arrive_text_nofin_open_bytes_with_fin_frame lwB lwE c5 sg
      bytes (h5st.takesText hest) (by rw [h5recv]; exact hrfin) hsyn0 hfin0
      (by rw [stageRing]; exact hwf) (by rw [stageRuns, h5recv]; exact hruns)
      (by rw [stageRing, h5recv]; exact hroom) (by rw [h5recv]; exact hle)
      (by rw [h5recv]; exact hedge) (by rw [stageRuns, h5recv]; exact hnot) hbytes noKept
    rw [hc6] at hc6'
    obtain rfl := TcpLayerArrive.ok_inj hc6'
    obtain ⟨hrq, hrcv6, hbuf6, hearly6⟩ :=
      TcpLayerTopDataGeneralGoTextZero.text_open_zero_window lwB lwE (x := x) hpost
        (by rw [h5recv]; exact hrfin)
        (by show rxVerd c arv.segment ≠ .accept; rw [hverd]; intro hh; cases hh)
        (by show rxRcvNxt c = _; rw [h5recv]; rfl)
        (by
          rw [show x.d.queued = boardSeqs (boardOf (lwE.view c6.early.rows) c6.early.len) ++
            (keptPeerFin c6).toList from rfl, noFinKept6, Option.toList, List.append_nil]) env.peer_syn
        (by rw [stageRuns, h5recv]; exact hruns) hzero5 hrcv5 hbuf5
    exact ⟨hrq, hrcv6, hbuf6, hearly6, fun _ _ => hpost,
      TcpLayerTopDataGeneralGoTextUrg.urgentPost_of_open hpost⟩
  refine ⟨?_, hrcv6, hbuf6, hearly6, hestL, hpostF, hurg6, frame6, deferred6, geometry6, backed6, mark6⟩
  -- `RecvOk` of the decision.
  obtain ⟨ack, hack_l, -, -⟩ := go_ack_in_range lwB lwE env hgo
  have hU : 4294967296 ≤ c.send.una.val := by
    have := env.iss_lo; have := env.iss_le_una; rewrite [seq.CYCLE_eq] at *; simp at *; omega
  have hU2 : c.send.una.val < 2 ^ 62 := by
    have := env.una_le_max; have := env.max_lim; rw [seq.LIMIT_val] at this; omega
  obtain ⟨ack', hack'', hackv⟩ := TcpLayerAcceptable.ok_of_spec
    (TcpLayerAcceptable.lift_seq_spec c.send.una sg.ack hU2)
  rw [hack_l] at hack''
  obtain rfl := TcpLayerArrive.ok_inj hack''
  have hw : sg.ack.val < 4294967296 := by have := sg.ack.hBounds; simpa using this
  have hinside := TcpEffect.inside_of_go _ _ _ _ hgo hack_l
  have haa : ackAction true false (sndState inc.agreed inc.proto).una
      (sndState inc.agreed inc.proto).nxt (ackReach (tcpLocalConfigOf rb deviceMtu key) inc.agreed inc.proto)
      arv.segment.header.ack = .process := by
    rw [env.ackReach_eq rb key, env.snd_una, env.snd_nxt, hseg.ack]
    rw [ackAction_open_low _ _ _ _ hU env.una_le_max
      (by have := env.flight_le; have := env.una_le_max; omega) (TcpEffect.ackLow_le_una c)
      (by
        have h1 := TcpEffect.window_low_le_ackLow c
        have h2 : c.incarnation.send.max_window.val ≤ 1073725440 := env.max_window_le
        have h3 : c.send.una.val = c.incarnation.send.una.val := rfl
        omega) hw]
    rw [← hackv]
    exact ite_eq_left_of_eq_true _ _ (eq_true ⟨hinside.low, hinside.high⟩)
  have hzwx : x.d.rcvWnd = 0 ∧ x.seg.header.flags.syn = false ∧
      (x.seg.header.seq = x.d.rcvNxt ∨
        (x.seg.header.flags.ack = true ∧ x.seg.header.seq = x.d.rcvNxt + 1)) := by
    refine ⟨hzw.1, hsyn, ?_⟩
    rcases hzw.2 with ⟨h0, -⟩ | ⟨h0, h1⟩
    · exact Or.inl h0
    · exact Or.inr ⟨h1, h0⟩
  have hact : ActionOk net (tcpLocalConfigOf rb deviceMtu key) inc.agreed inc.proto x :=
    actionOk_synced rb key inc.agreed inc.proto x env.phase env.time_wait hv1 hv2
      (Or.inr (Or.inr hzwx))
      (TcpLayerPacedLog.throttled_process env.invalid_ack_sync env.clock_far rfl rb key)
      (synced_ack rb key inc.agreed inc.proto x _ env.phase hrst hsyn hack haa.symm (by simp [x, openRx]))
  exact recvOk_go rb key net env c.now.val bts arv hrecv rfl hdisc hv2 hrst hsyn hack ce hce
    hce_back (fun h0 => (hm.ecn_sync hft).2.2.1 h0 env.peer_syn) _ samp hact hrq (hsamp _)

#print axioms go_slice_recv_tail

end Slice
end TcpLayerTopDataGeneralGo
