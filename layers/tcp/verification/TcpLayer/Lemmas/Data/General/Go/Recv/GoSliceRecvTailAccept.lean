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
import TcpLayer.Lemmas.Close.Arrive.TextSpec.Frames
import TcpLayer.Lemmas.Close.Arrive.TextSpec.PendingFin
import TcpLayer.Lemmas.Close.Arrive.TextSpec.Text.Steps
import TcpLayer.Lemmas.Data.EarlyAbove
import TcpLayer.Lemmas.Data.General.Classify
import TcpLayer.Lemmas.Data.General.Go.Recv.GoSliceKeepsNoFin
import TcpLayer.Lemmas.Data.General.Go.Stage
import TcpLayer.Lemmas.Data.General.Go.TakesText.FinWait2UnaEqMax
import TcpLayer.Lemmas.Data.General.Go.Text.Fin.TextFinAccept
import TcpLayer.Lemmas.Data.General.Go.Text.Fin.TextFinZeroQueue
import TcpLayer.Lemmas.Data.General.Go.Text.GoTextStageAny
import TcpLayer.Lemmas.Data.General.Go.Text.GoTextStageFinUntaken
import TcpLayer.Lemmas.Data.General.Go.Text.KeptFinOff
import TcpLayer.Lemmas.Data.General.Go.Text.OffNext.ReceiveOffNextKeptFin
import TcpLayer.Lemmas.Data.General.Go.Text.Open.AdvancingAckJoinsRetainedFin
import TcpLayer.Lemmas.Data.General.Go.Text.Open.ReceiveFromPendingFinPrefix
import TcpLayer.Lemmas.Data.General.Go.Text.Recv.RxPayloadProcInc
import TcpLayer.Lemmas.Data.General.Go.Text.Spec.NeZeroOfFlag
import TcpLayer.Lemmas.Data.General.Go.Text.Urg
import TcpLayer.Lemmas.Data.General.OpenBranch.AogwGoTailShapeFull
import TcpLayer.Lemmas.Data.General.OpenBranch.TimestampTimerFrame
import TcpLayer.Lemmas.Data.General.Predicted.Spec
import TcpLayer.Lemmas.Data.General.Rx
import TcpLayer.Lemmas.Data.General.Rx.Action
import TcpLayer.Lemmas.Data.General.Rx.Bridge
import TcpLayer.Lemmas.Data.Proc.Text.ArriveTextNofinOpenBytesSpec
import TcpLayer.Lemmas.Data.Proc.Text.TakeTextNofinEarlyNonemptySpec
import TcpLayer.Lemmas.Data.Rfc.Rx.ValidTraceUntimedSnocReceived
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

/-- The slice of `GoStep` on an ESTABLISHED row before the peer's FIN, for
every receive geometry the tail keeps ESTABLISHED (`TailGeometry`): a
segment without RST, SYN or FIN, with ACK, acceptable (`rxVerd` is
`.accept`), whose ACK check answered `Go`. The run's text stage
(`arrive_text` from the row `c5` the ACK, Timestamps and ECN steps left)
gives the decision `.process` with the out-of-order positions `c6` holds
and, on a row that keeps the peer's FIN ahead of RCV.NXT, that FIN's
sequence number (`keptPeerFin`), the CE mark taken when ECN is on and RTT
sample `samp`; that decision meets `RecvOk`, `c6` meets the receive-side
clauses against the log with the arrival appended, and the run ends in `c'`
as `aogw_go_tail` reads it. A kept FIN reads the log's history
(`ValidTraceUntimed`). -/
theorem go_slice_recv_tail_accept (rb : Usize) (key : Std.Array U8 32#usize) (net : Network)
    (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {l : List (CallsEv Msg)} {nm : Nat} {c c2 c' : conn.Conn B E} {inc : Inc Msg}
    {rs : ReceiveState} {bts : Bytes} {arv : Arrival} {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    {reply : arrive.Reply}
    {Secret : Type} {cfgOf : Secret → LocalConfig} {secret : Secret} {traceNet : Network}
    {tolPpm : Nat}
    (env : OpenEnv lwB lwE c inc.agreed inc.proto rs)
    (hm : RowMatchesInc lwB lwE l nm c inc)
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
    (hce_back : arv.ce = true → c.agreed.ecn = .On → ce = true)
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
    (hfin : TcpLayerTopDataGeneralGoTakesText.FinUntaken c c' arv.segment) (hverd : rxVerd c arv.segment = .accept)
    -- the segment's octets
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length)
    (hdata : ∀ i, i < sg.text.val →
      arv.segment.data.getD i 0 = UInt8.ofNat (bytes.val.getD (sg.at.val + i) 0#u8).val)
    (samp : Option UInt32)
    (hsamp : ∀ q sample, samp = some sample →
      tsOkNow inc.agreed inc.proto = true ∧
      acksNew inc.agreed inc.proto (openRx c c.now.val bts arv .process (ce && ecnOn c) q samp) = true ∧
      ∃ v ∈ arv.segment.tsValues, rxTsVal c arv.segment = some v.1 ∧
        sample = (tcpLocalConfigOf rb key).tsValue net arv.segment.header.dstPort
          arv.segment.header.srcPort c.now.val - v.2) :
    ∃ c5 c6, arrive.Conn.arrive_text iR iM eR eM c5 sg bytes = ok c6 ∧
      StageKeep c c5 ∧
      (c5.has_rx_ack_window = true ∧ c5.last_rx_ack_window = sg.window ∧
        receiveSettings c5 = receiveSettings c) ∧
      (let x := openRx c c.now.val bts arv .process (ce && ecnOn c)
          (boardSeqs (boardOf (lwE.view c6.early.rows) c6.early.len) ++ (keptPeerFin c6).toList)
          samp;
        RecvOk net (tcpLocalConfigOf rb key) inc.agreed inc.proto x ∧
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
      (c6.state = .Closed → c' = c6) ∧
      (c6.state ≠ .Closed → ∃ u, conn.Conn.unsent iR iM eR eM c6 = ok u ∧
        c' = { c6 with owes := c6.owes || tailOwes c6 u }) := by
  have hB2 : c.recv.next.val < 2 ^ 62 := by have := env.next_lim; rw [seq.LIMIT_val] at this; exact this
  have hfl : arv.segment.header.flags = Flags.ofNat sg.flags.val := hseg.flags
  have hr' : (Flags.ofNat sg.flags.val).rst = false := by rw [← hfl]; exact hrst
  have hsyn' : (Flags.ofNat sg.flags.val).syn = false := by rw [← hfl]; exact hsyn
  have hack' : (Flags.ofNat sg.flags.val).ack = true := by rw [← hfl]; exact hack
  -- The verdict `.accept`: no missing TSopt, no PAWS rejection, in the window.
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
  have hv1 : rxVerd c arv.segment ≠ .rejectSendAck := by rw [hverd]; intro hh; cases hh
  have hv2 : rxVerd c arv.segment ≠ .dropMissingTs := by rw [hverd]; intro hh; cases hh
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
  -- The run after the ACK check.
  obtain ⟨L, W, isAcc, c3, c4, c5, c6, hL, hW, hacc, hc3, hc4a, hc4b, hc5a, hc5b, hc6, htail⟩ :=
    aogw_go_tail iR iM eR eM c sg bytes sack sack_len ce reply c' c2 hrun hr' hm' hpass hsyn'
      hack' hgo
  have hA : isAcc = true := hacc_true L W isAcc hL hW hacc
  obtain ⟨hkeep, hw1, hw2, hw3, -⟩ := go_stage_rx lwB lwE env hest hgo hkf1 hc3
    (hc4a hA) (fun hs => hc4b (fun _ => hs)) (hc5a hA) hc5b
  have ⟨h5recv, h5us, h5cons, h5st, _⟩ := hkeep
  obtain ⟨hrep, hcl, hncl⟩ := htail hA
  refine ⟨c5, c6, hc6, hkeep, ⟨hw1, hw2, hw3⟩, ?_, hrep, hcl, hncl⟩
  -- The text stage.
  have hft : HasFourTuple c.state := TcpLayerTopDataGeneralGoTakesText.TakesText.hasFourTuple hest
  have hnss : c.state ≠ .SynSent := by rcases hest with e | e | e <;> rw [e] <;> intro hh <;> cases hh
  have ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, stageRing, stageRuns, stageFin, _⟩ := hkeep
  have hcg := rx_clauses_congr lwB lwE h5recv h5us h5cons stageFin stageRing stageRuns
    inc.agreed inc.proto (receivedStream (entries inc.log)).length
  have hrcv5 : RcvSyncAt lwE c5 inc.agreed inc.proto := hcg.1.mpr (hm.rcv_sync hft hnss)
  have hbuf5 : RecvBufAt lwB c5 inc.agreed inc.proto (receivedStream (entries inc.log)).length :=
    hcg.2.1.mpr (hm.recv_buf_bytes hft hnss)
  have hearly5 : RecvEarlyAt lwB lwE c5 inc.agreed inc.proto :=
    hcg.2.2.mpr (hm.recv_early_bytes hft hnss)
  have hmin : min c.recv.edge.val
      (c.recv.next.val + ((lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val)) =
      c.recv.edge.val := by omega
  have hrunsMin := hruns
  rw [hmin] at hruns
  have hnot : ¬ inBoard (boardOf (lwE.view c.early.rows) c.early.len) c.recv.next.val :=
    TcpLayerTopDataEarlyAbove.not_inBoard_of_runs (hm.early_above_next hft)
  -- The log is synchronized (`phase_eq`): established, or the peer's SYN taken and our FIN sent
  -- (FIN-WAIT-1 at SND.UNA = ISS); the receive reads only that.
  have hsyncP := TcpLayerTopDataGeneralGoTextOpen.sync_of_takesText hm hest
  have hsyncAll := fun y => TcpLayerTopDataGeneralGoTextOpen.synchronized_after inc.agreed
    inc.proto y env.peer_syn hsyncP
  -- Established after the receive when our SYN is acknowledged.
  have hestAll : TcpLayerTopDataGeneralGoTakesText.TextIss c →
      ∀ y : Rx, established inc.agreed (inc.proto ++ [.received y]) = true := by
    intro hkiss y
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
    rw [TcpProtoSpec.Handshake.peerSyn_append hps,
      TcpProtoSpec.SendStream.sndState_synAcked_append _ _ _ hsynA]
    rfl
  have hsyn0 : (sg.flags &&& arrive.SYN) = 0#u8 :=
    and_zero_of_flag (TcpLayerArrive.has_syn sg.flags) hsyn'
  have hrecv6 : c'.recv = c6.recv := by
    by_cases hc : c6.state = .Closed
    · rw [hcl hc]
    · obtain ⟨u, -, h⟩ := hncl hc
      rw [h]
  have stageMask := go_stage_mask lwB lwE env hgo hc3 (hc4a hA) (fun hs => hc4b (fun _ => hs))
    (hc5a hA) hc5b
  obtain ⟨frame6, -, -, -, -, -, -, -, -, -, -, -, deferred6, geometry6, backed6, -, mark6⟩ := go_text_stage_any lwB lwE hm hest h5recv
    (h5st.takesText hest) stageRing stageRuns stageFin stageMask hwf hruns hroom hle hedge hrfin hsyn0
    (fin0_any hseg hfin hrecv6) hbytes
    hgeometry hc6
  have core :
      (let x := openRx c c.now.val bts arv .process (ce && ecnOn c)
          (boardSeqs (boardOf (lwE.view c6.early.rows) c6.early.len) ++ (keptPeerFin c6).toList)
          samp;
        ReceiveQueueOk inc.agreed inc.proto x ∧
        RcvSyncAt lwE c6 inc.agreed (inc.proto ++ [.received x]) ∧
        RecvBufAt lwB c6 inc.agreed (inc.proto ++ [.received x])
          (receivedStream (entries inc.log)).length ∧
        RecvEarlyAt lwB lwE c6 inc.agreed (inc.proto ++ [.received x]) ∧
        (¬ TcpLayerArrive.KeptFin c → arv.segment.header.flags.fin = false →
          ArriveTextOpenPost lwB lwE c5 c6 sg bytes) ∧
        TcpLayerTopDataGeneralGoTextUrg.ArriveTextUrgentPost c5 c6 sg) := by
    have state6 : c6.state = c5.state := by
      have h := congrArg (fun r : conn.Conn B E => r.state) frame6
      simpa using h
    have irs6 : c6.recv.irs = c5.recv.irs := by
      have h := congrArg (fun r : conn.Conn B E => r.recv.irs) frame6
      simpa using h
    by_cases hkf : TcpLayerArrive.KeptFin c ∧ arv.segment.header.flags.fin = true
    · -- A FIN the run leaves untaken on a row keeping one: no text at RCV.NXT, the FIN-free run
      -- then `hold_fin` (`TcpLayerTopDataGeneralGoTextKeptFinOff.arrive_text_kept_fin_off`).
      obtain ⟨kept, hfT⟩ := hkf
      have hu6 : c6.recv.fin = false := by
        rcases hfin with h | h
        · rw [hfT] at h; cases h
        · rw [← hrecv6]; exact h.1
      have hoffS : sg.text.val = 0 ∨ c.recv.next.val < TcpLayerAcceptable.lifted c.recv.next.val sg.seq.val ∨
          TcpLayerAcceptable.lifted c.recv.next.val sg.seq.val + sg.text.val ≤ c.recv.next.val := by
        rcases hfin with h | ⟨-, h | h⟩
        · rw [hfT] at h; cases h
        · exact absurd kept h
        · rw [← hseg.seq_toNat, hseg.text]; exact h
      have keptC5 : TcpLayerArrive.KeptFin c5 := by
        change c5.recv.next.val ≤ c5.recv_cold.early_fin.val ∧
          c5.recv_cold.early_fin.val < c5.recv.edge.val
        rw [h5recv, stageFin]
        exact kept
      have fresh5 : c5.recv.fin = false := by rw [h5recv]; exact hrfin
      have ring5 : RingWf lwB c5.recv_buffer := by rw [stageRing]; exact hwf
      have hfinF : (Flags.ofNat sg.flags.val).fin = true := by rw [← hfl]; exact hfT
      have hoffS5 : sg.text.val = 0 ∨ c5.recv.next.val < TcpLayerAcceptable.lifted c5.recv.next.val sg.seq.val ∨
          TcpLayerAcceptable.lifted c5.recv.next.val sg.seq.val + sg.text.val ≤ c5.recv.next.val := by rw [h5recv]; exact hoffS
      have hruns5 : RunsInv lwE c5.early c5.recv.next.val c5.recv.edge.val := by
        rw [stageRuns, h5recv]; exact hruns
      have hroom5 : c5.recv.edge.val - c5.recv.next.val ≤
          (lwB.view c5.recv_buffer.storage).length - c5.recv_buffer.len.val := by
        rw [stageRing, h5recv]; exact hroom
      have hnot5 : ¬ inBoard (boardOf (lwE.view c5.early.rows) c5.early.len) c5.recv.next.val := by
        rw [stageRuns, h5recv]; exact hnot
      have htextLt : sg.text.val < 2 ^ 62 := Nat.lt_of_le_of_lt hseg.text_le (by omega)
      obtain ⟨c0, h0, post0, koff0, -, hne, ao, finU, -, hfinv, hhold⟩ :=
        TcpLayerTopDataGeneralGoTextKeptFinOff.arrive_text_kept_fin_off lwB lwE c5 c6 sg bytes
          (h5st.takesText hest) fresh5 hfinF hsyn' stageMask ring5 hruns5 hroom5
          (by rw [h5recv]; exact hle) (by rw [h5recv]; exact hedge) hnot5 hbytes htextLt keptC5
          hoffS5 hc6 hu6
      obtain ⟨c0', h0', -, -, -, frame0, -, st0, -, rc0, -, -, rp0, us0⟩ :=
        TcpLayerTopDataGeneralGoTextKeptFinOff.arrive_text_kept_untaken_twin lwB lwE c5 c6 sg bytes
          (h5st.takesText hest) fresh5 hfinF hsyn' stageMask ring5 hruns5 hroom5
          (by rw [h5recv]; exact hle) (by rw [h5recv]; exact hedge) hnot5 hbytes htextLt keptC5
          hoffS5 hc6 hu6
      obtain rfl := TcpLayerArrive.ok_inj (h0.symm.trans h0')
      have offNext5 : c5.recv.next.val < TcpLayerAcceptable.lifted c5.recv.next.val sg.seq.val ∨ TcpLayerAcceptable.lifted c5.recv.next.val sg.seq.val + sg.text.val ≤ c5.recv.next.val := by
        rcases hoffS5 with h | h
        · rw [h] at hne ⊢; omega
        · exact h
      have queueHistory : ∀ before r after,
          inc.proto = before ++ .received r :: after → ReceiveQueueOk inc.agreed before r := by
        intro before r after historySplit
        have seen : (before, Event.received r) ∈ withPrefix inc.proto := by
          rw [historySplit, show before ++ .received r :: after = (before ++ [.received r]) ++ after by simp]
          apply TcpProtoSpec.SendStream.withPrefix_append_mem
          rw [TcpLayerTopDataRfcRx.withPrefix_snoc]
          exact List.mem_append_right _ List.mem_cons_self
        obtain ⟨_, _, _, _, _, _, _, _, _, _, events⟩ := history kept
        have valid : RecvOk traceNet (cfgOf secret) inc.agreed before r :=
          (events _ seen).2.2.2.2.2.2
        exact valid.2.2.2.2.2.1
      obtain ⟨backingRun, backingMember, backingEnd⟩ :=
        hm.kept_fin_backed hft (isSome_of_keptFin hrfin kept)
      have backing5 : ∃ run ∈ boardOf (lwE.view c5.early.rows) c5.early.len,
          run.2 = c5.recv_cold.early_fin.val :=
        ⟨backingRun, by rw [stageRuns]; exact backingMember, by rw [stageFin]; exact backingEnd⟩
      -- The consumed count: the FIN-free run's, which `hold_fin` keeps.
      have hpost0 := post0
      dsimp only [ArriveTextOpenPost] at hpost0
      obtain ⟨heq0, -, hcons1, hcons2, hsig, -, -, -⟩ := hpost0
      have irs0 : c0.recv.irs = c5.recv.irs := by rw [heq0]
      have bufCount := hbuf5.1
      have bufCursor := hbuf5.2.1
      have bufSignal := hbuf5.2.2.1
      have consumed0 : c0.recv_cold.urgent_signaled = true →
          c0.recv_cold.consumed.val = c0.recv.irs.val + 1 + (receivedStream (entries inc.log)).length := by
        intro hs
        rw [irs0]
        cases hu : (((TcpLayerTopCloseArriveFinTake.finFree sg).flags &&& arrive.URG) != 0#u8)
        · have hc := hcons2 hu
          rw [hsig, hu] at hs
          simp only [Bool.false_and, Bool.false_or] at hs
          rw [hc]
          exact bufSignal hs fresh5
        · rw [hcons1 hu]
          rw [fresh5] at bufCursor
          simp only [Bool.false_eq_true, ↓reduceIte, Nat.sub_zero] at bufCursor
          omega
      have consumedAt : c6.recv_cold.urgent_signaled = true →
          c6.recv_cold.consumed.val = c6.recv.irs.val + 1 + (receivedStream (entries inc.log)).length := by
        intro hs
        have hcons6 : c6.recv_cold.consumed = c0.recv_cold.consumed := by rw [frame0]
        rw [hcons6, rc0]
        exact consumed0 (by rw [← us0]; exact hs)
      intro x
      have hq := TcpLayerTopDataGeneralGoTextFin.text_kept_fin_queue lwB lwE (c := c5) (c' := c6)
        (x := x) (h5st.takesText hest) fresh5 hseg hbytes hsyn hfT
        (by show rxVerd c arv.segment = .accept; exact hverd) rfl
        (by show rxRcvNxt c = _; rw [h5recv]; rfl)
        (by show rxRcvWnd c = _; rw [h5recv]; rfl) rfl env.peer_syn queueHistory stageMask ring5
        hruns5 hroom5 (by rw [h5recv]; exact env.next_lo) (by rw [h5recv]; exact hle)
        (by rw [h5recv]; exact env.wnd_le) (by rw [h5recv]; exact hedge) hnot5 hrcv5 hearly5 keptC5
        backing5 hc6
      obtain ⟨sync, buffer, early⟩ := receive_kept_fin_hold lwB lwE (c := c5) (c0 := c0)
        (final := c6) (x := x) hseg hdata hsyn hfT
        (by show rxVerd c arv.segment = .accept; exact hverd) rfl
        (by show rxRcvNxt c = _; rw [h5recv]; rfl)
        (by show rxRcvWnd c = _; rw [h5recv]; rfl) env.peer_syn (hsyncAll x) fresh5 keptC5
        (by rw [h5recv]; exact env.next_lo) (by rw [h5recv]; exact env.wnd_le)
        (by rw [h5recv]; exact hedge) queueHistory hrcv5 hbuf5 hearly5 hruns5 hnot5 backing5
        offNext5 hne rfl post0 koff0 ao finU hfinv hhold consumedAt
      exact ⟨hq, sync, buffer, early, fun h _ => absurd kept h,
        urgentPost_of_twin (TcpLayerTopDataGeneralGoTextUrg.urgentPost_of_open post0) st0 rc0 us0
          rp0⟩
    have hfinKf : TcpLayerArrive.KeptFin c → arv.segment.header.flags.fin = false :=
      fun k => Bool.eq_false_iff.mpr (fun h => hkf ⟨k, h⟩)
    have hfinK0 : TcpLayerArrive.KeptFin c → (sg.flags &&& arrive.FIN) = 0#u8 := fun k =>
      and_zero_of_flag (TcpLayerArrive.has_fin sg.flags) (by rw [← hfl]; exact hfinKf k)
    rcases hgeometry with hnoKept | ⟨kept, position, textPosition, liftedStart, textStart,
      inOrder, hasText, cap⟩ | third | fourth
    · -- No retained FIN: the text stage takes the text in order and holds the rest.
      have noFinKept : keptPeerFin c = none := by
        exact (keptPeerFin_none_iff c).mpr (fun h => hnoKept (by
          unfold TcpLayerArrive.KeptFin
          exact ⟨h.2.1, h.2.2⟩))
      have noKept : ¬ TcpLayerArrive.KeptFin c5 := by
        change ¬ (c5.recv.next.val ≤ c5.recv_cold.early_fin.val ∧
          c5.recv_cold.early_fin.val < c5.recv.edge.val)
        rw [h5recv, stageFin]
        exact hnoKept
      by_cases hff : arv.segment.header.flags.fin = true
      · -- A FIN the run leaves untaken (RFC 9293 section 3.10.7.4, eighth check: at the receive
        -- edge, or not in order): the receive side is `text_fin_accept`'s, the urgent part the
        -- FIN-free run's (`arrive_text_untaken_twin`).
        have hu6 : c6.recv.fin = false := by
          rcases hfin with h | h
          · rw [hff] at h; cases h
          · rw [← hrecv6]; exact h.1
        obtain ⟨c0, -, post0, -, -, -, st0, -, rc0, -, -, rp0, us0⟩ :=
          arrive_text_untaken_twin lwB lwE (h5st.takesText hest) (by rw [h5recv]; exact hrfin)
            stageMask (by rw [stageRing]; exact hwf) (by rw [stageRuns, h5recv]; exact hruns)
            (by rw [stageRing, h5recv]; exact hroom) (by rw [h5recv]; exact hle)
            (by rw [h5recv]; exact hedge) (by rw [stageRuns, h5recv]; exact hnot) hsyn0 hbytes
            (Nat.lt_of_le_of_lt hseg.text_le (by omega)) noKept (by rw [← hfl]; exact hff) hc6 hu6
        intro x
        obtain ⟨hrq, hrcv6, hbuf6, hearly6⟩ :=
          TcpLayerTopDataGeneralGoTextFin.text_fin_accept lwB lwE (c := c5) (c' := c6) (x := x)
            (h5st.takesText hest) (by rw [h5recv]; exact hrfin) hseg hbytes hdata hsyn hff
            (by show rxVerd c arv.segment = .accept; exact hverd) rfl
            (by show rxRcvNxt c = _; rw [h5recv]; rfl)
            (by show rxRcvWnd c = _; rw [h5recv]; rfl) rfl env.peer_syn (hsyncAll x)
            stageMask
            (by rw [stageRing]; exact hwf) (by rw [stageRuns, h5recv]; exact hruns)
            (by rw [stageRing, h5recv]; exact hroom) (by rw [h5recv]; exact env.next_lo)
            (by rw [h5recv]; exact hle) (by rw [h5recv]; exact env.wnd_le)
            (by rw [h5recv]; exact hedge) (by rw [stageRuns, h5recv]; exact hnot) hrcv5 hbuf5
            hearly5 noKept hc6
        exact ⟨hrq, hrcv6, hbuf6, hearly6, (fun _ h => by rw [hff] at h; cases h),
          urgentPost_of_twin (TcpLayerTopDataGeneralGoTextUrg.urgentPost_of_open post0) st0 rc0 us0
            rp0⟩
      have hff' : arv.segment.header.flags.fin = false := by simpa using hff
      have hfin0 : (sg.flags &&& arrive.FIN) = 0#u8 :=
        and_zero_of_flag (TcpLayerArrive.has_fin sg.flags) (by rw [← hfl]; exact hff')
      -- The text stage keeps no FIN either (a FIN the eviction forgets is no FIN kept).
      have kept6 : keptPeerFin c6 = keptPeerFin c := by
        obtain ⟨c6', hc6', -, noKept6⟩ := arrive_text_nofin_open_bytes_with_fin_frame lwB lwE c5 sg
          bytes (h5st.takesText hest) (by rw [h5recv]; exact hrfin) hsyn0 hfin0
          (by rw [stageRing]; exact hwf) (by rw [stageRuns, h5recv]; exact hruns)
          (by rw [stageRing, h5recv]; exact hroom) (by rw [h5recv]; exact hle)
          (by rw [h5recv]; exact hedge) (by rw [stageRuns, h5recv]; exact hnot) hbytes noKept
        rw [hc6] at hc6'
        obtain rfl := TcpLayerArrive.ok_inj hc6'
        rw [noFinKept, keptPeerFin_none_iff]
        exact fun h => noKept6.1 ⟨h.2.1, h.2.2⟩
      rw [kept6, noFinKept]
      intro x
      obtain ⟨hrq, hrcv6, hbuf6, hearly6, hpost⟩ :=
        TcpLayerTopDataGeneralGoTextOpen.text_open_accept lwB lwE (c := c5) (x := x)
          (sg := sg) (sl := sg)
          (h5st.takesText hest) (by rw [h5recv]; exact hrfin) hseg rfl rfl
          (TcpLayerTopDataGeneralGoTextSpec.and_zero_of_flag (TcpLayerArrive.has_syn sg.flags)
            (by rw [← hseg.flags]; exact hsyn))
          (TcpLayerTopDataGeneralGoTextSpec.and_zero_of_flag (TcpLayerArrive.has_fin sg.flags)
            (by rw [← hseg.flags]; exact hff'))
          hbytes hdata hsyn (Or.inl hff')
          (by show rxVerd c arv.segment = .accept; exact hverd) rfl
          (by show rxRcvNxt c = _; rw [h5recv]; rfl)
          (by show rxRcvWnd c = _; rw [h5recv]; rfl) (List.append_nil _) env.peer_syn (hsyncAll x)
          (by rw [stageRing]; exact hwf) (by rw [stageRuns, h5recv]; exact hruns)
          (by rw [stageRing, h5recv]; exact hroom) (by rw [h5recv]; exact env.next_lo)
          (by rw [h5recv]; exact hle) (by rw [h5recv]; exact env.wnd_le)
          (by rw [h5recv]; exact hedge) (by rw [stageRuns, h5recv]; exact hnot) hrcv5 hbuf5 hearly5
          noKept hc6
      exact ⟨hrq, hrcv6, hbuf6, hearly6, fun _ _ => hpost,
        TcpLayerTopDataGeneralGoTextUrg.urgentPost_of_open hpost⟩
    · -- A retained FIN and in-order new text that stops before the FIN's run: the FIN stays
      -- pending and is queued with the held positions.
      have someFin : keptPeerFin c = some (UInt32.ofNat c.recv_cold.early_fin.val) := by
        rw [keptPeerFin, ite_eq_left ⟨hrfin, kept.1, kept.2⟩]
      have keptC5 : TcpLayerArrive.KeptFin c5 := by
        change c5.recv.next.val ≤ c5.recv_cold.early_fin.val ∧
          c5.recv_cold.early_fin.val < c5.recv.edge.val
        rw [h5recv, stageFin]
        exact kept
      have stops : TcpLayerTopCloseArriveTextSpec.CappedTextBeforeFinRun iR iM eR eM lwB lwE
          c5 sg textPosition := by
        unfold TcpLayerTopCloseArriveTextSpec.CappedTextBeforeFinRun at *
        rw [h5recv, stageRing, stageRuns, stageFin]
        exact cap
      have mask := go_stage_mask lwB lwE env hgo hc3 (hc4a hA) (fun hs => hc4b (fun _ => hs))
        (hc5a hA) hc5b
      obtain ⟨u, ustage, -, -, ufin, -, -, fin6, cold6, urgent6, reports6, -, -, backing, -⟩ :=
        TcpLayerTopCloseArriveTextSpec.arrive_text_inorder_urgent_keeps_pending_fin iR iM eR eM lwB lwE
          (h5st.takesText hest) mask (by rw [stageRing]; exact hwf)
          (by rw [stageRuns, h5recv, stageRing]; exact hrunsMin)
          (by rw [h5recv]; exact hrfin) keptC5 (by rw [h5recv]; exact hedge)
          (by rw [h5recv]; exact liftedStart) textStart (by rw [h5recv]; exact inOrder)
          (by rw [h5recv]; exact hasText) (hfinK0 kept) hbytes hc6 (Or.inr stops)
      obtain ⟨held, heldIn, heldFin, -⟩ := stops
      obtain ⟨short, -, native, -, -⟩ := backing ⟨held, heldIn, heldFin⟩
      -- The take stops short of the FIN: the text stage keeps it where it was.
      have kept6 : keptPeerFin c6 = keptPeerFin c := by
        have edge6 : c6.recv.edge = c.recv.edge := by
          have h := congrArg (fun r : conn.Conn B E => r.recv.edge) frame6
          simpa [h5recv] using h
        have efin6 : c6.recv_cold.early_fin = c.recv_cold.early_fin := by rw [cold6, ufin, stageFin]
        have below : c6.recv.next.val ≤ c6.recv_cold.early_fin.val := by
          rw [efin6]; rw [stageFin] at short; omega
        have inside : c6.recv_cold.early_fin.val < c6.recv.edge.val := by
          rw [efin6, edge6]; exact kept.2
        rw [someFin, keptPeerFin, ite_eq_left ⟨fin6, below, inside⟩, efin6]
      rw [kept6, someFin]
      intro x
      have ring5 : RingWf lwB c5.recv_buffer := by rw [stageRing]; exact hwf
      have bounded5 : c5.recv.next.val < 2 ^ 62 := by rw [h5recv]; exact hB2
      have fresh5 : c5.recv.fin = false := by rw [h5recv]; exact hrfin
      have consumedAt : c6.recv_cold.urgent_signaled = true →
          c6.recv_cold.consumed.val = c6.recv.irs.val + 1 + (receivedStream (entries inc.log)).length := by
        have hbuf := hm.recv_buf_bytes hft hnss
        have hnext : c.recv.next.val = c.recv.irs.val + 1 + rcvdData inc.agreed inc.proto := by
          simpa only [hrfin, Bool.false_eq_true, ↓reduceIte, Nat.sub_zero] using hbuf.2.1
        have hrcvd := hbuf.1
        obtain ⟨u', stage', -, -, -, -, -, -, consOn, consOff, signal, -, -⟩ :=
          TcpLayerTopDataProcText.arrive_urgent_stage_spec lwB c5 sg ring5 bounded5 fresh5
        obtain rfl := TcpLayerArrive.ok_inj (stage'.symm.trans ustage)
        intro signaled
        rw [cold6] at signaled ⊢
        rw [irs6, h5recv]
        by_cases on : ((sg.flags &&& arrive.URG) != 0#u8) = true
        · rw [consOn on, h5recv, stageRing]
          omega
        · have off : ((sg.flags &&& arrive.URG) != 0#u8) = false := Bool.eq_false_iff.mpr on
          rw [consOff off, h5cons]
          rw [signal] at signaled
          simp only [off, Bool.false_and, Bool.false_or] at signaled
          rw [h5us] at signaled
          exact hbuf.2.2.1 signaled hrfin
      have textLiftedNat :
          textPosition.val = TcpLayerAcceptable.lifted c.recv.next.val sg.seq.val := by
        obtain ⟨actual, lifting, positionValue⟩ := TcpLayerAcceptable.ok_of_spec
          (TcpLayerAcceptable.lift_seq_spec c.recv.next sg.seq hB2)
        rw [liftedStart] at lifting
        obtain rfl := TcpLayerArrive.ok_inj lifting
        have start : position + 0#u64 = ok textPosition := by
          simpa only [hsyn0, bne_self_eq_false, TcpLayerTopDataGeneralPredictedSpec.from_false]
            using textStart
        rw [TcpLayerArrive.add_ok _ _ _ start, show (0#u64).val = 0 by rfl, Nat.add_zero]
        exact positionValue
      have nativeC : TcpLayerTopCloseArriveTextSpec.PendingFinReceiveBytes iR iM eR eM lwB lwE
          c c6 sg bytes textPosition := by
        unfold TcpLayerTopCloseArriveTextSpec.PendingFinReceiveBytes at native ⊢
        rw [h5recv, stageRing, stageRuns] at native
        exact native
      obtain ⟨queueOk, sync, buffer, early⟩ :=
        TcpLayerTopDataGeneralGoTextOpen.pending_fin_receive_queue lwB lwE (bts := bts) env hm
          (history kept) hest hsyncP hseg hdata hsyn (hfinKf kept) hverd hrfin kept hroom textLiftedNat
          hrunsMin fin6 (by rw [stageFin] at short; exact short) nativeC
          (by rw [cold6, ufin, stageFin]) consumedAt (ce && ecnOn c) samp
      exact ⟨queueOk, sync, buffer, early, fun h _ => absurd kept h,
        TcpLayerTopDataGeneralGoTextUrg.urgentPost_of_stage lwB ring5 bounded5 fresh5 ustage state6
          irs6 urgent6 cold6 reports6⟩
    · -- A retained FIN and a segment without text at RCV.NXT: the row stays as it is and the
      -- FIN is queued with the held positions.
      have ring5 : RingWf lwB c5.recv_buffer := by rw [stageRing]; exact hwf
      have bounded5 : c5.recv.next.val < 2 ^ 62 := by rw [h5recv]; exact hB2
      have fresh5 : c5.recv.fin = false := by rw [h5recv]; exact hrfin
      obtain ⟨ustage, shape, efin, -⟩ := kept_fin_empty_text lwB h5recv (h5st.takesText hest)
        hle hedge hsyn0 (hfinK0 third.1) ring5 hrfin third hc6
      have n6 : c6.recv.next = c5.recv.next := by rw [shape]
      have e6 : c6.recv.edge = c5.recv.edge := by rw [shape]
      have f6 : c6.recv.fin = c5.recv.fin := by rw [shape]
      have ring6 : c6.recv_buffer = c5.recv_buffer := by rw [shape]
      have early6 : c6.early = c5.early := by rw [shape]
      have kept := third.1
      have someFin : keptPeerFin c = some (UInt32.ofNat c.recv_cold.early_fin.val) := by
        rw [keptPeerFin, ite_eq_left ⟨hrfin, kept.1, kept.2⟩]
      have kept6 : keptPeerFin c6 = keptPeerFin c := by
        unfold keptPeerFin
        rw [n6, e6, f6, efin, h5recv, stageFin]
      rw [kept6, someFin, early6]
      intro x
      have empty : arv.segment.data = [] := by
        have zero : sg.text.val = 0 := by
          have noText := third.2
          change ¬ 0 < sg.text.val at noText
          omega
        exact List.eq_nil_of_length_eq_zero (by rw [← hseg.text]; exact zero)
      obtain ⟨accepted, noPositions⟩ := TcpLayerTopDataGeneralGoTextOpen.empty_accept_taken
        (now := c.now.val) (bts := bts) (ceHonored := ce && ecnOn c)
        (queue := boardSeqs (boardOf (lwE.view c5.early.rows) c5.early.len) ++
          [UInt32.ofNat c.recv_cold.early_fin.val])
        (sample := samp) (a := inc.agreed) (p := inc.proto) hverd empty hsyn (hfinKf kept)
      obtain ⟨queueOk, sync, early, -, buffer⟩ :=
        TcpLayerTopDataGeneralGoTextOpen.retained_fin_queue_without_new_positions env hm hest
          (history kept) hrfin kept hruns h5recv stageRing stageRuns stageFin accepted (hfinKf kept)
          noPositions rfl
          (fun y => by
            show y ∈ _ ++ [_] ↔ _
            rw [stageRuns, List.mem_append, List.mem_singleton])
      -- The urgent step moved RCV.UP and the urgent bookkeeping only: the queue, the
      -- held text and the ring read as on `c5`; the consumed count is the arm's.
      have consumedAt : c6.recv_cold.urgent_signaled = true →
          c6.recv_cold.consumed.val = c6.recv.irs.val + 1 + (receivedStream (entries inc.log)).length := by
        have hbuf := hm.recv_buf_bytes hft hnss
        have hnext : c.recv.next.val = c.recv.irs.val + 1 + rcvdData inc.agreed inc.proto := by
          simpa only [hrfin, Bool.false_eq_true, ↓reduceIte, Nat.sub_zero] using hbuf.2.1
        have hrcvd := hbuf.1
        obtain ⟨u', stage', -, -, -, -, -, -, consOn, consOff, signal, -, -⟩ :=
          TcpLayerTopDataProcText.arrive_urgent_stage_spec lwB c5 sg ring5 bounded5 fresh5
        obtain rfl := TcpLayerArrive.ok_inj (stage'.symm.trans ustage)
        intro signaled
        rw [irs6, h5recv]
        by_cases on : ((sg.flags &&& arrive.URG) != 0#u8) = true
        · rw [consOn on, h5recv, stageRing]
          omega
        · have off : ((sg.flags &&& arrive.URG) != 0#u8) = false := Bool.eq_false_iff.mpr on
          rw [consOff off, h5cons]
          rw [signal] at signaled
          simp only [off, Bool.false_and, Bool.false_or] at signaled
          rw [h5us] at signaled
          exact hbuf.2.2.1 signaled hrfin
      have congr6 := rx_sync_early_congr lwB lwE n6 e6 f6 irs6 efin ring6 early6 inc.agreed
        (inc.proto ++ [.received x])
      have buffer6 : RecvBufAt lwB c6 inc.agreed (inc.proto ++ [.received x])
          (receivedStream (entries inc.log)).length := by
        unfold RecvBufAt at buffer ⊢
        obtain ⟨b1, b2, -, b4⟩ := buffer
        refine ⟨by rw [ring6, stageRing]; exact b1, by rw [n6, f6, irs6, h5recv]; exact b2,
          fun signaled _ => consumedAt signaled, ?_⟩
        rw [ring6, stageRing]
        exact b4
      exact ⟨queueOk, congr6.1.mpr sync, buffer6, congr6.2.mpr early, fun h _ => absurd kept h,
        TcpLayerTopDataGeneralGoTextUrg.urgentPost_of_stage lwB ring5 bounded5 fresh5 ustage state6
          irs6 rfl rfl rfl⟩
    · -- A retained FIN and text off RCV.NXT: RCV.NXT stays, the text is held below the FIN or
      -- not at all, and the FIN stays with its run or is forgotten (`receive_off_next_kept_fin`).
      obtain ⟨kept, -, off⟩ := fourth
      have keptC5 : TcpLayerArrive.KeptFin c5 := by
        change c5.recv.next.val ≤ c5.recv_cold.early_fin.val ∧
          c5.recv_cold.early_fin.val < c5.recv.edge.val
        rw [h5recv, stageFin]
        exact kept
      obtain ⟨c6', hc6', hpost, -, offPost, -⟩ :=
        TcpLayerTopDataProcText.arrive_text_open_bytes_marker lwB lwE c5 sg bytes
          (h5st.takesText hest) (by rw [h5recv]; exact hrfin) hsyn0 (hfinK0 kept)
          (by rw [stageRing]; exact hwf) (by rw [stageRuns, h5recv]; exact hruns)
          (by rw [stageRing, h5recv]; exact hroom) (by rw [h5recv]; exact hle)
          (by rw [h5recv]; exact hedge) (by rw [stageRuns, h5recv]; exact hnot) hbytes
          (Or.inr (by rw [h5recv]; exact off))
      rw [hc6] at hc6'
      obtain rfl := TcpLayerArrive.ok_inj hc6'
      obtain ⟨n6, -, -, marker6, newBelow, -⟩ := offPost keptC5
      have hpost0 := hpost
      dsimp only [ArriveTextOpenPost] at hpost
      obtain ⟨heq, -, hcons1, hcons2, hsig, -, -, htake⟩ := hpost
      have hlen' := htake.length
      have hruns' := htake.runs
      have hb1sub := htake.retained
      have hold := htake.old_bytes
      have hb1bytes := htake.queued_bytes
      dsimp only at hlen' hruns' hb1sub hold hb1bytes
      have edge6 : c6.recv.edge = c5.recv.edge := by rw [heq]
      have fin6 : c6.recv.fin = c5.recv.fin := by rw [heq]
      have len6 : c6.recv_buffer.len = c5.recv_buffer.len := by
        apply UScalar.eq_of_val_eq
        rw [hlen', n6]
        simp
      have queueHistory : ∀ before r after,
          inc.proto = before ++ .received r :: after → ReceiveQueueOk inc.agreed before r := by
        intro before r after historySplit
        have seen : (before, Event.received r) ∈ withPrefix inc.proto := by
          rw [historySplit, show before ++ .received r :: after = (before ++ [.received r]) ++ after by simp]
          apply TcpProtoSpec.SendStream.withPrefix_append_mem
          rw [TcpLayerTopDataRfcRx.withPrefix_snoc]
          exact List.mem_append_right _ List.mem_cons_self
        obtain ⟨_, _, _, _, _, _, _, _, _, _, events⟩ := history kept
        have valid : RecvOk traceNet (cfgOf secret) inc.agreed before r :=
          (events _ seen).2.2.2.2.2.2
        exact valid.2.2.2.2.2.1
      obtain ⟨backingRun, backingMember, backingEnd⟩ :=
        hm.kept_fin_backed hft (isSome_of_keptFin hrfin kept)
      have bufCount := hbuf5.1
      have bufCursor := hbuf5.2.1
      have bufSignal := hbuf5.2.2.1
      have fresh5 : c5.recv.fin = false := by rw [h5recv]; exact hrfin
      have consumedAt : c6.recv_cold.urgent_signaled = true →
          c6.recv_cold.consumed.val = c6.recv.irs.val + 1 + (receivedStream (entries inc.log)).length := by
        intro hs
        rw [irs6]
        cases hu : ((sg.flags &&& arrive.URG) != 0#u8)
        · have hc := hcons2 hu
          rw [hsig, hu] at hs
          simp only [Bool.false_and, Bool.false_or] at hs
          rw [hc]
          exact bufSignal hs fresh5
        · rw [hcons1 hu]
          rw [fresh5] at bufCursor
          simp only [Bool.false_eq_true, ↓reduceIte, Nat.sub_zero] at bufCursor
          omega
      intro x
      obtain ⟨queueOk, sync, buffer, early⟩ :=
        TcpLayerTopDataGeneralGoTextOffNext.receive_off_next_kept_fin lwB lwE (c := c5) (final := c6)
          (x := x) (sg := sg) hseg hdata hsyn (hfinKf kept)
          (by show rxVerd c arv.segment = .accept; exact hverd) rfl
          (by show rxRcvNxt c = _; rw [h5recv]; rfl)
          (by show rxRcvWnd c = _; rw [h5recv]; rfl) env.peer_syn (hsyncAll x) fresh5 keptC5
          (by rw [h5recv]; exact env.next_lo) (by rw [h5recv]; exact env.wnd_le)
          (by rw [h5recv]; exact hedge) queueHistory hrcv5 hbuf5 hearly5
          (by rw [stageRuns, h5recv]; exact hruns) (by rw [stageRuns, h5recv]; exact hnot)
          ⟨backingRun, by rw [stageRuns]; exact backingMember, by rw [stageFin]; exact backingEnd⟩
          (by rw [h5recv]; exact off) rfl n6 edge6 irs6 fin6 len6
          (by rw [← n6]; exact hruns') marker6 hb1sub newBelow hold hb1bytes consumedAt
      exact ⟨queueOk, sync, buffer, early, fun h _ => absurd kept h,
        TcpLayerTopDataGeneralGoTextUrg.urgentPost_of_open hpost0⟩
  intro x
  obtain ⟨hrq, hrcv6, hbuf6, hearly6, hpost, hurgent⟩ := core
  refine ⟨?_, hrcv6, hbuf6, hearly6, fun hkiss => hestAll hkiss x, hpost, hurgent, frame6, deferred6, geometry6, backed6, mark6⟩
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
      (sndState inc.agreed inc.proto).nxt (ackReach (tcpLocalConfigOf rb key) inc.agreed inc.proto)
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
  have hact : ActionOk (tcpLocalConfigOf rb key) inc.agreed inc.proto x :=
    actionOk_synced rb key inc.agreed inc.proto x env.phase env.time_wait hv1 hv2
      (Or.inr (Or.inl hin))
      (synced_ack rb key inc.agreed inc.proto x _ env.phase hrst hsyn hack haa.symm)
  exact recvOk_go rb key net env c.now.val bts arv hrecv rfl hdisc hv2 hrst hsyn hack ce hce
    (fun h0 _ => hce_back h0) (fun h0 => (hm.ecn_sync hft).2.2.1 h0 env.peer_syn) _ samp hact hrq (hsamp _)

#print axioms go_slice_recv_tail_accept

end Slice
end TcpLayerTopDataGeneralGo
