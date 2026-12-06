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
import TcpLayer.Lemmas.Close.Arrive.TextSpec.Text.Steps
import TcpLayer.Lemmas.Data.EarlyAbove
import TcpLayer.Lemmas.Data.General.Classify
import TcpLayer.Lemmas.Data.General.Go.Recv.GoSliceKeepsNoFin
import TcpLayer.Lemmas.Data.General.Go.Recv.GoSliceRecvTailAccept
import TcpLayer.Lemmas.Data.General.Go.Stage
import TcpLayer.Lemmas.Data.General.Go.TakesText.FinWait2UnaEqMax
import TcpLayer.Lemmas.Data.General.Go.Text.GoTextStageFinUntaken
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

/-- The slice of `GoStep` on an ESTABLISHED row before the peer's FIN: a
segment without RST, SYN or FIN, with ACK, acceptable (`rxVerd` is
`.accept`), whose ACK check answered `Go`. The run's text stage
(`arrive_text` from the row `c5` the ACK, Timestamps and ECN steps left)
gives the decision `.process` with the out-of-order positions `c6` holds,
the CE mark taken when ECN is on and RTT sample `samp`; that decision meets
`RecvOk`, `c6` meets the receive-side clauses against the log with the
arrival appended, and the run ends in `c'` as `aogw_go_tail` reads it.
The case without a retained FIN of `go_slice_recv_tail`. -/
theorem go_slice_recv (rb : Usize) (key : Std.Array U8 32#usize) (net : Network)
    (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {l : List (CallsEv Msg)} {nm : Nat} {c c2 c' : conn.Conn B E} {inc : Inc Msg}
    {rs : ReceiveState} {bts : Bytes} {arv : Arrival} {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    {reply : arrive.Reply}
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
    (hest : c.state = .Established) (hrfin : c.recv.fin = false)
    (hnoKept : ¬ TcpLayerArrive.KeptFin c)
    (hfin0 : arv.segment.header.flags.fin = false) (hverd : rxVerd c arv.segment = .accept)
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
          (boardSeqs (boardOf (lwE.view c6.early.rows) c6.early.len)) samp;
        RecvOk net (tcpLocalConfigOf rb key) inc.agreed inc.proto x ∧
        RcvSyncAt lwE c6 inc.agreed (inc.proto ++ [.received x]) ∧
        RecvBufAt lwB c6 inc.agreed (inc.proto ++ [.received x])
          (receivedStream (entries inc.log)).length ∧
        RecvEarlyAt lwB lwE c6 inc.agreed (inc.proto ++ [.received x]) ∧
        established inc.agreed (inc.proto ++ [.received x]) = true ∧
        ArriveTextOpenPost lwB lwE c5 c6 sg bytes) ∧
      reply = .None ∧
      (c6.state = .Closed → c' = c6) ∧
      (c6.state ≠ .Closed → ∃ u, conn.Conn.unsent iR iM eR eM c6 = ok u ∧
        c' = { c6 with owes := c6.owes || tailOwes c6 u }) := by
  have hfin : TcpLayerTopDataGeneralGoTakesText.FinUntaken c c' arv.segment :=
    TcpLayerTopDataGeneralGoTakesText.FinUntaken.of_false hfin0
  have hkiss : TcpLayerTopDataGeneralGoTakesText.TextIss c := fun hn => absurd hest hn
  obtain ⟨c5, c6, hc6, hkeep, hwindow, hx, hrep, hcl, hncl⟩ :=
    go_slice_recv_tail_accept rb key net lwB lwE (Secret := Unit)
      (cfgOf := fun _ => tcpLocalConfigOf rb key) (secret := ()) (traceNet := net) (tolPpm := 0)
      env hm hwf hruns hroom hle hedge hrecv hseg hdisc hce hce_back hrst hsyn hack hgo hrun hsui
      (Or.inl hest) (TcpLayerTopDataGeneralGoTakesText.TextAckKept.of_established hest) hrfin (Or.inl hnoKept) (fun k => absurd k hnoKept) hfin hverd hbytes hdata samp hsamp
  have noFinKept6 : keptPeerFin c6 = none :=
    text_keeps_no_fin lwB lwE hm hkeep (TcpLayerTopDataGeneralGoTakesText.TakesText.of_established hest)
      hwf hruns hroom hle hedge hseg hsyn hfin0 hrfin hbytes hnoKept hc6
  rw [noFinKept6] at hx
  simp only [Option.toList, List.append_nil] at hx
  refine ⟨c5, c6, hc6, hkeep, hwindow, ?_, hrep, hcl, hncl⟩
  intro x
  obtain ⟨r1, r2, r3, r4, r5, r6, -, -⟩ := hx
  exact ⟨r1, r2, r3, r4, r5 hkiss, r6 hnoKept hfin0⟩

/-- The zero-window ACK on the ESTABLISHED slice before the peer's FIN (RFC
9293 section 3.10.7.4, first check: "If the RCV.WND is zero, no segments will
be acceptable, but special allowance should be made to accept valid ACKs, URGs,
and RSTs"): the verdict is `.outsideWindow` and the allowance holds (`hzw`, what
`ActionOk` forces on that verdict). The run skips `note_timestamp` and the CE
mark (RFC 3168 section 6.1.5: "the TCP data receiver SHOULD ignore the CE
codepoint on out-of-window packets"), so the decision is processed with the CE
mark not taken; `arrive_text` takes nothing
(`TcpLayerTopDataGeneralGoTextZero.text_open_zero_window`), and the run ends in
the text stage's row with an ACK owed and `owes` raised
(`aogw_go_tail_shape`). The final row keeps the agreement the ACK check left and
its ECN state but for the CWR step (`tailEcn`). -/
theorem go_slice_recv_zero_window (rb : Usize) (key : Std.Array U8 32#usize) (net : Network)
    (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {l : List (CallsEv Msg)} {nm : Nat} {c c2 c' : conn.Conn B E} {inc : Inc Msg}
    {rs : ReceiveState} {bts : Bytes} {arv : Arrival} {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    {reply : arrive.Reply}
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
    (hrst : arv.segment.header.flags.rst = false) (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true)
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with iR iM eR eM c sg bytes sack sack_len ce =
      ok (reply, c'))
    -- the slice
    (hsui : c.send.una = c.send.iss →
      c.state = .SynSent ∨ c.state = .SynReceived ∨ c.state = .FinWait1 ∨ c.state = .Closing)
    (hest : c.state = .Established) (hrfin : c.recv.fin = false)
    (hnoKept : ¬ TcpLayerArrive.KeptFin c)
    (hfin0 : arv.segment.header.flags.fin = false)
    (hverd : rxVerd c arv.segment = .outsideWindow)
    (hzw : rxRcvWnd c = 0 ∧
      ((arv.segment.header.seq = rxRcvNxt c ∧
          (arv.segment.header.flags.ack = true ∨ arv.segment.header.flags.urg = true)) ∨
       (arv.segment.header.seq = rxRcvNxt c + 1 ∧ arv.segment.header.flags.ack = true)))
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length)
    (samp : Option UInt32)
    (hsamp : ∀ q sample, samp = some sample →
      tsOkNow inc.agreed inc.proto = true ∧
      acksNew inc.agreed inc.proto (openRx c c.now.val bts arv .process false q samp) = true ∧
      ∃ v ∈ arv.segment.tsValues, rxTsVal c arv.segment = some v.1 ∧
        sample = (tcpLocalConfigOf rb key).tsValue net arv.segment.header.dstPort
          arv.segment.header.srcPort c.now.val - v.2) :
    ∃ c5 c6, arrive.Conn.arrive_text iR iM eR eM c5 sg bytes = ok c6 ∧
      StageKeep c c5 ∧
      (c5.has_rx_ack_window = true ∧ c5.last_rx_ack_window = sg.window ∧
        receiveSettings c5 = receiveSettings c) ∧
      (let x := openRx c c.now.val bts arv .process false
          (boardSeqs (boardOf (lwE.view c6.early.rows) c6.early.len)) samp;
        RecvOk net (tcpLocalConfigOf rb key) inc.agreed inc.proto x ∧
        RcvSyncAt lwE c6 inc.agreed (inc.proto ++ [.received x]) ∧
        RecvBufAt lwB c6 inc.agreed (inc.proto ++ [.received x])
          (receivedStream (entries inc.log)).length ∧
        RecvEarlyAt lwB lwE c6 inc.agreed (inc.proto ++ [.received x]) ∧
        established inc.agreed (inc.proto ++ [.received x]) = true ∧
        ArriveTextOpenPost lwB lwE c5 c6 sg bytes) ∧
      reply = .None ∧
      c' = { c6 with incarnation.ack_owed := true, owes := true } ∧
      c'.agreed = c2.agreed ∧ c'.ecn = tailEcn c2 sg := by
  have hB2 : c.recv.next.val < 2 ^ 62 := by have := env.next_lim; rw [seq.LIMIT_val] at this; exact this
  have hfl : arv.segment.header.flags = Flags.ofNat sg.flags.val := hseg.flags
  have hr' : (Flags.ofNat sg.flags.val).rst = false := by rw [← hfl]; exact hrst
  have hsyn' : (Flags.ofNat sg.flags.val).syn = false := by rw [← hfl]; exact hsyn
  have hack' : (Flags.ofNat sg.flags.val).ack = true := by rw [← hfl]; exact hack
  -- The verdict `.outsideWindow`: no missing TSopt, no PAWS rejection, outside the window.
  have hmiss : rxMissing c arv.segment = false := by
    cases h0 : rxMissing c arv.segment
    · rfl
    · simp [rxVerd, h0] at hverd
  have hrej : rxPawsRej c arv.segment = false := by
    cases h0 : rxPawsRej c arv.segment
    · rfl
    · simp [rxVerd, hmiss, h0] at hverd
  have hout : rxInWin c arv.segment = false := by
    cases h0 : rxInWin c arv.segment
    · rfl
    · simp [rxVerd, hmiss, hrej, h0] at hverd
  have hv1 : rxVerd c arv.segment ≠ .rejectSendAck := by rw [hverd]; intro hh; cases hh
  have hv2 : rxVerd c arv.segment ≠ .dropMissingTs := by rw [hverd]; intro hh; cases hh
  have hm' : missingStamp c sg = false := by rw [missingStamp_eq c hseg hrst]; exact hmiss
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
    aogw_go_tail_shape iR iM eR eM c sg bytes sack sack_len ce reply c' c2 hrun hr' hm' hpass
      hsyn' hack' hgo
  have hA : isAcc = false := hacc_false L W isAcc hL hW hacc
  have hc43 : c4 = c3 := hc4b (fun h => by rw [hA] at h; cases h)
  subst hc43
  have hc5 : c5 = { c4 with incarnation.ecn := tailEcn c4 sg } :=
    hc5b (fun h => by rw [hA] at h; cases h)
  obtain ⟨hkeep, hseen, hwin, hset, -, hagr5, hecn5⟩ :=
    go_stage_rx_untaken lwB lwE env (Or.inl hest) hgo
      (TcpLayerTopDataGeneralGoTakesText.TextAckKept.of_established hest) hc3 hc5
  have ⟨h5recv, h5us, h5cons, h5st, _⟩ := hkeep
  have ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, stageRing, stageRuns, stageFin, _⟩ := hkeep
  -- The text stage takes nothing.
  have noKept : ¬ TcpLayerArrive.KeptFin c5 := by
    change ¬ (c5.recv.next.val ≤ c5.recv_cold.early_fin.val ∧ c5.recv_cold.early_fin.val < c5.recv.edge.val)
    rw [h5recv, stageFin]
    exact hnoKept
  have hmin : min c.recv.edge.val
      (c.recv.next.val + ((lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val)) =
      c.recv.edge.val := by omega
  rw [hmin] at hruns
  have hft : HasFourTuple c.state := by rw [hest]; trivial
  have hnss : c.state ≠ .SynSent := by rw [hest]; intro hh; cases hh
  have hnot : ¬ inBoard (boardOf (lwE.view c.early.rows) c.early.len) c.recv.next.val :=
    TcpLayerTopDataEarlyAbove.not_inBoard_of_runs (hm.early_above_next hft)
  have hsyn0 : (sg.flags &&& arrive.SYN) = 0#u8 :=
    and_zero_of_flag (TcpLayerArrive.has_syn sg.flags) hsyn'
  have hfin0 : (sg.flags &&& arrive.FIN) = 0#u8 :=
    and_zero_of_flag (TcpLayerArrive.has_fin sg.flags) (by rw [← hfl]; exact hfin0)
  obtain ⟨c6', hc6', hpost, -⟩ := arrive_text_nofin_open_bytes_with_fin_frame lwB lwE c5 sg bytes
    (h5st.takesText (Or.inl hest)) (by rw [h5recv]; exact hrfin) hsyn0 hfin0 (by rw [stageRing]; exact hwf)
    (by rw [stageRuns, h5recv]; exact hruns) (by rw [stageRing, h5recv]; exact hroom)
    (by rw [h5recv]; exact hle) (by rw [h5recv]; exact hedge)
    (by rw [stageRuns, h5recv]; exact hnot) hbytes noKept
  rw [hc6] at hc6'
  obtain rfl := TcpLayerArrive.ok_inj hc6'
  have hcl6 : c6.state ≠ .Closed := by
    have hpost' := hpost
    dsimp only [ArriveTextOpenPost] at hpost'
    have hst6 : c6.state = .Established := by rw [hpost'.1]; exact (h5st.eq_of_ne (by rw [hest]; intro e; cases e)).trans hest
    rw [hst6]; intro hh; cases hh
  obtain ⟨hrep, hc'eq, -, -, hacked, -⟩ := htail hcl6
  obtain ⟨hao, hows⟩ := hacked hA
  have hc' : c' = { c6 with incarnation.ack_owed := true, owes := true } := by
    have h := hc'eq
    rw [hao, hows] at h
    exact h
  have hagr6 : c6.agreed = c5.agreed ∧ c6.ecn = c5.ecn := by
    have hpost' := hpost
    dsimp only [ArriveTextOpenPost] at hpost'
    rw [hpost'.1]; exact ⟨rfl, rfl⟩
  refine ⟨c5, c6, hc6, hkeep, ⟨hseen, hwin, hset⟩, ?_, hrep, hc',
    by rw [hc']; exact hagr6.1.trans hagr5, by rw [hc']; exact hagr6.2.trans hecn5⟩
  intro x
  have hcg := rx_clauses_congr lwB lwE h5recv h5us h5cons stageFin stageRing stageRuns
    inc.agreed inc.proto (receivedStream (entries inc.log)).length
  have hrcv5 : RcvSyncAt lwE c5 inc.agreed inc.proto := hcg.1.mpr (hm.rcv_sync hft hnss)
  have hbuf5 : RecvBufAt lwB c5 inc.agreed inc.proto (receivedStream (entries inc.log)).length :=
    hcg.2.1.mpr (hm.recv_buf_bytes hft hnss)
  have hiu : c.send.iss.val < c.send.una.val := by
    have h1 := env.iss_le_una
    rcases Nat.lt_or_ge c.send.iss.val c.send.una.val with h | h
    · exact h
    · have heq : c.send.una = c.send.iss := UScalar.eq_of_val_eq (by omega)
      rcases hsui heq with h0 | h0 | h0 | h0 <;> rw [hest] at h0 <;> cases h0
  have hsynA : (sndState inc.agreed inc.proto).synAcked = true := by
    have hss := hm.snd_sync hft (by have := env.una_le_max; omega)
    rw [hss.2.2.2.1]; exact decide_eq_true hiu
  have hestL : established inc.agreed (inc.proto ++ [.received x]) = true := by
    unfold established
    obtain ⟨ps, hps⟩ := Option.isSome_iff_exists.mp env.peer_syn
    rw [TcpProtoSpec.Handshake.peerSyn_append hps, TcpProtoSpec.SendStream.sndState_synAcked_append _ _ _ hsynA]
    rfl
  have hzero : c5.recv.edge.val = c5.recv.next.val := by
    have h := hzw.1
    unfold rxRcvWnd at h
    rw [h5recv]; omega
  obtain ⟨hrq, hrcv6, hbuf6, hearly6⟩ :=
    TcpLayerTopDataGeneralGoTextZero.text_open_zero_window lwB lwE (x := x) hpost
      (by rw [h5recv]; exact hrfin)
      (by show rxVerd c arv.segment ≠ .accept; rw [hverd]; intro hh; cases hh)
      (by show rxRcvNxt c = _; rw [h5recv]; rfl) rfl env.peer_syn
      (by rw [stageRuns, h5recv]; exact hruns) hzero hrcv5 hbuf5
  refine ⟨?_, hrcv6, hbuf6, hearly6, hestL, hpost⟩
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
  have hzwx : x.d.rcvWnd = 0 ∧ x.seg.header.flags.syn = false ∧
      (x.seg.header.seq = x.d.rcvNxt ∨
        (x.seg.header.flags.ack = true ∧ x.seg.header.seq = x.d.rcvNxt + 1)) := by
    refine ⟨hzw.1, hsyn, ?_⟩
    rcases hzw.2 with ⟨h0, -⟩ | ⟨h0, h1⟩
    · exact Or.inl h0
    · exact Or.inr ⟨h1, h0⟩
  have hact : ActionOk (tcpLocalConfigOf rb key) inc.agreed inc.proto x :=
    actionOk_synced rb key inc.agreed inc.proto x env.phase env.time_wait hv1 hv2
      (Or.inr (Or.inr hzwx))
      (synced_ack rb key inc.agreed inc.proto x _ env.phase hrst hsyn hack haa.symm)
  exact recvOk_go rb key net env c.now.val bts arv hrecv rfl hdisc hv2 hrst hsyn hack false
    (fun h0 => by cases h0) (fun _ h0 => by rw [hverd] at h0; cases h0)
    (fun h0 => (hm.ecn_sync hft).2.2.1 h0 env.peer_syn) _ samp hact hrq (hsamp _)

#print axioms go_slice_recv_zero_window

end Slice
end TcpLayerTopDataGeneralGo
