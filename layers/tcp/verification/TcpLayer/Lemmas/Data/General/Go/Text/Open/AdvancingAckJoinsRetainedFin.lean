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
import TcpLayer.Lemmas.Arrive.ArriveAckWithGoSenderKept
import TcpLayer.Lemmas.Arrive.ArriveRfc
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Calls.MatchesRowOk
import TcpLayer.Lemmas.Close.Arrive.AckSyncSpec.Sync
import TcpLayer.Lemmas.Close.Arrive.TextSpec.Backed.Arrive
import TcpLayer.Lemmas.Close.Arrive.TextSpec.Backed.Fin.TakeTextReachesBackedFinWithBytes
import TcpLayer.Lemmas.Close.Arrive.TextSpec.Frames
import TcpLayer.Lemmas.Close.Arrive.TextSpec.Open.Frame
import TcpLayer.Lemmas.Close.Arrive.TextSpec.Text.Steps
import TcpLayer.Lemmas.Close.Spec.HostAbortSpec
import TcpLayer.Lemmas.Data.General.Classify
import TcpLayer.Lemmas.Data.General.Go.TakesText.FinWait2UnaEqMax
import TcpLayer.Lemmas.Data.General.Go.Text.Open.ReceiveFromPendingFinPrefix
import TcpLayer.Lemmas.Data.General.Go.Text.Spec.NeZeroOfFlag
import TcpLayer.Lemmas.Data.General.OpenBranch.AogwGoTailShapeFull
import TcpLayer.Lemmas.Data.General.OpenBranch.TimestampTimerFrame
import TcpLayer.Lemmas.Data.General.Rx
import TcpLayer.Lemmas.Data.General.Rx.Bridge
import TcpLayer.Lemmas.Data.Proc.Pos
import TcpLayer.Lemmas.Data.Proc.Rfc.ReceiveArrivalOpenNofin
import TcpLayer.Lemmas.Data.Proc.Rfc.ReceiveSnocProcessAfterFin
import TcpLayer.Lemmas.Data.Proc.Rfc.ReceiveStateQueuedInOrder
import TcpLayer.Lemmas.Data.Proc.Text.ArriveTextNofinOpenBytesSpec
import TcpLayer.Lemmas.Data.Proc.Text.TakeTextNofinEarlyNonemptySpec
import TcpLayer.Lemmas.Data.Rfc.Rx.ValidTraceUntimedSnocReceived
import TcpLayer.Lemmas.Data.Runs.Mem.AssembleRunsReachesStoredFin
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.SackRecovery
open TcpProtoSpec.HostCalls (tcpLocalConfigOf)
open TcpLayerTopInv TcpLayerTopDataRunsMem TcpLayerTopDataArriveRfcCore
open TcpLayerTopDataProcPos TcpLayerTopDataProcRfc TcpLayerTopDataProcText
open TcpLayerTopDataGeneralRxBridge TcpLayerTopDataGeneralGoTextSpec
open TcpLayerAcceptable (lifted)
open TcpLayerTopDataGeneralOpenBranch (recvColdText recvTextFields)
open TcpLayerTopCloseArriveTextSpec (TextHostFrame)
open TcpLayerSackInv (boardOf RunsInv)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataGeneralGoTextOpen

theorem text_open_accept {B E : Type}
    {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {c c6 : conn.Conn B E} {sg sl : arrive.Seg} {bytes : Slice U8}
    {a : Agreed} {p : List Event} {dl : Nat} {x : Rx}
    (hstate : c.state = .Established ∨ c.state = .FinWait1 ∨ c.state = .FinWait2)
    (hfin0 : c.recv.fin = false)
    (hseg : SegRel sl x.seg) (hslq : sl.seq = sg.seq) (hslt : sl.text = sg.text)
    (hsyn0 : (sg.flags &&& arrive.SYN) = 0#u8) (hfin0' : (sg.flags &&& arrive.FIN) = 0#u8)
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length)
    (hdata : ∀ i, i < sg.text.val →
      x.seg.data.getD i 0 = UInt8.ofNat (bytes.val.getD (sg.at.val + i) 0#u8).val)
    (hnosyn : x.seg.header.flags.syn = false)
    (hnoOffer : FinNotOffered x c.recv.next.val c.recv.edge.val)
    (hverd : x.d.verdict = .accept) (hact : x.d.action = .process)
    (hnxt : x.d.rcvNxt = UInt32.ofNat c.recv.next.val)
    (hwnd : x.d.rcvWnd = c.recv.edge.val - c.recv.next.val)
    (hq : x.d.queued = boardSeqs (boardOf (lwE.view c6.early.rows) c6.early.len))
    (hpeer : (peerSyn p).isSome = true)
    (hest : (established a (p ++ [.received x]) || ((peerSyn p).isSome && (ourFinSeq p).isSome)) = true)
    (hwf : RingWf lwB c.recv_buffer)
    (hruns : RunsInv lwE c.early c.recv.next.val c.recv.edge.val)
    (hroom : c.recv.edge.val - c.recv.next.val ≤
      (lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val)
    (hnext_lo : 4294967296 ≤ c.recv.next.val)
    (hle : c.recv.next.val ≤ c.recv.edge.val)
    (hspan : c.recv.edge.val - c.recv.next.val ≤ 1073741824)
    (hedge : c.recv.edge.val < seq.LIMIT.val)
    (hnot_at_next : ¬ inBoard (boardOf (lwE.view c.early.rows) c.early.len)
      c.recv.next.val)
    (hrcv : RcvSyncAt lwE c a p) (hbuf : RecvBufAt lwB c a p dl)
    (hearly : RecvEarlyAt lwB lwE c a p)
    (hnoKept : ¬ TcpLayerArrive.KeptFin c)
    (hrun : arrive.Conn.arrive_text iR iM eR eM c sg bytes = ok c6) :
    ReceiveQueueOk a p x ∧
    RcvSyncAt lwE c6 a (p ++ [.received x]) ∧
    RecvBufAt lwB c6 a (p ++ [.received x]) dl ∧
    RecvEarlyAt lwB lwE c6 a (p ++ [.received x]) ∧
    ArriveTextOpenPost lwB lwE c c6 sg bytes := by
  -- The Rust run.
  obtain ⟨c', hc', hpost, hnoKeptOut, -⟩ := arrive_text_nofin_open_bytes_with_fin_frame lwB lwE c sg bytes hstate hfin0
    hsyn0 hfin0' hwf hruns hroom hle hedge hnot_at_next hbytes hnoKept
  rw [hrun] at hc'
  obtain rfl := TcpLayerArrive.ok_inj hc'
  have hpost0 := hpost
  dsimp only [ArriveTextOpenPost] at hpost
  obtain ⟨heq, -, hcons1, hcons2, hsig, -, -, htake⟩ := hpost
  have hn_ge := htake.next_lower
  have hn_le := htake.next_upper
  have hlen' := htake.length
  have hruns' := htake.runs
  have hcov := htake.covered
  have hstop := htake.first_gap
  have hb1sub := htake.retained
  have hold := htake.old_bytes
  have hnew := htake.new_bytes
  have hb1bytes := htake.queued_bytes
  dsimp only at hn_ge hn_le hlen' hruns' hcov hstop hb1sub hold hnew hb1bytes
  -- Fields `arrive_text` keeps.
  have hedge6 : c6.recv.edge = c.recv.edge := by rw [heq]
  have hfin6 : c6.recv.fin = c.recv.fin := by rw [heq]
  have hirs6 : c6.recv.irs = c.recv.irs := by rw [heq]
  -- The segment's place and length in the log's terms.
  have hpos_eq : x.seg.header.seq.toNat = sg.seq.val := by rw [← hslq]; exact hseg.seq_toNat
  have hlen_eq : x.seg.data.length = sg.text.val := by rw [← hslt]; exact hseg.text.symm
  have hdlen : x.seg.data.length ≤ 1073741824 := by rw [hlen_eq, ← hslt]; have := hseg.text_le; omega
  -- The receive state before.
  obtain ⟨rs, hrs, hrn, hrfd, hrfin, hpf, hsa1, hsa2, hqu⟩ := hrcv
  have hrfd' : rs.finDone = false := by rw [hrfd, hfin0]
  have noMarker (row : conn.Conn B E) (hno : ¬ TcpLayerArrive.KeptFin row) :
      keptPeerFin row = none := (keptPeerFin_none_iff row).2
        (fun ⟨_, lo, hi⟩ => hno ⟨lo, hi⟩)
  have hrfin' : rs.fin = none := (hrfin hfin0).trans (noMarker c hnoKept)
  obtain ⟨hrcvd, hnxt_rcvd, hsig0, hbytes0⟩ := hbuf
  have hnxt_rcvd' : c.recv.next.val = c.recv.irs.val + 1 + rcvdData a p := by
    rw [hfin0] at hnxt_rcvd; simpa using hnxt_rcvd
  set b0 := boardOf (lwE.view c.early.rows) c.early.len with hb0
  set b1 := boardOf (lwE.view c6.early.rows) c6.early.len with hb1
  have hb0_win : ∀ seg ∈ b0, c.recv.next.val ≤ seg.1 ∧ seg.2 ≤ c.recv.edge.val := hruns.within
  have hb1_win : ∀ seg ∈ b1, c6.recv.next.val ≤ seg.1 ∧ seg.2 ≤ c.recv.edge.val := hruns'.within
  have hq0 : ∀ y, y ∈ rs.queued ↔ y ∈ boardSeqs b0 := by
    intro y
    simpa only [hb0, hrfin', reduceCtorEq, or_false] using
      queued_iff_board_or_fin lwB lwE c a p rs hrs hrfd' hqu hearly y
  have hcov' : ∀ q, c.recv.next.val ≤ q → q < c6.recv.next.val →
      inBoard b0 q ∨
        (max (lifted c.recv.next.val x.seg.header.seq.toNat) c.recv.next.val ≤ q ∧
         q < min (lifted c.recv.next.val x.seg.header.seq.toNat + x.seg.data.length)
           c.recv.edge.val) := by
    rw [hpos_eq, hlen_eq]; exact hcov
  have hstop' : ¬ (inBoard b0 c6.recv.next.val ∨
      (max (lifted c.recv.next.val x.seg.header.seq.toNat) c.recv.next.val ≤ c6.recv.next.val ∧
       c6.recv.next.val <
         min (lifted c.recv.next.val x.seg.header.seq.toNat + x.seg.data.length)
           c.recv.edge.val)) := by
    rw [hpos_eq, hlen_eq]; exact hstop
  have hb1sub' : ∀ q, inBoard b1 q →
      inBoard b0 q ∨
        (max (lifted c.recv.next.val x.seg.header.seq.toNat) c.recv.next.val ≤ q ∧
         q < min (lifted c.recv.next.val x.seg.header.seq.toNat + x.seg.data.length)
           c.recv.edge.val) := by
    rw [hpos_eq, hlen_eq]; exact hb1sub
  -- The log after the arrival.
  obtain ⟨hrq, hrs', hpf', hrcvd'⟩ := receiveArrival_open_nofin a p x rs b0 b1
    c.recv.next.val c6.recv.next.val c.recv.edge.val hverd hact hnosyn hnoOffer hpeer hest hrs hrn
    hrfd' hrfin' hb0_win hq0 hnxt hwnd hnext_lo hle hspan hdlen hsa1 hn_ge hn_le hcov' hstop'
    hb1_win hb1sub' hq
  have hoct := recvOctets_and_acceptedBytes_snoc_process_nofin a p x rs b0 b1 c.recv.irs.val
    c.recv.next.val c6.recv.next.val c.recv.edge.val
    (fun q => ringByteAt lwB c.recv_buffer (c.recv_buffer.len.val + (q - c.recv.next.val)))
    hverd hact hnosyn hnoOffer hpeer hest hrs hrn hrfd' hrfin' hb0_win hq0 hnxt hwnd hnext_lo hle
    hspan hdlen hsa1 hn_ge hn_le hcov' hstop' hb1_win hb1sub' hq hnxt_rcvd'
    (fun q hin => by
      obtain ⟨r, hr, h1, h2⟩ := hin
      exact hearly r hr q h1 h2)
  dsimp only at hoct
  obtain ⟨hab_mono, hpo_old, hpo_new, hheld⟩ := hoct
  -- The octet the segment carries at stream position `q`, outside the old runs.
  have hseg_byte : ∀ q, ¬ inBoard b0 q →
      (max (lifted c.recv.next.val sg.seq.val) c.recv.next.val ≤ q ∧
        q < min (lifted c.recv.next.val sg.seq.val + sg.text.val) c.recv.edge.val) →
      x.seg.data.getD (q - lifted c.recv.next.val x.seg.header.seq.toNat) 0 =
        UInt8.ofNat (bytes.val.getD (sg.at.val + (q - lifted c.recv.next.val sg.seq.val)) 0#u8).val := by
    intro q _ hacc
    rw [hpos_eq]
    exact hdata _ (by have := Nat.max_le.mp hacc.1; have := Nat.lt_min.mp hacc.2; omega)
  refine ⟨hrq, ?_, ?_, ?_, hpost0⟩
  · -- `rcv_sync`
    obtain ⟨hs1, hs2⟩ := sentAcks_advance a p x c.recv.next.val c6.recv.next.val c.recv.edge.val
      hpeer hnxt hn_ge hn_le hspan (fun sa hsa w hw => hsa2 sa hsa w hw)
    refine ⟨_, hrs', rfl, by simp [hfin6, hfin0], (fun _ => (noMarker c6 hnoKeptOut).symm), by simp [hpf', hfin6, hfin0],
      ?_, ?_, ?_⟩
    · rw [hedge6]; exact hs1
    · rw [hedge6]; exact hs2
    · intro y hy
      exact Or.inl (exists_of_mem_boardSeqs hy)
  · -- `recv_buf_bytes`
    refine ⟨by rw [hrcvd']; omega, ?_, ?_, ?_⟩
    · rw [hfin6, hfin0, hirs6, hrcvd']; simp only [Bool.false_eq_true, ↓reduceIte, Nat.sub_zero]
      rw [← Nat.add_assoc, ← hnxt_rcvd', Nat.add_sub_cancel' hn_ge]
    · intro hs _
      rw [hirs6]
      cases hu : ((sg.flags &&& arrive.URG) != 0#u8)
      · have hc := hcons2 hu
        rw [hsig, hu] at hs
        simp only [Bool.false_and, Bool.false_or] at hs
        rw [hc]
        exact hsig0 hs hfin0
      · rw [hcons1 hu]; omega
    · intro k hk
      dsimp only
      by_cases hkl : k < c.recv_buffer.len.val
      · rw [hold k hkl]
        obtain ⟨h1, h2⟩ := hbytes0 k hkl
        refine ⟨?_, hab_mono _ h2⟩
        rw [hpo_old (dl + k) (by omega)]
        exact h1
      · obtain ⟨j, rfl⟩ : ∃ j, k = c.recv_buffer.len.val + j := ⟨k - c.recv_buffer.len.val, by omega⟩
        have hj : j < c6.recv.next.val - c.recv.next.val := by omega
        obtain ⟨h1, h2⟩ := hpo_new j hj
        have hidx : rcvdData a p + j = dl + (c.recv_buffer.len.val + j) := by omega
        have hbyte := hnew j hj
        rw [hbyte]
        rw [hidx] at h1 h2
        by_cases hin : inBoard b0 (c.recv.next.val + j)
        · simp only [hin, ↓reduceIte, Nat.add_sub_cancel_left] at h1 h2 ⊢
          exact ⟨h1, h2⟩
        · simp only [hin, ↓reduceIte] at h1 h2 ⊢
          have hacc : max (lifted c.recv.next.val sg.seq.val) c.recv.next.val ≤ c.recv.next.val + j ∧
              c.recv.next.val + j < min (lifted c.recv.next.val sg.seq.val + sg.text.val)
                c.recv.edge.val := by
            rcases hcov (c.recv.next.val + j) (Nat.le_add_right _ _)
              (by have hh := Nat.add_lt_add_left hj c.recv.next.val; rwa [Nat.add_sub_cancel' hn_ge] at hh) with h | h
            · exact absurd h hin
            · exact h
          rw [← hseg_byte _ hin hacc]
          exact ⟨h1, h2⟩
  · -- `recv_early_bytes`
    intro r hr q h1 h2
    dsimp only
    have hinb1 : inBoard b1 q := ⟨r, hr, h1, h2⟩
    obtain ⟨hl, hm⟩ := hheld q hinb1
    have hbyte := hb1bytes q hinb1
    rw [hbyte, hirs6]
    by_cases hin : inBoard b0 q
    · simp only [hin, ↓reduceIte] at hl hm ⊢
      exact ⟨hl, hm⟩
    · simp only [hin, ↓reduceIte] at hl hm ⊢
      have hacc : max (lifted c.recv.next.val sg.seq.val) c.recv.next.val ≤ q ∧
          q < min (lifted c.recv.next.val sg.seq.val + sg.text.val) c.recv.edge.val := by
        rcases hb1sub q hinb1 with h | h
        · exact absurd h hin
        · exact h
      rw [← hseg_byte _ hin hacc]
      exact ⟨hl, hm⟩

/-- Read the actual text input and final receive writeback after an
advancing ACK. The ACK and the following setup keep the receive storage
and the pending FIN at their original positions. -/
theorem advancing_ack_text_stage {B E : Type}
    {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {c c2 final : conn.Conn B E} {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sackLen : U8}
    {ce : Bool} {reply : arrive.Reply} {ack : U64}
    {a : Agreed} {p : List Event} {rs : ReceiveState}
    (env : TcpLayerTopDataGeneralClassify.OpenEnv lwB lwE c a p rs)
    (established : c.state = .Established)
    (run : arrive.Conn.arrive_open_general_with iR iM eR eM c sg bytes sack sackLen ce =
      ok (reply, final))
    (noRst : (Flags.ofNat sg.flags.val).rst = false)
    (stamp : TcpLayerTopDataGeneralOpenBranch.missingStamp c sg = false)
    (checks : TcpLayerTopDataGeneralOpenBranch.ChecksPass iR iM eR eM c sg)
    (noSyn : (Flags.ofNat sg.flags.val).syn = false)
    (hasAck : (Flags.ofNat sg.flags.val).ack = true)
    (go : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sackLen = ok (.Go, c2))
    (liftAck : seq.lift_seq c.send.una sg.ack = ok ack)
    (advancing : c.send.una.val < ack.val) (sent : ack.val ≤ c.send.max.val) :
    c2.send.una = ack ∧ reply = .None ∧
    ∃ (input output : conn.Conn B E),
      input.state = .Established ∧ input.recv = c.recv ∧ input.recv_buffer = c.recv_buffer ∧
      input.early = c.early ∧ recvTextFields input = recvTextFields c ∧
      TextHostFrame c input ∧ ColdMaskSound input ∧
      arrive.Conn.arrive_text iR iM eR eM input sg bytes = ok output ∧
      final.state = output.state ∧ final.recv = output.recv ∧ final.recv_buffer = output.recv_buffer ∧
      final.early = output.early ∧ recvTextFields final = recvTextFields output ∧ TextHostFrame output final ∧
      (output.ack_owed = true → final.ack_owed = true) ∧
      (final.state ≠ .Closed → output.ack_owed = true → final.owes = true) ∧
      input.timers.retransmit = c2.timers.retransmit ∧ input.now = c2.now ∧ input.rtt = c2.rtt ∧
      final.timers.retransmit = output.timers.retransmit ∧ final.now = output.now ∧
      final.rtt = output.rtt ∧ (ColdMaskSound output → ColdMaskSound final) := by
  have flight : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
    rw [UScalarTy.Usize_numBits_eq]
    have := env.flight_le
    rcases System.Platform.numBits_eq with bits | bits <;> rw [bits] <;> omega
  obtain ⟨ack', step, post, ackRun, lifted, _, inside⟩ :=
    TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_sync_total_spec iR iM eR eM lwB lwE
      c sg sack sackLen env.state env.cold env.send_buf env.sacked env.iss_lo
      (env.iss_le_una.trans_lt (env.una_le_max.trans_lt env.max_lim))
      env.iss_le_una env.una_le_max env.max_lim.le (env.una_le_max.trans_lt env.max_lim)
      env.next_lim env.send_shift env.cong env.rtt_valid env.rtt_bounded flight
  rw [go] at ackRun
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj ackRun)
  rw [liftAck] at lifted
  obtain rfl := TcpLayerArrive.ok_inj lifted
  have lower := (Nat.sub_le c.send.una.val c.send.max_window.val).trans advancing.le
  have inRangeFacts := inside ⟨lower, sent⟩
  have mask := inRangeFacts.cold_mask_sound
  have ackDeferred := inRangeFacts.deferred_mask
  have una := inRangeFacts.una_after
  have recv := inRangeFacts.recv_kept
  have ackNow := inRangeFacts.clock_kept
  have ackEnds := inRangeFacts.ends_kept
  have ackGeneration := inRangeFacts.generation_kept
  have cold := inRangeFacts.recv_cold_kept
  have ackAdvice := inRangeFacts.negative_advice_kept
  have after := inRangeFacts.fin_transition
  obtain ⟨state, ackReports⟩ : c2.state = .Established ∧ c2.reports = c.reports := by
    have notFinWait : c.state ≠ .FinWait1 := by rw [established]; intro h; cases h
    have notClosing : c.state ≠ .Closing := by rw [established]; intro h; cases h
    have notLastAck : c.state ≠ .LastAck := by rw [established]; intro h; cases h
    by_cases finished : (match c.send.fin with
      | .Sent at' => decide ((if c.send.una.val < ack.val then ack.val else c.send.una.val) > at'.val)
      | _ => false) = true
    · obtain ⟨_, state, _, _, reports, _⟩ := (after.2 finished).2.2.2 notFinWait notClosing notLastAck
      exact ⟨state.trans established, reports⟩
    · obtain ⟨_, state, _, _, reports, _⟩ := after.1 (Bool.eq_false_iff.mpr finished)
      exact ⟨state.trans established, reports⟩
  have inactive : c.state ≠ .SynReceived := by
    rw [established]
    exact conn.State.noConfusion
  have hunsent := TcpLayerArrive.syn_ack_unsent_false iR iM eR eM c (.inl inactive)
  obtain ⟨step, post, ackRun, _, tail⟩ :=
    TcpLayerTopDataGeneralOpenBranch.aogw_ack_with_text iR iM eR eM c sg bytes sack sackLen ce
      reply final c run noRst hunsent stamp checks ⟨noSyn, rfl⟩ hasAck
  rw [go] at ackRun
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj ackRun)
  obtain ⟨noReply, _, input, output, textInput, finalTimer, finalNow, finalRtt, entered, finalState, outputSound, finalRecv,
    finalRing, finalEarly, finalCold, finalHost, finalAck, finalOwes, -⟩ := tail rfl
  obtain ⟨inputTimer, inputNow, inputRtt, inputRecv, inputState, inputRing, inputRuns, inputCold,
    inputHost, inputMask, -⟩ :=
    entered (by rw [recv]; exact env.next_lim)
  have hr := inputRecv.trans recv
  obtain ⟨buffer, early⟩ := TcpLayerArrive.arrive_ack_with_go_receive_storage iR iM eR eM _ _
    sg sack sackLen go
  have hb := inputRing.trans buffer
  have he := inputRuns.trans early
  have ackFields : recvTextFields c2 = recvTextFields c := by
    unfold recvTextFields
    rw [cold, ackReports]
  have ackHost : TextHostFrame c c2 := ⟨ackGeneration, ackEnds, ackNow, ackAdvice, by
    rw [state] at ackDeferred
    exact ackDeferred⟩
  rw [ite_eq_left advancing] at una
  exact ⟨una, noReply, input, output, inputState.trans state, hr, hb, he,
    inputCold.trans ackFields, ackHost.trans inputHost, inputMask mask,
    textInput, finalState, finalRecv, finalRing, finalEarly, finalCold, finalHost, finalAck, finalOwes,
    inputTimer, inputNow, inputRtt, finalTimer, finalNow, finalRtt, outputSound⟩

/-- An advancing ACK that answers `Go` preserves the backing receive storage
through the actual text input. When the new text reaches the backing run,
the text stage consumes the retained FIN and leaves the received bytes
through that FIN in order. -/
theorem advancing_ack_joins_retained_fin {B E : Type}
    {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {c c2 final : conn.Conn B E} {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sackLen : U8}
    {ce : Bool} {reply : arrive.Reply} {ack position textPosition : U64}
    {a : Agreed} {p : List Event} {rs : ReceiveState}
    (env : TcpLayerTopDataGeneralClassify.OpenEnv lwB lwE c a p rs)
    (established : c.state = .Established)
    (run : arrive.Conn.arrive_open_general_with iR iM eR eM c sg bytes sack sackLen ce =
      ok (reply, final))
    (noRst : (Flags.ofNat sg.flags.val).rst = false)
    (stamp : TcpLayerTopDataGeneralOpenBranch.missingStamp c sg = false)
    (checks : TcpLayerTopDataGeneralOpenBranch.ChecksPass iR iM eR eM c sg)
    (noSyn : (Flags.ofNat sg.flags.val).syn = false)
    (hasAck : (Flags.ofNat sg.flags.val).ack = true)
    (go : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sackLen = ok (.Go, c2))
    (liftAck : seq.lift_seq c.send.una sg.ack = ok ack)
    (advancing : c.send.una.val < ack.val) (sent : ack.val ≤ c.send.max.val)
    (ring : RingWf lwB c.recv_buffer)
    (runs : RunsInv lwE c.early c.recv.next.val
      (min c.recv.edge.val (c.recv.next.val +
        ((lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val))))
    (kept : TcpLayerArrive.KeptFin c) (edge : c.recv.edge.val < seq.LIMIT.val)
    (fresh : c.recv.fin = false)
    (positionRun : seq.lift_seq c.recv.next sg.seq = ok position)
    (textRun : position + core.convert.num.FromU64Bool.from ((sg.flags &&& arrive.SYN) != 0#u8) =
      ok textPosition)
    (inOrder : textPosition.val ≤ c.recv.next.val)
    (newText : c.recv.next.val - textPosition.val < sg.text.val)
    (noFin : (sg.flags &&& arrive.FIN) = 0#u8)
    (fit : sg.at.val + sg.text.val ≤ bytes.length)
    (backed : ∃ held ∈ boardOf (lwE.view c.early.rows) c.early.len,
      held.2 = c.recv_cold.early_fin.val ∧
      held.1 ≤ c.recv.next.val + min
        (min (min (sg.text.val - (c.recv.next.val - textPosition.val))
          (c.recv.edge.val - c.recv.next.val))
          ((lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val))
        (c.recv_cold.early_fin.val - c.recv.next.val)) :
    c2.send.una = ack ∧ reply = .None ∧ final.state = .CloseWait ∧
    final.recv.fin = true ∧ final.recv.next.val = c.recv_cold.early_fin.val + 1 ∧
    final.early.len = 0#usize ∧ final.recv.edge = c.recv.edge ∧ final.recv.irs = c.recv.irs ∧
    final.ack_owed = true ∧ final.owes = true ∧
    final.timers.retransmit = c2.timers.retransmit ∧ final.now = c2.now ∧ final.rtt = c2.rtt ∧
    ∃ (input output beforeFin : conn.Conn B E),
      input.recv = c.recv ∧ input.recv_buffer = c.recv_buffer ∧ input.early = c.early ∧
      input.recv_cold.early_fin = c.recv_cold.early_fin ∧
      arrive.Conn.arrive_text iR iM eR eM input sg bytes = ok output ∧
      final.recv = output.recv ∧ final.early = output.early ∧
      TcpLayerTopCloseArriveTextSpec.BackedFinReceiveBytes lwB lwE c beforeFin sg bytes textPosition ∧
      final.recv_buffer = beforeFin.recv_buffer := by
  obtain ⟨una, noReply, input, output, state, hr, hb, he, cold, _, mask, textInput, finalState,
    finalRecv, finalRing, finalEarly, _, _, ackFrame, owedFrame,
    inputTimer, inputNow, inputRtt, finalTimer, finalNow, finalRtt, _⟩ :=
    advancing_ack_text_stage lwB lwE env established run noRst stamp checks noSyn hasAck
      go liftAck advancing sent
  have hf : input.recv_cold.early_fin = c.recv_cold.early_fin := congrArg (fun fields => fields.1.1) cold
  have keptInput : TcpLayerArrive.KeptFin input := by
    change input.recv.next.val ≤ input.recv_cold.early_fin.val ∧
      input.recv_cold.early_fin.val < input.recv.edge.val
    rw [hr, hf]
    exact kept
  obtain ⟨beforeFin, _, actual, arrived, _, _, _, _, _, consumed, next, received, sameRing,
    empty, finalEdge, finalIrs, closes, -⟩ :=
    TcpLayerTopCloseArriveTextSpec.arrive_text_reaches_backed_fin_with_bytes iR iM eR eM lwB lwE
      input sg bytes position textPosition c.recv.next.val (Or.inl state)
      mask (by rw [hb]; exact ring) (by rw [he, hr, hb]; exact runs)
      keptInput (by rw [hr]; exact edge) (by rw [hr]; exact fresh)
      (by rw [hr]; exact positionRun) textRun (by rw [hr]; exact inOrder)
      (by rw [hr]; exact newText) noFin fit (by rw [he, hr, hb, hf]; exact backed)
  rw [textInput] at arrived
  obtain rfl := TcpLayerArrive.ok_inj arrived
  have outputState := (closes state).1
  have closed := finalState.trans outputState
  have ack := (closes state).2.1
  obtain ⟨clockAfterText, rttAfterText, _, timerAfterText⟩ :=
    TcpLayerTopCloseArriveTextSpec.arrive_text_established_timer_mask_frame iR iM eR eM lwB lwE (Or.inl state) mask
      (by rw [hb]; exact ring) (by rw [he, hr, hb]; exact runs)
      (by rw [hr]; exact kept.1.trans kept.2.le) (by rw [hr]; exact edge) fit textInput
  have survives : output.timers.retransmit = input.timers.retransmit := by
    rcases timerAfterText with same | ⟨_, reset, _⟩
    · exact same
    · rw [outputState] at reset
      cases reset
  refine ⟨una, noReply, closed,
    by rw [finalRecv, consumed], by rw [finalRecv, next, hf], by rw [finalEarly, empty],
    by rw [finalRecv, finalEdge, hr], by rw [finalRecv, finalIrs, hr],
    ackFrame ack, owedFrame (by rw [closed]; intro impossible; cases impossible) ack,
    finalTimer.trans (survives.trans inputTimer), finalNow.trans (clockAfterText.trans inputNow),
    finalRtt.trans (rttAfterText.trans inputRtt), input, output, beforeFin, hr, hb, he, hf, textInput, finalRecv, finalEarly, ?_,
    finalRing.trans sameRing⟩
  simpa only [TcpLayerTopCloseArriveTextSpec.BackedFinReceiveBytes, hr, hb, he, hf] using received

#print axioms advancing_ack_text_stage
/-- Interpret a completed retained FIN using the row's existing receive
history. The processed decision has no queued positions because the
actual final row cleared its early runs. -/
theorem retained_fin_receive_of_row {B E : Type}
    {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {l : List (TcpProtoSpec.HostCalls.CallsEv Msg)} {nm : Nat}
    {inc : TcpProtoSpec.HostForm.Inc Msg}
    {c final beforeFin : conn.Conn B E} {sg : arrive.Seg} {bytes : Slice U8} {textPosition : U64}
    {rs : ReceiveState} {bts : Bytes} {arv : Arrival}
    (env : TcpLayerTopDataGeneralClassify.OpenEnv lwB lwE c inc.agreed inc.proto rs)
    (rowMatch : RowMatchesInc lwB lwE l nm c inc)
    (establishedRow : c.state = .Established)
    (establishedHistory : (established inc.agreed inc.proto ||
      ((peerSyn inc.proto).isSome && (ourFinSeq inc.proto).isSome)) = true)
    (segment : SegRel sg arv.segment)
    (data : ∀ i, i < sg.text.val →
      arv.segment.data.getD i 0 = UInt8.ofNat (bytes.val.getD (sg.at.val + i) 0#u8).val)
    (noSyn : arv.segment.header.flags.syn = false)
    (finPast : arv.segment.header.flags.fin = false ∨
      (lifted c.recv.next.val sg.seq.val ≤ c.recv.next.val ∧
        c.recv_cold.early_fin.val < lifted c.recv.next.val sg.seq.val + sg.text.val))
    (verdict : TcpLayerTopDataGeneralRx.rxVerd c arv.segment = .accept)
    (fresh : c.recv.fin = false) (kept : TcpLayerArrive.KeptFin c)
    (position : textPosition.val = lifted c.recv.next.val sg.seq.val)
    (runs : RunsInv lwE c.early c.recv.next.val
      (min c.recv.edge.val (c.recv.next.val +
        ((lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val))))
    (consumed : final.recv.fin = true) (next : final.recv.next.val = c.recv_cold.early_fin.val + 1)
    (received : TcpLayerTopCloseArriveTextSpec.BackedFinReceiveBytes lwB lwE c beforeFin sg bytes textPosition)
    (ring : final.recv_buffer = beforeFin.recv_buffer) (empty : final.early.len = 0#usize)
    (edge : final.recv.edge = c.recv.edge) (irs : final.recv.irs = c.recv.irs)
    (ceHonored : Bool) (sample : Option UInt32) :
    let x := TcpLayerTopDataGeneralRx.openRx c c.now.val bts arv .process ceHonored [] sample
    ReceiveQueueOk inc.agreed inc.proto x ∧
    RcvSyncAt lwE final inc.agreed (inc.proto ++ [.received x]) ∧
    RecvBufAt lwB final inc.agreed (inc.proto ++ [.received x])
      (receivedStream (entries inc.log)).length ∧
    RecvEarlyAt lwB lwE final inc.agreed (inc.proto ++ [.received x]) := by
  let x := TcpLayerTopDataGeneralRx.openRx c c.now.val bts arv .process ceHonored [] sample
  have connected : HasFourTuple c.state := by rw [establishedRow]; trivial
  have notSynSent : c.state ≠ .SynSent := by rw [establishedRow]; intro h; cases h
  obtain ⟨old, before, oldNext, oldDone, oldMarker, _, acks, remainder, queued⟩ :=
    rowMatch.rcv_sync connected notSynSent
  rw [env.rcv] at before
  obtain rfl := Option.some.inj before
  have pending : rs.finDone = false := oldDone.trans fresh
  have marker : rs.fin = some (UInt32.ofNat c.recv_cold.early_fin.val) := by
    rw [oldMarker fresh, keptPeerFin, ite_eq_left ⟨fresh, kept.1, kept.2⟩]
  have early := rowMatch.recv_early_bytes connected notSynSent
  have inQueue (y : UInt32) : y ∈ rs.queued ↔
      y ∈ boardSeqs (boardOf (lwE.view c.early.rows) c.early.len) ∨
        y = UInt32.ofNat c.recv_cold.early_fin.val := by
    have h := queued_iff_board_or_fin lwB lwE c inc.agreed inc.proto rs env.rcv pending queued early y
    rw [h, marker, Option.some.injEq]
    exact or_congr Iff.rfl eq_comm
  have establishedAfter := synchronized_after inc.agreed inc.proto x env.peer_syn establishedHistory
  have outputQueue : x.d.queued = boardSeqs (boardOf (lwE.view final.early.rows) final.early.len) := by
    have zero : final.early.len.val = 0 := by rw [empty]; rfl
    simp [x, TcpLayerTopDataGeneralRx.openRx, boardOf, boardSeqs, zero]
  exact receive_from_completed_retained_fin lwB lwE (x := x) segment data noSyn
    (show arv.segment.header.flags.fin = false ∨
      (lifted c.recv.next.val arv.segment.header.seq.toNat ≤ c.recv.next.val ∧
        c.recv_cold.early_fin.val <
          lifted c.recv.next.val arv.segment.header.seq.toNat + arv.segment.data.length) by
      rw [segment.seq_toNat, ← segment.text]; exact finPast) verdict rfl
    rfl rfl env.peer_syn establishedAfter env.rcv oldNext pending marker fresh kept env.next_lo
    env.wnd_le position inQueue acks remainder (rowMatch.recv_buf_bytes connected notSynSent)
    early runs outputQueue consumed next received ring empty edge irs

/-- An accepted partial receive that stops before the backed peer FIN: the
decision's queue and the receive sync, buffer and run clauses after it, from
the row's earlier clauses and the native readback. It reads no URG bit; the
urgent state enters only through the consumed count when the signal is set. -/
theorem pending_fin_receive_queue {B E Secret : Type}
    {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {l : List (TcpProtoSpec.HostCalls.CallsEv Msg)} {nm : Nat}
    {inc : TcpProtoSpec.HostForm.Inc Msg} {rs : ReceiveState}
    {c final : conn.Conn B E} {sg : arrive.Seg} {bytes : Slice U8} {textPosition : U64}
    {bts : Bytes} {arv : Arrival}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {net : Network} {tolPpm : Nat}
    (env : TcpLayerTopDataGeneralClassify.OpenEnv lwB lwE c inc.agreed inc.proto rs)
    (rowMatch : RowMatchesInc lwB lwE l nm c inc)
    (history : ValidTraceUntimed cfgOf secret net tolPpm inc.agreed inc.proto)
    (establishedRow : TcpLayerTopDataGeneralGoTakesText.TakesText c.state)
    (establishedHistory : (established inc.agreed inc.proto ||
      ((peerSyn inc.proto).isSome && (ourFinSeq inc.proto).isSome)) = true)
    (segment : SegRel sg arv.segment)
    (data : ∀ i, i < sg.text.val →
      arv.segment.data.getD i 0 = UInt8.ofNat (bytes.val.getD (sg.at.val + i) 0#u8).val)
    (noSyn : arv.segment.header.flags.syn = false) (noFin : arv.segment.header.flags.fin = false)
    (verdict : TcpLayerTopDataGeneralRx.rxVerd c arv.segment = .accept)
    (fresh : c.recv.fin = false) (kept : TcpLayerArrive.KeptFin c)
    (room : c.recv.edge.val - c.recv.next.val ≤
      (lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val)
    (position : textPosition.val = lifted c.recv.next.val sg.seq.val)
    (runs : RunsInv lwE c.early c.recv.next.val
      (min c.recv.edge.val (c.recv.next.val +
        ((lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val))))
    (pending : final.recv.fin = false)
    (short : final.recv.next.val < c.recv_cold.early_fin.val)
    (native : TcpLayerTopCloseArriveTextSpec.PendingFinReceiveBytes iR iM eR eM
      lwB lwE c final sg bytes textPosition)
    (marker : final.recv_cold.early_fin = c.recv_cold.early_fin)
    (urgent : final.recv_cold.urgent_signaled = true →
      final.recv_cold.consumed.val = final.recv.irs.val + 1 + (receivedStream (entries inc.log)).length)
    (ceHonored : Bool) (sample : Option UInt32) :
    let queued := boardSeqs (boardOf (lwE.view final.early.rows) final.early.len) ++
      [UInt32.ofNat c.recv_cold.early_fin.val]
    let x := TcpLayerTopDataGeneralRx.openRx c c.now.val bts arv .process ceHonored queued sample
    ReceiveQueueOk inc.agreed inc.proto x ∧
    RcvSyncAt lwE final inc.agreed (inc.proto ++ [.received x]) ∧
    RecvBufAt lwB final inc.agreed (inc.proto ++ [.received x]) (receivedStream (entries inc.log)).length ∧
    RecvEarlyAt lwB lwE final inc.agreed (inc.proto ++ [.received x]) := by
  intro queued x
  have connected : HasFourTuple c.state := TcpLayerTopDataGeneralGoTakesText.TakesText.hasFourTuple establishedRow
  have notSynSent : c.state ≠ .SynSent := by rcases establishedRow with e | e | e <;> rw [e] <;> intro h <;> cases h
  have markerPresent : (keptPeerFin c).isSome = true := by
    rw [keptPeerFin, ite_eq_left ⟨fresh, kept.1, kept.2⟩]
    rfl
  have establishedAfter := synchronized_after inc.agreed inc.proto x env.peer_syn establishedHistory
  have queueHistory : ∀ before r after,
      inc.proto = before ++ .received r :: after → ReceiveQueueOk inc.agreed before r := by
    intro before r after historySplit
    have seen : (before, Event.received r) ∈ withPrefix inc.proto := by
      rw [historySplit, show before ++ .received r :: after = (before ++ [.received r]) ++ after by simp]
      apply TcpProtoSpec.SendStream.withPrefix_append_mem
      rw [TcpLayerTopDataRfcRx.withPrefix_snoc]
      exact List.mem_append_right _ List.mem_cons_self
    obtain ⟨_, _, _, _, _, _, _, _, _, _, events⟩ := history
    have valid : RecvOk net (cfgOf secret) inc.agreed before r := (events _ seen).2.2.2.2.2.2
    exact valid.2.2.2.2.2.1
  have priorBuf := rowMatch.recv_buf_bytes connected notSynSent
  have priorSync := rowMatch.rcv_sync connected notSynSent
  exact receive_from_pending_fin_prefix lwB lwE (x := x)
    segment data noSyn noFin verdict rfl rfl rfl env.peer_syn establishedAfter fresh kept
    env.next_lo env.wnd_le room queueHistory position priorSync
    priorBuf (rowMatch.recv_early_bytes connected notSynSent) runs
    (rowMatch.kept_fin_backed connected markerPresent) rfl pending marker short urgent native

#print axioms pending_fin_receive_queue

/-- A processed arrival with no new receive positions retains the queued FIN
and its backing data while RCV.NXT stays below every held position. The
arrival's queue holds the row's held positions and the FIN's. -/
theorem retained_fin_queue_without_new_positions {B E Secret : Type}
    {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful iR iM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (TcpProtoSpec.HostCalls.CallsEv Msg)} {nm : Nat}
    {inc : TcpProtoSpec.HostForm.Inc Msg} {rs : ReceiveState}
    {c final : conn.Conn B E} {x : Rx}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {net : Network} {tolPpm : Nat}
    (env : TcpLayerTopDataGeneralClassify.OpenEnv lwB lwE c inc.agreed inc.proto rs)
    (rowMatch : RowMatchesInc lwB lwE l nm c inc)
    (establishedRow : TcpLayerTopDataGeneralGoTakesText.TakesText c.state)
    (history : ValidTraceUntimed cfgOf secret net tolPpm inc.agreed inc.proto)
    (fresh : c.recv.fin = false) (kept : TcpLayerArrive.KeptFin c)
    (runs : RunsInv lwE c.early c.recv.next.val c.recv.edge.val)
    (finalRecv : final.recv = c.recv) (finalBuffer : final.recv_buffer = c.recv_buffer)
    (finalEarly : final.early = c.early)
    (finalMarker : final.recv_cold.early_fin = c.recv_cold.early_fin)
    (accepted : x.taken = true) (noFin : x.seg.header.flags.fin = false)
    (noPositions : receivePositions inc.agreed inc.proto x = [])
    (nextRx : x.d.rcvNxt = UInt32.ofNat c.recv.next.val)
    (decision : ∀ y, y ∈ x.d.queued ↔
      y ∈ boardSeqs (boardOf (lwE.view c.early.rows) c.early.len) ∨
        y = UInt32.ofNat c.recv_cold.early_fin.val) :
    ReceiveQueueOk inc.agreed inc.proto x ∧
    RcvSyncAt lwE final inc.agreed (inc.proto ++ [.received x]) ∧
    RecvEarlyAt lwB lwE final inc.agreed (inc.proto ++ [.received x]) ∧
    needsAck inc.agreed inc.proto x = false ∧
    RecvBufAt lwB c inc.agreed (inc.proto ++ [.received x]) (receivedStream (entries inc.log)).length := by
  have connected : HasFourTuple c.state := TcpLayerTopDataGeneralGoTakesText.TakesText.hasFourTuple establishedRow
  have notSynSent : c.state ≠ .SynSent := by rcases establishedRow with e | e | e <;> rw [e] <;> intro h <;> cases h
  obtain ⟨old, state, next, done, oldMarker, peerFin, _, remainder, inQueue⟩ :=
    rowMatch.rcv_sync connected notSynSent
  rw [env.rcv] at state
  obtain rfl := Option.some.inj state
  have pending : rs.finDone = false := done.trans fresh
  have marker : rs.fin = some (UInt32.ofNat c.recv_cold.early_fin.val) := by
    rw [oldMarker fresh, keptPeerFin, ite_eq_left ⟨fresh, kept.1, kept.2⟩]
  have markerPresent : (keptPeerFin c).isSome = true := by
    rw [← oldMarker fresh, marker]
    rfl
  obtain ⟨backing, member, finish⟩ := rowMatch.kept_fin_backed connected markerPresent
  have markerAbove : c.recv.next.val < c.recv_cold.early_fin.val := by
    have above := rowMatch.early_above_next connected backing member
    have boardLength : (boardOf (lwE.view c.early.rows) c.early.len).length = c.early.len.val := by
      simp [boardOf, Nat.min_eq_left runs.len_le]
    obtain ⟨i, index, read⟩ := List.mem_iff_getElem.mp member
    have bound : i < c.early.len.val := by rwa [boardLength] at index
    have interval := (TcpLayerSackInv.runsInv_to_sliceRunsOk runs).bounds i bound
    have inside : backing.1 < backing.2 := by
      rw [← read]
      simpa [boardOf, List.getElem_take] using interval.2.1
    omega
  have nextEdge : c.recv.next.val ≤ c.recv.edge.val := Nat.le_of_lt (markerAbove.trans kept.2)
  have serialBack {i : Nat} (gt : c.recv.next.val < i) (edge : i < c.recv.edge.val) :
      le32 (UInt32.ofNat i) (UInt32.ofNat c.recv.next.val) = false :=
    le32_ofNat_false gt (by have := env.wnd_le; omega)
  have gap : rs.next ∉ rs.queued := by
    intro atNext
    rcases inQueue rs.next atNext with ⟨r, hr, i, start, ending, wire⟩ | fin
    · have above := rowMatch.early_above_next connected r hr
      have inside := runs.within r hr
      have backward := serialBack (i := i) (by omega) (by omega)
      rw [← wire, ← next] at backward
      simp [le32] at backward
    · rw [marker, Option.some.injEq, next] at fin
      have backward := serialBack markerAbove kept.2
      rw [fin] at backward
      simp [le32] at backward
  have finAhead : rs.fin.any (fun f => lt32 f rs.next) = false := by
    have backward := serialBack markerAbove kept.2
    rw [marker, next]
    apply Bool.eq_false_of_not_eq_true
    intro behind
    change lt32 (UInt32.ofNat c.recv_cold.early_fin.val) (UInt32.ofNat c.recv.next.val) = true at behind
    simp [le32, behind] at backward
  have queueHistory : ∀ before r after,
      inc.proto = before ++ .received r :: after → ReceiveQueueOk inc.agreed before r := by
    intro before r after splitLog
    have seen : (before, Event.received r) ∈ withPrefix inc.proto := by
      rw [splitLog, show before ++ .received r :: after = (before ++ [.received r]) ++ after by simp]
      apply TcpProtoSpec.SendStream.withPrefix_append_mem
      rw [TcpLayerTopDataRfcRx.withPrefix_snoc]
      exact List.mem_append_right _ List.mem_cons_self
    obtain ⟨_, _, _, _, _, _, _, _, _, _, events⟩ := history
    have valid : RecvOk net (cfgOf secret) inc.agreed before r :=
      (events _ seen).2.2.2.2.2.2
    exact valid.2.2.2.2.2.1
  have eligible : ∀ y ∈ rs.queued, (le32 rs.next y &&
      match rs.fin with | none => true | some f => le32 y f) = true := by
    intro y member
    obtain ⟨front, back⟩ := receiveState_queuedInOrder inc.agreed inc.proto queueHistory rs env.rcv y member
    rw [marker]
    exact (Bool.and_eq_true _ _).mpr ⟨front, back _ marker⟩
  have keepsQueue : ∀ y, y ∈ x.d.queued ↔ y ∈ rs.queued := by
    intro y
    rw [decision y, queued_iff_board_or_fin lwB lwE c inc.agreed inc.proto rs env.rcv pending
      inQueue (rowMatch.recv_early_bytes connected notSynSent) y, marker, Option.some.injEq]
    exact or_congr_right ⟨Eq.symm, Eq.symm⟩
  obtain ⟨queueOk, newState⟩ := receiveState_open_keeps_pending_fin inc.agreed inc.proto x rs
    env.rcv pending accepted noFin noPositions gap eligible finAhead keepsQueue
  have peerUnchanged : peerFinSeq inc.agreed (inc.proto ++ [.received x]) =
      peerFinSeq inc.agreed inc.proto := by
    simp [peerFinSeq, newState, env.rcv]
  obtain ⟨ackWindows, remaining⟩ := sentAcks_advance inc.agreed inc.proto x c.recv.next.val c.recv.next.val
    c.recv.edge.val env.peer_syn nextRx (Nat.le_refl _) nextEdge env.wnd_le remainder
  refine ⟨queueOk, ?_, ?_, ?_, recvBuf_without_new_positions lwB env.rcv newState keepsQueue
    noPositions (rowMatch.recv_buf_bytes connected notSynSent)⟩
  · refine ⟨{ rs with queued := x.d.queued }, newState, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [finalRecv]; exact next
    · rw [finalRecv]; exact done
    · simp only [keptPeerFin, finalRecv, finalMarker]
      simpa only [keptPeerFin] using oldMarker
    · rw [peerUnchanged, finalRecv]; exact peerFin
    · rw [finalRecv]; exact ackWindows
    · rw [finalRecv]; exact remaining
    · rw [finalEarly]
      exact fun y member => inQueue y ((keepsQueue y).mp member)
  · obtain ⟨octets, acceptedBytesEq⟩ := receiveBytes_unchanged_without_positions inc.agreed inc.proto
      x rs env.rcv newState keepsQueue noPositions
    unfold RecvEarlyAt
    rw [finalRecv, finalBuffer, finalEarly, octets, acceptedBytesEq]
    exact rowMatch.recv_early_bytes connected notSynSent
  · rw [needsAck_of_receiveState _ _ _ env.rcv newState, accepted, Bool.true_and,
      ← TcpProtoSpec.SerialEquivalence.lt32_eq]
    unfold TcpProtoSpec.Before.lt32
    try dsimp only
    have zero : (rs.next - rs.next).toNat = 0 := by
      change (rs.next.toBitVec - rs.next.toBitVec).toNat = 0
      simp
    rw [zero]
    decide

#print axioms advancing_ack_joins_retained_fin

#print axioms retained_fin_receive_of_row
#print axioms retained_fin_queue_without_new_positions
#print axioms text_open_accept

end TcpLayerTopDataGeneralGoTextOpen
