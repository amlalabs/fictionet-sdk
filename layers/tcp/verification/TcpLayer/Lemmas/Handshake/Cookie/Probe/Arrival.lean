import TcpLayer.Lemmas.Handshake.Cookie.Path.Crossing
import TcpLayer.Lemmas.Handshake.Cookie.Path.RowWith
import TcpLayer.Lemmas.Handshake.Cookie.SeatedRow
import TcpLayer.Lemmas.Handshake.SynRecv.Open
import TcpLayer.Lemmas.Data.General.Classify
import TcpLayer.Lemmas.Cookie.Tag
import TcpLayer.Lemmas.Handshake.Cookie.Probe.Facts
import TcpLayer.Lemmas.Handshake.Cookie.Path.OpenTotal
import TcpLayer.Lemmas.Data.General.OpenBranch.AogwGoTailShapeFull
import TcpLayer.Lemmas.Data.General.Rx.Bridge
import TcpLayer.Lemmas.Handshake.SynRecv.Classify.Rfc
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Arrive.ArriveRfc.Setup
import TcpLayer.Lemmas.Arrive.AdvanceUnaColdAckStorage
import TcpLayer.Effect.Arrive.RetryPassiveSyn
import TcpLayer.Effect.Conn.InvalidAckPaced

/-!
# The seated row takes a window probe: an <ACK> owed, still SYN-RECEIVED

RFC 9293 §3.10.7.4, SYN-RECEIVED, first check: the window probe the cookie
seated lies at SEG.SEQ = IRS, before RCV.NXT = IRS+1, and the cookie
<SYN,ACK> offered RCV.WND = 0, so the segment is not acceptable: "an
acknowledgment should be sent in reply ... After sending the
acknowledgment, drop the unacceptable segment". The row is not processed:
it changes only in what it owes (`NonProcRow`), it owes the <ACK>, and the
arrival answers no reply (the <ACK> goes out from the owed ring).

* `probe_open`: `arrive_open_with` on the seated row, for the probe.
* `probe_arrival`: `arrive_row_with` at the row's clock, as the take runs it.

Native check (`tests/suite/cookie_window_probe.rs`, extended, server 3,
2026-12-18): probes at SEQ = IRS, empty, with text, with a FIN, with both,
and of one octet: each leaves the seated row SYN-RECEIVED with RCV.NXT =
IRS+1, takes no text, and sends one <ACK> (SEQ = ISS+1, ACK = IRS+1).
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec
open TcpLayerTopInv
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge
open TcpLayerTopDataGeneralClassify (NonProcRow)

set_option autoImplicit false

namespace TcpLayerCookieProbe

variable {M Bf Rn Rw Ow : Type}

/-- **The seated row takes a window probe.** For the row `c` that
`open_cookie_listener` seats for the probe `sg` (the cookie validated at ISN
SEG.SEQ), well formed in its slot, `arrive_open_with` is
`arrive_open_general_with` with the SACK blocks and CE bit it reads; it
answers no reply, changes the row only in what it owes, and leaves it owing
the <ACK>. -/
theorem probe_open
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config}
    {listener accepted seatedRow : conn.Conn Bf Rn} {sg : arrive.Seg} {ends : conn.Ends}
    {now free sent : U64} {peerMss : U16} {peerIsn : U32} {mtu : U32}
    (listening : listener.incarnation.state = .Listen)
    (acceptSyn : user.Conn.accept_syn_with_mtu mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst listener (some peerMss) none
      fictionet_proto_tcp.segment.Permitted.No (TcpEffect.rebuiltSynSeg sg peerIsn) ends now mtu = ok accepted)
    (seatIss : user.Conn.seat_iss mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst
      (TcpEffect.cookieAnnounced accepted (TcpEffect.cookieAckOwed accepted free))
      (core.num.U32.wrapping_sub sg.ack 1#u32) = ok seatedRow)
    (synAckEnd : seatedRow.incarnation.send.iss + 1#u64 = ok sent)
    (probe : peerIsn = sg.seq)
    {c : conn.Conn Bf Rn} (hc : c = TcpEffect.cookieSynAckSent seatedRow sent now)
    {matched : Prop} (wf : TcpLayerTopInv.RowSlotWfWith laws config matched c)
    (cold : TcpLayerTopInv.ColdMaskSound c)
    (never : c.incarnation.recv_cold.invalid_ack_at = seq.FAR) (clockFar : now.val < seq.FAR.val)
    (bits : TcpEffect.confirmBits sg.flags = arrive.ACK)
    {seg : Segment} (hseg : SegRel sg seg)
    (decoded : fictionet_proto_tcp.segment.Decoded) (bytes : Slice U8)
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length) (ce twOffers : Bool) :
    ∃ (sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize) (sackLen : U8) (ce' : Bool)
      (c' : conn.Conn Bf Rn),
      arrive.Conn.arrive_open_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst c decoded sg bytes ce twOffers =
        arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
          mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
          mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes sack sackLen ce' ∧
      (ce' = true → ce = true) ∧ (c.incarnation.agreed.ecn = .On → ce' = ce) ∧
      arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes sack sackLen ce' = ok (.None, c') ∧
      NonProcRow c c' ∧ c'.owes = true ∧ c'.ack_owed = true ∧
      c' = { c with
        owes := true,
        incarnation.ack_owed := true,
        incarnation.recv_cold.invalid_ack_at :=
          if seg.segLen = 0 then c.now else c.incarnation.recv_cold.invalid_ack_at } := by
  have cross := TcpLayerCookieSeatedAck.seated_crossing (sent := sent) laws acceptSyn seatIss
  obtain ⟨st0, -⟩ :=
    TcpLayerCookieSeated.seated_row mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst (bufLaw laws) listening acceptSyn seatIss synAckEnd
  have st : c.incarnation.state = .SynReceived := by rw [hc]; exact st0
  replace cross : c.incarnation.send_cold.crossing = .Settled := by rw [hc]; exact cross
  obtain ⟨sack, sackLen, ce', select, ceIn, ceOn⟩ :=
    TcpLayerTopHandshakeSynRecvOpen.arrive_open_with_synReceived_spec
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      c decoded sg bytes ce twOffers st (by rw [cross]; nofun)
  -- RFC 9293 §3.10.7.4, SYN-RECEIVED, first check: the probe at SEG.SEQ = IRS lies before
  -- RCV.NXT = IRS+1 and RCV.WND = 0, so it is not acceptable, and the zero-window
  -- allowance (SEG.SEQ = RCV.NXT, or RCV.NXT+1) does not take it. No Timestamps, so PAWS
  -- passes it; it has no SYN, so it is no passive retry and no crossing <SYN,ACK>. The run
  -- owes the <ACK> (`oowAckRow`): the row never paced a reply (`never`).
  have arm : ∃ c', arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes sack sackLen ce' = ok (.None, c') ∧
      NonProcRow c c' ∧ c'.owes = true ∧ c'.ack_owed = true ∧
      c' = { c with
        owes := true,
        incarnation.ack_owed := true,
        incarnation.recv_cold.invalid_ack_at :=
          if seg.segLen = 0 then c.now else c.incarnation.recv_cold.invalid_ack_at } := by
    obtain ⟨-, -, -, -, -, now0, -, -, -, -, -, -, next0, max0, -, -, -, -, -, -, hirs0, hrnxt0,
        hedge0, -, stamps0, -⟩ :=
      TcpLayerCookieSeated.seated_row mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst (bufLaw laws) listening acceptSyn seatIss synAckEnd
    have nowC : c.now = now := by rw [hc]; exact now0
    have hedge : c.recv.edge = c.recv.next := by rw [hc]; exact hedge0
    have hnextv : c.recv.next.val = 4294967296 + sg.seq.val + 1 := by
      have e1 : c.recv.next.val = c.recv.irs.val + 1 := by rw [hc]; exact hrnxt0
      have e2 : c.recv.irs.val = seq.CYCLE.val + peerIsn.val := by rw [hc]; exact hirs0
      have hcyc : seq.CYCLE.val = 4294967296 := seq.CYCLE_val
      rw [e1, e2, hcyc, probe]
    have hstOff : c.agreed.stamps = .Off := by rw [hc]; exact stamps0
    have hsent : c.incarnation.send.max ≠ c.incarnation.send.iss := by
      intro e
      have e1 : c.incarnation.send.next.val = c.incarnation.send.iss.val + 1 := by rw [hc]; exact next0
      have e2 : c.incarnation.send.max = c.incarnation.send.next := by rw [hc]; exact max0
      rw [e2] at e
      rw [e] at e1
      omega
    have hunsent : user.Conn.syn_ack_unsent mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst c = ok false :=
      TcpLayerArrive.syn_ack_unsent_false _ _ _ _ c (.inr hsent)
    obtain ⟨-, hsynF, hrstF⟩ := TcpLayerCookieTag.ack_only_flags sg.flags bits
    -- the run exists (`arrive_open_with` is total on a SYN-RECEIVED row)
    obtain ⟨reply, c', hrunOpen⟩ :=
      TcpLayerCookieSeatedAck.arrive_open_with_syn_received_total_with c decoded sg bytes ce twOffers
        st wf hbytes hseg.text_le
    have hrun : arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes sack sackLen ce' = ok (reply, c') := by
      rw [← select]; exact hrunOpen
    -- RCV.NXT, RCV.WND and the bounds the bridges read
    have hB : 4294967296 ≤ c.recv.next.val := by rw [hnextv]; omega
    have connected : HasFourTuple c.state := by
      rw [show c.state = .SynReceived from st]; trivial
    have cw := wf.connected connected
    have edgeLim : c.recv.edge.val < seq.LIMIT.val :=
      Nat.lt_of_lt_of_le cw.edge_lt_limit (Nat.sub_le _ _)
    have hB2 : c.recv.next.val < 2 ^ 62 := by
      have h := edgeLim
      rw [hedge, seq.LIMIT_val] at h
      rw [show (2 : Nat) ^ 62 = 4611686018427387904 from rfl]
      exact h
    have hW : c.recv.edge.val - c.recv.next.val ≤ 1073741824 := by rw [hedge]; simp
    have hnxt : rxRcvNxt c = seg.header.seq + 1 := by
      unfold rxRcvNxt
      rw [hseg.seq, hnextv]
      apply UInt32.toNat_inj.mp
      rw [UInt32.toNat_add, UInt32.toNat_ofNat', UInt32.toNat_ofNat']
      simp only [UInt32.toNat_one]
      rw [show (2 : Nat) ^ 32 = 4294967296 from rfl]
      omega
    have hwnd : rxRcvWnd c = 0 := by unfold rxRcvWnd; rw [hedge]; simp
    have hin : rxInWin c seg = false := by
      unfold rxInWin acceptableWith
      rw [hwnd, hnxt]
      simp
    have hpaws : TcpLayerTopDataGeneralOpenBranch.pawsRejects c sg = false := by
      rw [pawsRejects_eq c hseg]
      simp [rxPawsRej, rxTsOn, rxIdle, hstOff]
    -- the checks of the run
    obtain ⟨rd, checks, result⟩ := TcpLayerTopDataGeneralOpenBranch.aogw_checks_or_retry _ _ _ _ c sg
      bytes sack sackLen ce' reply c' hrun hrstF hunsent
    obtain ⟨W', hW'', hWv⟩ := TcpLayerArrive.receive_window_eq mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c
    have hWe : rd.window = W' := TcpLayerArrive.ok_inj (checks.receiveWindow.symm.trans hW'')
    rw [← hWe] at hWv
    have haccF : rd.acceptable = false := by
      rw [acceptable_eq c hseg hB hB2 hW rd.length rd.window rd.acceptable checks.segmentLength hWv
        checks.acceptable]
      exact hin
    have hzwF : TcpLayerTopDataGeneralOpenBranch.zeroWindowAllow c sg rd.window rd.lifted = false := by
      cases hz : TcpLayerTopDataGeneralOpenBranch.zeroWindowAllow c sg rd.window rd.lifted
      · rfl
      · exfalso
        obtain ⟨-, -, h⟩ := (zeroWindowAllow_iff c hseg hB hB2 rd.window rd.lifted hWv checks.liftSeq).mp hz
        rw [hnxt] at h
        simp [u32_ne_add_two] at h
    rcases result with ⟨-, handled⟩ | ordinary
    · -- a passive retry needs a SYN
      exfalso
      have guard := TcpEffect.retry_passive_syn_guard _ _ _ _ handled
      have hsynT : (TcpProtoSpec.Flags.ofNat sg.flags.val).syn = true := by
        have hbits := congrArg UScalar.val guard.flags
        have hmask : (~~~(arrive.ECE ||| arrive.CWR)).val = 63 := by
          simp [arrive.ECE_eq, arrive.CWR_eq]
        rw [UScalar.val_and, hmask, arrive.SYN_eq] at hbits
        have same := congrArg (fun (n : Nat) => n.testBit 1) hbits
        have h1 : sg.flags.val.testBit 1 = true := by
          simpa only [Nat.testBit_and, show (63 : Nat).testBit 1 = true from rfl, Bool.and_true,
            show (2#u8).val.testBit 1 = true from rfl] using same
        exact h1
      rw [hsynF] at hsynT
      cases hsynT
    · simp only [TcpLayerTopDataGeneralOpenBranch.OrdinaryChecks, hsynF, Bool.false_and,
        Bool.false_eq_true, ↓reduceIte] at ordinary
      obtain ⟨-, hout⟩ := ordinary
      obtain ⟨hrep, -, crossed, hcrossed, htwa⟩ := hout hpaws haccF hzwF
      have hmask : ¬ (sg.flags &&& (arrive.SYN ||| arrive.ACK) = (arrive.SYN ||| arrive.ACK)) := by
        intro m
        have syn := syn_of_synAck_mask sg.flags m
        rw [hsynF] at syn
        cases syn
      rw [ite_eq_right hmask] at hcrossed
      have hcr : crossed = TcpEffect.oowAckRow c rd.length := (TcpLayerArrive.ok_inj hcrossed).symm
      subst hcr
      have hchFrame := TcpEffect.oowAckRow_frame c rd.length
      have hntw : c.state ≠ .TimeWait := by
        rw [show c.state = .SynReceived from st]
        intro hh
        cases hh
      obtain ⟨-, htw2⟩ := TcpLayerArrive.time_wait_again_eq mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst (TcpEffect.oowAckRow c rd.length) c' sg.flags sg.seq
        sg.text (by rw [hchFrame]; exact hB2) htwa
      have hcc : c' = TcpEffect.oowAckRow c rd.length :=
        htw2 (fun hh => by
          apply hntw
          have h1 := hh.1
          rw [hchFrame] at h1
          exact h1)
      let paceable : Bool := decide (rd.length.val = 0)
      have hpl0 : (rd.length.val = 0) ↔ paceable = true := by simp [paceable]
      obtain ⟨hnp, -, hreply, hinv⟩ :=
        TcpLayerTopDataGeneralClassify.oow_nonProc_row cold wf.challenge_le rd.length paceable hpl0
      have notPaced : TcpEffect.invalidAckWithinPace c = false := by
        unfold TcpEffect.invalidAckWithinPace
        rw [never, nowC]
        exact decide_eq_false (fun paced => absurd paced.1 (Nat.not_le.mpr clockFar))
      have hact : (if paceable && TcpEffect.invalidAckWithinPace c then RxAction.dropSilent
          else .replyAck) = .replyAck := by
        rw [notPaced, Bool.and_false]
        rfl
      obtain ⟨howes, hacked⟩ := hreply hact
      have hlen : rd.length.val = seg.segLen := (segLen_eq hseg rd.length checks.segmentLength).1.symm
      have hinvEq : (TcpEffect.oowAckRow c rd.length).incarnation.recv_cold.invalid_ack_at =
          if seg.segLen = 0 then c.now else c.incarnation.recv_cold.invalid_ack_at := by
        rw [hinv, notPaced, Bool.not_false, Bool.and_true]
        simp [paceable, hlen]
      have hrowEq : c' = { c with
          owes := true,
          incarnation.ack_owed := true,
          incarnation.recv_cold.invalid_ack_at :=
            if seg.segLen = 0 then c.now else c.incarnation.recv_cold.invalid_ack_at } := by
        rw [hcc, hchFrame]
        simp only [howes, hacked, hinvEq]
      exact ⟨c', by rw [hrun, hrep], by rw [hcc]; exact hnp, by rw [hcc]; exact howes,
        by rw [hcc]; exact hacked, hrowEq⟩
  obtain ⟨c', run, nonProc, owes, acked, rowEq⟩ := arm
  exact ⟨sack, sackLen, ce', c', select, ceIn, ceOn, run, nonProc, owes, acked, rowEq⟩

/-- **The probe's arrival on the seated row**: `arrive_row_with` at the row's
clock, with no timer due, is `probe_open`'s run. -/
theorem probe_arrival
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config}
    {listener accepted seatedRow : conn.Conn Bf Rn} {sg : arrive.Seg} {ends : conn.Ends}
    {now free sent : U64} {peerMss : U16} {peerIsn : U32} {mtu : U32}
    (listening : listener.incarnation.state = .Listen)
    (acceptSyn : user.Conn.accept_syn_with_mtu mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst listener (some peerMss) none
      fictionet_proto_tcp.segment.Permitted.No (TcpEffect.rebuiltSynSeg sg peerIsn) ends now mtu = ok accepted)
    (seatIss : user.Conn.seat_iss mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst
      (TcpEffect.cookieAnnounced accepted (TcpEffect.cookieAckOwed accepted free))
      (core.num.U32.wrapping_sub sg.ack 1#u32) = ok seatedRow)
    (synAckEnd : seatedRow.incarnation.send.iss + 1#u64 = ok sent)
    (probe : peerIsn = sg.seq)
    {c : conn.Conn Bf Rn} (hc : c = TcpEffect.cookieSynAckSent seatedRow sent now)
    {matched : Prop} (wf : TcpLayerTopInv.RowSlotWfWith laws config matched c)
    (cold : TcpLayerTopInv.ColdMaskSound c)
    (never : c.incarnation.recv_cold.invalid_ack_at = seq.FAR) (clockFar : now.val < seq.FAR.val)
    (hwake : ¬ (c.incarnation.timers.wake ≤ now ∧ c.incarnation.timers.wake < seq.FAR))
    (bits : TcpEffect.confirmBits sg.flags = arrive.ACK)
    {seg : Segment} (hseg : SegRel sg seg)
    (key : Std.Array U8 32#usize) (decoded : fictionet_proto_tcp.segment.Decoded) (bytes : Slice U8)
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length)
    (net : fictionet_proto_tcp.segment.Network) (sp dp : U16) (ce twOffers : Bool) :
    ∃ (sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize) (sackLen : U8) (ce' : Bool)
      (c' : conn.Conn Bf Rn),
      arrive_row_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst c key decoded sg bytes net sp dp ce twOffers now =
        ok (.None, c') ∧
      arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes sack sackLen ce' = ok (.None, c') ∧
      (ce' = true → ce = true) ∧ (c.incarnation.agreed.ecn = .On → ce' = ce) ∧
      NonProcRow c c' ∧ c'.owes = true ∧ c'.ack_owed = true ∧
      c' = { c with
        owes := true,
        incarnation.ack_owed := true,
        incarnation.recv_cold.invalid_ack_at :=
          if seg.segLen = 0 then c.now else c.incarnation.recv_cold.invalid_ack_at } := by
  obtain ⟨st0, -, -, -, -, now0, -⟩ :=
    TcpLayerCookieSeated.seated_row mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst (bufLaw laws) listening acceptSyn seatIss synAckEnd
  obtain ⟨sack, sackLen, ce', c', select, ceIn, ceOn, run, nonProc, owes, acked, rowEq⟩ :=
    probe_open listening acceptSyn seatIss synAckEnd probe hc wf cold never clockFar bits hseg decoded bytes
      hbytes ce twOffers
  have st : c.incarnation.state = .SynReceived := by rw [hc]; exact st0
  have clock : c.now = now := by rw [hc]; exact now0
  have dispatch := TcpLayerCookieSeatedAck.seated_arrive_row_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
    mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
    mem.coreconvertAsMutSelf_RunsSliceRunInst c key decoded sg bytes net sp dp ce twOffers now st
    clock hwake
  exact ⟨sack, sackLen, ce', c', by rw [dispatch, select, run], run, ceIn, ceOn, nonProc, owes, acked, rowEq⟩

end TcpLayerCookieProbe
