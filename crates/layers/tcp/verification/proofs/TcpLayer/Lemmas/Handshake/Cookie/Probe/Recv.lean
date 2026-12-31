import TcpLayer.Lemmas.Handshake.Cookie.Probe.Ctx
import TcpLayer.Lemmas.Handshake.Cookie.Probe.Trace
import TcpLayer.Lemmas.Handshake.Cookie.Seated.Env.Classify
import TcpLayer.Lemmas.Handshake.Cookie.Seated.Env.Log
import TcpLayer.Lemmas.Handshake.Cookie.SeatedRow
import TcpLayer.Lemmas.Handshake.SynRecv.Classify.Env
import TcpLayer.Lemmas.Handshake.SynRecv.Classify.Rfc

/-!
# A seated window probe meets the receive rules

RFC 4987 §3.6 with RFC 9293 §3.10.7.4: the row a cookie seats is in
SYN-RECEIVED with RCV.NXT = IRS + 1 and RCV.WND = 0. A window probe at
SEG.SEQ = IRS is not acceptable (first check: with RCV.WND = 0 only SEG.SEQ =
RCV.NXT is, and only with no text or FIN), it is no <RST>, and the zero-window
allowance does not reach it (SEG.SEQ ≠ RCV.NXT). The row has no Timestamps,
so PAWS passes it, and it never paced a reply (`invalidAckAt_rs`: the log
`[r, s]` has no paced attempt), so the reply is the <ACK>
(`oowReplyActionOf` is `.replyAck`).

`probe_recvOk`: `RecvOk` of the probe `probeRx` after `[r, s]`, through
`recvOk_unprocessed_sr` and `actionOk_sr_outside`.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv
open TcpLayerTopDataGeneralRx
open TcpLayerCookieSeatedPremises TcpLayerCookieCompose

set_option autoImplicit false

namespace TcpLayerCookieProbe

variable {M Bf Rn Rw Ow : Type}

/-- **A seated window probe meets `RecvOk`**: not acceptable, answered with an
<ACK>. -/
theorem probe_recvOk
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : TcpHostConfig} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey}
    {deviceMtu : Aeneas.Std.U32}
    {s0 : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)} {at_ : Usize}
    {row : conn.Conn Bf Rn} {eff : U64} {sg : arrive.Seg} {ends : conn.Ends} {peerMss : U16} {peerIsn : U32}
    {accepted : conn.Conn Bf Rn} {free : U64} {seatedRow : conn.Conn Bf Rn} {sent : U64} {nm : Nat}
    {inc : Inc Msg} {net : Network} {tag : Cookie.Tag} {localMss : Nat} {p : Pair Address}
    {a : Agreed} {r : Rx} {rm : RecvMore} {s : Tx} {sm : SendMore}
    {si : SegmentIn} {x : Segment} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sackLen : U8} {ce : Bool}
    {c' : conn.Conn Bf Rn}
    (ctx : ProbeCtx mem laws config key cookieKey deviceMtu s0 cs l at_ row eff sg ends peerMss peerIsn accepted
      free seatedRow sent nm inc net tag localMss p a r rm s sm
      (probeRx (TcpEffect.cookieSynAckSent seatedRow sent eff) eff.val si x [])
      bytes sack sackLen ce c')
    (hrecv : Received net si.bytes (.accept x)) :
    RecvOk net (tcpLocalConfigOf (config.receive_bytes nm) deviceMtu key) a [.received r, .sent s]
      (probeRx (TcpEffect.cookieSynAckSent seatedRow sent eff) eff.val si x []) := by
  obtain ⟨run, op, -, -, -, clock⟩ := ctx
  set c := TcpEffect.cookieSynAckSent seatedRow sent eff with hc
  have sh := op.shape
  -- the seated row: its clock, and RCV.WND = 0
  obtain ⟨-, -, -, -, -, now0, -⟩ :=
    TcpLayerCookieSeated.seated_row mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst (bufLaw laws) run.listening run.accept run.seatIss
      run.synAckEnd
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hedge0, -⟩ :=
    TcpLayerCookieSeated.seated_row mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst (bufLaw laws) run.listening run.accept run.seatIss
      run.synAckEnd
  have env := seated_synRecvEnv run op.toSeating
  have hxt : eff.val = c.now.val := by rw [now0]
  have clockC : c.now.val < seq.FAR.val := by rw [← hxt]; exact clock
  -- the probe's flags and SEG.SEQ = IRS
  have hsyn : x.header.flags.syn = false := sh.y_syn
  have hrst : x.header.flags.rst = false := sh.y_rst
  have hseqx : x.header.seq = UInt32.ofBitVec peerIsn.bv := probe_seq x op.probe op.ackSeg.seq
  have hrseq : r.seg.header.seq = UInt32.ofBitVec peerIsn.bv := by rw [op.synSeg]; rfl
  -- RCV.NXT = IRS + 1, RCV.WND = 0
  have hnxt : rxRcvNxt c = UInt32.ofBitVec peerIsn.bv + 1 := by
    have h : r.seg.header.seq + 1 = rxRcvNxt c := env.rcv_next
    rw [← h, hrseq]
  have hwnd : rxRcvWnd c = 0 := by
    show c.recv.edge.val - c.recv.next.val = 0
    rw [show c.recv.edge = c.recv.next from hedge0]
    simp
  -- first check: not acceptable, and PAWS (no Timestamps) passes it
  have hin : rxInWin c x = false := by
    unfold rxInWin acceptableWith
    rw [hwnd, hnxt]
    simp [hseqx]
  have hts : rxTsOn c = false := env.ts_now.symm.trans (tsOkNow_rs a op.agreedTs)
  have hpaws : rxPawsRej c x = false := by simp [rxPawsRej, hts]
  have hverd : rxVerd c x = .outsideWindow := by simp [rxVerd, hpaws, hin]
  -- the log `[r, s]` paced no reply
  have never : c.incarnation.recv_cold.invalid_ack_at = seq.FAR := by
    have sync := env.invalid_ack_sync (config.receive_bytes nm) key
    rw [invalidAckAt_rs] at sync
    exact sync
  have hpace : invalidAckPaced (tcpLocalConfigOf (config.receive_bytes nm) deviceMtu key) a
      [.received r, .sent s] eff.val = false := by
    rw [← TcpLayerTopInv.invalidAckWithinPace_eq_paced_raw env.invalid_ack_sync clockC
      (config.receive_bytes nm) key hxt]
    unfold TcpEffect.invalidAckWithinPace
    rw [never]
    exact decide_eq_false (fun paced => absurd paced.1 (Nat.not_le.mpr clockC))
  have hne : RxAction.replyAck ≠ .process := by decide
  have heq : probeRx c eff.val si x [] =
      openRxWithThrottle c eff.val si.bytes (ackArrival x si) .replyAck false [] none false :=
    (openRxWithThrottle_false c _ _ _ _ _ _ _ hne).symm
  rw [heq]
  refine TcpLayerTopHandshakeSynRecvClassifyEnv.recvOk_unprocessed_sr (config.receive_bytes nm) key net env
    eff.val si.bytes (ackArrival x si) hrecv hxt ?_ .replyAck false false hne (fun h => by cases h)
    (TcpLayerTopHandshakeSynRecvClassifyEnv.crossingSynAck_false_of_shape _ _ (Or.inl hsyn)) ?_
  · have hsynx : x.header.flags.syn = false := hsyn
    simp [discardsSyn, ackArrival, hsynx]
  · refine TcpLayerTopHandshakeSynRecvClassifyRfc.actionOk_sr_outside (config.receive_bytes nm) key a _ _
      env.phase env.time_wait
      (by show rxVerd c x ≠ _; rw [hverd]; decide)
      (by show rxVerd c x ≠ _; rw [hverd]; decide) hrst
      (by show rxInWin c x = false; exact hin) ?_ ?_
    · -- the zero-window allowance reads SEG.SEQ = RCV.NXT: the probe is one below
      rintro ⟨-, -, hsq, -⟩
      have h : x.header.seq = rxRcvNxt c := hsq
      rw [hseqx, hnxt] at h
      simp at h
    · show RxAction.replyAck = _
      simp [TcpLayerTopDataGeneralRxAction.oowReplyActionOf, passiveSynRetry, Rx.seg, hsyn, hpace, openRxWithThrottle, openRx, ackArrival]

#print axioms probe_recvOk

end TcpLayerCookieProbe
