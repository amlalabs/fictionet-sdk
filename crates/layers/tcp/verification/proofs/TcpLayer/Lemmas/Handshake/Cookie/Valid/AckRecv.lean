import TcpLayer.Lemmas.Data.General.Rx.PacedLog
import TcpLayer.Lemmas.Handshake.Cookie.Compose.Ctx
import TcpLayer.Lemmas.Handshake.SynRecv.Dispatch.Proc

/-!
# The confirming <ACK> meets the receive rules on the seated row

RFC 4987 §3.6 with RFC 9293 §3.10.7.4: the row a cookie <ACK> seats is in
SYN-RECEIVED with SND.UNA = ISS = SEG.ACK-1, SND.NXT = SEG.ACK, RCV.NXT =
SEG.SEQ and RCV.WND = 0, against the log of the rebuilt <SYN> `r` and
<SYN,ACK> `s`. The same call gives it the <ACK> `y` (`ackRx`, the decision
`openRx` makes on that row):

* first check: SEG.SEQ = RCV.NXT, so with RCV.WND = 0 the segment is
  acceptable when it carries no text and no FIN, and let through by the
  zero-window allowance otherwise (`GoVerdict`);
* fifth check, SYN-RECEIVED: SND.UNA < SEG.ACK =< SND.NXT, so `.process`
  (`sr_ack`);
* the queue is the processed row's (`synRecv_go_recv_fields`), no CE is
  honored (no ECN agreed), no RTT sample is taken.

`seat_ack_recvOk`: `RecvOk` of `y` after `[r, s]`, from the seat's context
(`SeatCtx`) and what IP handed up with the octets.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv
open TcpLayerTopDataGeneralRx
open TcpLayerCookieSeatedPremises TcpLayerCookieShape TcpLayerCookieCompose

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerCookieValid

/-- RFC 5961 §5.2's acceptable range reaches back from SND.UNA = SEG.ACK-1 by
less than half the sequence space: SEG.ACK is in it. -/
theorem le32_ack_reach (k : UInt32) (w : Nat) (hw : w ≤ 1073725440) :
    le32 (k - 1 - UInt32.ofNat w) k = true := by
  have h : (k - (k - 1 - UInt32.ofNat w)).toNat = w + 1 := by
    have hk := k.toNat_lt
    have hsz : UInt32.size = 4294967296 := rfl
    have hwv : (UInt32.ofNat w).toNat = w := UInt32.toNat_ofNat_of_lt' (by rw [hsz]; omega)
    simp only [UInt32.toNat_sub, UInt32.toNat_one, hwv, hsz] at *
    omega
  simp only [le32, Bool.or_eq_true]
  right
  rw [Handshake.lt32_iff, h]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  omega

variable {M Bf Rn Rw Ow : Type}

/-- **The confirming <ACK> meets `RecvOk` on the seated row.** -/
theorem seat_ack_recvOk
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : TcpHostConfig} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}
    {s0 : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)} {at_ : Usize}
    {row : conn.Conn Bf Rn} {eff : U64} {sg : arrive.Seg} {ends : conn.Ends} {peerMss : U16} {peerIsn : U32}
    {accepted : conn.Conn Bf Rn} {free : U64} {seatedRow : conn.Conn Bf Rn} {sent : U64} {nm : Nat}
    {inc : Inc Msg} {net : Network} {tag : Cookie.Tag} {localMss : Nat} {p : Pair Address}
    {a : Agreed} {r : Rx} {rm : RecvMore} {s : Tx} {sm : SendMore}
    {si : SegmentIn} {x : Segment} {q : List UInt32} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sackLen : U8} {ce : Bool}
    {reply : arrive.Reply} {c' : conn.Conn Bf Rn}
    (ctx : SeatCtx mem laws config key cookieKey deviceMtu s0 cs l at_ row eff sg ends peerMss peerIsn accepted free
      seatedRow sent nm inc net tag localMss p a r rm s sm
      (ackRx (TcpEffect.cookieSynAckSent seatedRow sent eff) eff.val si x q)
      bytes sack sackLen ce reply c')
    (hrecv : Received net si.bytes (.accept x)) :
    RecvOk net (tcpLocalConfigOf (config.receive_bytes nm) deviceMtu key) a [.received r, .sent s]
      (ackRx (TcpEffect.cookieSynAckSent seatedRow sent eff) eff.val si x q) := by
  obtain ⟨run, op, -, localPort, ack, clock⟩ := ctx
  set c := TcpEffect.cookieSynAckSent seatedRow sent eff with hc
  set y := ackRx c eff.val si x q with hy
  have sh := op.shape
  -- the seated row
  obtain ⟨st0, -, -, -, -, now0, -⟩ :=
    TcpLayerCookieSeated.seated_row mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst (bufLaw laws) run.listening run.accept run.seatIss
      run.synAckEnd
  obtain ⟨wf, -⟩ := seated_slotWfWith run
    (matched := (TcpEffect.cookieSynAckSent seatedRow sent eff).generation.val > 0) id
  have recv := seated_receive run
  have env := seated_synRecvEnv run op.toSeating
  have facts := run.seatedFacts
  -- the <ACK> on the seated row (part (d))
  obtain ⟨hverd, hgv, ⟨hrst, hsyn, hack⟩, -, -, -, -, -, c2, -, -, -, -, -, -, -, -, -, -, hgo, -⟩ :=
    TcpLayerCookieSeatedAck.seated_ack_go run.listening run.accept run.seatIss run.synAckEnd op.acked rfl wf
      ack.bits op.ackSeg sack sackLen
  have hxt : eff.val = c.now.val := by rw [now0]
  -- the fifth check: SND.UNA < SEG.ACK = SND.NXT
  obtain ⟨-, hu, hn, hsa⟩ := TcpLayerCookieTrace.sndState_rs a sh
  have hseq : s.seg.header.seq = x.header.ack - 1 := sh.s_seq
  have hproc : RxAction.process = ackAction true true (sndState a [.received r, .sent s]).una
      (sndState a [.received r, .sent s]).nxt
      (ackReach (tcpLocalConfigOf (config.receive_bytes nm) deviceMtu key) a [.received r, .sent s]) y.seg.header.ack := by
    rw [TcpLayerTopDataGeneralClassify.ackReach_of_synReceived (config.receive_bytes nm) key a _ env.phase hsa,
      env.snd_max_wnd, hu, hn, hseq]
    show RxAction.process = ackAction true true (x.header.ack - 1) (x.header.ack - 1 + 1)
      c.send.max_window.val x.header.ack
    unfold ackAction
    have hle : le32 (x.header.ack - 1 - UInt32.ofNat c.send.max_window.val) x.header.ack = true :=
      le32_ack_reach _ _ env.send_max_win
    simp [UInt32.sub_add_cancel, TcpLayerCookieTrace.lt32_pred, TcpLayerCookieTrace.le32_self', hle]
  have hact : ActionOk net (tcpLocalConfigOf (config.receive_bytes nm) deviceMtu key) a [.received r, .sent s] y := by
    refine TcpLayerTopHandshakeSynRecvClassifyRfc.actionOk_sr_synced (config.receive_bytes nm) key a _ y
      env.phase env.time_wait hverd.1 hverd.2 ?_
      (TcpLayerPacedLog.throttled_process env.invalid_ack_sync (by rw [← hxt]; exact clock) hxt
        (config.receive_bytes nm) key)
      (TcpLayerTopHandshakeSynRecvClassifyRfc.sr_ack (config.receive_bytes nm) key a _ y .process env.phase
        hrst (.inl hsyn) hack hproc)
    rcases hgv with hv | ⟨-, hw, hz⟩
    · exact Or.inr (Or.inl (rxInWin_of_accept hv))
    · refine Or.inr (Or.inr ⟨hw, hsyn, ?_⟩)
      rcases hz with ⟨hs, -⟩ | ⟨hs, hk⟩
      · exact Or.inl hs
      · exact Or.inr ⟨hk, hs⟩
  -- the queue: the processed row's (`synRecv_go_recv_fields`)
  have hrq : ReceiveQueueOk a [.received r, .sent s] y := by
    have h := (TcpLayerTopHandshakeSynRecvGoMatch.synRecv_go_recv_fields (l' := []) (nm' := nm)
      st0 wf (TcpLayerCookieFinal.seated_butKarn run op localPort)
      (by rw [op.proto]; exact TcpLayerCookieTrace.phase_rs a sh)
      recv.hlo recv.hwnd recv.hruns recv.hroom recv.hnot op.ackSeg hrst (TcpLayerOldSyn.past_of_no_syn hsyn) hack hgv recv.hrfin
      recv.hnoKept ack.fit hgo ack.run (x := y) (m := si.ip) (es := []) rfl ack.data rfl
      ack.verdict ack.rcvNxt ack.rcvWnd ack.queued (fun _ h => by cases h)
      (by rw [op.proto]; exact TcpLayerCookieTrace.established_rsy a sh op.ackTaken)).1
    rw [op.proto] at h
    exact h
  have hecn : ecnRequired [Event.received r, .sent s] = false := by
    have hs_ecn : s.seg.isEcnSetup = false := by
      simp [Segment.isEcnSetup, Segment.isEcnSetupSyn, Segment.isEcnSetupSynAck, sh.s_flags,
        Cookie.synAckOnly]
    simp [ecnRequired, txs_rs, hs_ecn]
  exact TcpLayerTopHandshakeSynRecvDispatchProc.recvOk_go_sr (config.receive_bytes nm) key net env eff.val
    si.bytes (ackArrival x si) hrecv hxt (by have hsynx : x.header.flags.syn = false := hsyn; simp [discardsSyn, ackArrival, hsynx]) hrst hsyn hack
    si.facts.ce false rfl (by rw [facts.ecn]; simp) (fun h => by rw [hecn] at h; cases h) q none
    hact hrq (fun _ h => by cases h)

#print axioms seat_ack_recvOk

end TcpLayerCookieValid
