import TcpLayer.Lemmas.Stream.Closed.PeerFin
import TcpLayer.Lemmas.Close.Arrive.PeerFin.AckDataKept
import TcpLayer.Lemmas.Close.Arrive.PeerFin.InOrder.Timers
import TcpLayer.Lemmas.Close.Arrive.PeerFin.InOrder.State
import TcpLayer.Lemmas.Close.Arrive.PeerFin.InOrder.Recv
import TcpLayer.Lemmas.Close.Arrive.PeerFin.Inputs
import TcpLayer.Lemmas.Close.Arrive.LastSend
import TcpLayer.Lemmas.Close.Arrive.Closing.Go.Rest
import TcpLayer.Lemmas.Close.Arrive.Closing.Go.Replies
import TcpLayer.Lemmas.Close.Arrive.Closing.Go.Timers
import TcpLayer.Lemmas.Data.General.Go.Proc.Alive
import TcpLayer.Lemmas.Data.General.Go.Adv.Rtt
import TcpLayer.Lemmas.Data.General.Go.Adv.Row
import TcpLayer.Lemmas.Data.General.Go.SameAck
import TcpLayer.Lemmas.Data.General.Go.SameAck.Fields.Row
import TcpLayer.Lemmas.Data.General.Go.Adv.Ecn
import TcpLayer.Lemmas.Data.General.Go.Adv.Tail.Fields
import TcpLayer.Lemmas.Data.Arrive.Quiet.Residual
import TcpLayer.Lemmas.Data.General.Go.Proc.Answer
import TcpLayer.Lemmas.Handshake.SynRecv.Go.Cong
import TcpLayer.Lemmas.OpenGo.Tail
import TcpLayer.Lemmas.Data.General.Go.SameAck.Entry
import TcpLayer.Lemmas.Close.Arrive.PeerFin.Queue
import TcpLayer.Lemmas.Data.General.Go.Adv.SackStep
import TcpLayer.Lemmas.Close.Arrive.PeerFin.Residual.Timers
import TcpLayer.Lemmas.Close.Arrive.PeerFin.Residual.RowMatch
import TcpLayer.Lemmas.Close.Arrive.PeerFin.Residual.Ecn
import TcpLayer.Lemmas.Close.Arrive.PeerFin.Residual.NonAdv
import TcpLayer.Lemmas.Close.Arrive.PeerFin.Residual.BareFields
import TcpLayer.Lemmas.Close.Arrive.PeerFin.Residual.AdvAck
import TcpLayer.Lemmas.Close.Arrive.PeerFin.Residual.CongSync
/-! # TcpLayerTopCloseArrivePeerFinResidual: FIN-WAIT-1 to CLOSING or TIME-WAIT: state sync and ProcRowOk -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly TcpLayerTopPhases
open TcpLayerTopFrame (Fld)
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge TcpLayerTopDataGeneralClassify
open TcpLayerTopDataGeneralProcEvs TcpLayerTopDataGeneralProcRow
open TcpLayerTopDataGeneralGo (IdleClauses)
open TcpLayerTopDataGeneralGoLog (procInc procInc_entries)
open TcpLayerTopDataGeneralGoTextRecv (ecnOn)
open TcpLayerTopDataGeneralGoAckObs (ReactEntry CwndOnly cwndOnly_proj proto_procInc burstEntry_of_react)
open TcpLayerTopDataGeneralGoReact (Reaction ReactionStep)
open TcpLayerTopDataGeneralGoAdvReact
  (AdvReactionOk CrossingAckCompatible burstEs advRest go_slice_trace_open_compatible)
open TcpLayerTopDataGeneralGoRttInputs (sampOf rttOf)
open TcpLayerTopDataGeneralGoReactInputs (no_further_reactions)
open TcpLayerTopDataArriveQuietInputs (open_go_ack_lift)
open TcpLayerTopCloseArriveCommon TcpLayerTopCloseArriveUntaken
open TcpLayerTopCloseArriveClosingLastAck (arrivalClock sackUsed)
open TcpLayerTopCloseArriveClosingGo (runSack runSackLen)
open TcpLayerTopCloseArriveClosingGoFields (go_snd_sync_open gen_mono_proc una_lt_max_of_earliest)
open TcpLayerTopCloseArriveClosingGoTailAny (pre_text_shape_any)
open TcpLayerTopDataGeneralGo (aogw_go_tail_shape)
open TcpLayerTopCloseArrivePeerFin
  (PeerFinGoStep PeerFinGoInputs open_data_state_ne open_data_state6 open_data_has_four_tuple
   open_data_ack_go_fields)
open TcpLayerTopCloseArrivePeerFinInputs
open TcpLayerTopCloseArriveFinLog (FinInOrder)
open TcpLayerTopCloseArriveFinStep
  (StateSyncAt RcvFinAt TwExactAt TwEntered FinTaken
   finWait1_fin_closing finWait1_fin_timeWait activeClose_of_closeRequested)
open TcpLayerTopHandshakeSynRecvEndNextDefs (slotWf_of_rowsInv)
open TcpLayerTopRowReads (RowReads)
open TcpLayerTopRowsInvPlus (RowRecords TcpTopInvPlus)
set_option autoImplicit false

namespace TcpLayerTopCloseArrivePeerFinResidual

section PerSlice
variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-- A row whose log reads synchronized after the arrival `x` has sent its SYN:
SND.MAX > ISS. With SND.MAX = ISS the row's log holds no SYN of ours
(`unsent_syn_no_syns`), so no ACK of it was processed (`synAcked = false`). This
covers SND.UNA = ISS, a FIN-WAIT-1 row left by a CLOSE in SYN-RECEIVED. -/
theorem peerFin_iss_lt_max_of_ready {l : List (CallsEv Msg)} {at_ : Usize} {c : conn.Conn Bf Rn}
    {inc : Inc Msg} {rs0 : ReceiveState} {x : Rx}
    (hmatch0 : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (env : OpenEnv (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
    (hft : HasFourTuple c.state)
    (hready : established inc.agreed (inc.proto ++ [.received x]) = true) :
    c.send.iss.val < c.send.max.val := by
  by_contra hnot
  have heq : c.send.max.val = c.send.iss.val := by
    have := env.iss_le_una; have := env.una_le_max; omega
  have hnil : ourSyns (inc.proto ++ [.received x]) = [] := by
    rw [TcpLayerTopCloseArriveOpenFinRfc.ourSyns_snoc_received]
    exact (hmatch0.unsent_syn_no_syns hft heq).1
  have hsa := TcpProtoSpec.sndState_synAcked_false_of_ourSyns_nil inc.agreed _ hnil
  unfold established at hready
  rw [hsa, Bool.and_false] at hready
  cases hready

/-- **A synchronizing arrival on a row whose SYN is unacknowledged acknowledges it**
(SND.UNA = ISS; the FIN-WAIT-1 row a CLOSE in SYN-RECEIVED left). The log after the arrival is
established only if its send state latched the ACK of our SYN, and the latch is set only by an
ACK that advances SND.UNA past ISS (`sndStep`; RFC 9293 section 3.10.7.4, SYN-RECEIVED STATE:
"If SND.UNA < SEG.ACK =< SND.NXT, then enter ESTABLISHED state"). The log's send state reads
the row's (`snd_sync`), and the advance is the row's (`peerFin_go_acks_new`). -/
theorem peerFin_adv_of_syn_unacked {l : List (CallsEv Msg)} {at_ : Usize} {c c2 : conn.Conn Bf Rn}
    {inc : Inc Msg} {rs0 : ReceiveState} {bts : Bytes} {arv : Arrival} {sg : arrive.Seg}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sackLen : U8}
    {ack : U64} {ceHon : Bool} {q : List UInt32} {samp : Option UInt32}
    (hmatch0 : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (env : OpenEnv (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
    (hft : HasFourTuple c.state) (hiss_max : c.send.iss.val < c.send.max.val)
    (hui : c.send.una = c.send.iss)
    (hseg : SegRel sg arv.segment) (hack : arv.segment.header.flags.ack = true)
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sackLen = ok (.Go, c2))
    (hlift : seq.lift_seq c.send.una sg.ack = ok ack)
    (hready : established inc.agreed
      (inc.proto ++ [.received (openRx c c.now.val bts arv .process ceHon q samp)]) = true) :
    c.send.una.val < ack.val := by
  by_contra hn
  obtain ⟨x, hx⟩ : ∃ x : Rx, x = openRx c c.now.val bts arv .process ceHon q samp := ⟨_, rfl⟩
  rw [← hx] at hready
  have hss0 := hmatch0.snd_sync hft hiss_max
  have hiss_some : (sndState inc.agreed inc.proto).iss.isSome = true := by rw [hss0.1]; rfl
  have hsa0 : (sndState inc.agreed inc.proto).synAcked = false := by
    rw [hss0.2.2.2.1, hui]; simp
  have hnew := peerFin_go_acks_new (mem := mem) (laws := laws) (bts := bts) env hiss_some hseg hack
    hgo hlift ceHon q samp
  rw [← hx, decide_eq_false hn] at hnew
  have hactx : x.d.action = .process := by rw [hx]; rfl
  have hackx : x.seg.header.flags.ack = true := by rw [hx]; exact hack
  have hadvF : (lt32 (sndState inc.agreed inc.proto).una x.seg.header.ack &&
      le32 x.seg.header.ack (sndState inc.agreed inc.proto).nxt) = false := by
    cases hc : (lt32 (sndState inc.agreed inc.proto).una x.seg.header.ack &&
        le32 x.seg.header.ack (sndState inc.agreed inc.proto).nxt) with
    | false => rfl
    | true =>
      have h0 := hnew
      unfold acksNew at h0
      rw [(TcpLayerTopCloseArriveFinAckRfc.una_snoc_process inc.agreed inc.proto x hactx hackx
        hiss_some).1, hc] at h0
      simp only [↓reduceIte] at h0
      rw [(Bool.and_eq_true_iff.mp hc).1] at h0
      cases h0
  have hS : (sndState inc.agreed (inc.proto ++ [.received x])).synAcked = false := by
    have e := (TcpLayerTopDataGeneralGoAckObs.observers_after inc.agreed inc.proto x []
      (fun _ h => by cases h)).1
    rw [List.append_nil] at e
    rw [e]
    unfold sndStep
    simp only [hactx, beq_self_eq_true, hackx, hiss_some, Bool.and_self, ↓reduceIte, hsa0, hadvF,
      Bool.and_false, Bool.or_false]
  unfold established at hready
  rw [hS, Bool.and_false] at hready
  cases hready

/-- **An ACK of nothing new at SND.UNA = ISS leaves our SYN unacknowledged in the log**
(RFC 9293 section 3.10.7.4: SEG.ACK =< SND.UNA is a duplicate): the send state latches the ACK of
our SYN only on an ACK that advances SND.UNA (`sndStep`), and the row's SND.UNA reads the log's
(`snd_sync`, `peerFin_go_acks_new`). -/
theorem peerFin_synAcked_false_of_syn_nonadv {l : List (CallsEv Msg)} {at_ : Usize}
    {c c2 : conn.Conn Bf Rn}
    {inc : Inc Msg} {rs0 : ReceiveState} {bts : Bytes} {arv : Arrival} {sg : arrive.Seg}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sackLen : U8}
    {ack : U64} {ceHon : Bool} {q : List UInt32} {samp : Option UInt32}
    (hmatch0 : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (env : OpenEnv (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
    (hft : HasFourTuple c.state) (hiss_max : c.send.iss.val < c.send.max.val)
    (hui : c.send.una = c.send.iss)
    (hseg : SegRel sg arv.segment) (hack : arv.segment.header.flags.ack = true)
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sackLen = ok (.Go, c2))
    (hlift : seq.lift_seq c.send.una sg.ack = ok ack)
    (hn : ¬ c.send.una.val < ack.val) :
    (sndState inc.agreed
      (inc.proto ++ [.received (openRx c c.now.val bts arv .process ceHon q samp)])).synAcked =
      false := by
  obtain ⟨x, hx⟩ : ∃ x : Rx, x = openRx c c.now.val bts arv .process ceHon q samp := ⟨_, rfl⟩
  rw [← hx]
  have hss0 := hmatch0.snd_sync hft hiss_max
  have hiss_some : (sndState inc.agreed inc.proto).iss.isSome = true := by rw [hss0.1]; rfl
  have hsa0 : (sndState inc.agreed inc.proto).synAcked = false := by
    rw [hss0.2.2.2.1, hui]; simp
  have hnew := peerFin_go_acks_new (mem := mem) (laws := laws) (bts := bts) env hiss_some hseg hack
    hgo hlift ceHon q samp
  rw [← hx, decide_eq_false hn] at hnew
  have hactx : x.d.action = .process := by rw [hx]; rfl
  have hackx : x.seg.header.flags.ack = true := by rw [hx]; exact hack
  have hadvF : (lt32 (sndState inc.agreed inc.proto).una x.seg.header.ack &&
      le32 x.seg.header.ack (sndState inc.agreed inc.proto).nxt) = false := by
    cases hc : (lt32 (sndState inc.agreed inc.proto).una x.seg.header.ack &&
        le32 x.seg.header.ack (sndState inc.agreed inc.proto).nxt) with
    | false => rfl
    | true =>
      have h0 := hnew
      unfold acksNew at h0
      rw [(TcpLayerTopCloseArriveFinAckRfc.una_snoc_process inc.agreed inc.proto x hactx hackx
        hiss_some).1, hc] at h0
      simp only [↓reduceIte] at h0
      rw [(Bool.and_eq_true_iff.mp hc).1] at h0
      cases h0
  have e := (TcpLayerTopDataGeneralGoAckObs.observers_after inc.agreed inc.proto x []
    (fun _ h => by cases h)).1
  rw [List.append_nil] at e
  rw [e]
  unfold sndStep
  simp only [hactx, beq_self_eq_true, hackx, hiss_some, Bool.and_self, ↓reduceIte, hsa0, hadvF,
    Bool.and_false, Bool.or_false]

/-- **An ACK of our SYN at SND.UNA = ISS establishes the log** (RFC 9293 section 3.10.7.4,
SYN-RECEIVED STATE: "If SND.UNA < SEG.ACK =< SND.NXT, then enter ESTABLISHED state"): the ACK
advances the log's SND.UNA (`peerFin_go_acks_new`), which is ISS, so `sndStep` latches it; the
peer's SYN is kept by a receive without SYN. -/
theorem peerFin_est_after_of_syn_adv {l : List (CallsEv Msg)} {at_ : Usize}
    {c c2 : conn.Conn Bf Rn}
    {inc : Inc Msg} {rs0 : ReceiveState} {bts : Bytes} {arv : Arrival} {sg : arrive.Seg}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sackLen : U8}
    {ack : U64} {ceHon : Bool} {q : List UInt32} {samp : Option UInt32}
    (hmatch0 : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (env : OpenEnv (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
    (hft : HasFourTuple c.state) (hiss_max : c.send.iss.val < c.send.max.val)
    (hui : c.send.una = c.send.iss)
    (hseg : SegRel sg arv.segment) (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true)
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sackLen = ok (.Go, c2))
    (hlift : seq.lift_seq c.send.una sg.ack = ok ack)
    (hadv : c.send.una.val < ack.val) :
    established inc.agreed
      (inc.proto ++ [.received (openRx c c.now.val bts arv .process ceHon q samp)]) = true := by
  obtain ⟨x, hx⟩ : ∃ x : Rx, x = openRx c c.now.val bts arv .process ceHon q samp := ⟨_, rfl⟩
  rw [← hx]
  have hss0 := hmatch0.snd_sync hft hiss_max
  have hiss_some : (sndState inc.agreed inc.proto).iss.isSome = true := by rw [hss0.1]; rfl
  have hnew := peerFin_go_acks_new (mem := mem) (laws := laws) (bts := bts) env hiss_some hseg hack
    hgo hlift ceHon q samp
  rw [← hx, decide_eq_true hadv] at hnew
  have hactx : x.d.action = .process := by rw [hx]; rfl
  have hackx : x.seg.header.flags.ack = true := by rw [hx]; exact hack
  have hsynx : x.seg.header.flags.syn = false := by rw [hx]; exact hsyn
  have hadvT : (lt32 (sndState inc.agreed inc.proto).una x.seg.header.ack &&
      le32 x.seg.header.ack (sndState inc.agreed inc.proto).nxt) = true := by
    cases hc : (lt32 (sndState inc.agreed inc.proto).una x.seg.header.ack &&
        le32 x.seg.header.ack (sndState inc.agreed inc.proto).nxt) with
    | true => rfl
    | false =>
      have h0 := hnew
      unfold acksNew at h0
      rw [(TcpLayerTopCloseArriveFinAckRfc.una_snoc_process inc.agreed inc.proto x hactx hackx
        hiss_some).1, hc] at h0
      simp only [Bool.false_eq_true, ↓reduceIte, TcpProtoSpec.SendStream.lt32_self] at h0
  have hS : (sndState inc.agreed (inc.proto ++ [.received x])).synAcked = true := by
    have e := (TcpLayerTopDataGeneralGoAckObs.observers_after inc.agreed inc.proto x []
      (fun _ h => by cases h)).1
    rw [List.append_nil] at e
    rw [e]
    unfold sndStep
    simp only [hactx, beq_self_eq_true, hackx, hiss_some, Bool.and_self, ↓reduceIte, hadvT,
      Bool.and_true]
    rw [hss0.1, hss0.2.1, hui]
    simp
  have hps := (TcpLayerTopDataProcSnd.nonSyn_observers_snoc_rx inc.agreed inc.proto x hsynx).1
  unfold established
  rw [hps, hS, env.peer_syn]
  rfl

/-- **The ACK of our SYN on the FIN-WAIT-1 row a CLOSE in SYN-RECEIVED left** (SND.UNA = ISS,
RFC 9293 section 3.10.7.4): our SYN and FIN are all that was sent (SND.MAX <= ISS + 2: no text
queued, `RowMatchesInc.syn_unacked_no_text`), so after the advancing ACK at most the FIN octet
is outstanding and the ACK check takes no SACK entry (`fw1_iss_ack_cong`). It keeps SMSS,
counts no duplicate ACK, leaves no fast recovery and no previous loss window
(`RowReads.fw1_syn_cong`), and keeps `recover` (`AckSackStage.advancing_recovery`: only a SACK
entry moves it). -/
theorem peerFin_fw1_iss_ack {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {at_ : Usize} {c c2 : conn.Conn Bf Rn} {inc : Inc Msg}
    {rs0 : ReceiveState} {sg : arrive.Seg}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sackLen : U8} {ack pos : U64}
    (hRows : RowsInv mem laws config key s cs l) (hslot : SlotSome mem s at_ c)
    (hmatch0 : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (hrec : RowRecords (runsLaw laws) c inc)
    (env : OpenEnv (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
    (hfw1 : c.state = .FinWait1) (hui : c.send.una = c.send.iss)
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sackLen = ok (.Go, c2))
    (hlift : seq.lift_seq c.send.una sg.ack = ok ack)
    (hpos : seq.lift_seq c.recv.next sg.seq = ok pos)
    (hlo : c.send.una.val - c.send.max_window.val ≤ ack.val) (hhi : ack.val ≤ c.send.max.val)
    (hadv : c.send.una.val < ack.val) :
    c.send.max.val ≤ c.send.iss.val + 2 ∧
    c2.congestion.mss = c.congestion.mss ∧ c2.congestion.duplicate_acks = 0#u64 ∧
    c2.congestion.recovery ≠ .Fast ∧ c2.send_cold.prev_loss_end = 0#u64 ∧
    c2.congestion.recover = c.congestion.recover ∧
    (ack.val ≤ c.send.iss.val + 1 →
      c2.cc.cubic.epoch_active = true → c.cc.cubic.epoch_active = true) ∧
    ((ack.val ≤ c.send.iss.val + 1 ∨
        ∃ at' : U64, c.send.fin = .Sent at' ∧ at'.val ≤ c.send.iss.val + 1) →
      c2.congestion.cwnd.val ≤ c.congestion.cwnd.val) := by
  have hft : HasFourTuple c.state := by rw [hfw1]; trivial
  have wf0 := slotWf_of_rowsInv hRows hslot
  unfold TcpLayerTopHandshakeSynRecvEndNextDefs.SlotWf at wf0
  have sendRing := wf0.send_ring
  have board := wf0.sack_board
  have hConnected := wf0.connected
  obtain ⟨issCycle, -, -, -, maxLimit, span, -, -, shift, -, -, -, -, -, -, -, rttConfig, rtt,
    -, -, -, -, -, -, -, congestion, -⟩ := hConnected hft
  have flight : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
    apply (span_of_room span).trans_lt
    simp only [UScalarTy.numBits]
    rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> decide
  have hcong := (hrec.2.1.fw1_syn_cong (Or.inl hfw1) hui).1
  -- SND.MAX <= ISS + 2: no text queued (`syn_unacked_no_text`), the FIN octet at most
  have hmax2 := TcpLayerTopHandshakeSynRecvGoCong.fw1_iss_max_le hRows hslot hmatch0 hfw1 hui
  obtain ⟨hmss, hdup, hnf2, hprev, hepoch, hcwnd⟩ :=
    TcpLayerTopHandshakeSynRecvGoCong.fw1_iss_ack_cong (bufLaw laws) (runsLaw laws) hgo
      hfw1 hui board sendRing congestion issCycle maxLimit shift rttConfig rtt flight
      hcong.not_fast hcong.prev_loss_zero hmax2 hlift hpos hlo hhi hadv
  -- `recover` moves only on a SACK entry, which leaves fast recovery on
  have flight' : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
    rw [UScalarTy.Usize_numBits_eq]
    have := env.flight_le
    rcases System.Platform.numBits_eq with hb | hb <;> rw [hb] <;> omega
  obtain ⟨_step, c3, r, hrun3, -, stage, -, -, -, -, hcr, -⟩ :=
    TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_sack_stage_spec _ _ _ _
      (bufLaw laws) (runsLaw laws) c sg sack sackLen ack hlift ⟨hlo, hhi⟩ env.state env.cold
      env.send_buf env.sacked env.iss_lo
      (by have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega)
      env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
      (by have := env.una_le_max; have := env.max_lim; omega) env.next_lim env.send_shift
      env.cong env.rtt_valid env.rtt_bounded flight'
  rw [hgo] at hrun3
  obtain ⟨-, hc3⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj hrun3)
  subst hc3
  have hrecover : c2.congestion.recover = c.congestion.recover := by
    rcases TcpLayerTopCloseArriveAckSyncSpec.AckSackStage.advancing_recovery _ _ _ _ stage hadv with
      h | ⟨-, -, hfast, -⟩
    · rw [hcr]; exact h
    · rw [← hcr] at hfast; exact absurd hfast hnf2
  exact ⟨hmax2, hmss, hdup, hnf2, hprev, hrecover, hepoch, hcwnd⟩

#print axioms peerFin_fw1_iss_ack

/-- **`ProcRowOk` for the in-order `<FIN>` (text or none, `c'.recv.fin = true`) on `FinWait1`**, past our SYN or at SND.UNA = ISS
(a CLOSE in SYN-RECEIVED), where the arrival is the ACK of our SYN (`peerFin_adv_of_syn_unacked`;
its `snd_sync` is `go_snd_sync_syn`, its crossing check reads `RowReads.shift_off`, and the old log
holds no congestion record for `ecn_sync`) (`FinWait1 → Closing`, or `→ TimeWait` when the ACK also
covers our FIN): assembled through
`peerFin_procRowOk_of_match`. Our sent FIN is in flight (`close_fin_flight`); the state, its
TIME-WAIT entry and timer come from `TcpLayerTopCloseArrivePeerFinInOrder.peerFin_finWait1_in_order_state_sync`; `retrans_sync` and
`retrans_timer_ge_lastSend` hold at `TimeWait` through `SND.UNA = SND.MAX`; `AdvReactionOk` and
`rto_sync`, `last_send_rto`, `karn_sync`, `urgent_sync` are proved on a non-advancing ACK and
on an advancing one (from the ACK stage, in CLOSING and in TIME-WAIT; at SND.UNA = ISS as on
CLOSING, `close_go_rto_sync_synack`). `cong_sync` at SND.UNA = ISS is `synRecv_go_cong_sync`
(the old log holds no congestion record; the ACK takes no SACK entry, `peerFin_fw1_iss_ack`).
The rest is `hleaf`: the reaction, `cong_sync` past our SYN and `ecn_sync` on an ACK of nothing new;
the zero-window probe reading (`proc_zwp`), `retrans_sync` and `retrans_timer_ge_lastSend` at
`Closing` come from the ACK stage, which keeps its row while our FIN is unacknowledged. -/
theorem peerFin_finWait1_procRowOk {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64} {at_ : Usize}
    {c c2 c' : conn.Conn Bf Rn} {init : List (Inc Msg)} {inc : Inc Msg} {rs0 : ReceiveState}
    {net : Network} {bts : Bytes} {arv : Arrival} {m : RecvMore} {sg : arrive.Seg} {bytes : Slice U8}
    {decoded : fictionet_proto_tcp.segment.Decoded} {ack : U64} {tv : U32}
    (hrel : TcpTopRel mem laws config key s l h)
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRows : RowsInv mem laws config key s cs l) (hNB : NotBeforeInv mem laws s cs l)
    (hDue : DueInv mem laws s cs l)
    (hslot : SlotSome mem s at_ c)
    (hfw1 : c.state = .FinWait1)
    (hfresh : c.recv.fin = false) (hnoKept : TcpLayerTopCloseArriveFinTakeKept.KeptDirect c sg)
    (hcs_nm : cs (slotRecordId at_ c) = init ++ [inc])
    (hmatch0 : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (hrec : RowRecords (runsLaw laws) c inc)
    (env : OpenEnv (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
    (offers : TcpLayerTopDataGeneralEnvTrace.CrossingOffers c inc.agreed inc.proto)
    (hnow : c.now.val = (tcpHostForm config.receive_bytes key).clock l now)
    (hrecv : Received net bts (.accept arv.segment))
    (hseg : SegRel sg arv.segment)
    (hdisc : (discardsSyn arv || (arv.segment.header.flags.syn && net.localGroup)) = false)
    (hnet : network inc.pair = some net)
    (hloc : m.localAddress = inc.pair.localSocket.address)
    (hdst : arv.segment.header.dstPort = inc.pair.localSocket.port)
    (hsrc : arv.segment.header.srcPort = inc.pair.remoteSocket.port)
    (hret : arv.returnRoute.isSome → m.ipOptions.any ipOptionUnderstood)
    (hverd : rxVerd c arv.segment = .accept)
    (hrst : arv.segment.header.flags.rst = false) (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true) (hfin : arv.segment.header.flags.fin = true)
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length)
    (hdata : ∀ i, i < sg.text.val →
      arv.segment.data.getD i 0 = UInt8.ofNat (bytes.val.getD (sg.at.val + i) 0#u8).val)
    (htaken : c'.recv.fin = true)
    (hchecks : TcpLayerTopDataGeneralOpenBranch.missingStamp c sg = false ∧
      TcpLayerTopDataGeneralOpenBranch.ChecksPass mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst c sg)
    (hactOk : ∀ ceHon q samp, ActionOk (tcpLocalConfigOf config.receive_bytes key) inc.agreed inc.proto
      (openRx c c.now.val bts arv .process ceHon q samp))
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg
      (runSack c decoded sg arv.ce) (runSackLen c decoded sg arv.ce) = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes
      (runSack c decoded sg arv.ce) (runSackLen c decoded sg arv.ce)
      (if sackUsed c decoded sg arv.ce then arv.ce else false) = ok (arrive.Reply.None, c'))
    (hlift : seq.lift_seq c.send.una sg.ack = ok ack)
    (htv : conn.Conn.tx_tsval mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c = ok tv)
    (hready : (established inc.agreed
      (inc.proto ++ [.received (openRx c c.now.val bts arv .process (arv.ce && ecnOn c) []
        (sampOf c sg.stamps ack tv))]) ||
      ((peerSyn inc.proto).isSome && (ourFinSeq inc.proto).isSome)) = true)
    (hclk : s.clock.val ≤ s'.clock.val)
    (hnow_le : c.now.val ≤ s'.clock.val)
    (hpr_off : c.idle = .Off → c.probes_unanswered = 0#u8)
    (hleaf :
      let samp := sampOf c sg.stamps ack tv
      let optRtt := rttOf c sg.stamps ack tv
      let x := openRx c c.now.val bts arv .process (arv.ce && ecnOn c) [] samp
      let optCong := pinCong c c2 c' ack
      let emitCwndRed := pinCwndRed c c2 ack sg
      let rs := pinReaction c c2 c' ack sg c.now.val
      let es := burstEs x.t optRtt (TcpLayerTopDataGeneralGoTextUrg.urgentReport c c' sg) optCong emitCwndRed ++ rs
      let rest := advRest (slotRecordId at_ c) x.t optRtt (TcpLayerTopDataGeneralGoTextUrg.urgentReport c c' sg) optCong emitCwndRed rs
      let inc' := procInc inc (Entry.received x m :: es)
      let l' := l ++ procEv (slotRecordId at_ c) inc.pair x m :: rest
      ((¬ c.send.una.val < ack.val ∧ optCong = none ∧ emitCwndRed = false) ∨
        AdvReactionOk (tcpLocalConfigOf config.receive_bytes key) net inc.agreed (entries inc.log)
          x m optRtt (TcpLayerTopDataGeneralGoTextUrg.urgentReport c c' sg) optCong emitCwndRed) ∧
      (¬ (c.send.una = c.send.iss ∧ ¬ c.send.una.val < ack.val) →
        ReactionStep config.receive_bytes key net inc.agreed inc.start.isReopened
          (entries inc.log ++ Entry.received x m :: burstEs c.now.val optRtt (TcpLayerTopDataGeneralGoTextUrg.urgentReport c c' sg) optCong emitCwndRed) rs) ∧
      (c.send.iss.val < c.send.una.val →
        Fld.cong_sync.holds (bufLaw laws) (runsLaw laws) l' (slotRecordId at_ c) c' inc')) :
    let samp := sampOf c sg.stamps ack tv
    let optRtt := rttOf c sg.stamps ack tv
    ∃ (optCong : Option CongestionVars) (emitCwndRed : Bool) (rs : List (Entry Msg)),
      let x := openRx c c.now.val bts arv .process (arv.ce && ecnOn c) [] samp
      let es : List (Entry Msg) := burstEs x.t optRtt (TcpLayerTopDataGeneralGoTextUrg.urgentReport c c' sg) optCong emitCwndRed ++ rs
      let rest : List (CallsEv Msg) :=
        advRest (slotRecordId at_ c) x.t optRtt (TcpLayerTopDataGeneralGoTextUrg.urgentReport c c' sg) optCong emitCwndRed rs
      let inc' := procInc inc (Entry.received x m :: es)
      let l' := l ++ procEv (slotRecordId at_ c) inc.pair x m :: rest
      AdvReactionOk (tcpLocalConfigOf config.receive_bytes key) net inc.agreed (entries inc.log)
        x m optRtt (TcpLayerTopDataGeneralGoTextUrg.urgentReport c c' sg) optCong emitCwndRed ∧
      (∀ e ∈ rs, Reaction e ∧ e.time = c.now.val) ∧
      ReactionStep config.receive_bytes key net inc.agreed inc.start.isReopened
        (entries inc.log ++ Entry.received x m :: burstEs c.now.val optRtt (TcpLayerTopDataGeneralGoTextUrg.urgentReport c c' sg) optCong emitCwndRed)
        rs ∧
      ProcRowOk mem laws config key s' l' at_ c' inc' ∧ TcpLayerTopRowRecovery.RtoEst c' inc' ∧
      (∀ t y, Entry.lossDetected t y ∈ rs → y = UInt32.ofNat c'.send.una.val) := by
  have hopen : IsOpenDataState c.state := by simp [IsOpenDataState, hfw1]
  obtain ⟨pos, hpos, -⟩ := TcpLayerAcceptable.ok_of_spec
    (TcpLayerAcceptable.lift_seq_spec c.recv.next sg.seq (by
      have := env.next_lim; have : seq.LIMIT.val = 2 ^ 62 := by unfold seq.LIMIT; decide
      omega))
  have hft : HasFourTuple c.state := open_data_has_four_tuple hopen
  have hiss_max : c.send.iss.val < c.send.max.val :=
    TcpLayerTopDataGeneralEnvTrace.iss_lt_max_of_slot hRows hR hslot (Or.inr (Or.inl hfw1))
      (by rw [hcs_nm]; simp) hmatch0
  -- Past our SYN, or at SND.UNA = ISS (a CLOSE in SYN-RECEIVED), where the arrival is the ACK of
  -- our SYN (`peerFin_adv_of_syn_unacked`).
  have hsa : c.send.iss.val < c.send.una.val ∨ c.send.una = c.send.iss := by
    by_cases hui : c.send.una = c.send.iss
    · exact Or.inr hui
    · left
      have := env.iss_le_una
      have hne : c.send.una.val ≠ c.send.iss.val := fun e => hui (UScalar.eq_of_val_eq e)
      omega
  -- The log after the receive is established past our SYN or on the ACK of it
  -- (`peerFin_est_after_of_syn_adv`); at SND.UNA = ISS an ACK of nothing new leaves it
  -- unestablished (`peerFin_synAcked_false_of_syn_nonadv`): FIN-WAIT-1 entered by a CLOSE in
  -- SYN-RECEIVED, where the FIN is taken on the peer's SYN and our FIN (`receiveArrival`).
  have hestAfterOf : ¬ (c.send.una = c.send.iss ∧ ¬ c.send.una.val < ack.val) →
      established inc.agreed (inc.proto ++ [.received (openRx c c.now.val bts arv .process
        (arv.ce && ecnOn c) [] (sampOf c sg.stamps ack tv))]) = true := by
    intro hn
    by_cases hui : c.send.una = c.send.iss
    · exact peerFin_est_after_of_syn_adv hmatch0 env hft hiss_max hui hseg hsyn hack hgo hlift
        (Classical.byContradiction fun h => hn ⟨hui, h⟩)
    · exact peerFin_est_after_of_una_ne hmatch0 env hft hsyn hui
  -- At SND.UNA = ISS on an ACK of nothing new the ACK check runs `accept_ack` alone
  -- (`fw1_iss_quiet_ack`): it keeps the recovery state and starts no CUBIC epoch.
  have hissQuiet : c.send.una = c.send.iss → ¬ c.send.una.val < ack.val →
      c2.congestion.recovery = c.congestion.recovery ∧ c.congestion.recovery ≠ .Fast ∧
      (c2.cc.cubic.epoch_active = true → c.cc.cubic.epoch_active = true) := fun hui hadv => by
    obtain ⟨-, -, -, hnf, hkept, hep⟩ := TcpLayerTopDataArriveQuietResidual.fw1_iss_quiet_ack hR
      hRows hslot hcs_nm hmatch0 hrec env (Or.inr (Or.inl hfw1)) hui hseg
      (peerFin_noadv_of_le env hseg hlift (Nat.le_of_not_lt hadv)) hgo
    exact ⟨hkept, hnf, hep⟩
  obtain ⟨hreact_or, hstep, hcongPast⟩ := hleaf
  obtain ⟨hrs_all, hpin, hpinE0, -⟩ := pin_facts (c := c) (c2 := c2) (c' := c') (ack := ack) (sg := sg) (t := c.now.val)
  have hrs : ∀ e ∈ pinReaction c c2 c' ack sg c.now.val, Reaction e ∧ e.time = c.now.val :=
    fun e he => (hrs_all e he).1
  have hrs_nortt : ¬ c.send.una.val < ack.val →
      ∀ e ∈ pinReaction c c2 c' ack sg c.now.val, e.isRtt = false := fun _ e he => (hrs_all e he).2
  have hpinE := fun (hA : c.send.una.val < ack.val) (hE : TcpLayerTopDataGeneralGoAdvCongCc.advEntered c c2 ack) =>
    And.intro ((hpinE0 hE).1 hA) (hpinE0 hE).2
  clear hrs_all hpinE0
  generalize hrsDef : pinReaction c c2 c' ack sg c.now.val = rs at hstep hcongPast hrs hrs_nortt hpin hpinE
  generalize hcrDef : pinCwndRed c c2 ack sg = emitCwndRed at hreact_or hstep hcongPast hpin hpinE
  generalize hocDef : pinCong c c2 c' ack = optCong at hreact_or hstep hcongPast hpin hpinE
  let samp := sampOf c sg.stamps ack tv
  let optRtt := rttOf c sg.stamps ack tv
  let x := openRx c c.now.val bts arv .process (arv.ce && ecnOn c) [] samp
  let es := burstEs x.t optRtt (TcpLayerTopDataGeneralGoTextUrg.urgentReport c c' sg) optCong emitCwndRed ++ rs
  let rest := advRest (slotRecordId at_ c) x.t optRtt (TcpLayerTopDataGeneralGoTextUrg.urgentReport c c' sg) optCong emitCwndRed rs
  let r_evs := procEv (slotRecordId at_ c) inc.pair x m :: rest
  have hreact_full : AdvReactionOk (tcpLocalConfigOf config.receive_bytes key) net inc.agreed
      (entries inc.log) x m optRtt (TcpLayerTopDataGeneralGoTextUrg.urgentReport c c' sg) optCong emitCwndRed := by
    rcases hreact_or with ⟨hnadv, rfl, rfl⟩ | hr
    · have hs0 : samp = none := by unfold samp sampOf; simp [hnadv]
      have hr0 : optRtt = none := by unfold optRtt rttOf; simp [hnadv]
      have hx0 : x = openRx c c.now.val bts arv .process (arv.ce && ecnOn c) [] none := by
        simp only [x, hs0]
      rw [hx0, hr0]
      exact peerFin_nonAdv_advReactionOk_urg hmatch0 env hft hiss_max hseg hack hgo hlift hnadv _
    · exact hr
  refine ⟨optCong, emitCwndRed, rs, hreact_full, hrs, ?_⟩
  have hes : ∀ e ∈ es, ReactEntry e := burstEs_react hrs
  -- our sent FIN is the last octet and not yet acknowledged
  have hflight := TcpLayerTopDataGeneralGoTakesText.close_fin_flight hR hRows hslot hcs_nm hmatch0
    (Or.inr (Or.inr hfw1))
  have hfin_flight : ∀ at' : U64, c.send.fin = .Sent at' →
      c.send.una.val ≤ at'.val → at'.val + 1 = c.send.max.val := fun at' hs _ => (hflight at' hs).2
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, htk, _, hack_owed', howes', hnext', _, hearly0, hrep', hgen, _, _, _, hnow', _, _, hbuf_k⟩ :=
    TcpLayerTopCloseArrivePeerFinInOrder.peerFin_in_order_step hRows hslot hmatch0 env (Or.inr (Or.inl hfw1)) hfresh
      hnoKept hseg hrst hsyn hack hfin hverd hbytes hchecks.1 hchecks.2 hgo hrun htaken
  have hrfin' : c'.recv.fin = true := htaken
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hrq, _, _⟩ :=
    TcpLayerTopCloseArrivePeerFinInOrder.peerFin_in_order_log hRows hslot hmatch0 env (Or.inr (Or.inl hfw1))
      hfresh hnoKept hseg hrst hsyn hack hfin hverd hbytes hchecks.1 hchecks.2 hgo hrun htaken
      samp hready
  obtain ⟨hring_in, hearly_cap_in, hearly_runs_in, -, hirs_in, hedge_in, hnext_ge_in,
      hnext_le_in⟩ :=
    TcpLayerTopCloseArrivePeerFinInOrderRecv.peerFin_in_order_ring hRows hslot hmatch0 env (Or.inr (Or.inl hfw1))
      hfresh hnoKept hseg hrst hsyn hack hfin hverd hbytes hgo hrun htaken
  obtain ⟨hcl_tw, hst_sync, hTW, hcl_fin, hcl_nacked⟩ :=
    TcpLayerTopCloseArrivePeerFinInOrder.peerFin_finWait1_in_order_state_sync hRows hslot
      hmatch0 env hfw1 hiss_max hflight hfresh hnoKept hseg hrst hsyn hack hfin hverd hbytes
      hchecks.1 hchecks.2 hgo hrun htaken samp hready
  obtain ⟨hcms', hst'3, _, hntw_t, hrto_fl, hpers_fl, hpers_w, hut_v, hidle_pos, hidle_ex,
      hwake_eq, hftw, hkam_wf, hutm_wf, hidle_iff, hrlo, hrhi, hkaf, hus, hos, hlh, hps,
      hidle', had_eq, hch_eq, hsum_eq, hlen_eq, hnag', hop', htos', hhop', hkam', hutm',
      hirs', hedge', hunack_le, hack_arm, htw_kao', hon_pr, hpa_eq⟩ :=
    TcpLayerTopCloseArrivePeerFinInOrder.peerFin_in_order_timers hRows hNB hslot hcs_nm hmatch0 env (Or.inr (Or.inl hfw1))
      hfresh hnoKept hseg hrst hsyn hack hfin hverd hbytes hchecks.1 hchecks.2 hgo hrun
      htaken (fun h2 => by rw [hfw1] at h2; cases h2) hclk
  obtain ⟨-, -, -, -, -, g_iss, g_max, g_uge, g_un, g_nm, -, -, -, -, -, -, -, g_agr, g_ends,
      g_has, g_lastw, g_set⟩ :=
    peerFin_slot_rows hRows hslot hopen env hgo htk had_eq hch_eq hsum_eq hlen_eq
  obtain ⟨hfin', -, -⟩ := peerFin_send_max_le_buf_and_fin_wf hRows hslot hopen env hgo htk hfin_flight
  have hnss' : c'.state ≠ .SynSent := by
    rcases hcl_tw with h0 | h0 <;> rw [h0] <;> intro h1 <;> cases h1
  -- SND.UNA after the ACK check
  obtain ⟨ack1, hlift1, hlo1, hhi1⟩ := open_go_ack_lift (mem := mem) (laws := laws) env hgo
  rw [hlift] at hlift1
  have hack1 : ack1 = ack := (TcpLayerArrive.ok_inj hlift1).symm
  rw [hack1] at hlo1 hhi1
  obtain ⟨_, _, _, _, hun2', _, _, _, _⟩ :=
    open_data_ack_go_fields hopen (slotWf_of_rowsInv hRows hslot)
      (hRows.cold_mask_sound _ _ hslot) hlift ⟨hlo1, hhi1⟩ hgo
  have huna_syn : c.send.una.val < ack.val → c'.send.una = ack := fun hadv => by
    rw [htk.send, hun2']; simp [hadv]
  have k_una0 : ¬ c.send.una.val < ack.val → c'.send.una = c.send.una := fun hadv => by
    rw [htk.send, hun2']; simp [hadv]
  -- The reaction of an ACK of nothing new at SND.UNA = ISS is empty: no SACK entry and no
  -- ECN-Echo cut (`not_eceCut_of_una_iss`), the recovery state kept, no cwnd change
  -- (`same_ack_no_eceCut_not_fast_quietReaction_nil_tail`).
  have hntw_iss : c.send.una = c.send.iss → ¬ c.send.una.val < ack.val → c'.state ≠ .TimeWait := by
    intro hui hadv htw
    have hum := (hTW htw).2.2
    have h1 := congrArg UScalar.val hum
    rw [k_una0 hadv, g_max] at h1
    have := congrArg UScalar.val hui
    omega
  have hstep' : ReactionStep config.receive_bytes key net inc.agreed inc.start.isReopened
      (entries inc.log ++ Entry.received x m :: burstEs c.now.val optRtt
        (TcpLayerTopDataGeneralGoTextUrg.urgentReport c c' sg) optCong emitCwndRed) rs := by
    by_cases hq : c.send.una = c.send.iss ∧ ¬ c.send.una.val < ack.val
    · obtain ⟨hui, hadv⟩ := hq
      have huiv := congrArg UScalar.val hui
      obtain ⟨hkept, hnf, -⟩ := hissQuiet hui hadv
      have hnE : ¬ TcpLayerTopDataGeneralGoAdvCongCc.advEntered c c2 ack := fun hE =>
        hnf (hkept ▸ hE.1)
      have hnoadv := peerFin_noadv_of_le env hseg hlift (Nat.le_of_not_lt hadv)
      obtain ⟨_, posLift, posUnadv, -⟩ :=
        TcpLayerTopDataGeneralGoReact.same_ack_lift (bufLaw laws) (runsLaw laws) env hseg hnoadv
      have ht : TcpLayerTopDataGeneralGoTakesText.TakesText c.state := Or.inr (Or.inl hfw1)
      have hkf1 : TcpLayerTopDataGeneralGoTakesText.TextAckKept c sg :=
        TcpLayerTopDataGeneralGoTakesText.textAckKept_of_not_advancing hR hRows hslot hcs_nm hmatch0
          (fun a ha => by
            rw [hlift] at ha
            obtain rfl := TcpLayerArrive.ok_inj ha
            exact hadv)
      have est2 : c2.state = c.state :=
        (TcpLayerTopDataGeneralGoTakesText.ack_go_state (bufLaw laws) (runsLaw laws) env ht hgo
          posLift).trans (hkf1.state_same posLift (Nat.not_lt.mpr posUnadv))
      obtain ⟨_, _, hrecv2, -⟩ :=
        open_data_ack_go_fields hopen (slotWf_of_rowsInv hRows hslot)
          (hRows.cold_mask_sound _ _ hslot) hlift ⟨hlo1, hhi1⟩ hgo
      have tecn := peerFin_tail_ecn env hseg hrst hsyn hack hverd hchecks.1 hchecks.2 hgo hrun
        (by rw [hrecv2]; exact env.next_lim) (by rw [← htk.reopen]; exact hftw)
      have hnil : pinReaction c c2 c' ack sg c.now.val = [] := by
        unfold pinReaction
        rw [ite_eq_right hnE, ite_eq_right hadv]
        exact TcpLayerTopDataArriveQuietResidual.same_ack_no_eceCut_not_fast_quietReaction_nil_tail
          (x := x) (bufLaw laws) (runsLaw laws) c.now.val env hseg hgo ht hkf1 hnoadv htk.send
          htk.congestion htk.agreed tecn (hntw_t (hntw_iss hui hadv)).1 est2
          (TcpLayerTopDataGeneralGoSameAckFields.not_eceCut_of_una_iss huiv)
          (fun _ h => by have := h.2.2.2.1; omega) hkept hnf
      rw [← hrsDef, hnil]
      exact TcpLayerTopDataGeneralGoReact.reactionStep_nil _ _ _ _ _ _
    · exact hstep hq
  refine ⟨hstep', ?_⟩
  have hsnd : Fld.snd_sync.holds (bufLaw laws) (runsLaw laws) (l ++ r_evs) (slotRecordId at_ c) c'
      (procInc inc (Entry.received x m :: es)) := by
    intro hft' hlt
    rcases hsa with hiu | hui
    · have h0 := peerFin_bare_snd_sync (l' := l ++ r_evs) (m := m) (x := x) hR hcs_nm hmatch0 env
        (Or.inr (Or.inl hfw1)) hiu hseg hsyn hack rfl rfl hgo htk.send hft' hlt
      rw [TcpLayerTopDataGeneralGoAdvRow.sndState_react inc x m es hes,
        TcpLayerTopDataGeneralGoAdvRow.peerSyn_react inc x m es hes]
      exact h0
    · -- the ACK of our SYN (`go_snd_sync_syn`), with the send shift in force read off the log
      -- (`snd_shift_now`, `RowReads.shift_off`)
      have hlast : (cs (slotRecordId at_ c)).getLast? = some inc := by rw [hcs_nm]; simp
      obtain ⟨net0, -, -, het0⟩ := (hR.1 (slotRecordId at_ c) hmatch0.in_names).2.2.2.2.2.2.2.2 inc
        (List.mem_of_getLast? hlast)
      have hph : phase inc.agreed inc.proto = .synchronized := by
        rw [hmatch0.phase_eq]; simp only [rowPhase, hfw1]
      have hshift : sndShiftNow inc.agreed inc.proto = c.agreed.send_shift.val :=
        TcpLayerTopSndShift.snd_shift_now hR hlast hmatch0 hft
          (by rw [hfw1]; intro h0; cases h0)
          (TcpLayerTopDataGeneralEnvTraceSyn.ourSyns_ne_nil_of_synchronized het0.2.2.2.2.1
            hmatch0.not_ended hph)
          (TcpLayerTopDataGeneralEnv.peerSyn_of_sync _ _ hph) hrec.2.1.shift_off
      by_cases hadv : c.send.una.val < ack.val
      · exact TcpLayerTopCloseArriveClosingGoMatch.go_snd_sync_syn (bufLaw laws) (runsLaw laws)
          (l' := l ++ r_evs) (nm' := slotRecordId at_ c) (x := x) (m := m) (es := es)
          env hmatch0 hft hui hiss_max hshift hseg hsyn hack rfl rfl hgo htk.send hes
          (by rw [huna_syn hadv]; exact hadv) hft' hlt
      · -- an ACK of nothing new: SND.UNA and IRS stay (`go_snd_sync_open`)
        have h0 := go_snd_sync_open (bufLaw laws) (runsLaw laws) (c' := c') (x := x) (m := m)
          env hmatch0 hft (by rw [hfw1]; intro h1; cases h1)
          (Or.inr ⟨k_una0 hadv, hirs_in⟩) hshift hseg hsyn hack rfl rfl hgo htk.send hft' hlt
        rw [TcpLayerTopDataGeneralGoAdvRow.sndState_react inc x m es hes,
          TcpLayerTopDataGeneralGoAdvRow.peerSyn_react inc x m es hes]
        exact h0
  -- The advancing ACK past our SYN: `rto_sync` from the run's own sample, `last_send_rto`,
  -- `karn_sync` and `urgent_sync` from the ACK stage, as on CLOSE-WAIT
  -- (`peerFin_closeWait_dup_procRowOk`). The ACK stage leaves its row (CLOSING) or, when this
  -- ACK covers our FIN, moves it to FIN-WAIT-2 keeping its send state, RTT state and Karn
  -- marker (`peerFin_est_adv_ack_stage`); the acknowledged offset of the old log is
  -- SND.UNA - ISS - 1 with our FIN queued, unsent or sent and unacknowledged.
  have hadv_rto : c.send.una.val < ack.val →
      Fld.rto_sync.holds (bufLaw laws) (runsLaw laws) (l ++ r_evs) (slotRecordId at_ c) c'
        (procInc inc (Entry.received x m :: es)) ∧
      Fld.last_send_rto.holds (bufLaw laws) (runsLaw laws) (l ++ r_evs) (slotRecordId at_ c) c'
        (procInc inc (Entry.received x m :: es)) ∧
      Fld.karn_sync.holds (bufLaw laws) (runsLaw laws) (l ++ r_evs) (slotRecordId at_ c) c'
        (procInc inc (Entry.received x m :: es)) ∧
      Fld.urgent_sync.holds (bufLaw laws) (runsLaw laws) (l ++ r_evs) (slotRecordId at_ c) c'
        (procInc inc (Entry.received x m :: es)) ∧
      TcpLayerTopRowRecovery.RtoEst c' (procInc inc (Entry.received x m :: es)) := by
    intro hadv
    by_cases hui : c.send.una = c.send.iss
    · -- SND.UNA = ISS: the ACK of our SYN, as on CLOSING (`close_go_rto_sync_synack`,
      -- `close_go_last_send_rto`, `close_go_karn_sync_adv`). The old log is not established;
      -- the ACK takes no SACK entry (`peerFin_fw1_iss_ack`), so its reaction is the
      -- congestion record and the ECN-Echo cut at most, with no sample.
      have hss0 := hmatch0.snd_sync hft hiss_max
      have hft' : HasFourTuple c'.state := by rcases hcl_tw with h0 | h0 <;> rw [h0] <;> trivial
      have huna_eq : c'.send.una = ack := huna_syn hadv
      have hsnd_new := hsnd hft' (by rw [g_iss, g_max]; exact hiss_max)
      rw [proto_procInc, TcpLayerTopDataGeneralGoAckObs.sndState_cwnd _ _ _ (cwndOnly_proj hes)]
        at hsnd_new
      have huna_rx : (sndState inc.agreed (inc.proto ++ [.received x])).una =
          UInt32.ofNat ack.val := by
        exact hsnd_new.2.1.trans (by rw [huna_eq])
      have hsaNew : (sndState inc.agreed (inc.proto ++ [.received x])).synAcked = true := by
        refine hsnd_new.2.2.2.1.trans ?_
        rw [g_iss, huna_eq]
        exact decide_eq_true (by have := congrArg UScalar.val hui; omega)
      have hnest : established inc.agreed inc.proto = false := by
        unfold established; rw [hss0.2.2.2.1, hui]; simp
      have hestAfter : established inc.agreed (inc.proto ++ [.received x]) = true :=
        hestAfterOf (fun h => h.2 hadv)
      obtain ⟨-, -, -, hnf2, -, -⟩ :=
        peerFin_fw1_iss_ack hRows hslot hmatch0 hrec env hfw1 hui hgo hlift hpos hlo1 hhi1 hadv
      obtain ⟨-, -, hor⟩ := hpin hadv (fun hE => hnf2 hE.1)
      let es2 : List (Entry Msg) :=
        TcpLayerTopDataProcBurst.optEntry (TcpLayerTopDataGeneralGoTextUrg.urgentReport c c' sg)
          (fun n => Entry.report x.t (.urgent n)) ++
        TcpLayerTopDataProcBurst.optEntry optCong (Entry.congestion x.t) ++
        TcpLayerTopDataProcBurst.optCwnd emitCwndRed x.t ++ rs
      have hes_split : es = TcpLayerTopDataProcBurst.optEntry optRtt (Entry.rtt x.t) ++ es2 := by
        simp [es, es2, burstEs, TcpLayerTopDataProcBurst.optEntry, List.append_assoc]
      have hes2_eq : es2 = burstEs x.t none (TcpLayerTopDataGeneralGoTextUrg.urgentReport c c' sg) optCong emitCwndRed ++ rs := by
        simp [es2, burstEs, TcpLayerTopDataProcBurst.optEntry]
      have hes2_react : ∀ e ∈ es2, ReactEntry e := by
        rw [hes2_eq]; exact burstEs_react hrs
      have hes2_nortt : ∀ e ∈ es2, e.isRtt = false := by
        rw [hes2_eq]; exact burstEs_nortt (fun e he => by rw [hor] at he; cases he)
      have hflight' : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
        rw [UScalarTy.Usize_numBits_eq]
        have := env.flight_le
        rcases System.Platform.numBits_eq with hb | hb <;> rw [hb] <;> omega
      have hmem : inc ∈ cs (slotRecordId at_ c) := by rw [hcs_nm]; simp
      obtain ⟨net0, hnet0_eq, -, htr0⟩ :=
        (hR.1 (slotRecordId at_ c) hmatch0.in_names).2.2.2.2.2.2.2.2 inc hmem
      -- `rto_sync`: the ACK check ends the handshake's RTT state (`begin_data`) and observes
      -- the ACK's sample on that row, which the receive tail keeps
      obtain ⟨hrto', hrtoEst'⟩ : Fld.rto_sync.holds (bufLaw laws) (runsLaw laws) (l ++ r_evs)
          (slotRecordId at_ c) c' (procInc inc (Entry.received x m :: es)) ∧
            TcpLayerTopRowRecovery.RtoEst c' (procInc inc (Entry.received x m :: es)) := by
        obtain ⟨_step2, c2', hrun2, syn⟩ :=
          TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_syn_observation_spec _ _ _ _
            (bufLaw laws) (runsLaw laws) c sg (runSack c decoded sg arv.ce)
            (runSackLen c decoded sg arv.ce) ack hlift ⟨hlo1, hhi1⟩ env.state env.cold
            env.send_buf env.sacked env.iss_lo
            (by have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega)
            env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
            (by have := env.una_le_max; have := env.max_lim; omega) env.next_lim env.send_shift
            env.cong env.rtt_valid env.rtt_bounded hflight'
        rw [hgo] at hrun2
        obtain ⟨-, hc2⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj hrun2)
        obtain ⟨xr, valid, cfg, began, obs, xnow, xkarn, xagr, xoff⟩ := syn hui hadv
        have e_rtt : c'.incarnation.rtt = c2.incarnation.rtt := htk.rtt
        rw [← hc2, ← e_rtt] at obs
        have htvx : conn.Conn.tx_tsval mem.coreconvertAsRefSelf_BufferSliceU8Inst
            mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
            mem.coreconvertAsMutSelf_RunsSliceRunInst xr = ok tv := by
          rw [TcpLayerTopHandshakeSynRecvGoRtt.tx_tsval_congr _ _ _ _ xnow xoff]; exact htv
        have hnative : optRtt =
            (TcpLayerTopCloseArriveAckSpec.ackRttSample xr sg.stamps ack tv).map
              fun sample => sample.acknowledged_at.val - sample.sent_at.val := by
          rw [TcpLayerTopHandshakeSynRecvGoRtt.ackRttSample_congr sg.stamps ack tv xnow xkarn xagr]
          exact TcpLayerTopDataGeneralGoRttInputs.w_rtt_native_of hadv htv tv htv
        rw [hes_split]
        refine And.imp id (fun h _ => h) ?_
        exact (TcpLayerTopHandshakeSynRecvGoRtt.establishing_ack_rto_sync
          (l' := l ++ r_evs) (nm' := slotRecordId at_ c) (x := x) (m := m) (t := x.t) (es2 := es2)
          hmatch0 hft hnest hestAfter hes2_react hes2_nortt began cfg obs htvx hnative
          (hNB.rtt_min_floor at_ c hslot).2 (hrec.1.rto_est_sync hft))
      -- `last_send_rto`: every last send's RTO is at most the RTO now (`lastSend_rto_le`)
      have hlast' : Fld.last_send_rto.holds (bufLaw laws) (runsLaw laws) (l ++ r_evs)
          (slotRecordId at_ c) c' (procInc inc (Entry.received x m :: es)) := by
        rw [hes_split]
        have hlog : entries (procInc inc (.received x m ::
            (TcpLayerTopDataProcBurst.optEntry optRtt (Entry.rtt x.t) ++ es2))).log =
            entries inc.log ++ Entry.received x m ::
              (TcpLayerTopDataProcBurst.optEntry optRtt (Entry.rtt x.t) ++ es2) := by
          rw [procInc_entries]
        dsimp only [Fld.holds]
        intro _ _ y t0 r0 _ hls
        rw [hlog] at hls ⊢
        exact TcpLayerTopCloseArriveClosingGoTiming.lastSend_rto_le _ _
          (TcpLayerTopCloseArriveClosingGoTiming.shapeOk_receive_react _ x m x.t optRtt es2
            htr0.1 hes2_react) y t0 r0 hls
      -- `urgent_sync` (RFC 9293 section 3.7.5): nothing of the stream was acknowledged before
      have hurg' : Fld.urgent_sync.holds (bufLaw laws) (runsLaw laws) (l ++ r_evs)
          (slotRecordId at_ c) c' (procInc inc (Entry.received x m :: es)) := by
        obtain ⟨-, hurg2, -, -, r_uact, -, -⟩ :=
          peerFin_est_adv_ack_stage env (Or.inr hfw1) hlift hadv hhi1 hgo
        have hold_off : ackedStreamOffset inc.agreed inc.proto =
            c.send.una.val - (c.send.iss.val + 1) := by
          have hsa0 : (sndState inc.agreed inc.proto).synAcked = false := by
            rw [hss0.2.2.2.1, hui]; exact decide_eq_false (Nat.lt_irrefl _)
          have h0 := TcpLayerTopDataSend.ackedStreamOffset_zero_of_synAcked_false (entries inc.log)
            htr0.1 htr0.events_ok hsa0
          change ackedStreamOffset inc.agreed inc.proto = 0 at h0
          rw [h0]
          have := congrArg UScalar.val hui
          omega
        exact TcpLayerTopDataGeneralGoAdvRow.advancing_ack_urgent_sync_of_offset hmatch0 hft
          hold_off env.una_le_max env.flight_le (Or.inr ⟨hui, hsaNew⟩) hadv hhi1 huna_rx hes g_iss
          (by rw [htk.send_cold]; exact hurg2) (by rw [htk.send_cold]; exact r_uact)
      -- `karn_sync` (RFC 6298 section 3): a marker the run clears with Timestamps off is
      -- covered by this ACK (`arrive_ack_with_karn_kept_syn`), so the run takes its sample, the
      -- first reaction entry; otherwise the marker and its history are the old row's
      -- (`advancing_ack_karn_received` on `arrive_ack_with_advancing_karn_spec`).
      have hkarn' : Fld.karn_sync.holds (bufLaw laws) (runsLaw laws) (l ++ r_evs)
          (slotRecordId at_ c) c' (procInc inc (Entry.received x m :: es)) := by
        obtain ⟨_step3, c3, hrun3, s_karn⟩ :=
          TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_advancing_karn_spec _ _ _ _
            (bufLaw laws) (runsLaw laws) c sg (runSack c decoded sg arv.ce)
            (runSackLen c decoded sg arv.ce) ack hlift ⟨hlo1, hhi1⟩ env.state env.cold
            env.send_buf env.sacked env.iss_lo
            (by have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega)
            env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
            (by have := env.una_le_max; have := env.max_lim; omega) env.next_lim env.send_shift
            env.cong env.rtt_valid env.rtt_bounded hflight' hadv
        rw [hgo] at hrun3
        obtain ⟨-, hc3⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj hrun3)
        rw [← hc3] at s_karn
        by_cases hcl : c'.agreed.stamps = .Off ∧ c'.karn.active = false ∧ c.karn.active = true
        · have hoffc : c.agreed.stamps = .Off := by rw [← g_agr]; exact hcl.1
          have hkept := TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_karn_kept_syn _ _ _ _
            (bufLaw laws) (runsLaw laws) c sg (runSack c decoded sg arv.ce)
            (runSackLen c decoded sg arv.ce) ack pos env.send_buf env.sacked
            env.iss_lo
            (by have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega)
            env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
            (by have := env.una_le_max; have := env.max_lim; omega) env.next_lim env.send_shift
            env.cong env.rtt_valid env.rtt_bounded hflight' c2 (Or.inr (Or.inl hfw1)) hui hadv
            hhi1 hlift hpos hgo
          have hcov : c.karn.seq.val ≤ ack.val := by
            by_contra hlt
            have h1 : c'.karn.active = true := by
              rw [htk.karn]; exact hkept hoffc hcl.2.2 (by omega)
            rw [hcl.2.1] at h1; cases h1
          obtain ⟨-, -, i, s0, n0, -, hent, hst0, -⟩ := (hmatch0.karn_sync hft).1 hcl.2.2
          have htimeH : ∀ ev ∈ toHostLog l, ∀ te, ev.time = some te → te ≤ c.now.val := by
            intro ev hev te hte
            have h1 := hrel.clock_inv.host_time_le ev hev te hte
            have h2 : s.clock.val ≤ (tcpHostForm config.receive_bytes key).clock l now := by
              rw [hrel.clock_inv.clock_eq]; exact TcpLayerTopDataKept.latest_le_clock l now
            rw [hnow]; omega
          have htime : ∀ y ∈ entries inc.log, y.time ≤ c.now.val :=
            TcpLayerTopRecoverable.entries_time_le_of_hostReads hR htimeH hmatch0.in_names inc
              (by rw [hcs_nm]; simp)
          have hsent : c.karn.sent_at.val ≤ c.now.val := by
            rw [← hst0]; exact htime _ (List.mem_of_getElem? hent)
          have hsome := TcpLayerTopDataGeneralGoRttInputs.w_rtt_native_of (stamps := sg.stamps)
            hadv htv tv htv
          simp only [TcpLayerTopCloseArriveAckSpec.ackRttSample, hoffc, hcl.2.2, hcov, hsent,
            and_self, ↓reduceIte, Option.map_some] at hsome
          obtain ⟨d, hd⟩ : ∃ d, optRtt = some d := ⟨_, hsome⟩
          exact TcpLayerTopDataGeneralGo.karn_cleared_by_rtt_reaction (bufLaw laws) (runsLaw laws)
            hcl.2.1 hes (j := 0) (t := x.t) (delay := d)
            (by rw [hes_split, hd]; simp [TcpLayerTopDataProcBurst.optEntry])
        · exact TcpLayerTopDataGeneralGo.advancing_ack_karn_received (l' := l ++ r_evs)
            (bufLaw laws) (runsLaw laws) hmatch0 hft s_karn htk.karn (by rw [huna_eq])
            (Nat.le_of_lt hadv) g_max (by rw [g_agr])
            (fun h1 h2 => by
              cases h3 : c.karn.active
              · rfl
              · exact absurd ⟨h1, h2, h3⟩ hcl)
            hes
      exact ⟨hrto', hlast', hkarn', hurg', hrtoEst'⟩
    have hiu : c.send.iss.val < c.send.una.val := hsa.resolve_right hui
    have hss0 := hmatch0.snd_sync hft hiss_max
    have hestL : established inc.agreed inc.proto = true := by
      unfold established; rw [env.peer_syn, hss0.2.2.2.1, decide_eq_true hiu]; rfl
    obtain ⟨huna2, hurg2, -, -, r_uact, -, hobs⟩ :=
      peerFin_est_adv_ack_stage env (Or.inr hfw1) hlift hadv hhi1 hgo
    have huna_eq : c'.send.una = ack := by rw [htk.send, huna2]
    have hft' : HasFourTuple c'.state := by rcases hcl_tw with h0 | h0 <;> rw [h0] <;> trivial
    have huna_rx : (sndState inc.agreed (inc.proto ++ [.received x])).una =
        UInt32.ofNat ack.val := by
      have h1 := (hsnd hft' (by rw [g_iss, g_max]; exact hiss_max)).2.1
      rw [proto_procInc, TcpLayerTopDataGeneralGoAckObs.sndState_cwnd _ _ _ (cwndOnly_proj hes),
        huna_eq] at h1
      exact h1
    have hestAfter : established inc.agreed (inc.proto ++ [.received x]) = true :=
      hestAfterOf (fun h => h.2 hadv)
    -- Every entry of the old log is at or before now (the host clock).
    have htimeH : ∀ ev ∈ toHostLog l, ∀ te, ev.time = some te → te ≤ c.now.val := by
      intro ev hev te hte
      have h1 := hrel.clock_inv.host_time_le ev hev te hte
      have h2 : s.clock.val ≤ (tcpHostForm config.receive_bytes key).clock l now := by
        rw [hrel.clock_inv.clock_eq]; exact TcpLayerTopDataKept.latest_le_clock l now
      rw [hnow]; omega
    have htime : ∀ y ∈ entries inc.log, y.time ≤ c.now.val :=
      TcpLayerTopRecoverable.entries_time_le_of_hostReads hR htimeH hmatch0.in_names inc
        (by rw [hcs_nm]; simp)
    -- The reaction of an advancing ACK takes no sample: none, or the SACK entry's loss record.
    have hrs_nortt' : ∀ e ∈ rs, e.isRtt = false := by
      intro e he
      by_cases hent : TcpLayerTopDataGeneralGoAdvCongCc.advEntered c c2 ack
      · obtain ⟨-, -, hor⟩ := hpinE hadv hent
        rw [hor] at he
        unfold TcpLayerTopDataGeneralGoAdvCongCc.entryReaction TcpLayerTopDataProcBurst.optCwnd
          at he
        simp only [List.mem_cons] at he
        rcases he with rfl | rfl | he
        · rfl
        · rfl
        · split at he
          · simp at he; subst he; rfl
          · simp at he
      · obtain ⟨-, -, hor⟩ := hpin hadv hent
        rw [hor] at he; cases he
    let es2 : List (Entry Msg) :=
      TcpLayerTopDataProcBurst.optEntry (TcpLayerTopDataGeneralGoTextUrg.urgentReport c c' sg)
        (fun n => Entry.report x.t (.urgent n)) ++
      TcpLayerTopDataProcBurst.optEntry optCong (Entry.congestion x.t) ++
      TcpLayerTopDataProcBurst.optCwnd emitCwndRed x.t ++ rs
    have hes_split : es = TcpLayerTopDataProcBurst.optEntry optRtt (Entry.rtt x.t) ++ es2 := by
      simp [es, es2, burstEs, TcpLayerTopDataProcBurst.optEntry, List.append_assoc]
    have hes2_eq : es2 = burstEs x.t none (TcpLayerTopDataGeneralGoTextUrg.urgentReport c c' sg) optCong emitCwndRed ++ rs := by
      simp [es2, burstEs, TcpLayerTopDataProcBurst.optEntry]
    have hes2_react : ∀ e ∈ es2, ReactEntry e := by
      rw [hes2_eq]; exact burstEs_react hrs
    have hes2_nortt : ∀ e ∈ es2, e.isRtt = false := by
      rw [hes2_eq]; exact burstEs_nortt hrs_nortt'
    obtain ⟨hrto', hrtoEst'⟩ : Fld.rto_sync.holds (bufLaw laws) (runsLaw laws) (l ++ r_evs) (slotRecordId at_ c)
        c' (procInc inc (Entry.received x m :: es)) ∧
          TcpLayerTopRowRecovery.RtoEst c' (procInc inc (Entry.received x m :: es)) := by
      have observed : TcpLayerTopCloseArriveAckSpec.AckRttObservation
          mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
          mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
          c sg.stamps ack c'.rtt env.rtt_valid := by
        rw [htk.rtt]; exact (hobs hiu).2
      rw [hes_split]
      refine And.imp id (fun h _ => h) ?_
      exact (TcpLayerTopDataGeneralGoAdvRtt.advancing_ack_rto_sync
        (l' := l ++ r_evs) (nm' := slotRecordId at_ c) (x := x) (m := m) (t := x.t) (es2 := es2)
        hmatch0 hft hestL hestAfter hes2_react hes2_nortt observed htv
        (TcpLayerTopDataGeneralGoRttInputs.w_rtt_native_of hadv htv tv htv)
        (hNB.rtt_min_floor at_ c hslot).2 (hrec.1.rto_est_sync hft))
    have hstill : ∀ z, outstanding (sndState inc.agreed
        (procInc inc (Entry.received x m ::
          (TcpLayerTopDataProcBurst.optEntry optRtt (Entry.rtt x.t) ++ es2))).proto) z = true →
        outstanding (sndState inc.agreed inc.proto) z = true := by
      intro z hz
      rw [proto_procInc] at hz
      have hws' : CwndOnly
          (proj (TcpLayerTopDataProcBurst.optEntry optRtt (Entry.rtt x.t) ++ es2)) := by
        rw [← hes_split]; exact cwndOnly_proj hes
      rw [TcpLayerTopDataGeneralGoAckObs.sndState_cwnd _ _ _ hws'] at hz
      have hss_r : (sndState inc.agreed (inc.proto ++ [.received x])).iss =
            (sndState inc.agreed inc.proto).iss ∧
          (sndState inc.agreed (inc.proto ++ [.received x])).nxt =
            (sndState inc.agreed inc.proto).nxt :=
        ⟨(TcpLayerTopCloseArriveFinAckRfc.una_snoc_process inc.agreed inc.proto x rfl hack
            (by rw [hss0.1]; rfl)).2.1,
         (TcpLayerTopCloseArriveFinAckRfc.una_snoc_process inc.agreed inc.proto x rfl hack
            (by rw [hss0.1]; rfl)).2.2⟩
      unfold outstanding at hz ⊢
      obtain ⟨his, hin⟩ := Bool.and_eq_true_iff.mp hz
      rw [hss_r.1] at his
      rw [hss_r.2, huna_rx, hss0.2.2.1] at hin
      rw [hss0.2.1, hss0.2.2.1]
      exact Bool.and_eq_true_iff.mpr ⟨his, inRange32_shrinks_of_adv z hadv hhi1 env.flight_le hin⟩
    have hlast' : Fld.last_send_rto.holds (bufLaw laws) (runsLaw laws) (l ++ r_evs)
        (slotRecordId at_ c) c' (procInc inc (Entry.received x m :: es)) := by
      rw [hes_split]
      exact TcpLayerTopDataGeneralGoAdvRtt.advancing_ack_last_send_rto hestL hestAfter hes2_react
        hes2_nortt (hmatch0.last_send_rto hft hestL) hstill
    -- `urgent_sync` (RFC 9293 section 3.7.5) from the old log's acknowledged offset.
    have hurg' : Fld.urgent_sync.holds (bufLaw laws) (runsLaw laws) (l ++ r_evs)
        (slotRecordId at_ c) c' (procInc inc (Entry.received x m :: es)) := by
      have hmem : inc ∈ cs (slotRecordId at_ c) := by rw [hcs_nm]; simp
      obtain ⟨net0, hnet0_eq, -, htr0⟩ :=
        (hR.1 (slotRecordId at_ c) hmatch0.in_names).2.2.2.2.2.2.2.2 inc hmem
      rw [hnet] at hnet0_eq; obtain rfl := Option.some.inj hnet0_eq
      have hsmb := hRows.send_max_le_buf at_ c hslot hft
      have hfinpos := ((hRows.slot_wf at_ c hslot).connected hft).fin_sent
      have hts : textStart c = c.send.una.val := by unfold textStart; omega
      have hold_off : ackedStreamOffset inc.agreed inc.proto =
          c.send.una.val - (c.send.iss.val + 1) := by
        cases hf : c.send.fin with
        | Sent at' =>
          obtain ⟨hua, hmx⟩ := hflight at' hf
          exact TcpLayerTopDataSend.ackedStreamOffset_eq_of_finSent
            (bufLaw laws) (runsLaw laws) htr0 hmatch0 hft hf hiu hua ((hfinpos at' hf).1 hua) hmx
            env.flight_le
        | None =>
          have h := TcpLayerTopDataSend.ackedStreamOffset_eq_of_noFin (bufLaw laws) (runsLaw laws)
            htr0 hmatch0 hft (Or.inl hf) env.iss_le_una env.una_le_max env.flight_le
            (by rw [hf] at hsmb; simpa using hsmb)
          rwa [hts] at h
        | Queued =>
          have h := TcpLayerTopDataSend.ackedStreamOffset_eq_of_noFin (bufLaw laws) (runsLaw laws)
            htr0 hmatch0 hft (Or.inr hf) env.iss_le_una env.una_le_max env.flight_le
            (by rw [hf] at hsmb; simpa using hsmb)
          rwa [hts] at h
      exact TcpLayerTopDataGeneralGoAdvRow.advancing_ack_urgent_sync_of_offset hmatch0 hft hold_off
        env.una_le_max env.flight_le (Or.inl hiu) hadv hhi1 huna_rx hes g_iss
        (by rw [htk.send_cold]; exact hurg2) (by rw [htk.send_cold]; exact r_uact)
    -- `karn_sync` (RFC 6298 section 3), as on CLOSE-WAIT: a marker the run clears with
    -- Timestamps off is covered by this ACK (`arrive_ack_with_karn_kept` on FIN-WAIT-1), so the
    -- run takes its sample, the first reaction entry; otherwise the marker and its history are
    -- the old row's (`advancing_ack_karn_received`).
    have hkarn' : Fld.karn_sync.holds (bufLaw laws) (runsLaw laws) (l ++ r_evs)
        (slotRecordId at_ c) c' (procInc inc (Entry.received x m :: es)) := by
      by_cases hcl : c'.agreed.stamps = .Off ∧ c'.karn.active = false ∧ c.karn.active = true
      · have hoffc : c.agreed.stamps = .Off := by rw [← g_agr]; exact hcl.1
        have hflight' : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
          rw [UScalarTy.Usize_numBits_eq]
          have := env.flight_le
          rcases System.Platform.numBits_eq with hb | hb <;> rw [hb] <;> omega
        have hkept := TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_karn_kept _ _ _ _
          (bufLaw laws) (runsLaw laws) c sg (runSack c decoded sg arv.ce)
          (runSackLen c decoded sg arv.ce) ack env.cold env.send_buf env.sacked env.iss_lo
          (by have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega)
          env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
          (by have := env.una_le_max; have := env.max_lim; omega) env.next_lim env.send_shift
          env.cong env.rtt_valid env.rtt_bounded hflight' c2 (Or.inr (Or.inl hfw1)) hiu hadv hhi1
          hlift hgo
        have hcov : c.karn.seq.val ≤ ack.val := by
          by_contra hlt
          have h1 : c'.karn.active = true := by
            rw [htk.karn]; exact hkept hoffc hcl.2.2 (by omega)
          rw [hcl.2.1] at h1; cases h1
        obtain ⟨-, -, i, s0, n0, -, hent, hst0, -⟩ := (hmatch0.karn_sync hft).1 hcl.2.2
        have hsent : c.karn.sent_at.val ≤ c.now.val := by
          rw [← hst0]; exact htime _ (List.mem_of_getElem? hent)
        have hsome := TcpLayerTopDataGeneralGoRttInputs.w_rtt_native_of (stamps := sg.stamps) hadv htv tv htv
        simp only [TcpLayerTopCloseArriveAckSpec.ackRttSample, hoffc, hcl.2.2, hcov, hsent,
          and_self, ↓reduceIte, Option.map_some] at hsome
        obtain ⟨d, hd⟩ : ∃ d, optRtt = some d := ⟨_, hsome⟩
        exact TcpLayerTopDataGeneralGo.karn_cleared_by_rtt_reaction (bufLaw laws) (runsLaw laws)
          hcl.2.1 hes (j := 0) (t := x.t) (delay := d)
          (by rw [hes_split, hd]; simp [TcpLayerTopDataProcBurst.optEntry])
      · exact TcpLayerTopDataGeneralGo.advancing_ack_karn_received (l' := l ++ r_evs)
          (bufLaw laws) (runsLaw laws) hmatch0 hft (hobs hiu).1 htk.karn (by rw [huna_eq])
          (Nat.le_of_lt hadv) g_max (by rw [g_agr])
          (fun h1 h2 => by
            cases h3 : c.karn.active
            · rfl
            · exact absurd ⟨h1, h2, h3⟩ hcl)
          hes
    exact ⟨hrto', hlast', hkarn', hurg', hrtoEst'⟩
  have hrlku :
      Fld.rto_sync.holds (bufLaw laws) (runsLaw laws) (l ++ r_evs) (slotRecordId at_ c) c'
        (procInc inc (Entry.received x m :: es)) ∧
      Fld.last_send_rto.holds (bufLaw laws) (runsLaw laws) (l ++ r_evs) (slotRecordId at_ c) c'
        (procInc inc (Entry.received x m :: es)) ∧
      Fld.karn_sync.holds (bufLaw laws) (runsLaw laws) (l ++ r_evs) (slotRecordId at_ c) c'
        (procInc inc (Entry.received x m :: es)) ∧
      Fld.urgent_sync.holds (bufLaw laws) (runsLaw laws) (l ++ r_evs) (slotRecordId at_ c) c'
        (procInc inc (Entry.received x m :: es)) ∧
      TcpLayerTopRowRecovery.RtoEst c' (procInc inc (Entry.received x m :: es)) := by
    by_cases hadv : c.send.una.val < ack.val
    · exact hadv_rto hadv
    · -- an ACK that moves nothing: past our SYN the log is established before and after; at
      -- SND.UNA = ISS it stays unestablished (`peerFin_synAcked_false_of_syn_nonadv`)
      have hs0 : samp = none := by unfold samp sampOf; simp [hadv]
      have hr0 : optRtt = none := by unfold optRtt rttOf; simp [hadv]
      have hx0 : x = openRx c c.now.val bts arv .process (arv.ce && ecnOn c) [] none := by
        simp only [x, hs0]
      have hes_nortt : ∀ e ∈ es, e.isRtt = false := by
        show ∀ e ∈ burstEs x.t optRtt (TcpLayerTopDataGeneralGoTextUrg.urgentReport c c' sg) optCong emitCwndRed ++ rs, e.isRtt = false
        rw [hr0]; exact burstEs_nortt (hrs_nortt hadv)
      have hestC : (established inc.agreed inc.proto = true ∧ established inc.agreed
          (inc.proto ++ [.received (openRx c c.now.val bts arv .process (arv.ce && ecnOn c) [] none)]) = true) ∨
          (sndState inc.agreed
            (inc.proto ++ [.received (openRx c c.now.val bts arv .process (arv.ce && ecnOn c) [] none)])).synAcked = false := by
        rcases hsa with hiu | hui
        · left
          have hss0 := hmatch0.snd_sync hft hiss_max
          refine ⟨by unfold established; rw [env.peer_syn, hss0.2.2.2.1, decide_eq_true hiu]; rfl, ?_⟩
          exact peerFin_est_after_of_una_ne hmatch0 env hft hsyn
            (fun h => by have := congrArg UScalar.val h; omega)
        · exact Or.inr (peerFin_synAcked_false_of_syn_nonadv hmatch0 env hft hiss_max hui hseg hack
            hgo hlift hadv)
      rw [hx0]
      exact peerFin_nonAdv_rto_last_karn_urgent_gen (l' := l ++ r_evs) (nm' := slotRecordId at_ c)
        (m := m) (bts := bts) hRows hslot hopen hmatch0 env hseg hack (Or.inl hfin) hgo htk hlift hadv
        hiss_max hestC hes hes_nortt hrec.1.rto_est_sync
  obtain ⟨hts', hpr_off_eq⟩ := TcpLayerTopCloseArrivePeerFinInOrder.peerFin_in_order_ts_and_probes (l' := l ++ r_evs) (nm' := slotRecordId at_ c)
    (m := m) (es := es) hRows hslot hmatch0 env (Or.inr (Or.inl hfw1)) hfresh hnoKept hseg hrst hsyn
    hack hfin hverd hbytes hchecks.1 hchecks.2 hgo hrun htaken hst'3
    (arv.ce && ecnOn c) [] samp hes
  have hpr0 : c'.probes_unanswered = 0#u8 := by
    cases hid : c.idle with
    | On => exact (hon_pr (hidle'.trans hid)).1
    | Off => rw [hpr_off_eq hid, hpr_off hid]
  have hclosing_of : c'.state ≠ .TimeWait → c'.state = .Closing := fun hntw =>
    hcl_tw.resolve_right hntw
  -- The zero-window probe answer out of TIME-WAIT (RFC 9293 section 3.8.6.1), as on CLOSE-WAIT
  -- (`proc_zwp`).
  -- At SND.UNA = ISS no zero-window probe was seen (`RowReads.syn_unseen`), so no effective probe
  -- was sent (`ProbeSync`) and the ACK answers none (`arrive_ack_with_probe_answer_spec`).
  have hunseen_iss : c.send.una = c.send.iss → c.retrans.probe_seen = false := fun hui =>
    hrec.2.1.syn_unseen (by rw [hfw1]; intro h0; cases h0) hft hui
  have hprobe_iss : c.send.una = c.send.iss → c'.probe_answered = .No := by
    intro hui
    have hfl : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
      rw [UScalarTy.Usize_numBits_eq]; have := env.flight_le
      rcases System.Platform.numBits_eq with hb | hb <;> rw [hb] <;> omega
    obtain ⟨hans2, -, -⟩ :=
      TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_probe_answer_spec _ _ _ _
        (bufLaw laws) (runsLaw laws) c sg (runSack c decoded sg arv.ce)
        (runSackLen c decoded sg arv.ce) env.state env.cold env.send_buf env.sacked
        env.iss_lo (by have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega)
        env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
        (by have := env.una_le_max; have := env.max_lim; omega) env.next_lim env.send_shift
        env.cong env.rtt_valid env.rtt_bounded hfl hgo
    rw [hpa_eq]
    rcases hans2 with h0 | ⟨-, h0⟩
    · rw [h0]; exact hmatch0.syn_probe_unanswered hft hui
    · rw [hunseen_iss hui] at h0; cases h0
  have hzwp_open : c'.state ≠ .TimeWait →
      ((c'.send.window = 0#u64 ∧ c'.probe_answered = .Yes) ↔
        (adoptedZero inc.agreed (inc.proto ++ [.received x]) &&
          TcpLayerTopDataGeneralGoProcAlive.effProbeSent inc.agreed inc.proto) = true) := by
    intro hntw
    have hfl : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
      rw [UScalarTy.Usize_numBits_eq]; have := env.flight_le
      rcases System.Platform.numBits_eq with hb | hb <;> rw [hb] <;> omega
    have hft' : HasFourTuple c'.state := by
      rcases hcl_tw with h0 | h0 <;> rw [h0] <;> trivial
    by_cases hiu' : c'.send.iss.val < c'.send.una.val
    swap
    · -- SND.UNA = ISS: no probe was sent before our SYN is acknowledged
      have hui : c.send.una = c.send.iss := by
        have := congrArg UScalar.val g_iss
        have := g_uge
        have := env.iss_le_una
        exact UScalar.eq_of_val_eq (by omega)
      have hnone : TcpLayerTopDataGeneralGoProcAlive.effProbeSent inc.agreed inc.proto = false := by
        cases he : TcpLayerTopDataGeneralGoProcAlive.effProbeSent inc.agreed inc.proto
        · rfl
        · have := (hrec.2.1.probe_sync hft).1.mpr he
          rw [hunseen_iss hui] at this; cases this
      rw [hnone, Bool.and_false]
      constructor
      · rintro ⟨-, hy⟩
        rw [hprobe_iss hui] at hy; cases hy
      · intro h; cases h
    have hum' : c'.send.una.val ≤ c'.send.max.val := Nat.le_trans g_un g_nm
    have hsnd1 : Fld.snd_sync.holds (bufLaw laws) (runsLaw laws) (l ++ r_evs)
        (slotRecordId at_ c) c' (procInc inc [Entry.received x m]) := by
      dsimp only [Fld.holds] at hsnd ⊢
      intro h1 h2
      have h := hsnd h1 h2
      rwa [TcpLayerTopDataGeneralGoAdvRow.sndState_react inc x m es hes,
        TcpLayerTopDataGeneralGoAdvRow.peerSyn_react inc x m es hes] at h
    have hwnd := TcpLayerTopDataArriveQuietInputs.adoptedZero_of_snd_sync hsnd1 hft' hntw hiu' hum'
    exact TcpLayerTopDataGeneralGoProcAnswer.proc_zwp (bufLaw laws) (runsLaw laws) env.state
      env.cold env.send_buf env.sacked env.iss_lo
      (by have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega)
      env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
      (by have := env.una_le_max; have := env.max_lim; omega) env.next_lim env.send_shift
      env.cong env.rtt_valid env.rtt_bounded hfl hgo hpa_eq (by rw [htk.send])
      (by rw [← htk.send]; exact hiu') hrec.2.1.probe_sync hft hwnd hntw
  have halive' : Fld.alive_sync.holds (bufLaw laws) (runsLaw laws) (l ++ r_evs) (slotRecordId at_ c) c'
      (procInc inc (Entry.received x m :: es)) :=
    TcpLayerTopDataGeneralGoProcAlive.alive_sync_proc (l := l) (nm := slotRecordId at_ c)
      hmatch0.alive_sync hft
      (cwndOnly_proj hes) rfl hack rfl
      (by obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, o_lh, -⟩ :=
            (hRows.slot_wf at_ c hslot).connected hft; exact o_lh)
      (by obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, o_kaf, -⟩ :=
            (hRows.slot_wf at_ c hslot).connected hft; exact o_kaf)
      hidle' hpr0 (fun hon => ⟨(hon_pr hon).2.1, (hon_pr hon).2.2⟩)
      hzwp_open
  have hmono_rn : c.recv.next.val ≤ c'.recv.next.val := hnext_ge_in
  have hcap_rn : c'.recv.next.val ≤ c.recv.edge.val := hnext_le_in
  have howed' : Fld.owed_sync.holds (bufLaw laws) (runsLaw laws) (l ++ r_evs) (slotRecordId at_ c) c'
      (procInc inc (Entry.received x m :: es)) := by
    rcases hsa with hiu | hui
    · exact peerFin_bare_owed_sync hmatch0 env hft hgo htk
        (fun h => by
          have o_un := ((hRows.slot_wf at_ c hslot).connected hft).una_le_next
          have := congrArg UScalar.val h; omega)
        rfl hverd hes hack_owed' hmono_rn hcap_rn hedge'
    · -- At SND.UNA = ISS the old log is synchronized (`phase_eq`) but not established, so it holds
      -- our FIN (`phase`), and a log with our FIN owes no <SYN,ACK> (`RowReads.synack_head`).
      have hnoSynAck : Reply.synAck ∉ owedReplies inc.agreed inc.proto := by
        intro hown
        have hnone := (hrec.2.1.synack_head hft (by rw [hfw1]; intro h0; cases h0) hown).1
        have hph : phase inc.agreed inc.proto = .synchronized := by
          rw [hmatch0.phase_eq]; simp only [rowPhase, hfw1]
        have hnest : established inc.agreed inc.proto = false := by
          have hsa0 := (hmatch0.snd_sync hft hiss_max).2.2.2.1
          unfold established; rw [hsa0, hui]; simp
        unfold phase at hph
        rw [hnest, hnone] at hph
        simp only [Bool.false_or, Option.isSome_none, Bool.and_false, Bool.false_eq_true,
          ↓reduceIte] at hph
        split_ifs at hph
      intro _ r hr
      obtain ⟨-, -, -, howed⟩ := TcpLayerTopDataProcSnd.ended_and_owed_snoc_process_open inc.agreed
        inc.proto x rfl hverd env.phase hmatch0.not_ended
      change r ∈ owedReplies inc.agreed (procInc inc (Entry.received x m :: es)).proto at hr
      rw [proto_procInc, TcpLayerTopDataGeneralGoAdvRow.owedReplies_cwnd _ _ _ (cwndOnly_proj hes),
        howed] at hr
      rcases hmatch0.owed_sync hft r hr with ⟨n, rfl, _, _, hle2⟩ | ⟨rfl, _, hsendA⟩ | ⟨rfl, -⟩
      · refine Or.inl ⟨n, rfl, hack_owed',
          (TcpLayerTopInv.owedWindow_after_receive n hle2 hmono_rn hcap_rn).1, ?_⟩
        rw [hedge']
        exact (TcpLayerTopInv.owedWindow_after_receive n hle2 hmono_rn hcap_rn).2
      · exact Or.inr (Or.inl ⟨rfl, hack_owed',
          TcpLayerTopCloseArrivePeerFinAckDataKept.peerFin_ackData_kept (bufLaw laws) (runsLaw laws)
            env hgo htk hsendA⟩)
      · exact absurd hr hnoSynAck
  -- At CLOSING (our FIN unacknowledged, so the ACK stage keeps its row): `retrans_sync` and
  -- `retrans_timer_ge_lastSend` as on CLOSE-WAIT (`peerFin_closeWait_dup_procRowOk`): on an ACK
  -- of new data from the ACK stage (`advancing_ack_retrans_sync`, `advancing_ack_retrans_timer`);
  -- on an ACK of nothing new the same-ACK walk and the stage's kept-or-armed timer.
  have htimeH : ∀ ev ∈ toHostLog l, ∀ te, ev.time = some te → te ≤ c.now.val := by
    intro ev hev te hte
    have h1 := hrel.clock_inv.host_time_le ev hev te hte
    have h2 : s.clock.val ≤ (tcpHostForm config.receive_bytes key).clock l now := by
      rw [hrel.clock_inv.clock_eq]; exact TcpLayerTopDataKept.latest_le_clock l now
    rw [hnow]; omega
  have htime : ∀ y ∈ entries inc.log, y.time ≤ c.now.val :=
    TcpLayerTopRecoverable.entries_time_le_of_hostReads hR htimeH hmatch0.in_names inc
      (by rw [hcs_nm]; simp)
  have hclose_rt : c'.state = .Closing →
      Fld.retrans_sync.holds (bufLaw laws) (runsLaw laws) (l ++ r_evs) (slotRecordId at_ c) c'
        (procInc inc (Entry.received x m :: es)) ∧
      Fld.retrans_timer_ge_lastSend.holds (bufLaw laws) (runsLaw laws) (l ++ r_evs)
        (slotRecordId at_ c) c' (procInc inc (Entry.received x m :: es)) := by
    intro hcl
    have hss0 := hmatch0.snd_sync hft hiss_max
    have hnacked := hcl_nacked hcl ack hlift
    obtain ⟨ack0, hlift0, hlo0, hhi0⟩ := open_go_ack_lift (mem := mem) (laws := laws) env hgo
    rw [hlift] at hlift0
    have hack_eq0 : ack0 = ack := (TcpLayerArrive.ok_inj hlift0).symm
    rw [hack_eq0] at hlo0 hhi0
    have hfl : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
      rw [UScalarTy.Usize_numBits_eq]; have := env.flight_le
      rcases System.Platform.numBits_eq with hb | hb <;> rw [hb] <;> omega
    have hrange : c.send.una.val - c.send.max_window.val ≤ ack.val ∧ ack.val ≤ c.send.max.val :=
      ⟨hlo0, hhi0⟩
    have hntw' : c'.state ≠ .TimeWait := by rw [hcl]; intro h; cases h
    have hft' : HasFourTuple c'.state := by rw [hcl]; trivial
    have hrt_c2 : c'.timers.retransmit = c2.timers.retransmit := (hntw_t hntw').1
    obtain ⟨-, hout_since⟩ := TcpLayerTopCloseArrivePeerFinInOrder.peerFin_in_order_early_and_outstanding hRows hslot hmatch0 env
      (Or.inr (Or.inl hfw1)) hfresh hnoKept hseg hrst hsyn hack hfin hverd hbytes
      hchecks.1 hchecks.2 hgo hrun htaken
    by_cases hadv : c.send.una.val < ack.val
    · obtain ⟨huna2, -, r_rt, r_lt, -, r_probe, -⟩ :=
        peerFin_est_adv_ack_stage env (Or.inl hnacked) hlift hadv hhi0 hgo
      have huna_eq : c'.send.una = ack := by rw [htk.send, huna2]
      -- retransmission state
      have hret : Fld.retrans_sync.holds (bufLaw laws) (runsLaw laws) (l ++ r_evs)
          (slotRecordId at_ c) c' (procInc inc (Entry.received x m :: es)) := by
        by_cases hlt_m : ack.val < c.send.max.val
        · obtain ⟨hru, hrr1, hros⟩ := r_lt hlt_m
          have hmoved : ((sndState inc.agreed inc.proto).una !=
              (sndState inc.agreed (inc.proto ++ [.received x])).una) = true := by
            have h1 : acksNew inc.agreed inc.proto x = true := by
              rw [peerFin_go_acks_new (mem := mem) (laws := laws) env (by rw [hss0.1]; rfl) hseg
                hack hgo hlift]
              exact decide_eq_true hadv
            unfold acksNew at h1
            rw [TcpLayerArrive.lt32_nat, decide_eq_true_eq] at h1
            simp only [bne_iff_ne, ne_eq]
            intro heq; rw [heq] at h1; omega
          exact TcpLayerTopDataGeneralGoAdvRtt.advancing_ack_retrans_sync hes hsnd hmoved
            (by rw [g_iss, huna_eq]; have := env.iss_le_una; omega)
            (by rw [g_max, huna_eq]; have := env.flight_le; omega)
            hntw' hack rfl
            (by rw [htk.retrans, hru]; rfl)
            (by rw [htk.retrans]; exact hrr1)
            (fun hon => by
              have hon0 : c.idle = .On := by rw [← hidle']; exact hon
              rw [hout_since, htk.retrans, hru]; exact hros hon0)
            (fun hw0 => by rw [htk.retrans]; exact r_probe (by rw [← htk.send]; exact hw0))
        · intro _ hlt; rw [huna_eq, g_max] at hlt; omega
      -- retransmission timer
      let es2 : List (Entry Msg) :=
        TcpLayerTopDataProcBurst.optEntry (TcpLayerTopDataGeneralGoTextUrg.urgentReport c c' sg)
          (fun n => Entry.report x.t (.urgent n)) ++
        TcpLayerTopDataProcBurst.optEntry optCong (Entry.congestion x.t) ++
        TcpLayerTopDataProcBurst.optCwnd emitCwndRed x.t ++ rs
      have hes_split : es = TcpLayerTopDataProcBurst.optEntry optRtt (Entry.rtt x.t) ++ es2 := by
        simp [es, es2, burstEs, TcpLayerTopDataProcBurst.optEntry, List.append_assoc]
      have hes2_eq : es2 = burstEs x.t none (TcpLayerTopDataGeneralGoTextUrg.urgentReport c c' sg) optCong emitCwndRed ++ rs := by
        simp [es2, burstEs, TcpLayerTopDataProcBurst.optEntry]
      have hes2_react : ∀ e ∈ es2, ReactEntry e := by
        rw [hes2_eq]; exact burstEs_react hrs
      have hrto' := (hadv_rto hadv).1
      have htimer_disj : c'.timers.retransmit = seq.FAR ∨
          (core.num.U64.saturating_add c.now (TcpLayerTopCloseSpec.connRtoU64 c')).val ≤
            c'.timers.retransmit.val ∨
          c'.send.una = c'.send.max := by
        rcases r_rt with h1 | h2 | hfull
        · exact Or.inl (hrt_c2.trans h1)
        · exact Or.inr (Or.inl (by
            rw [hrt_c2]; simpa [TcpLayerTopCloseSpec.connRtoU64, htk.rtt] using h2))
        · exact Or.inr (Or.inr (by rw [huna_eq, g_max, hfull]))
      refine ⟨hret, ?_⟩
      rcases hsa with hiu | _hui
      · -- past our SYN: the old log is established (`advancing_ack_retrans_timer`)
        have hestL : established inc.agreed inc.proto = true := by
          unfold established; rw [env.peer_syn, hss0.2.2.2.1, decide_eq_true hiu]; rfl
        have hrs_nortt' : ∀ e ∈ rs, e.isRtt = false := by
          intro e he
          by_cases hent : TcpLayerTopDataGeneralGoAdvCongCc.advEntered c c2 ack
          · obtain ⟨-, -, hor⟩ := hpinE hadv hent
            rw [hor] at he
            unfold TcpLayerTopDataGeneralGoAdvCongCc.entryReaction TcpLayerTopDataProcBurst.optCwnd
              at he
            simp only [List.mem_cons] at he
            rcases he with rfl | rfl | he
            · rfl
            · rfl
            · split at he
              · simp at he; subst he; rfl
              · simp at he
          · obtain ⟨-, -, hor⟩ := hpin hadv hent
            rw [hor] at he; cases he
        have hes2_nortt : ∀ e ∈ es2, e.isRtt = false := by
          rw [hes2_eq]; exact burstEs_nortt hrs_nortt'
        have hrto_le : (rtoAfter tcpEndpointConfig.rto
            (procInc inc (.received x m ::
              (TcpLayerTopDataProcBurst.optEntry optRtt (Entry.rtt x.t) ++ es2))).agreed
            (entries (procInc inc (.received x m ::
              (TcpLayerTopDataProcBurst.optEntry optRtt (Entry.rtt x.t) ++ es2))).log)).rto
            ≤ (c'.rtt.rto.val : Rat) := by
          rw [← hes_split]; exact (hrto' hft').1
        have hlastRto : optRtt = none → c'.send.una.val < c'.send.max.val → ∀ t0 r0,
            lastSend tcpEndpointConfig.rto inc.agreed (entries inc.log)
              (UInt32.ofNat c'.send.una.val) = some (t0, r0) →
            r0 ≤ (rtoAfter tcpEndpointConfig.rto inc.agreed (entries inc.log)).rto := by
          intro _ hlt t0 r0 hls
          have hout0 : outstanding (sndState inc.agreed inc.proto)
              (UInt32.ofNat c'.send.una.val) = true := by
            unfold outstanding
            rw [hss0.2.1, hss0.2.2.1, huna_eq]
            rw [huna_eq, g_max] at hlt
            exact Bool.and_eq_true_iff.mpr ⟨by rw [hss0.1]; rfl,
              inRange32_of_lt_of_le hadv hlt env.flight_le⟩
          exact hmatch0.last_send_rto hft hestL _ t0 r0 hout0 hls
        rw [hes_split]
        exact TcpLayerTopDataGeneralGoAdvRtt.advancing_ack_retrans_timer hestL
          (hestAfterOf (fun h => h.2 hadv))
          hes2_react hes2_nortt htime hrto_le hlastRto htimer_disj
      · -- the ACK of our SYN (SND.UNA = ISS), as on CLOSING (`close_go_retrans_timer_synack`):
        -- SND.UNA's last send is an old send (`lastSend_time_keep`), at most now (`htime`), and its
        -- RTO is at most the RTO now (`lastSend_rto_le`), at most the row's (`rto_sync`).
        have hlog : entries (procInc inc (.received x m :: es)).log =
            entries inc.log ++ Entry.received x m :: es := by
          rw [procInc_entries]
        have hshape : ShapeOk (entries inc.log) := by
          obtain ⟨_, -, -, het0⟩ :=
            (hR.1 (slotRecordId at_ c) hmatch0.in_names).2.2.2.2.2.2.2.2 inc (by rw [hcs_nm]; simp)
          exact het0.1
        have hshape' : ShapeOk (entries (procInc inc (.received x m :: es)).log) := by
          rw [hlog, hes_split]
          exact TcpLayerTopCloseArriveClosingGoTiming.shapeOk_receive_react _ x m x.t optRtt es2
            hshape hes2_react
        have hnosent : ∀ e ∈ Entry.received x m :: es, ∀ x' n', e ≠ .sent x' n' := by
          intro e he x' n' heq
          subst heq
          rcases List.mem_cons.mp he with h0 | h0
          · cases h0
          · rcases hes _ h0 with ⟨_, _, h'⟩ | ⟨_, _, h'⟩ | ⟨_, _, h'⟩ | ⟨_, h'⟩ | ⟨_, _, h'⟩ <;>
              cases h'
        dsimp only [Fld.holds]
        intro _ running houts t0 r0 last
        have hr0 := TcpLayerTopCloseArriveClosingGoTiming.lastSend_rto_le _ _ hshape' _ t0 r0 last
        have hrr : r0 ≤ (c'.rtt.rto.val : Rat) := le_trans hr0 (hrto' hft').1
        rw [hlog] at last
        obtain ⟨_r1, h1⟩ :=
          TcpLayerTopCloseArriveClosingGoTiming.lastSend_time_keep _ _ _ _ t0 _ hnosent r0 last
        obtain ⟨e, he, het⟩ := TcpLayerTopDataGeneralGoAdvRtt.lastSend_time _ _ _ _ h1
        have sentBy : t0 ≤ c.now.val := het ▸ htime e he
        rcases htimer_disj with afar | deadline | full
        · exact absurd afar running
        · rw [core.num.U64.saturating_add_val_eq, TcpLayerTopDataGeneralGo.connRtoU64_val_far]
            at deadline
          have hfar : seq.FAR.val = 18446744073709551615 := by
            simp [seq.FAR, core.num.U64.MAX, U64.rMax]
          have hmax : UScalar.max UScalarTy.U64 = 18446744073709551615 := by
            simp [U64.max, U64.numBits]
          rw [hmax, hfar] at deadline
          have below : c'.timers.retransmit.val < 18446744073709551616 := by
            have := UScalar.hmax c'.timers.retransmit
            rw [UScalarTy.U64_numBits_eq] at this
            exact this
          have notFar : c'.timers.retransmit.val ≠ 18446744073709551615 := by
            intro hv
            apply running
            apply UScalar.eq_of_val_eq
            rw [hv, hfar]
          have restart : t0 + c'.rtt.rto.val ≤ c'.timers.retransmit.val := by omega
          have cast : ((t0 + c'.rtt.rto.val : Nat) : Rat) ≤ (c'.timers.retransmit.val : Rat) :=
            Nat.cast_le.mpr restart
          push_cast at cast
          linarith
        · rw [full] at houts
          exact absurd houts (Nat.lt_irrefl _)
    · -- an ACK that moves nothing: past our SYN on an established log, or at SND.UNA = ISS on an
      -- unestablished one (FIN-WAIT-1 entered by a CLOSE in SYN-RECEIVED)
      have hestL : c.send.iss.val < c.send.una.val → established inc.agreed inc.proto = true :=
        fun hiu => by
          unfold established; rw [env.peer_syn, hss0.2.2.2.1, decide_eq_true hiu]; rfl
      have hr0 : optRtt = none := by unfold optRtt rttOf; simp [hadv]
      have hes_nortt : ∀ e ∈ es, e.isRtt = false := by
        show ∀ e ∈ burstEs x.t optRtt (TcpLayerTopDataGeneralGoTextUrg.urgentReport c c' sg) optCong emitCwndRed ++ rs, e.isRtt = false
        rw [hr0]; exact burstEs_nortt (hrs_nortt hadv)
      have k_una : c'.send.una = c.send.una := by
        obtain ⟨ack', step', c2', hstep', hlift', -, hin2'⟩ :=
          TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_sync_total_spec _ _ _ _
            (bufLaw laws) (runsLaw laws) c sg (runSack c decoded sg arv.ce)
            (runSackLen c decoded sg arv.ce) env.state env.cold env.send_buf env.sacked
            env.iss_lo
            (by have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega)
            env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
            (by have := env.una_le_max; have := env.max_lim; omega) env.next_lim env.send_shift
            env.cong env.rtt_valid env.rtt_bounded hfl
        rw [hgo] at hstep'; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj hstep')
        rw [hlift] at hlift'; obtain rfl := TcpLayerArrive.ok_inj hlift'
        obtain ⟨-, -, -, -, -, -, -, -, -, -, huna2, -⟩ := hin2' hrange
        rw [htk.send, huna2]; simp [hadv]
      -- retransmission state: the same-ACK walk
      have hret : Fld.retrans_sync.holds (bufLaw laws) (runsLaw laws) (l ++ r_evs)
          (slotRecordId at_ c) c' (procInc inc (Entry.received x m :: es)) := by
        obtain ⟨w_zero, w_nz, w_pre⟩ :=
          TcpLayerTopDataArriveQuietResidual.same_ack_retrans_walk (runsLaw laws) env.sacked
            (Nat.lt_of_le_of_lt env.una_le_max env.max_lim) (Or.inr (Or.inl hfw1)) hgo hlift
            (Nat.le_of_not_lt hadv)
        have hsnd1 : Fld.snd_sync.holds (bufLaw laws) (runsLaw laws) (l ++ r_evs)
            (slotRecordId at_ c) c' (procInc inc [Entry.received x m]) := by
          dsimp only [Fld.holds] at hsnd ⊢
          intro h1 h2
          have h := hsnd h1 h2
          rwa [TcpLayerTopDataGeneralGoAdvRow.sndState_react inc x m es hes,
            TcpLayerTopDataGeneralGoAdvRow.peerSyn_react inc x m es hes] at h
        have hum' : c'.send.una.val ≤ c'.send.max.val := by
          rw [k_una, g_max]; exact env.una_le_max
        have hss1 := hsnd1 hft' (by rw [g_iss, g_max]; exact hiss_max)
        have hp1 : (procInc inc [Entry.received x m]).proto = inc.proto ++ [.received x] := by
          rw [proto_procInc inc x m []]; exact List.append_nil _
        have ha1 : (procInc inc [Entry.received x m]).agreed = inc.agreed := rfl
        rw [hp1, ha1] at hss1
        have hsa1 : (sndState inc.agreed (inc.proto ++ [.received x])).synAcked =
            decide (c.send.iss.val < c.send.una.val) := by
          rw [hss1.2.2.2.1, g_iss, k_una]
        have huna1 : (sndState inc.agreed (inc.proto ++ [.received x])).una =
            UInt32.ofNat c.send.una.val := by
          rw [hss1.2.1, k_una]
        have hzw1 : zeroWindowRegime inc.agreed (inc.proto ++ [.received x]) =
            (decide (c.send.iss.val < c.send.una.val) && decide (c'.send.window = 0#u64)) := by
          by_cases hiu : c.send.iss.val < c.send.una.val
          · have hiu' : c'.send.iss.val < c'.send.una.val := by rw [g_iss, k_una]; exact hiu
            have hadz := TcpLayerTopDataArriveQuietInputs.adoptedZero_of_snd_sync hsnd1 hft' hntw'
              hiu' hum'
            unfold zeroWindowRegime
            rw [hsa1, decide_eq_true hiu, Bool.true_and, Bool.true_and, Bool.eq_iff_iff,
              decide_eq_true_eq]
            exact hadz
          · unfold zeroWindowRegime
            rw [hsa1, decide_eq_false hiu, Bool.false_and, Bool.false_and]
        exact TcpLayerTopDataArriveQuietResidual.same_ack_retrans_sync_row hmatch0 hft
          (by rw [hfw1]; intro h; cases h) env.iss_le_una env.una_le_max env.flight_le k_una g_max
          hidle' hsa1 huna1 hzw1 hack hsyn rfl rfl hes
          (fun hiu0 hz => by
            rw [htk.retrans, hout_since]
            exact w_zero hiu0 (by rwa [htk.send] at hz))
          (fun h0 h1 => by
            rw [htk.retrans, hout_since]
            exact w_nz h0 (by rwa [htk.send] at h1))
          (fun early => by
            obtain ⟨p1, p2, p3, p4⟩ := w_pre early
            rw [htk.retrans, hout_since]
            exact ⟨p1, p2, p3, fun hw => p4 (by rwa [htk.send] at hw)⟩)
      refine ⟨hret, ?_⟩
      -- retransmission timer: the stage's kept-or-armed timer
      obtain ⟨step3, c3, r, hrun3, -, -, -, -, -, -, -, -, -, -, r_same, -, -, -, -, r_after⟩ :=
        TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_stage_detail_spec _ _ _ _
          (bufLaw laws) (runsLaw laws) c sg (runSack c decoded sg arv.ce)
          (runSackLen c decoded sg arv.ce) ack hlift hrange env.state env.cold
          env.send_buf env.sacked env.iss_lo
          (by have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega)
          env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
          (by have := env.una_le_max; have := env.max_lim; omega) env.next_lim env.send_shift
          env.cong env.rtt_valid env.rtt_bounded hfl
      rw [hgo] at hrun3; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj hrun3)
      have hc2r : c2 = r := (r_after.1 hnacked).2
      obtain ⟨-, -, -, ⟨hrt, -⟩, -⟩ := r_same hadv
      dsimp only [Fld.holds]
      intro _ running houts t0 r0 last
      have hlog : entries (procInc inc (.received x m :: es)).log =
          (entries inc.log ++ [Entry.received x m]) ++ es := by
        rw [procInc_entries]; simp
      have hag : (procInc inc (.received x m :: es)).agreed = inc.agreed := rfl
      rw [hlog, hag, TcpLayerTopDataGeneralGoAdvRtt.lastSend_append_react _ _ _ _ _ hes hes_nortt,
        TcpLayerTopDataProcRetransObs.lastSend_snoc_nonSent_nonRtt tcpEndpointConfig.rto inc.agreed
          (entries inc.log) (Entry.received x m) _ trivial
          (by
            by_cases hiu : c.send.iss.val < c.send.una.val
            · exact synRtoReinit_false_of_established _ (hestL hiu)
            · refine synRtoReinit_false_of_unestablished ?_
              have hui : c.send.una = c.send.iss :=
                UScalar.eq_of_val_eq (by have := env.iss_le_una; omega)
              rw [TcpLayerTopHandshakePreEstRxTrace.proj_snoc_rx]
              unfold established
              have hS := peerFin_synAcked_false_of_syn_nonadv (bts := bts)
                (ceHon := arv.ce && ecnOn c) (q := []) (samp := samp) hmatch0 env hft hiss_max hui
                hseg hack hgo hlift hadv
              rw [show (sndState inc.agreed (proj (entries inc.log) ++ [Event.received x])).synAcked =
                false from hS, Bool.and_false]), k_una] at last
      rw [k_una] at houts
      have hk_max := congrArg UScalar.val g_max
      have hout_old : outstanding (sndState inc.agreed inc.proto) (UInt32.ofNat c.send.una.val) =
          true :=
        TcpLayerTopDataGeneralGoAdvRow.outstanding_of_nat _ c.send.una.val c.send.max.val
          c.send.una.val (by rw [hss0.1]; rfl) hss0.2.1 hss0.2.2.1 (Nat.le_refl _)
          (by omega) (Nat.lt_of_le_of_lt env.flight_le (by norm_num))
      have hr0' : r0 ≤ (rtoAfter tcpEndpointConfig.rto inc.agreed (entries inc.log)).rto := by
        by_cases hiu : c.send.iss.val < c.send.una.val
        · exact hmatch0.last_send_rto hft (hestL hiu) _ t0 r0 hout_old last
        · obtain ⟨_, -, -, het0⟩ :=
            (hR.1 (slotRecordId at_ c) hmatch0.in_names).2.2.2.2.2.2.2.2 inc (by rw [hcs_nm]; simp)
          exact TcpLayerTopCloseArriveClosingGoTiming.lastSend_rto_le _ _ het0.1 _ t0 r0 last
      have hrto_old := ((hmatch0.rto_sync hft).1)
      have hrt' : c'.timers.retransmit = r.timers.retransmit := by rw [hrt_c2, hc2r]
      rcases hrt with kept | armed
      · have hold : c.timers.retransmit ≠ seq.FAR := by
          rw [← kept, ← hrt']; exact running
        have h0 := hmatch0.retrans_timer_ge_lastSend hft hold (by omega) t0 r0 last
        rw [hrt', kept]
        exact h0
      · obtain ⟨e, he, het⟩ := TcpLayerTopDataGeneralGoAdvRtt.lastSend_time _ _ _ _ last
        have sentBy : t0 ≤ c.now.val := het ▸ htime e he
        have deadline :
            (core.num.U64.saturating_add c.now (TcpLayerTopCloseSpec.connRtoU64 c)).val
              = r.timers.retransmit.val := by rw [armed]
        rw [core.num.U64.saturating_add_val_eq, TcpLayerTopDataGeneralGo.connRtoU64_val_far]
          at deadline
        have hfar : seq.FAR.val = 18446744073709551615 := by
          simp [seq.FAR, core.num.U64.MAX, U64.rMax]
        have hmax : UScalar.max UScalarTy.U64 = 18446744073709551615 := by
          simp [U64.max, U64.numBits]
        rw [hmax, hfar] at deadline
        have notFar : r.timers.retransmit.val ≠ 18446744073709551615 := by
          intro hv
          apply running
          rw [hrt']
          apply UScalar.eq_of_val_eq
          rw [hv, hfar]
        have restart : t0 + c.rtt.rto.val ≤ r.timers.retransmit.val := by omega
        have cast : ((t0 + c.rtt.rto.val : Nat) : Rat) ≤ (r.timers.retransmit.val : Rat) :=
          Nat.cast_le.mpr restart
        push_cast at cast
        rw [hrt']
        linarith [hr0', hrto_old]
  have hretrans' : Fld.retrans_sync.holds (bufLaw laws) (runsLaw laws) (l ++ r_evs) (slotRecordId at_ c) c'
      (procInc inc (Entry.received x m :: es)) := by
    rcases hcl_tw with hcl | htw
    · exact (hclose_rt hcl).1
    · have hum' := (hTW htw).2.2
      exact fun _ hlt => by rw [hum'] at hlt; omega
  have hrt_ge' : Fld.retrans_timer_ge_lastSend.holds (bufLaw laws) (runsLaw laws) (l ++ r_evs)
      (slotRecordId at_ c) c' (procInc inc (Entry.received x m :: es)) := by
    rcases hcl_tw with hcl | htw
    · exact (hclose_rt hcl).2
    · have hum' := (hTW htw).2.2
      exact fun _ _ hlt => by rw [hum'] at hlt; omega
  have hrecv' := TcpLayerTopCloseArrivePeerFinInOrderRecv.peerFin_in_order_recv_fields (l' := l ++ r_evs) (nm' := slotRecordId at_ c)
    (m := m) (es := es) hRows hslot hmatch0 env (Or.inr (Or.inl hfw1)) hfresh hnoKept hseg
    hrst hsyn hack hfin hverd hbytes hdata hgo hrun htaken samp hready hes
  have hsamp_ok := (TcpLayerTopDataGeneralGoRttInputs.open_rtt_inputs hRows hslot hmatch0 env
    hseg hrst hsyn hack hnet hdst hsrc hgo hlift htv).1 bts (arv.ce && ecnOn c) []
  -- At SND.UNA = ISS the old log is not established and holds no congestion record
  -- (`congestionNow_none_of_not_established`).
  have hcongNone : c.send.una = c.send.iss → congestionNow (entries inc.log) = none := by
    intro hui
    have hmem : inc ∈ cs (slotRecordId at_ c) := by rw [hcs_nm]; simp
    obtain ⟨net0, -, -, htr0⟩ := (hR.1 (slotRecordId at_ c) hmatch0.in_names).2.2.2.2.2.2.2.2 inc hmem
    have hnest : established inc.agreed inc.proto = false := by
      have hsa0 := (hmatch0.snd_sync hft hiss_max).2.2.2.1
      unfold established; rw [hsa0, hui]; simp
    have h0 := TcpLayerTopHandshakeTickTrace.congestionNow_none_of_not_established
      htr0.congestion_records hnest (entries inc.log).length
    rwa [List.take_length] at h0
  -- `ecn_sync` (S3): read from the run on an advancing ACK, in and outside a SACK entry into recovery.
  have hecn' : Fld.ecn_sync.holds (bufLaw laws) (runsLaw laws) (l ++ r_evs) (slotRecordId at_ c) c'
      (procInc inc (Entry.received x m :: es)) := by
    by_cases hadv : c.send.una.val < ack.val
    · have hft' : HasFourTuple c'.state := by
        rcases hcl_tw with h0 | h0 <;> rw [h0] <;> trivial
      have hrto0 : (rtoAfter tcpEndpointConfig.rto inc.agreed
          (entries (procInc inc (Entry.received x m :: es)).log)).rto ≤ (c'.rtt.rto.val : Rat) :=
        ((hadv_rto hadv).1 hft').1
      rw [procInc_entries] at hrto0
      obtain ⟨ack0, hlift0, hlo0, hhi0⟩ := open_go_ack_lift (mem := mem) (laws := laws) env hgo
      rw [hlift] at hlift0
      have hack_eq : ack0 = ack := (TcpLayerArrive.ok_inj hlift0).symm
      rw [hack_eq] at hlo0 hhi0
      obtain ⟨_, hst2, hrecv2, _, hun2, _, _, _, _⟩ :=
        open_data_ack_go_fields hopen (slotWf_of_rowsInv hRows hslot)
          (hRows.cold_mask_sound _ _ hslot) hlift ⟨hlo0, hhi0⟩ hgo
      have hc2open : c2.state = .FinWait1 ∨ c2.state = .FinWait2 := by
        cases hsf : c.send.fin with
        | Sent at' =>
          simp only [hfw1, hsf] at hst2
          by_cases hcond : (if c.send.una.val < ack.val then ack.val else c.send.una.val) > at'.val
          · simp only [hcond, decide_true, ↓reduceIte] at hst2; exact Or.inr hst2
          · simp only [hcond, decide_false, Bool.false_eq_true, ↓reduceIte] at hst2; exact Or.inl hst2
        | None | Queued => simp only [hfw1, hsf] at hst2; exact Or.inl hst2
      have hc2tw : c2.state ≠ .TimeWait := by
        rcases hc2open with h0 | h0 <;> rw [h0] <;> intro h1 <;> cases h1
      have huna_eq : c'.send.una = ack := by rw [htk.send, hun2]; simp [hadv]
      have huna_rx : (sndState inc.agreed (inc.proto ++ [.received x])).una =
          UInt32.ofNat ack.val := by
        have h1 := (hsnd hft' (by rw [g_iss, g_max]; exact hiss_max)).2.1
        rw [proto_procInc, TcpLayerTopDataGeneralGoAckObs.sndState_cwnd _ _ _ (cwndOnly_proj hes),
          huna_eq] at h1
        exact h1
      have hfromtw2 : c2.reopen.from_tw = false := by rw [← htk.reopen]; exact hftw
      have hrb := TcpLayerTopDataArriveQuietInputs.open_go_records_bundle (now := now) (bts := bts)
        (arv := arv) (m := m) (sg := sg) hrel hR hRows hslot (Or.inl hopen) hcs_nm hmatch0 hrec hnet hsyn
      have hcex : x.d.ceHonored =
          ((if sackUsed c decoded sg arv.ce then arv.ce else false) && ecnOn c) :=
        (TcpLayerTopDataArriveQuietInputs.ce_and_ecnOn_eq c
          (fun h0 => by split at h0 <;> first | exact h0 | exact absurd h0 Bool.false_ne_true)
          (fun hc hecn =>
            TcpLayerTopDataArriveQuietInputs.sackUsed_ce_back c decoded sg arv.ce hc hecn)).symm
      by_cases hent : TcpLayerTopDataGeneralGoAdvCongCc.advEntered c c2 ack
      · obtain ⟨hoc, hoe, hor⟩ := hpinE hadv hent
        have hes_eq : es = (TcpLayerTopDataGeneralGoAdvCong.headEs x.t optRtt (TcpLayerTopDataGeneralGoTextUrg.urgentReport c c' sg) ++
            TcpLayerTopDataProcBurst.optEntry (exitCong c2) (Entry.congestion x.t)) ++
            (Entry.lossDetected x.t (UInt32.ofNat c'.send.una.val) ::
              Entry.congestion x.t ⟨c'.congestion.cwnd.val, c'.congestion.ssthresh.val,
                c'.congestion.mss.val⟩ ::
              TcpLayerTopDataProcBurst.optCwnd
                (pinEntryRed c c2 sg) x.t) := by
          show burstEs x.t optRtt (TcpLayerTopDataGeneralGoTextUrg.urgentReport c c' sg) optCong emitCwndRed ++ rs = _
          rw [hoc, hoe, hor]
          exact burstEs_exit_eq _ _ _ _ _
        rw [hes_eq] at hrto0
        rw [hes_eq]
        exact peerFin_entry_ecn_sync (l' := l ++ r_evs) (nm' := slotRecordId at_ c) (x := x) (m := m)
          (hfiniss := hrec.2.1.fin_past_iss)
          (hfinmax := open_fin_lt_max hR hRows hslot hcs_nm hmatch0 hrec.2.1.recv_fin_state env.state)
          env hmatch0 (Or.inr (Or.inl hfw1)) hseg hsyn hgo hc2tw htk.agreed htk.send htk.rtt
          (peerFin_tail_ecn env hseg hrst hsyn hack hverd hchecks.1 hchecks.2 hgo hrun
            (by rw [hrecv2]; exact env.next_lim) hfromtw2)
          (fun hntw => (hntw_t hntw).1) (hsa.imp id fun hui => ⟨hcongNone hui, hestAfterOf (fun h => h.2 hadv)⟩) rfl hcex rfl
          hlift hadv huna_rx hrb.ecn_off_quiet hrto0 hent (by rcases hcl_tw with h0 | h0 <;> rw [h0] <;> intro h1 <;> cases h1)
          (fun hF => by
            rcases hsa with hiu | hui
            · have hss0 := hmatch0.snd_sync hft hiss_max
              exact TcpLayerTopDataArriveQuietInputs.est_adv_saved_loss_flight hR hcs_nm hmatch0 hft
                (by unfold established; rw [env.peer_syn, hss0.2.2.2.1, decide_eq_true hiu]; rfl) hF
            · exact absurd hent.1 (peerFin_fw1_iss_ack hRows hslot hmatch0 hrec env hfw1 hui hgo hlift
                hpos hlo1 hhi1 hadv).2.2.2.1)
      · obtain ⟨hoc, hoe, hor⟩ := hpin hadv hent
        have hes_eq : es = TcpLayerTopDataGeneralGoAdvCong.headEs x.t optRtt (TcpLayerTopDataGeneralGoTextUrg.urgentReport c c' sg) ++
            [Entry.congestion x.t ⟨c'.congestion.cwnd.val, c'.congestion.ssthresh.val,
              c'.congestion.mss.val⟩] ++
            TcpLayerTopDataProcBurst.optCwnd
              (decide (TcpLayerTopDataGeneralGoSameAckFields.eceCut c sg)) x.t := by
          show burstEs x.t optRtt (TcpLayerTopDataGeneralGoTextUrg.urgentReport c c' sg) optCong emitCwndRed ++ rs = _
          rw [hoc, hoe, hor, burstEs_some_eq]
        rw [hes_eq] at hrto0
        rw [hes_eq]
        exact peerFin_adv_ecn_sync (l' := l ++ r_evs) (nm' := slotRecordId at_ c) (x := x) (m := m)
          (hfiniss := hrec.2.1.fin_past_iss)
          (hcv := by show c'.congestion.cwnd.val = _; rw [htk.congestion])
          (hfinmax := open_fin_lt_max hR hRows hslot hcs_nm hmatch0 hrec.2.1.recv_fin_state env.state)
          env hmatch0 (Or.inr (Or.inl hfw1)) hseg hsyn hgo (fun _ => hc2tw)
          htk.agreed htk.send htk.rtt
          (peerFin_tail_ecn env hseg hrst hsyn hack hverd hchecks.1 hchecks.2 hgo hrun
            (by rw [hrecv2]; exact env.next_lim) hfromtw2)
          (fun hntw => (hntw_t hntw).1) (hsa.imp id hcongNone) rfl hcex rfl hlift hadv huna_rx
          hrb.ecn_off_quiet hrb.ecn_may_mark hrto0 hent (by rcases hcl_tw with h0 | h0 <;> rw [h0] <;> intro h1 <;> cases h1)
    · -- an ACK of nothing new: the same-ACK walk, in and outside a SACK entry
      -- (`peerFin_nonAdv_ecn_sync`); SND.UNA stays past ISS
      obtain ⟨hoc, hoe⟩ :=
        (pin_facts (c := c) (c2 := c2) (c' := c') (ack := ack) (sg := sg) (t := c.now.val)).2.2.2 hadv
      have hr0 : optRtt = none := by unfold optRtt rttOf; simp [hadv]
      have hes_eq : es = TcpLayerTopDataProcBurst.optEntry (TcpLayerTopDataGeneralGoTextUrg.urgentReport c c' sg) (fun n => Entry.report x.t (.urgent n)) ++ pinReaction c c2 c' ack sg c.now.val := by
        show burstEs x.t optRtt (TcpLayerTopDataGeneralGoTextUrg.urgentReport c c' sg) optCong emitCwndRed ++ rs = _
        rw [hr0, ← hocDef, ← hcrDef, hoc, hoe, ← hrsDef]
        exact burstEs_urg_eq _ _ _
      rw [hes_eq]
      -- past our SYN the log is established; at SND.UNA = ISS it holds no congestion record and
      -- the ACK check takes no SACK entry (`hissQuiet`)
      have hestC : established inc.agreed inc.proto = true ∨
          (congestionNow (entries inc.log) = none ∧
            ¬ TcpLayerTopDataGeneralGoAdvCongCc.advEntered c c2 ack) := by
        rcases hsa with hiu | hui
        · left
          unfold established
          rw [env.peer_syn, (hmatch0.snd_sync hft hiss_max).2.2.2.1, decide_eq_true hiu]; rfl
        · obtain ⟨hkept, hnf, -⟩ := hissQuiet hui hadv
          exact Or.inr ⟨hcongNone hui, fun hE => hnf (hkept ▸ hE.1)⟩
      have k_una : c'.send.una = c.send.una := by rw [htk.send, hun2']; simp [hadv]
      obtain ⟨_, _, hrecv2, -⟩ :=
        open_data_ack_go_fields hopen (slotWf_of_rowsInv hRows hslot)
          (hRows.cold_mask_sound _ _ hslot) hlift ⟨hlo1, hhi1⟩ hgo
      have hfromtw2 : c2.reopen.from_tw = false := by rw [← htk.reopen]; exact hftw
      have hrb := TcpLayerTopDataArriveQuietInputs.open_go_records_bundle (now := now) (bts := bts)
        (arv := arv) (m := m) (sg := sg) hrel hR hRows hslot (Or.inl hopen) hcs_nm hmatch0 hrec hnet hsyn
      have hcex : x.d.ceHonored =
          ((if sackUsed c decoded sg arv.ce then arv.ce else false) && ecnOn c) :=
        (TcpLayerTopDataArriveQuietInputs.ce_and_ecnOn_eq c
          (fun h0 => by split at h0 <;> first | exact h0 | exact absurd h0 Bool.false_ne_true)
          (fun hc hecn =>
            TcpLayerTopDataArriveQuietInputs.sackUsed_ce_back c decoded sg arv.ce hc hecn)).symm
      exact peerFin_nonAdv_ecn_sync_gen (l' := l ++ r_evs) (nm' := slotRecordId at_ c) (x := x) (m := m)
        env hmatch0 (Or.inr (Or.inl hfw1)) hseg hsyn hfin hgo hlift hadv g_agr k_una g_max
        hfin'
        (htk.rtt.trans (peerFin_nonAdv_c2_kept (mem := mem) (laws := laws) hopen env hseg
          (Or.inl hfin) hgo hlift hadv).1)
        (peerFin_tail_ecn env hseg hrst hsyn hack hverd hchecks.1 hchecks.2 hgo hrun
          (by rw [hrecv2]; exact env.next_lim) hfromtw2)
        (fun hntw => (hntw_t hntw).1) (fun htw => (hTW htw).1.retransmit) hiss_max hestC
        (fun h => TcpLayerTopHandshakeTickTrace.established_mono _ _ _ h) rfl
        hcex rfl
        (peerFin_nonAdv_una_kept (mem := mem) (laws := laws) env hmatch0 hft hiss_max hseg hack hgo
          hlift hadv _ _ _)
        hrb.ecn_off_quiet hrb.ecn_may_mark
        g_iss (by rcases hcl_tw with h0 | h0 <;> rw [h0] <;> intro h1 <;> cases h1) hrec.2.1.fin_past_iss
        (open_fin_lt_max hR hRows hslot hcs_nm hmatch0 hrec.2.1.recv_fin_state env.state)
        hrec.2.1.fast_una_le htk.congestion (TcpLayerTopDataGeneralGoTextUrg.urgentReport c c' sg)
  -- `cong_sync`: past our SYN from `hleaf`; at SND.UNA = ISS the ACK of our SYN on an
  -- unestablished log (`synRecv_go_cong_sync`), which takes no SACK entry (`peerFin_fw1_iss_ack`).
  have hcong' : Fld.cong_sync.holds (bufLaw laws) (runsLaw laws) (l ++ r_evs) (slotRecordId at_ c) c'
      (procInc inc (Entry.received x m :: es)) := by
    rcases hsa with hiu | hui
    · exact hcongPast hiu
    by_cases hadv : c.send.una.val < ack.val
    swap
    · -- an ACK of nothing new at SND.UNA = ISS: the log stays unestablished, so `cong_sync`
      -- holds vacuously
      intro _ hestI
      exfalso
      rw [proto_procInc] at hestI
      have hws := cwndOnly_proj hes
      have hsynF := peerFin_synAcked_false_of_syn_nonadv (bts := bts) (ceHon := arv.ce && ecnOn c)
        (q := []) (samp := samp) hmatch0 env hft hiss_max hui hseg hack hgo hlift hadv
      unfold established at hestI
      rw [TcpLayerTopDataGeneralGoAckObs.sndState_cwnd _ _ _ hws] at hestI
      change (_ && (sndState inc.agreed (inc.proto ++ [.received x])).synAcked) = true at hestI
      rw [hsynF, Bool.and_false] at hestI
      cases hestI
    have hss0 := hmatch0.snd_sync hft hiss_max
    obtain ⟨-, hmss2, hdup2, hnf2, hprev2, hrecover2, -⟩ :=
      peerFin_fw1_iss_ack hRows hslot hmatch0 hrec env hfw1 hui hgo hlift hpos hlo1 hhi1 hadv
    obtain ⟨hoc, hoe, hor⟩ := hpin hadv (fun hE => hnf2 hE.1)
    have hes_eq : es = TcpLayerTopDataGeneralGoAdvCong.headEs x.t optRtt (TcpLayerTopDataGeneralGoTextUrg.urgentReport c c' sg) ++
        [Entry.congestion x.t ⟨c'.congestion.cwnd.val, c'.congestion.ssthresh.val,
          c'.congestion.mss.val⟩] ++
        TcpLayerTopDataProcBurst.optCwnd
          (decide (TcpLayerTopDataGeneralGoSameAckFields.eceCut c sg)) x.t := by
      show burstEs x.t optRtt (TcpLayerTopDataGeneralGoTextUrg.urgentReport c c' sg) optCong emitCwndRed ++ rs = _
      rw [hoc, hoe, hor, burstEs_some_eq]
    have hcongR := (hrec.2.1.fw1_syn_cong (Or.inl hfw1) hui).1
    have hmem : inc ∈ cs (slotRecordId at_ c) := by rw [hcs_nm]; simp
    obtain ⟨net0, -, -, htr0⟩ := (hR.1 (slotRecordId at_ c) hmatch0.in_names).2.2.2.2.2.2.2.2 inc hmem
    have hnest : established inc.agreed inc.proto = false := by
      unfold established; rw [hss0.2.2.2.1, hui]; simp
    have noCong : ∀ j, congestionNow ((entries inc.log).take j) = none :=
      TcpLayerTopHandshakeTickTrace.congestionNow_none_of_not_established
        htr0.congestion_records hnest
    have noLoss := TcpLayerTopDataGeneralGoReactInputs.noLoss_before_establishment
      htr0.congestion_records hnest hmatch0.no_pending_obl
    have hft' : HasFourTuple c'.state := by rcases hcl_tw with h0 | h0 <;> rw [h0] <;> trivial
    have huna_rx : (sndState inc.agreed (inc.proto ++ [.received x])).una =
        UInt32.ofNat c'.send.una.val := by
      have h1 := (hsnd hft' (by rw [g_iss, g_max]; exact hiss_max)).2.1
      rw [proto_procInc, TcpLayerTopDataGeneralGoAckObs.sndState_cwnd _ _ _ (cwndOnly_proj hes)]
        at h1
      exact h1
    have hnew : acksNew inc.agreed inc.proto x = true := by
      rw [peerFin_go_acks_new (mem := mem) (laws := laws) (bts := bts) env
        (by rw [hss0.1]; rfl) hseg hack hgo hlift]
      exact decide_eq_true hadv
    have hlastw : c'.last_rx_ack_window.val = x.seg.header.window.toNat := by
      rw [g_lastw]
      change sg.window.val = arv.segment.header.window.toNat
      rw [hseg.window, UInt16.toNat_ofNat']
      have hb : sg.window.val < 65536 := sg.window.hBounds
      exact (Nat.mod_eq_of_lt hb).symm
    rw [hes_eq]
    exact TcpLayerTopHandshakeSynRecvGoCong.synRecv_go_cong_sync hmatch0 hrec.1 hft
      (by rw [hfw1]; intro h0; cases h0) hcongR.mss_eq hcongR.prev_loss_zero noLoss noCong hui
      (by have := env.flight_le; omega) rfl hack hnew huna_rx
      (by rw [huna_syn hadv]; exact hadv) (Nat.le_trans g_un g_nm) g_max g_agr g_ends
      (by rw [htk.congestion]; exact hmss2) (by rw [htk.congestion]; exact hdup2)
      (by rw [htk.congestion]; exact hnf2)
      (by rw [htk.send_cold, hprev2, hcongR.prev_loss_zero])
      (fun _ => by rw [htk.congestion]; exact hrecover2) g_has hlastw
  -- an active epoch after the ACK of our SYN means TIME-WAIT: an ACK at most ISS + 1 keeps the
  -- epoch of a row whose SYN is unacknowledged (inactive, `rowCubicSync`), one at ISS + 2
  -- acknowledges our FIN at ISS + 1, which CLOSING excludes (`hcl_nacked`)
  have hsynEpoch : c.send.una = c.send.iss → c'.cc.cubic.epoch_active = true →
      c'.state = .TimeWait := by
    intro hui active
    rcases hcl_tw with hcl | htw
    · exfalso
      have huiv : c.send.una.val = c.send.iss.val := congrArg UScalar.val hui
      by_cases hadv : c.send.una.val < ack.val
      swap
      · -- an ACK of nothing new starts no epoch (`hissQuiet`); our SYN unacknowledged, none ran
        have c2Active : c2.cc.cubic.epoch_active = true := by rwa [htk.cc] at active
        have sync := hmatch0.cubic_sync (by rw [hfw1]; trivial) (by rw [hfw1]; exact nofun)
          ((hissQuiet hui hadv).2.2 c2Active)
        have := sync.2.2.2.1
        omega
      by_cases hai : ack.val ≤ c.send.iss.val + 1
      · obtain ⟨-, -, -, -, -, -, epoch, -⟩ :=
          peerFin_fw1_iss_ack hRows hslot hmatch0 hrec env hfw1 hui hgo hlift hpos hlo1 hhi1 hadv
        have c2Active : c2.cc.cubic.epoch_active = true := by rwa [htk.cc] at active
        have sync := hmatch0.cubic_sync (by rw [hfw1]; trivial) (by rw [hfw1]; exact nofun)
          (epoch hai c2Active)
        have := sync.2.2.2.1
        omega
      · have hmax2 := TcpLayerTopHandshakeSynRecvGoCong.fw1_iss_max_le hRows hslot hmatch0 hfw1 hui
        have nacked := hcl_nacked hcl ack hlift
        cases hf : c.send.fin with
        | Sent at' =>
          rw [hf] at nacked
          have hat := (hflight at' hf).2
          simp only [hadv, ↓reduceIte] at nacked
          have hgt : ack.val > at'.val := by omega
          simp [hgt] at nacked
        | None =>
          have hmb := hRows.send_max_le_buf at_ c hslot (by rw [hfw1]; trivial)
          have hlenv : c.send_buffer.len.val = 0 := by
            have h0 := congrArg UScalar.val
              (hmatch0.syn_unacked_no_text (by rw [hfw1]; trivial) hui hfw1)
            have hz : (0#usize : Usize).val = 0 := rfl
            omega
          unfold textStart at hmb
          simp only [hf] at hmb
          omega
        | Queued =>
          have hmb := hRows.send_max_le_buf at_ c hslot (by rw [hfw1]; trivial)
          have hlenv : c.send_buffer.len.val = 0 := by
            have h0 := congrArg UScalar.val
              (hmatch0.syn_unacked_no_text (by rw [hfw1]; trivial) hui hfw1)
            have hz : (0#usize : Usize).val = 0 := rfl
            omega
          unfold textStart at hmb
          simp only [hf] at hmb
          omega
    · exact htw
  -- The urgent report of the run (any URG): `peerFin_in_order_urgent`.
  obtain ⟨hurgOk, hurgNew, -, -⟩ := TcpLayerTopCloseArrivePeerFinInOrder.peerFin_in_order_urgent
    (bts := bts) hRows hslot hmatch0 env (Or.inr (Or.inl hfw1)) hfresh hnoKept hseg hrst hsyn hack hfin hverd
    hbytes hchecks.1 hchecks.2 hgo hrun htaken (arv.ce && ecnOn c) [] samp
  have hmatch' := peerFin_rowMatchesInc_arm (hsc := by
      -- `stream_closed`: the pinned reaction (`sc_pin`) past our SYN; at SND.UNA = ISS the log
      -- has no congestion state (`sc_noCong_kept`)
      dsimp only
      rw [← hrsDef, ← hcrDef, ← hocDef]
      have hntwK : c.state ≠ .TimeWait := by rw [hfw1]; intro h0; cases h0
      have hnsrK : c.state ≠ .SynReceived := by rw [hfw1]; intro h0; cases h0
      have hnclK : c.state ≠ .Closing := by rw [hfw1]; intro h0; cases h0
      have hnssK : c.state ≠ .SynSent := by rw [hfw1]; intro h0; cases h0
      have hss0K := hmatch0.snd_sync hft hiss_max
      obtain ⟨ack0, hlift0, hlo0, hhi0⟩ := open_go_ack_lift (mem := mem) (laws := laws) env hgo
      rw [hlift] at hlift0
      have hack_eq : ack0 = ack := (TcpLayerArrive.ok_inj hlift0).symm
      rw [hack_eq] at hlo0 hhi0
      rcases hsa with hiuK | huiK
      · have hestK : established inc.agreed inc.proto = true := by
          unfold established; rw [env.peer_syn, hss0K.2.2.2.1, decide_eq_true hiuK]; rfl
        obtain ⟨_, _, hrecv2, -⟩ :=
          open_data_ack_go_fields hopen (slotWf_of_rowsInv hRows hslot)
            (hRows.cold_mask_sound _ _ hslot) hlift ⟨hlo0, hhi0⟩ hgo
        exact TcpLayerTopStreamClosedPeerFin.sc_pin
          (x := openRx c c.now.val bts arv .process (arv.ce && ecnOn c) [] (sampOf c sg.stamps ack tv))
          env hmatch0 hrec.2.1 hft hntwK hnsrK hnclK hnssK hestK hiuK hseg
          (Or.inr (TcpLayerTopStreamClosedPeerFin.fin_u8_of hseg hfin)) hgo hlift hhi0
          (fun hadv => by
            rw [peerFin_go_acks_new (mem := mem) (laws := laws) env (by rw [hss0K.1]; rfl) hseg
              hack hgo hlift]
            exact decide_eq_true hadv)
          htk.congestion
          (TcpLayerTopStreamClosedPeerFin.ru_of_tail (peerFin_tail_ecn env hseg hrst hsyn hack
            hverd hchecks.1 hchecks.2 hgo hrun (by rw [hrecv2]; exact env.next_lim)
            (by rw [← htk.reopen]; exact hftw)))
          (fun hF => TcpLayerTopDataArriveQuietInputs.est_adv_saved_loss_flight hR hcs_nm hmatch0
            hft hestK hF) _ _ _
          (fun hadv => by unfold optRtt rttOf; simp [hadv])
      · have hnestK : established inc.agreed inc.proto = false := by
          unfold established; rw [hss0K.2.2.2.1, huiK]; simp
        have hmemK : inc ∈ cs (slotRecordId at_ c) := by rw [hcs_nm]; simp
        obtain ⟨_, -, -, htrK⟩ := (hR.1 _ hmatch0.in_names).2.2.2.2.2.2.2.2 inc hmemK
        by_cases hadv : c.send.una.val < ack.val
        · -- the ACK of our SYN: no SACK entry (`peerFin_fw1_iss_ack`), no ECN-Echo cut at
          -- SND.UNA = ISS, so the burst's one record (`sc_burst_noCong`)
          have hnEn : ¬ TcpLayerTopDataGeneralGoAdvCongCc.advEntered c c2 ack := fun hE =>
            (peerFin_fw1_iss_ack hRows hslot hmatch0 hrec env hfw1 huiK hgo hlift hpos hlo0 hhi0
              hadv).2.2.2.1 hE.1
          have hnc : ¬ TcpLayerTopDataGeneralGoSameAckFields.eceCut c sg :=
            TcpLayerTopDataGeneralGoSameAckFields.not_eceCut_of_una_iss (congrArg UScalar.val huiK)
          obtain ⟨hcg, hcr, hpr⟩ := (pin_facts (c := c) (c2 := c2) (c' := c') (ack := ack)
            (sg := sg) (t := c.now.val)).2.1 hadv hnEn
          rw [hcg, hcr, hpr, decide_eq_false hnc]
          exact TcpLayerTopStreamClosedRxCut.sc_burst_noCong
            (TcpLayerTopHandshakeTickTrace.congestionNow_none_of_not_established
              htrK.congestion_records hnestK)
            (TcpLayerTopStreamClosedRx.twLive_false_of_row hmatch0 hft hntwK) hnestK
        · obtain ⟨hoc, hoe⟩ := (pin_facts (c := c) (c2 := c2) (c' := c') (ack := ack) (sg := sg)
            (t := c.now.val)).2.2.2 hadv
          rw [hoc, hoe, show optRtt = none by unfold optRtt rttOf; simp [hadv]]
          refine TcpLayerTopStreamClosedPeerFin.sc_noCong_kept (c := c) (c' := c')
            (TcpLayerTopHandshakeTickTrace.congestionNow_none_of_not_established
              htrK.congestion_records hnestK)
            (TcpLayerTopStreamClosedRx.twLive_false_of_row hmatch0 hft hntwK) hnestK ?_
          unfold pinReaction
          split
          · exact Or.inr (Or.inr ⟨_, rfl⟩)
          · exact Or.inr (Or.inl ⟨_, rfl⟩)) (r := r_evs) (hrecv_move := ⟨hnext_ge_in, hedge_in⟩) hrel hR hRows hslot hopen hcs_nm hmatch0 env
    hnow hrecv hseg hdisc hnet hloc hdst hsrc hret hrst hsyn hack (Or.inl hverd) hactOk hgo htk
    arv.ce (fun h0 => h0) (fun h0 _ _ => h0) samp hsamp_ok
    hrq (peerFin_crossingAckCompatible (mem := mem) (laws := laws) hRows hslot hopen hmatch0 env offers
      (fun hfw1' hu =>
        TcpLayerTopRowReads.finWait1_una_iss_send_shift_off_of_reads hrec.2.1 hfw1' hu))
    hurgOk hurgNew
    hreact_full hrs hstep' hst'3 hrfin' hnow' hfin' g_iss g_max g_uge g_agr g_ends g_set g_has g_lastw
    hnag' hop' htos' hhop' hkam' hutm' hunack_le
    (peerFin_ackArm_of_tw (fun htw => (hTW htw).1.ack) hack_arm) (fun htw => (hTW htw).1.retransmit)
    htw_kao' (fun htw => (hTW htw).2.2) hcl_fin
    (fun hui' => hprobe_iss (by
      have := congrArg UScalar.val hui'; have := congrArg UScalar.val g_iss; have := g_uge
      have := env.iss_le_una
      exact UScalar.eq_of_val_eq (by omega)))
    hsnd hst_sync hrecv' hts'
    ⟨hcong', hecn', howed', hrlku.2.2.2.1, halive', hretrans', hrlku.1, hrt_ge', hrlku.2.1, hrlku.2.2.1⟩
    (by
      intro hiu' hact _
      rw [← hrsDef, ← hocDef]
      exact pin_single (fun hA hE => by
        have h0 := peerFin_adv_entry_epoch hR hcs_nm hmatch0 env (open_data_state6 hopen) hiu' hgo hlift hA hE
        rw [← htk.cc, hact] at h0
        cases h0))
    hsynEpoch
  obtain ⟨hearly_rows, _⟩ := TcpLayerTopCloseArrivePeerFinInOrder.peerFin_in_order_early_and_outstanding hRows hslot hmatch0 env (Or.inr (Or.inl hfw1))
    hfresh hnoKept hseg hrst hsyn hack hfin hverd hbytes hchecks.1 hchecks.2 hgo hrun htaken
  have htw_ex : c'.state = .TimeWait →
      c'.timers.time_wait.val =
        min (TcpProtoSpec.twAnchor (procInc inc (Entry.received x m :: es)).agreed
          (procInc inc (Entry.received x m :: es)).proto + 2 * TcpProtoSpec.mslMs) seq.FAR.val ∧
      c'.incarnation.tw_at_far =
        decide (TcpProtoSpec.twAnchor (procInc inc (Entry.received x m :: es)).agreed
          (procInc inc (Entry.received x m :: es)).proto + 2 * TcpProtoSpec.mslMs = seq.FAR.val) := by
    intro htw
    have htw_cw : TcpProtoSpec.twAnchor inc.agreed (inc.proto ++ [.received x] ++ proj es) =
        TcpProtoSpec.twAnchor inc.agreed (inc.proto ++ [.received x]) :=
      TcpLayerTopCloseArriveClosingGoTimers.twAnchor_cwnd inc.agreed (inc.proto ++ [.received x])
        (proj es) (cwndOnly_proj hes)
    have hagr_inc' : (procInc inc (Entry.received x m :: es)).agreed = inc.agreed := rfl
    rw [hagr_inc', proto_procInc, htw_cw]
    exact (hTW htw).2.1
  refine ⟨?_, hrlku.2.2.2.2,
    (fun t y h => pinReaction_loss_una c c2 c' ack sg c.now.val t y (by rwa [hrsDef]))⟩
  exact peerFin_procRowOk_of_match hR hRows hNB hslot hopen hcs_nm hmatch0 env hgo htk hrs hgen
    hst'3 hack_owed' howes' hcms' hrep' hring_in
    hearly_cap_in hearly_runs_in hirs_in hedge_in hnext_ge_in
    hnext_le_in
    had_eq hch_eq hsum_eq hlen_eq hfin_flight
    (fun _ => ⟨(fun h0 => by rcases h0 with h0 | h0 <;> rcases hcl_tw with h1 | h1 <;>
        rw [h1] at h0 <;> cases h0),
      (fun hui' => by
        rcases hcl_tw with h1 | h1
        · exact Or.inr (Or.inr (Or.inr h1))
        · exfalso
          have hum := (hTW h1).2.2
          have h2 := congrArg UScalar.val hum
          have h3 := congrArg UScalar.val hui'
          have h4 := congrArg UScalar.val g_iss
          have h5 := congrArg UScalar.val g_max
          omega)⟩)
    hrto_fl hpers_fl hpers_w htw_ex
    (fun hntw => ⟨(hntw_t hntw).2.2.2.1, (hntw_t hntw).2.2.2.2⟩) hut_v hidle_pos hidle_ex hwake_eq
    hftw hkam_wf hutm_wf hidle_iff hrlo hrhi hkaf hus hos hlh hps hmatch'
    (peerFin_ecn_hold_clock hRows hslot hopen env hgo htk
      (hrel.clock_inv.row_ecn_hold_clock at_ c hslot) hclk hnow_le hnow' hrhi
      (fun _ => by
        obtain ⟨ack0, hlift0, hlo0, hhi0⟩ := open_go_ack_lift (mem := mem) (laws := laws) env hgo
        obtain ⟨_, _, hrecv2, -⟩ :=
          open_data_ack_go_fields hopen (slotWf_of_rowsInv hRows hslot)
            (hRows.cold_mask_sound _ _ hslot) hlift0 ⟨hlo0, hhi0⟩ hgo
        have htail := peerFin_tail_ecn env hseg hrst hsyn hack hverd hchecks.1 hchecks.2 hgo hrun
          (by rw [hrecv2]; exact env.next_lim) (by rw [← htk.reopen]; exact hftw)
        rw [htail]
        exact (TcpLayerTopDataGeneralGoSameAckFields.tailEcnCe_cwr c2 sg _).2.2.1)
      (fun hntw => (hntw_t hntw).1))
    (peerFin_retransmit_armed hRows hDue hslot hopen hcs_nm hmatch0 env hgo htk
      (hrel.clock_inv.row_ecn_hold_clock at_ c hslot) hclk hnow_le howes'
      (fun _ => by
        obtain ⟨ack0, hlift0, hlo0, hhi0⟩ := open_go_ack_lift (mem := mem) (laws := laws) env hgo
        obtain ⟨_, _, hrecv2, -⟩ :=
          open_data_ack_go_fields hopen (slotWf_of_rowsInv hRows hslot)
            (hRows.cold_mask_sound _ _ hslot) hlift0 ⟨hlo0, hhi0⟩ hgo
        have htail := peerFin_tail_ecn env hseg hrst hsyn hack hverd hchecks.1 hchecks.2 hgo hrun
          (by rw [hrecv2]; exact env.next_lim) (by rw [← htk.reopen]; exact hftw)
        rw [htail]
        exact (TcpLayerTopDataGeneralGoSameAckFields.tailEcnCe_cwr c2 sg _).2.2.1)
      (fun hntw => (hntw_t hntw).1))

end PerSlice

#print axioms peerFin_iss_lt_max_of_ready


#print axioms peerFin_finWait1_procRowOk

end TcpLayerTopCloseArrivePeerFinResidual
