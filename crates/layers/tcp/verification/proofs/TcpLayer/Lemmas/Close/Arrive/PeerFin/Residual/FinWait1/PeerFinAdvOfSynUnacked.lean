import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.SendStream
import TcpProtoSpec.Cubic
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Endpoints
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Calls.MatchesRowOk
import TcpLayer.Lemmas.Close.Arrive.AckSyncSpec.StageDetail
import TcpLayer.Lemmas.Close.Arrive.AckSyncSpec.Stages.AckStall
import TcpLayer.Lemmas.Close.Arrive.Fin.AckRfc
import TcpLayer.Lemmas.Close.Arrive.Open.FinRfc.StalledSinceSnocReceived
import TcpLayer.Lemmas.Close.Arrive.PeerFin.Inputs.PeerFinCloseWaitDupOutsideEcn
import TcpLayer.Lemmas.Data.General.Classify
import TcpLayer.Lemmas.Data.General.Go.Ack.Obs
import TcpLayer.Lemmas.Data.General.Rx
import TcpLayer.Lemmas.Data.Proc.Snd.ConnectionLiveSnocProcessOpen
import TcpLayer.Lemmas.Handshake.SynRecv.EndNext.Defs
import TcpLayer.Lemmas.Handshake.SynRecv.Go.Cong.Fw1IssMaxLe
import TcpLayer.Lemmas.Handshake.SynRecv.Go.Cong.SynRecvGoCongNative
import TcpLayer.Lemmas.Row.Path
import TcpLayer.Lemmas.Row.Reads.ClosingNoTextOfNotClosing
import TcpLayer.Lemmas.Row.Reads.OpenedPassiveOfListen
import TcpLayer.Lemmas.Row.Recovery.Base.RtoStrict
import TcpLayer.Lemmas.Row.Sack
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Cookie.Tag

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly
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
open TcpLayerTopDataArriveQuietInputs (open_go_ack_lift)
open TcpLayerTopCloseArriveCommon TcpLayerTopCloseArriveUntaken
open TcpLayerTopCloseArriveClosingLastAck (arrivalClock sackUsed)
open TcpLayerTopCloseArriveClosingGo (runSack runSackLen)
open TcpLayerTopCloseArriveClosingGoFields (go_snd_sync_open una_lt_max_of_earliest)
open TcpLayerTopCloseArriveClosingGoTailAny (pre_text_shape_any)
open TcpLayerTopDataGeneralGo (aogw_go_tail_shape)
open TcpLayerTopCloseArrivePeerFin (PeerFinGoStep open_data_state_ne open_data_state6
  open_data_has_four_tuple open_data_ack_go_fields)
open TcpLayerTopCloseArrivePeerFinInputs
open TcpLayerTopCloseArriveFinLog (FinInOrder)
open TcpLayerTopHandshakeSynRecvEndNextDefs (slotWf_of_rowsInv)
open TcpLayerTopRowReads (RowReads)
open TcpLayerTopRowsInvPlus (RowRecords LiveRecords TcpTopInvPlus)
set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopCloseArrivePeerFinResidual

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

section PerSlice

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}
variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-! # TcpLayerTopCloseArrivePeerFinResidual: FIN-WAIT-1 to CLOSING or TIME-WAIT: state sync and ProcRowOk -/

/-- A row whose log reads synchronized after the arrival `x` has sent its SYN:
SND.MAX > ISS. With SND.MAX = ISS the row's log holds no SYN of ours
(`unsent_syn_no_syns`), so no ACK of it was processed (`synAcked = false`). This
covers SND.UNA = ISS, a FIN-WAIT-1 row left by a CLOSE in SYN-RECEIVED. -/
theorem peerFin_iss_lt_max_of_ready {l : List (CallsEv Msg)} {at_ : Usize} {c : conn.Conn Bf Rn}
    {inc : Inc Msg} {rs0 : ReceiveState} {x : Rx}
    (hmatch0 : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (env : OpenEnv deviceMtu (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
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
    (hmatch0 : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (env : OpenEnv deviceMtu (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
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
    (hmatch0 : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (env : OpenEnv deviceMtu (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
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
    (hmatch0 : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (env : OpenEnv deviceMtu (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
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
    (hRows : RowsInv mem laws config key cookieKey deviceMtu s cs l) (hslot : SlotSome mem s at_ c)
    (hmatch0 : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (hrec : LiveRecords deviceMtu (runsLaw laws) c inc)
    (env : OpenEnv deviceMtu (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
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
  have hcong := (hrec.records.2.1.fw1_syn_cong (Or.inl hfw1) hui).1
  -- SND.MAX <= ISS + 2: no text queued (`syn_unacked_no_text`), the FIN octet at most
  have hmax2 := TcpLayerTopHandshakeSynRecvGoCong.fw1_iss_max_le hRows hslot hmatch0 hfw1 hui
  obtain ⟨hmss, hdup, hnf2, hprev, hepoch, hcwnd⟩ :=
    TcpLayerTopHandshakeSynRecvGoCong.fw1_iss_ack_cong (bufLaw laws) (runsLaw laws) hgo
      hfw1 hui board sendRing wf0.flight.planning.bounds congestion issCycle maxLimit shift rttConfig rtt flight
      hcong.not_fast hcong.prev_loss_zero hmax2 hlift hpos hhi hadv
  -- `recover` moves only on a SACK entry, which leaves fast recovery on
  have flight' : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
    rw [UScalarTy.Usize_numBits_eq]
    have := env.flight_le
    rcases System.Platform.numBits_eq with hb | hb <;> rw [hb] <;> omega
  obtain ⟨_step, c3, r, hrun3, -, stage, -, -, -, -, hcr, -⟩ :=
    TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_sack_stage_spec _ _ _ _
      (bufLaw laws) (runsLaw laws) c sg sack sackLen ack hlift
      (TcpEffect.AckInside.of_window_unacked hui hlo hhi) env.state env.cold
      env.send_buf env.flight.planning env.sacked env.iss_lo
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

end PerSlice

#print axioms peerFin_iss_lt_max_of_ready

end TcpLayerTopCloseArrivePeerFinResidual
