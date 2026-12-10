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
import TcpLayer.Effect.Tcp.StepClock
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Assembly.Phase3Close
import TcpLayer.Lemmas.Calls.MatchesRowOk
import TcpLayer.Lemmas.Calls.TakeSegSpec
import TcpLayer.Lemmas.Close.Arrive.Closing.LastAck.DecodeReceivedSegFacts
import TcpLayer.Lemmas.Close.Arrive.Common.CannotReopen
import TcpLayer.Lemmas.Close.Arrive.Common.OwedRepliesHeadSynAckOfIssNone
import TcpLayer.Lemmas.Close.Arrive.Fin.AckRfc
import TcpLayer.Lemmas.Close.Arrive.LastAck.Burst
import TcpLayer.Lemmas.Close.Arrive.LastAck.FinLog.FinAckedLogOfRecvOk
import TcpLayer.Lemmas.Close.Arrive.LastAck.FinLog.RepOfDecodeReceived
import TcpLayer.Lemmas.Close.Arrive.LastAck.Finish.LastAckCloseTakeGeneralFromSource
import TcpLayer.Lemmas.Close.Arrive.LastAck.Log
import TcpLayer.Lemmas.Close.Arrive.Open.FinRfc.StalledSinceSnocReceived
import TcpLayer.Lemmas.Close.Arrive.Untaken.Be32HdrPortsFlags
import TcpLayer.Lemmas.Close.Arrive.Untaken.TakeWithCePhase3ToGeneralReceived
import TcpLayer.Lemmas.Close.Frame
import TcpLayer.Lemmas.Close.Helpers.SlotWfOtherSlot
import TcpLayer.Lemmas.Data.General.Classify
import TcpLayer.Lemmas.Data.General.Env
import TcpLayer.Lemmas.Data.General.Env.Trace
import TcpLayer.Lemmas.Data.General.Env.Trace.Syn
import TcpLayer.Lemmas.Data.General.Go.Ack.Seq
import TcpLayer.Lemmas.Data.General.Go.Out
import TcpLayer.Lemmas.Data.General.Go.Syns
import TcpLayer.Lemmas.Data.General.Go.Take.ConnectionPortsOkSnocRx
import TcpLayer.Lemmas.Data.General.Go.Text.Recv.RxPayloadProcInc
import TcpLayer.Lemmas.Data.General.OpenBranch.AogwGoTailShapeFull
import TcpLayer.Lemmas.Data.General.Rx
import TcpLayer.Lemmas.Handshake.Arrive.Base.TakesArriveOfTakeWithCe
import TcpLayer.Lemmas.Handshake.RowSpecs.SettingPreservesArmAfterSettle
import TcpLayer.Lemmas.Recoverable.Extend
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Tier1.SynSentSynWouldOweResetSpec
import TcpLayer.Lemmas.Timers.Tick.Rfc.RmiEcnHoldClear
import TcpLayer.Effect.Seq.Constants
import TcpLayer.Lemmas.Cookie.Tag

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTopCloseLog TcpLayerTopCloseFrame
open TcpLayerTopCloseArriveCommon TcpLayerTopCloseArriveUntaken
open TcpLayerTopCloseHelpers TcpLayerTopCloseReopen
open TcpLayerTopCloseArriveLastAckLog TcpLayerTopCloseArriveLastAckBurst
open TcpLayerTopCloseArriveClosingLastAck
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge TcpLayerTopDataGeneralClassify
open TcpLayerTopDataGeneralGo (segRel_of_take connectionPortsOk_snoc_rx)
open TcpLayerTopDataGeneralGoTextRecv (ecnOn)
open TcpLayerUser (prefixes_snoc forall_snoc)
open TcpLayerTopDataRfc TcpLayerTopDataRfcRx TcpLayerTopDataRfcReact TcpLayerTopDataRfcReactTrace
open TcpLayerTopDataProcNoPend TcpLayerTopDataProcTail
open TcpLayerTopDataProcBurst (optEntry optCwnd ReceiveRttWitness proc_rx_rtt_trace_ok)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopCloseArriveLastAckFinLog

variable {cookieKey : Option TcpCookieKey}

/-! ## `lastAck_finAckedLog`: endpoint log of a quiet LAST-ACK arrival acknowledging our FIN -/

private theorem decodedArrival_unique {b : Bl}
    {dg dg' : fictionet_interface_datagrams.Datagram (Slice U8)}
    {src dst src' dst' : fictionet_core.addresses.Address}
    {net net' : fictionet_proto_tcp.segment.Network} {bytes bytes' : Slice U8}
    {decoded decoded' : fictionet_proto_tcp.segment.Decoded} {sg sg' : arrive.Seg}
    (h1 : DecodedArrival b dg src dst net bytes decoded sg)
    (h2 : DecodedArrival b dg' src' dst' net' bytes' decoded' sg') :
    dg = dg' ∧ src = src' ∧ dst = dst' ∧ net = net' ∧ bytes = bytes' ∧ decoded = decoded' ∧
      sg = sg' := by
  obtain ⟨⟨p1, hb1⟩, ha1, hn1, hby1, hd1, hs1⟩ := h1
  obtain ⟨⟨p2, hb2⟩, ha2, hn2, hby2, hd2, hs2⟩ := h2
  rw [hb1] at hb2
  injection hb2 with hu
  injection hu with _ hdg
  subst hdg
  rw [ha1] at ha2
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective ha2)
  rw [hn1] at hn2
  obtain rfl := Option.some.inj (Result.ok_injective hn2)
  rw [hby1] at hby2
  obtain rfl := Result.ok_injective hby2
  rw [hd1] at hd2
  have hdd := Result.ok_injective hd2
  injection hdd with hdd
  subst hdd
  rw [hs1] at hs2
  obtain rfl := Result.ok_injective hs2
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

variable {M Bf Rn Rw Ow : Type}

theorem lastAck_finAckedLog
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (b : Bl) (i : Usize) (row : conn.Conn Bf Rn) (hasFin : Bool)
    (rel : TcpTopRel mem laws config key cookieKey s l h)
    (selected : TcpLayerTopCloseArrivalRoute.SelectedCloseArrival mem laws config key cookieKey s l b i row hasFin)
    (state : row.state = .LastAck)
    (quiet : ¬ (row.timers.wake ≤ arrivalClock s now ∧ row.timers.wake < seq.FAR))
    (cs : Nat → List (Inc Msg)) (inc : Inc Msg)
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (hact : ActiveRowInc mem laws s cs l i row inc)
    (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    (src dst : fictionet_core.addresses.Address)
    (net : fictionet_proto_tcp.segment.Network)
    (bytes : Slice U8)
    (decoded : fictionet_proto_tcp.segment.Decoded)
    (sg : arrive.Seg)
    (segSpec : TcpProtoSpec.Segment)
    (harrival : DecodedArrival b dg src dst net bytes decoded sg)
    (hrecv : Received (netSwap (TcpSegmentRfc.netOf net)) (tcpOcts bytes.val) (.accept segSpec))
    (hrun_fin : FinAckedRun mem row decoded sg bytes (dgCeBit dg) (arrivalClock s now))
    [noCookie : NoCookieKey cookieKey] :
    ∃ (x : Rx) (rsE : List (Entry Msg)),
      x.t = (arrivalClock s now).val ∧
      x.bytes = tcpOcts bytes.val ∧
      x.arrival = dgArrival dg net segSpec ∧
      x.d.action = .process ∧
      FinAckedLog config.receive_bytes key net dst inc x rsE
        (hostStaleOffer (toHostLog l) cs (slotRecordId i row) inc)
        (hostHandedOff (toHostLog l) cs (slotRecordId i row) inc) (inc.own.any Ev.isRebuilt) := by
  have noCookieEq := noCookie.eq
  subst noCookieEq
  let now1 : U64 := arrivalClock s now
  have hnow1_eq : now1.val = max (callTime now) s.clock.val :=
    TcpLayerStepClock.effNow_val s now
  have hclk_le : s.clock.val ≤ now1.val := by omega
  obtain ⟨proto0, dg0, src0, dst0, net0, bytes0, decoded0, sy, hb_eq0, haddr0, hnet0, hbytes0,
    hdec0, hsy, hign, hfind, hslot, _⟩ := selected.target
  obtain ⟨_, _, _, h4do0, _⟩ := decode_received_ok_hdr_facts hdec0
  obtain ⟨sg0, hseg0, -, -, hseg_fl0, -, -, -, -, -⟩ := seg_of_spec decoded0 bytes0 h4do0
  have harrival0 : DecodedArrival b dg0 src0 dst0 net0 bytes0 decoded0 sg0 :=
    ⟨⟨proto0, hb_eq0⟩, haddr0, hnet0, hbytes0, hdec0, hseg0⟩
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ :=
    decodedArrival_unique harrival0 harrival
  obtain ⟨cs0, _, hRows0, _, _⟩ := rel.witness
  have h4t : HasFourTuple row.state := by rw [state]; trivial
  have hrmi := hact.2.2.2
  have hinc_last := hact.2.2.1
  have hinc_mem := List.mem_of_getLast? hinc_last
  have hle : row.now.val ≤ now1.val :=
    Nat.le_trans (rel.clock_inv.row_now_le i row hslot) hclk_le
  -- the row's send facts
  have hwf0 := hRows0.slot_wf i row hslot
  have hiss_lo := (hwf0.connected h4t).iss_min
  have hiss_una := (hwf0.connected h4t).iss_le_una
  have huna_nxt := (hwf0.connected h4t).una_le_next
  have hnxt_max := (hwf0.connected h4t).next_le_max
  have hmax_lim := (hwf0.connected h4t).max_lt_limit
  have hflight := (hwf0.connected h4t).send_room
  have hmaxw := (hwf0.connected h4t).max_window_limit
  have hfin_wf := (hwf0.connected h4t).fin_sent
  have hmax_buf := hRows0.send_max_le_buf i row hslot h4t
  have huna_iss := (hRows0.syn_una_iss_sync i row hslot h4t).2
  have hiss_lt_una : row.send.iss.val < row.send.una.val := by
    rcases Nat.lt_or_eq_of_le hiss_una with hlt | heq
    · exact hlt
    · exfalso
      rcases huna_iss (UScalar.eq_of_val_eq heq.symm) with h1 | h1 | h1 | h1 <;>
        rw [state] at h1 <;> cases h1
  have hiss_lt_max : row.send.iss.val < row.send.max.val := by omega
  -- addresses, ports, and pair network
  obtain ⟨hdp_eq, hsp_eq, hnet_m⟩ := find_for_conn_ends mem s net0 decoded0.fields.source_port
    decoded0.fields.destination_port i row hfind hslot h4t
  have hnet_m_sym : NetMatches net0 row.ends.network := by
    cases h1 : net0 <;> cases h2 : row.ends.network <;> rw [h1, h2] at hnet_m <;>
      unfold NetMatches at hnet_m ⊢ <;> first | exact False.elim hnet_m | exact ⟨hnet_m.2.symm, hnet_m.1.symm⟩
  obtain ⟨_, _, _, haddr_dg, hnet_dg, _, _, hfam⟩ := dg_addresses_ok dg0
  rw [haddr0] at haddr_dg; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective haddr_dg)
  rw [hnet0] at hnet_dg; obtain rfl := Option.some.inj (Result.ok_injective hnet_dg)
  obtain ⟨hrem_a, hloc_a, hnet_pair⟩ := pair_addrs_and_network_of_match hfam hnet_m_sym
  have hpair_eq := hrmi.pair_eq h4t
  rw [hpair_eq] at hrem_a hloc_a hnet_pair
  have hrep : TcpSegmentRfc.Rep decoded0.options segSpec.options :=
    rep_of_decode_received hdec0 hrecv
  obtain ⟨hseg_rel, -, -, -⟩ := segRel_of_take hdec0 hseg0 hrecv hrep
  have hhdr_eq : segSpec.header = parseHeader (tcpOcts bytes0.val) := hrecv.2.2.2.2.2.1
  have hsrcp_s : segSpec.header.srcPort = UInt16.ofNat decoded0.fields.source_port.val := by
    have h := TcpLayerCalls.decode_received_rfc_with_options net0 bytes0 _ hdec0
    dsimp only at h
    obtain ⟨sS, hrecS, hhdrS, _⟩ := h
    have hsS_hdr : sS.header = parseHeader (tcpOcts bytes0.val) := by
      cases net0 <;> exact hrecS.2.2.2.2.2.1
    rw [hhdr_eq, ← hsS_hdr, hhdrS]
  have hdstp_s : segSpec.header.dstPort = UInt16.ofNat decoded0.fields.destination_port.val := by
    have h := TcpLayerCalls.decode_received_rfc_with_options net0 bytes0 _ hdec0
    dsimp only at h
    obtain ⟨sS, hrecS, hhdrS, _⟩ := h
    have hsS_hdr : sS.header = parseHeader (tcpOcts bytes0.val) := by
      cases net0 <;> exact hrecS.2.2.2.2.2.1
    rw [hhdr_eq, ← hsS_hdr, hhdrS]
  have hloc_port : segSpec.header.dstPort = inc.pair.localSocket.port := by
    rw [← hpair_eq, hdstp_s]; unfold endsToPair; rw [hdp_eq]
  have hrem_port : segSpec.header.srcPort = inc.pair.remoteSocket.port := by
    rw [← hpair_eq, hsrcp_s]; unfold endsToPair; rw [hsp_eq]
  -- endpoint trace of `inc`
  obtain ⟨net_inc, hnet_inc, _, hev_inc⟩ :=
    (hR.1 (slotRecordId i row) hrmi.in_names).2.2.2.2.2.2.2.2 inc hinc_mem
  rw [hnet_pair] at hnet_inc; obtain rfl := Option.some.inj hnet_inc
  -- `OpenEnv` on `row` and `row0 := { row with now := now1 }`
  have hph : phase inc.agreed inc.proto = .synchronized := by
    rw [hrmi.phase_eq]; unfold rowPhase; rw [state]
  have hpeer_syn := TcpLayerTopDataGeneralEnv.peerSyn_of_sync _ _ hph
  have hsynack := (hrmi.snd_sync h4t hiss_lt_max).2.2.2.1
  have hest : established inc.agreed inc.proto = true := by
    unfold established; rw [hpeer_syn, hsynack]; simp [hiss_lt_una]
  have hst6 : row.state = .Established ∨ row.state = .FinWait1 ∨ row.state = .FinWait2 ∨
      row.state = .CloseWait ∨ row.state = .Closing ∨ row.state = .LastAck :=
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inr state))))
  have hvu : ValidTraceUntimed (tcpLocalConfigOf config.receive_bytes) key
      (netSwap (TcpSegmentRfc.netOf net0)) 0 inc.agreed inc.proto := hev_inc.2.2.2.2.1
  have hsyns_ne : ourSyns inc.proto ≠ [] :=
    TcpLayerTopDataGeneralEnvTraceSyn.ourSyns_ne_nil_of_synchronized hvu hrmi.not_ended hph
  have hhs_seen : handshakeSeen inc.proto = true := by
    unfold handshakeSeen; rw [hpeer_syn]
    cases h0 : ourSyns inc.proto with
    | nil => exact absurd h0 hsyns_ne
    | cons _ _ => rfl
  have hAg := TcpLayerTopDataGeneralEnvTraceSyn.agreedOk_of_valid hvu
    (by intro h0; rw [h0] at hpeer_syn; simp [peerSyn, rxs] at hpeer_syn)
  have hnss : row.state ≠ .SynSent := by rw [state]; exact conn.State.noConfusion
  obtain ⟨-, hag_rcv, -, hag_ts, -, hag_set⟩ := hrmi.agreed_sync h4t hnss
  have hsettled_ag := TcpLayerTopDataGeneralEnvTraceSyn.agreed_shifts_and_tsOk_of_settled
    hAg hhs_seen (hag_set hest)
  have henv_tr : TcpLayerTopDataGeneralEnv.EnvTrace (bufLaw laws) row inc.agreed inc.proto :=
    { ts_now := hsettled_ag.2.2.trans hag_ts
      lr_le := TcpLayerTopDataGeneralEnvTrace.lr_le_of_slot hR hst6 hinc_last hrmi
      in_window := TcpLayerTopDataGeneralEnvTrace.in_window_of_slot hst6 hrmi
      eff_wnd := TcpLayerTopDataGeneralEnvTrace.eff_wnd_of_slot hst6 hrmi
      rcv_shift := hsettled_ag.1.trans hag_rcv
      iss_lt_max := hiss_lt_max
      acked := TcpLayerTopDataGeneralEnvTrace.acked_of_match (bufLaw laws) (runsLaw laws) hev_inc hrmi h4t
        (hwf0.connected h4t).iss_le_una
        (by have := (hwf0.connected h4t).una_le_next; have := (hwf0.connected h4t).next_le_max; omega)
        (hwf0.connected h4t).send_room.1 hmax_buf (hwf0.connected h4t).fin_sent }
  obtain ⟨ackState, env⟩ := TcpLayerTopDataGeneralEnv.openEnv_of_slot hRows0 hslot hst6 hrmi henv_tr
  let row0 : conn.Conn Bf Rn := { row with now := now1 }
  have env0 : OpenEnv (bufLaw laws) (runsLaw laws) row0 inc.agreed inc.proto ackState :=
    openEnv_now env hle
  have hrmi0 : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId i row) row0 inc :=
    TcpLayerTopTimersTickRfc.rmi_now_bump hrmi hle
  -- unpack `FinAckedRun` and classify action on `row0`
  obtain ⟨hrst, hchecks, hsyn, hack_flag, ack, reply, final, hlift, hin, hfin, hrun⟩ :=
    hrun_fin
  obtain ⟨ends, hends, -, -, -⟩ := TcpLayerTopHandshakeRowSpecs.ends_of_spec net0
    decoded0.fields.source_port decoded0.fields.destination_port
  have hreset := hRows0.live_no_reset i row hslot (by rw [state]; exact conn.State.noConfusion)
  have hwf_now : SlotWf laws config cs0 l i row0 :=
    slotWf_now laws config hwf0 rfl hle
  have hwake0 : ¬ (row0.timers.wake ≤ row0.now ∧ row0.timers.wake < seq.FAR) := quiet
  obtain ⟨_, -, -, -, -, hclose0⟩ := TcpLayerTopCloseArriveLastAckFinish.lastAck_arrive_row_closed
    laws config row0 s.key decoded0 sg0 bytes0 net0 decoded0.fields.source_port
    decoded0.fields.destination_port (dgCeBit dg0) ends hwf_now env0 state hreset hwake0 hends
    hrst hchecks hsyn hack_flag hlift ⟨hin.low, hin.high⟩ hfin reply final hrun
  let bts : Bytes := tcpOcts bytes0.val
  let arv : Arrival := dgArrival dg0 net0 segSpec
  have hfl_s : segSpec.header.flags = TcpProtoSpec.Flags.ofNat sg0.flags.val := hseg_rel.flags
  have hign_seg : syn_ignored sg0.flags sy net0 = ok false := by rw [hseg_fl0]; exact hign
  obtain ⟨hdis_f, hsyn_lg⟩ := syn_ignored_false_facts hsy hign_seg hfl_s
  have hdisc : (discardsSyn arv ||
      (arv.segment.header.flags.syn && (netSwap (TcpSegmentRfc.netOf net0)).localGroup)) = false := by
    change (discardsSyn arv || (segSpec.header.flags.syn && _)) = false
    rw [hdis_f, hsyn_lg]; rfl
  have hce' : (if sackUsed row decoded0 sg0 (dgCeBit dg0) = true then dgCeBit dg0 else false) = true →
      arv.ce = true := by
    intro hc
    change dgCeBit dg0 = true
    split at hc
    · exact hc
    · exact absurd hc Bool.false_ne_true
  obtain ⟨⟨_, hv2⟩, ⟨hrst_a, hsyn_a, hack_a⟩, hact_ok⟩ :=
    TcpLayerTopCloseArriveLastAckFinish.lastAck_closed_action
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      config.receive_bytes key (netSwap (TcpSegmentRfc.netOf net0))
      (bufLaw laws) (runsLaw laws) env0 bts arv hseg_rel hrecv hdisc hce'
      state hclose0.1 hrst hrun
      (by have := TcpLayerStepClock.callTime_lt_far now; have := rel.clock_inv.clock_lt_far; show now1.val < seq.FAR.val; omega)
  let x : Rx := openRx row0 row0.now.val bts arv .process (arv.ce && ecnOn row0) [] none
  have hrq : ReceiveQueueOk inc.agreed inc.proto x := by
    unfold ReceiveQueueOk
    split
    · rfl
    · intro y hy; cases hy
  have hrecvx : RecvOk (netSwap (TcpSegmentRfc.netOf net0))
      (tcpLocalConfigOf config.receive_bytes key) inc.agreed inc.proto x :=
    TcpLayerTopDataGeneralGoTextRecv.recvOk_go config.receive_bytes key
      (netSwap (TcpSegmentRfc.netOf net0)) env0 row0.now.val bts arv
      hrecv rfl hdisc hv2 hrst_a hsyn_a hack_a arv.ce (fun h0 => h0) (fun h0 _ _ => h0)
      (fun h0 => (hrmi0.ecn_sync h4t).2.2.1 h0 env0.peer_syn) [] none (hact_ok _ _ _) hrq (fun _ h0 => by cases h0)
  -- `acksNew inc.agreed inc.proto x = true`
  have hcyc : seq.CYCLE.val = 4294967296 := seq.CYCLE_val
  have hlim : seq.LIMIT.val = 4611686018427387904 := seq.LIMIT_val
  obtain ⟨at', hsent, hle_at, hmax_at, hof⟩ :=
    TcpLayerTopCloseArriveFinAckRfc.lastAck_fin_position hrmi state hev_inc hiss_una (by omega)
      hfin_wf hmax_buf
  obtain ⟨at2, hsent2, hlt_at⟩ := hfin
  rw [hsent] at hsent2
  obtain rfl : at' = at2 := by cases hsent2; rfl
  have hadv_ack : row.send.una.val < ack.val := by
    split_ifs at hlt_at with hlt
    · exact hlt
    · omega
  obtain ⟨hst_iss, hst_una, hst_nxt, -⟩ := hrmi.snd_sync h4t hiss_lt_max
  have hiss_some : (sndState inc.agreed inc.proto).iss.isSome = true := by rw [hst_iss]; rfl
  have hlift_v : ack.val = TcpLayerAcceptable.lifted row.send.una.val sg0.ack.val := by
    have spec := TcpLayerAcceptable.lift_seq_spec row.send.una sg0.ack (by omega)
    rw [hlift] at spec
    simpa using spec
  have hx_ack : x.seg.header.ack = UInt32.ofNat sg0.ack.val := hseg_rel.ack
  have hcmp := TcpLayerTopDataGeneralGoAckSeq.lifted_ack_cmp row.send.una.val row.send.max.val
    row.send.max_window.val sg0.ack.val (by omega) (by omega) (by omega) hmaxw sg0.ack.hBounds
    (by rw [← hlift_v]; exact le_trans (TcpEffect.window_low_le_ackLow row) hin.1)
    (by rw [← hlift_v]; exact hin.2)
  have hnew : acksNew inc.agreed inc.proto x = true := by
    rw [TcpLayerTopCloseArriveOpenFinRfc.acksNew_iff_process_ack inc.agreed inc.proto x rfl hack_a
      hiss_some, hst_una, hst_nxt, hx_ack, hcmp.2.1, hcmp.2.2.2.1, ← hlift_v]
    simp [hadv_ack]
  have hports : ConnectionPortsOk (inc.proto ++ [.received x]) :=
    connectionPortsOk_snoc_rx hR hrmi.in_names hinc_mem ⟨hloc_port, hrem_port⟩
  have htimeH : ∀ ev ∈ toHostLog l, ∀ te, ev.time = some te → te ≤ x.t := by
    intro ev hev te hte
    have h1 := rel.clock_inv.host_time_le ev hev te hte
    show te ≤ now1.val
    omega
  have htime : ∀ y ∈ entries inc.log, y.time ≤ x.t :=
    entries_time_le_of_host hR hrmi.in_names hinc_mem htimeH
  have hlocal : ({ localAddress := toAddr dst0, ipOptions := [] } : RecvMore).localAddress =
      (netSwap (TcpSegmentRfc.netOf net0)).localAddress :=
    hloc_a.symm.trans (TcpLayerTopRecoverable.network_localAddress hnet_pair).symm
  have hret : x.arrival.returnRoute.isSome → ([] : List (Nat × List UInt8)).any ipOptionUnderstood := by
    intro hrr
    change (dgArrival dg0 net0 segSpec).returnRoute.isSome = true at hrr
    unfold dgArrival at hrr
    cases hrr
  obtain ⟨rsE, hlog⟩ := finAckedLog_of_recvOk config.receive_bytes key net0 dst0
    env0 hrmi0 state hiss_lt_una (Nat.le_trans huna_nxt hnxt_max) (span_of_room hflight) hev_inc hrecvx rfl
    hsyn_a hnew hports htime hlocal hret (by simp [ChallengeArrivalOk, x, openRx])
  exact ⟨x, rsE, rfl, rfl, rfl, rfl, hlog⟩

/-- **LAST-ACK -> CLOSED, the public arrival with `FinAckedLog` discharged
internally** (RFC 9293 §3.10.7.4, fifth check, LAST-ACK STATE): wraps
`TcpLayerTopCloseArriveClosingLastAck.lastAck_close_take_general_ticked`
and `lastAck_finAckedLog`, removing the external `log` premise of
`TcpLayerTopCloseArriveClosingLastAck.lastAck_fin_acked`. -/
theorem lastAck_fin_acked_closed
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (b : Bl) (rel : TcpTopRel mem laws config key cookieKey s l h)
    {i : Usize} {row : conn.Conn Bf Rn} {hasFin : Bool}
    (selected : TcpLayerTopCloseArrivalRoute.SelectedCloseArrival mem laws config key cookieKey s l b i row hasFin)
    (state : row.state = .LastAck)
    (quiet : ¬ (row.timers.wake ≤ arrivalClock s now ∧ row.timers.wake < seq.FAR))
    (acked : ∀ dg src dst net bytes decoded sg, DecodedArrival b dg src dst net bytes decoded sg →
      FinAckedRun mem row decoded sg bytes (dgCeBit dg) (arrivalClock s now))
    [noCookie : NoCookieKey cookieKey] :
    ArriveObl mem laws config key cookieKey s l h now b := by
  have noCookieEq := noCookie.eq
  subst noCookieEq
  have hphase3 : IsPhase3Arrival mem s b :=
    ⟨i, row, hasFin, selected.target, .inl (by rw [state]; trivial)⟩
  refine TcpLayerTopCloseArrivalRoute.arrive_close_transport now b rel hphase3 fun unicast => ?_
  let now1 : U64 := arrivalClock s now
  have hnow1_eq : now1.val = max (callTime now) s.clock.val :=
    TcpLayerStepClock.effNow_val s now
  have hclk_le : s.clock.val ≤ now1.val := by omega
  have hnow1_clk : now1.val = (tcpHostForm config.receive_bytes key (tcpCookieTags none)).clock l now := by
    unfold Machines.Rfc.clock; rw [← rel.clock_inv.clock_eq]; omega
  obtain ⟨proto, dg, src, dst, net, bytes, decoded, sy, hb_eq, haddr, hnet, hbytes, hdec, hsy,
    hign, hfind, hslot, hfin_eq⟩ := selected.target
  obtain ⟨cs, inc, hR, hRows, hNb, hDue, hact⟩ := selected.active
  obtain ⟨_, _, _, h4do, _⟩ := decode_received_ok_hdr_facts hdec
  obtain ⟨sg, hseg, -, -, hseg_fl, -, -, -, -, -⟩ := seg_of_spec decoded bytes h4do
  have harrival : DecodedArrival b dg src dst net bytes decoded sg :=
    ⟨⟨proto, hb_eq⟩, haddr, hnet, hbytes, hdec, hseg⟩
  obtain ⟨segSpec, hrec_net, hfl_s, hack_s, hsrcp_s, hdstp_s⟩ := decode_received_seg_facts hdec hseg
  have hign_seg : syn_ignored sg.flags sy net = ok false := by rw [hseg_fl]; exact hign
  obtain ⟨hdis_f, -⟩ := syn_ignored_false_facts hsy hign_seg hfl_s
  have hce : ce_of net dg = ok (dgCeBit dg) := ce_of_eq_dgCeBit haddr hnet
  have h4t : HasFourTuple row.state := by rw [state]; trivial
  have hrmi := hact.2.2.2
  have hinc_last := hact.2.2.1
  have hinc_mem := List.mem_of_getLast? hinc_last
  have hp3 : IsClosingState row.state ∨ (IsOpenDataState row.state ∧ hasFin = true) :=
    Or.inl (by rw [state]; trivial)
  obtain ⟨rows', hsame, htwc⟩ := take_with_ce_phase3_to_general_received mem laws s net bytes sy
    (dgCeBit dg) now hdec hfind hslot hfin_eq hp3
  obtain ⟨hdp_eq, hsp_eq, hnet_m⟩ := find_for_conn_ends mem s net decoded.fields.source_port
    decoded.fields.destination_port i row hfind hslot h4t
  have hnet_m_sym : NetMatches net row.ends.network := by
    cases h1 : net <;> cases h2 : row.ends.network <;> rw [h1, h2] at hnet_m <;>
      unfold NetMatches at hnet_m ⊢ <;> first | exact False.elim hnet_m | exact ⟨hnet_m.2.symm, hnet_m.1.symm⟩
  obtain ⟨_, _, _, haddr0, hnet0, _, _, hfam⟩ := dg_addresses_ok dg
  rw [haddr] at haddr0; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective haddr0)
  rw [hnet] at hnet0; obtain rfl := Option.some.inj (Result.ok_injective hnet0)
  obtain ⟨hrem_a, hloc_a, hnet_pair⟩ := pair_addrs_and_network_of_match hfam hnet_m_sym
  have hpair_eq := hrmi.pair_eq h4t
  rw [hpair_eq] at hrem_a hloc_a hnet_pair
  have hloc_port : segSpec.header.dstPort = inc.pair.localSocket.port := by
    rw [← hpair_eq, hdstp_s]; unfold endsToPair; rw [hdp_eq]
  have hrem_port : segSpec.header.srcPort = inc.pair.remoteSocket.port := by
    rw [← hpair_eq, hsrcp_s]; unfold endsToPair; rw [hsp_eq]
  obtain ⟨pre, hcs_eq⟩ : ∃ pre, cs (slotRecordId i row) = pre ++ [inc] := by
    cases h0 : cs (slotRecordId i row) with
    | nil => rw [h0] at hinc_last; simp at hinc_last
    | cons a rest =>
      rw [h0] at hinc_last
      have hne : (a :: rest) ≠ [] := List.cons_ne_nil _ _
      rw [List.getLast?_eq_some_getLast hne] at hinc_last
      obtain rfl := Option.some.inj hinc_last
      exact ⟨(a :: rest).dropLast, (List.dropLast_append_getLast hne).symm⟩
  have hrun_fin := acked dg src dst net bytes decoded sg harrival
  obtain ⟨hrst, hchecks, hsyn, hack_flag, ack, reply, final, hlift, hin, hfin, hrun⟩ :=
    acked dg src dst net bytes decoded sg harrival
  obtain ⟨x, rsE, hxt, hxb, hxarr, hact_proc, hrsE, htrk, hno1⟩ :=
    lastAck_finAckedLog now b i row hasFin rel selected state quiet cs inc hR hact
      dg src dst net bytes decoded sg segSpec harrival hrec_net hrun_fin
  have hxs : x.seg = segSpec := by unfold Rx.seg; rw [hxarr]; rfl
  have hnd : Lookup.discardsIngress x.arrival = false := by
    rw [hxarr]
    change (_ || discardsSyn (dgArrival dg net segSpec)) = false
    exact Bool.or_eq_false_iff.mpr ⟨unicast _ _ _ _ _ hb_eq haddr hnet, hdis_f⟩
  have hwf0 := hRows.slot_wf i row hslot
  have hiss_lo := (hwf0.connected h4t).iss_min
  have hiss_una := (hwf0.connected h4t).iss_le_una
  have huna_nxt := (hwf0.connected h4t).una_le_next
  have hnxt_max := (hwf0.connected h4t).next_le_max
  have hmax_lim := (hwf0.connected h4t).max_lt_limit
  have hflight := (hwf0.connected h4t).send_room
  have hmaxw := (hwf0.connected h4t).max_window_limit
  have hfin_wf := (hwf0.connected h4t).fin_sent
  have hmax_buf := hRows.send_max_le_buf i row hslot h4t
  have huna_iss := (hRows.syn_una_iss_sync i row hslot h4t).2
  have hcyc : seq.CYCLE.val = 4294967296 := seq.CYCLE_val
  have hlim : seq.LIMIT.val = 4611686018427387904 := seq.LIMIT_val
  have hiss_lt_una : row.send.iss.val < row.send.una.val := by
    rcases Nat.lt_or_eq_of_le hiss_una with hlt | heq
    · exact hlt
    · exfalso
      rcases huna_iss (UScalar.eq_of_val_eq heq.symm) with h1 | h1 | h1 | h1 <;>
        rw [state] at h1 <;> cases h1
  have hiss_lt_max : row.send.iss.val < row.send.max.val := by omega
  have hph : phase inc.agreed inc.proto = .synchronized := by
    rw [hrmi.phase_eq]; unfold rowPhase; rw [state]
  have hpeer := TcpLayerTopDataGeneralEnv.peerSyn_of_sync _ _ hph
  have hsynack := (hrmi.snd_sync h4t hiss_lt_max).2.2.2.1
  have hest : established inc.agreed inc.proto = true := by
    unfold established; rw [hpeer, hsynack]; simp [hiss_lt_una]
  have hss := hrmi.state_sync h4t
  rw [state] at hss
  obtain ⟨-, -, hla_log, -⟩ := hss
  have hnss : row.state ≠ .SynSent := by rw [state]; exact conn.State.noConfusion
  obtain ⟨rs, hrs, -, hfinDone, -, hpeerFin, -⟩ := hrmi.rcv_sync h4t hnss
  have hdone : rs.finDone = true := by
    rw [hfinDone, ← hpeerFin]
    have hla' := hla_log
    unfold lastAck at hla'
    simp only [Bool.and_eq_true] at hla'
    exact hla'.2
  have hst6 : row.state = .Established ∨ row.state = .FinWait1 ∨ row.state = .FinWait2 ∨
      row.state = .CloseWait ∨ row.state = .Closing ∨ row.state = .LastAck :=
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inr state))))
  have hco : TcpLayerTopDataGeneralEnvTrace.CrossingOffers row inc.agreed inc.proto := by
    intro hne; rw [hest] at hne; cases hne
  obtain ⟨ackState, env⟩ := TcpLayerTopDataGeneralEnv.openEnv_of_slot hRows hslot hst6 hrmi
    (TcpLayerTopDataGeneralEnvTrace.envTrace_of_slot_of_crossingOffers hRows hR hslot hst6
      hinc_last hrmi hco)
  obtain ⟨_net0, _hnet0, _hown, hev_inc⟩ :=
    (hR.1 (slotRecordId i row) hrmi.in_names).2.2.2.2.2.2.2.2 inc hinc_mem
  have hack_x : x.seg.header.flags.ack = true := by rw [hxs, hfl_s]; exact hack_flag
  have hlift_v : ack.val = TcpLayerAcceptable.lifted row.send.una.val sg.ack.val := by
    have spec := TcpLayerAcceptable.lift_seq_spec row.send.una sg.ack (by omega)
    rw [hlift] at spec
    simpa using spec
  obtain ⟨hiss1, hend1, hnrst1, hpab1, hla1, hfa1, htw1⟩ :=
    TcpLayerTopCloseArriveFinAckRfc.lastAck_rfc_after hrmi state hev_inc hiss_una (by omega) (span_of_room hflight)
      hfin_wf hmax_buf huna_iss x sg.ack.val ack.val (row.send.una.val - TcpEffect.ackLow row) hact_proc
      hack_x (by rw [hxs, hack_s]) sg.ack.hBounds (by omega) hlift_v
      (by
        have h1 : TcpEffect.ackLow row ≤ row.send.una.val := TcpEffect.ackLow_le_una row
        have h2 : TcpEffect.ackLow row ≤ ack.val := hin.low
        have h3 : ack.val ≤ row.send.max.val := hin.high
        omega)
      (by
        have h1 : row.send.una.val - row.send.max_window.val ≤ TcpEffect.ackLow row :=
          TcpEffect.window_low_le_ackLow row
        omega) hfin
  have hws1 := TcpLayerTopDataGeneralGoSyns.syns_agree_append_quiet inc.proto [.received x]
    (by
      intro e he
      rw [List.mem_singleton] at he
      subst he
      refine ⟨rfl, fun r hr => ?_⟩
      cases hr
      rw [hxs, hfl_s]; exact hsyn)
    (hRows.all_syns_ws (slotRecordId i row) hrmi.in_names inc hinc_mem)
  have hwake : ¬ (row.timers.wake ≤ now1 ∧ row.timers.wake < seq.FAR) := quiet
  have htw : ¬ (now1 = seq.FAR ∧ row.tw_at_far = true) := by
    rw [(hNb.time_wait_only i row hslot (by simp [ClosingTimerInactive, state])).2]
    exact fun h => Bool.false_ne_true h.2
  obtain ⟨rows_final, es, htake, hrel', hat, htime⟩ :=
    lastAck_close_take_general_ticked mem laws config key now now1 b rel hR hRows hNb hDue hact
      hcs_eq state hclk_le hnow1_clk hb_eq haddr hnet hbytes hrem_a.symm hloc_a.symm hloc_port
      hrem_port hnet_pair hxt hxb hxarr hact_proc hnd hrs hdone hiss1 hend1 hnrst1 hpab1 hla1 hfa1
      htw1 hws1 hrsE htrk hno1 sy (dgCeBit dg) hdec hseg hign_seg hfind hsame hwake htw env hlift
      hin hfin hrst hchecks hsyn hack_flag reply hrun
  have harr : (tcpTakes mem).arrive s now b =
      ok (.Done, { s with clock := now1, rows := rows_final, reports_owed := true }) := by
    rw [hb_eq]
    exact takes_arrive_of_take_with_ce mem s
      { s with clock := now1, rows := rows_final, reports_owed := true } now proto dg
      haddr hnet hbytes hsy hce (htwc.trans htake) (unicast _ _ _ _ _ hb_eq haddr hnet)
  exact ⟨.Done, _, harr, trivial,
    Or.inl ⟨es, hrel', hat, htime, (fun h => by cases h), (fun _ h => by cases h)⟩⟩

#print axioms lastAck_finAckedLog
#print axioms lastAck_fin_acked_closed

end TcpLayerTopCloseArriveLastAckFinLog
