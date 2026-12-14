import TcpLayer.Lemmas.Frame.DeviceMssSync
import FictionetLayerTcp
import TcpLayer.Lemmas.Handshake.DeviceMss
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Endpoints
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.DeferredRtoOriginSnocReceivedNp
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowCongestionHistory
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Frame.Fields
import TcpLayer.Lemmas.Frame.Trans
import TcpLayer.Lemmas.Handshake.Arrive.Base.ArriveTransportGroup
import TcpLayer.Lemmas.Handshake.Arrive.ListenSyn.Helpers
import TcpLayer.Lemmas.Handshake.Arrive.ListenSyn.Row.Match.LroNoneOfListenClean
import TcpLayer.Lemmas.Handshake.Conn.Ops.AcceptSynSpec
import TcpLayer.Lemmas.Handshake.Host.Log.WireCloseOrigin
import TcpLayer.Lemmas.Handshake.Listen.SynTrace.AcceptSynProbeAt
import TcpLayer.Lemmas.Handshake.Listen.SynTrace.AcceptSynShiftOn
import TcpLayer.Lemmas.Handshake.Listen.SynTrace.AcceptSynStamps
import TcpLayer.Lemmas.Handshake.Listen.SynTrace.EndpointTraceUntimedAndNoPendingSnocListenSyn
import TcpLayer.Lemmas.Handshake.SynRecv.ToListen
import TcpLayer.Lemmas.PeerWsOffered
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Sack.Newest
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Stream.Closed.IdleExpiry
import TcpLayer.Lemmas.Tier1.SynSentSynWouldOweResetSpec
import TcpLayer.Lemmas.User.SetTimestampsPreservesUnsettledSynOffer
import TcpLayer.Effect.Arrive.Constants
import TcpLayer.Effect.Seq.Constants
import TcpLayer.Effect.Arrive.Has
import TcpLayer.Effect.Tcp.NetworkOf
import TcpLayer.Lemmas.Cookie.NoRebuilt
import TcpLayer.Lemmas.Data.Arrive.RfcCore.Endpoint
import TcpLayer.Lemmas.Frame.Outer.UserConnAcceptSyn
import TcpLayer.Lemmas.Log.ReleasedIn
import TcpLayer.Lemmas.Frame.SmssLeSendMss
import TcpLayer.Lemmas.Handshake.Listen.SynTrace.AcceptSynStampsMtu

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerAcceptable (ok_of_spec)
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTopHandshakeSpecs
open TcpLayerTopHandshakeRowSpecs
open TcpLayerTopHandshakeConnSpecs
open TcpLayerTopHandshakeHostSpecs
open TcpLayerTopHandshakeConnOps
open TcpLayerTopHandshakeArriveBase
open TcpLayerTopHandshakeTrace
open TcpLayerTopHandshakeHostLog
open TcpLayerTopHandshakeArriveDispatch
open TcpLayerTopHandshakeListenSynTrace
set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeArriveListenSyn
open TcpLayerScoreboard (ok_inj bind_ok_inv)

variable {M Bf Rn Rw Ow : Type}

theorem accept_syn_rowMatchesInc_core {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {l : List (CallsEv Msg)} {nm : Nat}
    {row row' : conn.Conn Bf Rn} {inc : Inc Msg}
    {srcA dstA : fictionet_core.addresses.Address}
    {net : fictionet_proto_tcp.segment.Network} {bytes : Slice U8}
    {decoded : fictionet_proto_tcp.segment.Decoded} {seg : TcpProtoSpec.Segment}
    {sg : arrive.Seg} {ends : conn.Ends} {eff : U64}
    {arr : HostForm.Arriving} {t : Nat}
    (hrm : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l nm row inc)
    (hclean : ListenClean l nm row.bound inc)
    (hlis : row.state = .Listen)
    (hnet_of : network_of srcA dstA = ok (some net))
    (hhel : ends.local_port = decoded.fields.destination_port)
    (hlisten_port : ends.local_port = row.ends.local_port)
    (hher : ends.remote_port = decoded.fields.source_port)
    (hhen : ends.network = swapNet net)
    (hsg_seq : sg.seq = decoded.fields.sequence)
    (hsg_flags : sg.flags = decoded.fields.flags)
    (hsg_stamps : sg.stamps = (decoded.options.timestamps.map fun ts => (ts.value, ts.echo)))
    (hsg_window : sg.window = decoded.fields.window)
    (hacc : user.Conn.accept_syn_with_mtu
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      { row with now := eff } decoded.options.mss decoded.options.window_scale decoded.options.sack_permitted
      sg ends eff deviceMtu = ok row')
    {staleOffer : Nat → List (Option Bool)} {handedOff : Bool}
    (hinc_ok : inc.Ok (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig staleOffer handedOff)
    (hnot_reop : inc.start ≠ .reopened)
    (hstart : inc.start = .fresh ∨ inc.start = .listen)
    (ht_le : ∀ e ∈ entries inc.log, e.time ≤ t)
    (hloc_bound : ∀ a, boundToAddr row.bound = some a → (netSwap (netOf net)).localAddress = a)
    (harr_arr : arr.arrival.segment = seg ∧ arr.arrival.returnRoute = none)
    (harr_pair : arr.pair =
      ⟨⟨tcpToAddr dstA, UInt16.ofNat decoded.fields.destination_port.val⟩,
       ⟨tcpToAddr srcA, UInt16.ofNat decoded.fields.source_port.val⟩⟩)
    (hrec_raw : TcpProtoSpec.Received (netOf net) (tcpOcts bytes.val) (.accept seg))
    (hseg_hdr : seg.header =
      { srcPort := UInt16.ofNat decoded.fields.source_port.val
        dstPort := UInt16.ofNat decoded.fields.destination_port.val
        seq := UInt32.ofNat decoded.fields.sequence.val
        ack := UInt32.ofNat decoded.fields.acknowledgment.val
        dataOffset := decoded.fields.data_offset.val
        reserved := decoded.fields.reserved.val
        flags := TcpProtoSpec.Flags.ofNat decoded.fields.flags.val
        window := UInt16.ofNat decoded.fields.window.val
        checksum := UInt16.ofNat decoded.fields.checksum.val
        urgent := UInt16.ofNat decoded.fields.urgent.val })
    (hmss_oc : TcpProtoSpec.OptionChoice seg.mssValues (decoded.options.mss.map (·.val)))
    (hws_oc : TcpProtoSpec.OptionChoice seg.wsValues (decoded.options.window_scale.map (·.val)))
    (hts_oc : TcpProtoSpec.OptionChoice seg.tsValues
      (decoded.options.timestamps.map fun ts => (UInt32.ofNat ts.value.val, UInt32.ofNat ts.echo.val)))
    (hsp_oc : TcpSegmentRfc.isYes decoded.options.sack_permitted = seg.hasSackPermitted)
    (hdisc_false : TcpProtoSpec.discardsSyn arr.arrival = false)
    (hloc_grp_false : (netSwap (netOf net)).localGroup = false)
    (hrst : seg.header.flags.rst = false)
    (hack : seg.header.flags.ack = false)
    (hsyn : seg.header.flags.syn = true)
    (ht_eff : t = eff.val)
    (hnext_rtt : row.next_rtt_config = fictionet_core.rtt.TcpConfig.DEFAULT)
    (room : row'.agreed.send_mss ≠ 0#u64 := by assumption)
    (timestampOffer : Bool := false)
    (v6ev : TcpEffect.V6Device net deviceMtu) :
    let rx := listenSynRx t arr.arrival bytes decoded timestampOffer
    let more : RecvMore := { localAddress := tcpToAddr dstA, ipOptions := [] }
    let net' : TcpProtoSpec.Network := netSwap (netOf net)
    let agreed' := listenSynAgreed row' net' decoded
    let inc' : Inc Msg :=
      { inc with
        pair := arr.pair
        agreed := agreed'
        own := inc.own ++ [.entry (.received rx more)] }
    let he : HostEv Msg := .conn nm ⟨some arr.pair, none, .entry (.received rx more)⟩
    inc'.proto = [.received rx] ∧
    inc'.Ok (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig ∧
    RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) (l ++ [.host he]) nm row' inc' := by
  intro rx more net' agreed' inc' he
  obtain ⟨r1, hacc1, h1_st, -, h1_ends, h1_bound, h1_now, -, -, -, h1_ack_ow, -, -, h1_rep,
      h1_iss, h1_una, h1_nxt, h1_max, -, h1_fin, -, -, h1_sbl,
      h1_irs, h1_rnxt, -, -, -, h1_rbl, -, h1_el, h1_rfin, -, -, -, -, h1_tr, -, -, h1_ta, -, -⟩ :=
    accept_syn_with_mtu_spec mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      (bufLaw laws) { row with now := eff } decoded.options.mss decoded.options.window_scale
      decoded.options.sack_permitted sg ends eff deviceMtu
  rw [hacc] at hacc1; obtain rfl := ok_inj hacc1
  obtain ⟨-, -, -, -, -, -, -, -, h2_edge, -, h2_kaf, -, -, h2_lh, -, -, -, -, h2_prb,
      h2_op, -, h2_nag, -, -, h2_ka, h2_ut, h2_r2, h2_tos, h2_hop, -, h2_alg,
      h2_ece, h2_cwr, h2_th, h2_red, h2_karn, h2_urg, h2_las, h2_smss, h2_stamps, -,
      -, -, -, -, h2_pa, h2_hraw, h2_unack, -, h2_rto, h2_sst, h2_tsb, h2_tsba, h2_urga,
      h2_rurg, h2_scaling, h2_r1, h2_rmss, h2_ecn_flags, -, -, h2_sack⟩ :=
    accept_syn_with_mtu_listen_spec mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      (bufLaw laws) { row with now := eff } row' decoded.options.mss decoded.options.window_scale
      decoded.options.sack_permitted sg ends eff deviceMtu hlis hacc
  obtain ⟨hproto0, hno_addr, hent_ok, -⟩ := hclean
  have hlog' : entries inc'.log = entries inc.log ++ [.received rx more] := by
    show entries (inc.carried ++ (inc.own ++ [.entry (.received rx more)])) = _
    rw [← List.append_assoc, entries_append_ev]; rfl
  have hproto' : inc'.proto = [.received rx] := by
    show proj (entries inc'.log) = _
    rw [hlog', proj_append_entry]
    have h0 : proj (entries inc.log) = [] := hproto0
    rw [h0, List.nil_append]; rfl
  have hnet_arr : HostForm.network arr.pair = some net' := by
    rw [harr_pair]
    cases srcA with
    | V4 a =>
      cases dstA with
      | V4 b =>
        simp only [TcpEffect.network_of_eq, lift, bind_ok, ok.injEq, Option.some.injEq] at hnet_of
        subst hnet_of; simp [HostForm.network, net', netSwap, netOf, tcpToAddr]
      | V6 _ => simp [TcpEffect.network_of_eq] at hnet_of
    | V6 a =>
      cases dstA with
      | V4 _ => simp [TcpEffect.network_of_eq] at hnet_of
      | V6 b =>
        simp only [TcpEffect.network_of_eq, lift, bind_ok, ok.injEq, Option.some.injEq] at hnet_of
        subst hnet_of; simp [HostForm.network, net', netSwap, netOf, tcpToAddr]
  have hmore_loc : more.localAddress = net'.localAddress := by
    cases srcA with
    | V4 a =>
      cases dstA with
      | V4 b =>
        simp only [TcpEffect.network_of_eq, lift, bind_ok, ok.injEq, Option.some.injEq] at hnet_of
        subst hnet_of; rfl
      | V6 _ => simp [TcpEffect.network_of_eq] at hnet_of
    | V6 a =>
      cases dstA with
      | V4 _ => simp [TcpEffect.network_of_eq] at hnet_of
      | V6 b =>
        simp only [TcpEffect.network_of_eq, lift, bind_ok, ok.injEq, Option.some.injEq] at hnet_of
        subst hnet_of; rfl
  have hreop_f : inc.start.isReopened = false := by
    rcases hstart with fresh | listen
    · rw [fresh]
      rfl
    · rw [listen]
      rfl
  have hreop_f' : inc'.start.isReopened = false := hreop_f
  have hrec_sw : Received net' (tcpOcts bytes.val) (.accept seg) :=
    received_swap (netOf net) (tcpOcts bytes.val) (.accept seg) hrec_raw
  have hseg_syn : seg.isSyn = true := by simp [Segment.isSyn, hsyn, hrst]
  have firstPeer : peerSyn inc'.proto = some rx := by
    rw [hproto']
    have synFlag : rx.seg.isSyn = true := by
      simpa only [rx, Rx.seg, harr_arr.1] using hseg_syn
    change [rx].find? (fun x => x.seg.isSyn && x.d.action == .process) = some rx
    simp [List.find?_cons, synFlag, show rx.d.action = .process from rfl]
  have hmss : SendMss net'.version seg agreed'.sendMss := by
    have h0 := sendMss_of_decode net'.version seg decoded.options.mss hseg_syn hmss_oc
    dsimp only [agreed']
    revert h0 hmss_oc
    cases decoded.options.mss <;> intro _ h0 <;> exact h0
  have hts_opt : OptionChoice (seg.tsValues.map Prod.fst) rx.d.tsVal :=
    optionChoice_tsVal_of_decode seg decoded.options.timestamps hts_oc
  obtain ⟨net_old, -, hok_old, htr_old⟩ := hinc_ok
  rw [hreop_f] at htr_old
  have hlis_tr : listening (entries inc.log) = true := (hrm.listen_sync hlis).2.1
  obtain ⟨htr', hnop'⟩ := endpointTraceUntimed_and_noPending_snoc_listen_syn
    config.receive_bytes key net_old net' inc.agreed agreed' row.bound (entries inc.log) rx more
    htr_old hproto0 hlis_tr hent_ok ht_le hloc_bound hmore_loc harr_arr.2
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    (by simp only [rx, Rx.seg, harr_arr.1]; exact hsyn)
    (by simp only [rx, Rx.seg, harr_arr.1]; exact hrst)
    (by simp only [rx, Rx.seg, harr_arr.1]; exact hack)
    (by simp only [rx, Rx.seg, harr_arr.1]; exact hrec_sw) hdisc_false hloc_grp_false
    (by simp only [rx, Rx.seg, harr_arr.1]; exact hmss)
    (by simp only [rx, Rx.seg, harr_arr.1]; exact hts_opt)
    (by constructor <;> intro throttled <;> cases throttled)
  have hinc'_ok : inc'.Ok (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig := by
    refine ⟨net', hnet_arr, ?_, ?_⟩
    · intro e he0
      rcases List.mem_append.mp he0 with h1 | h2
      · have hna := (hno_addr e h1).1
        have hok1 := hok_old e h1
        cases e with
        | entry x => cases x <;> first | exact trivial | exact hok1
        | rebuilt x => cases x <;> first | exact trivial | exact hok1
        | dropped _ _ _ => simp [Ev.addressed] at hna
        | reset _ _ _ => simp [Ev.addressed] at hna
      · rw [List.mem_singleton] at h2; subst h2; trivial
    · rw [hlog', hreop_f']; exact_flag htr'
  have hseg_data_lt : seg.data.length < 65536 := by
    have hmax := hrec_raw.2.1
    have hmax_le : TcpProtoSpec.maxSegmentLen (netOf net) ≤ 65535 := by
      cases net <;> simp [netOf, TcpProtoSpec.maxSegmentLen]
    have hp := hrec_raw.2.2.2.2.2.2.1
    rw [hp]
    simp [TcpProtoSpec.payload, List.length_drop]
    omega
  have hrs' := receiveState_listen_syn agreed' rx rfl rfl rfl
    (by simp only [rx, Rx.seg, harr_arr.1]; exact hsyn)
    (by simp only [rx, Rx.seg, harr_arr.1]; exact hrst)
    (by simp only [rx, Rx.seg, harr_arr.1]; exact hack)
    (by simpa [rx, Rx.seg, harr_arr.1] using hseg_data_lt)
  have hpair_ends : endsToPair row'.ends = inc'.pair := by
    dsimp only [inc']
    rw [h1_ends, harr_pair]
    show endsToPair ends = _
    cases srcA with
    | V4 a =>
      cases dstA with
      | V4 b =>
        simp only [TcpEffect.network_of_eq, lift, bind_ok, ok.injEq, Option.some.injEq] at hnet_of
        subst hnet_of; simp [endsToPair, hhen, hhel, hher, tcpToAddr, swapNet]
      | V6 _ => simp [TcpEffect.network_of_eq] at hnet_of
    | V6 a =>
      cases dstA with
      | V4 _ => simp [TcpEffect.network_of_eq] at hnet_of
      | V6 b =>
        simp only [TcpEffect.network_of_eq, lift, bind_ok, ok.injEq, Option.some.injEq] at hnet_of
        subst hnet_of; simp [endsToPair, hhen, hhel, hher, tcpToAddr, swapNet]
  have hopen_any : (entries inc.log).any Entry.openCall = true := by
    have h1 := hlis_tr
    unfold listening lastCall at h1
    simp only [Bool.and_eq_true, beq_iff_eq] at h1
    obtain ⟨tail, htail⟩ := List.head?_eq_some_iff.mp h1.1.1.1
    have hmem_fm := htail ▸ (List.mem_cons_self (a := true) (l := tail))
    obtain ⟨e, he_mem, he_f⟩ := List.mem_filterMap.mp hmem_fm
    rw [List.any_eq_true]
    refine ⟨e, List.mem_reverse.mp he_mem, ?_⟩
    cases e with
    | user _ c => cases c <;> simp [Entry.openCall] at he_f ⊢
    | _ => simp at he_f
  have hop_pass : openedPassively (entries inc.log) = true := by
    have h1 := hlis_tr
    unfold listening at h1
    simp only [Bool.and_eq_true, beq_iff_eq] at h1
    unfold openedPassively; rw [h1.1.1.1]; rfl
  have hr_opened : row.opened = conn.Opened.Passive := by
    have h0 := hrm.settings_sync.2.2.2.2.2.2.2.2.2
    rw [hop_pass] at h0
    cases ho : row.opened with
    | Passive => rfl
    | Active => rw [ho] at h0; cases h0
  have hset_snoc := settings_snoc_received tcpEndpointConfig (entries inc.log) rx more
  obtain ⟨oldNagle, oldCubic, oldR2, oldTimeout, oldKeepOn, oldKeepMs, oldReports, oldClass, oldHop, oldOpened⟩ :=
    hrm.settings_sync
  have readback :=
    accept_syn_with_mtu_estimator_spec mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst (bufLaw laws) { row with now := eff } row'
      decoded.options.mss decoded.options.window_scale decoded.options.sack_permitted sg ends eff deviceMtu hlis hacc
  have keepSettings : row'.settings = row.settings := readback.2.2.1
  have marker : row'.recv_cold.early_fin = seq.FAR := readback.2.2.2.2.1
  have epoch : row'.cc.cubic.epoch_active = false := readback.2.2.2.2.2.2.2
  clear readback
  have hss_nil : sendStream (entries inc'.log) = [] := by
    rw [hlog']
    simp only [sendStream, List.filterMap_append, List.filterMap_cons, List.filterMap_nil,
      List.flatten_append, List.flatten_nil, List.append_nil]
    exact sendStream_nil_of_listenClean hent_ok
  have hrs_nil : receivedStream (entries inc'.log) = [] := by
    rw [hlog']
    simp only [receivedStream, List.filterMap_append, List.filterMap_cons, List.filterMap_nil,
      List.flatten_append, List.flatten_nil, List.append_nil]
    exact receivedStream_nil_of_listenClean hent_ok
  have initialSend : sndState agreed' [.received rx] = SndState.init := by
    simp only [sndState, withPrefix, withPrefixAux, List.foldl_cons, List.foldl_nil,
      sndStep, SndState.init, Option.isSome, Bool.and_false, Bool.false_and,
      Bool.false_eq_true, ↓reduceIte]
  have hest_f : established agreed' [.received rx] = false := by
    rw [established, initialSend]
    exact Bool.and_false _
  have hrcvd0 : rcvdData agreed' [.received rx] = 0 := by
    unfold rcvdData
    have htaken : rx.taken = true := rfl
    have hest : established agreed' [.received rx] = false := hest_f
    have hrs0 : receiveState agreed' [] = none := rfl
    simp [withPrefix, withPrefixAux, receiveArrival, htaken, hest, hrs0, hrs']
  have hrnxt_u32 : UInt32.ofNat row'.recv.next.val = rx.seg.header.seq + 1 := by
    dsimp only [rx, Rx.seg]
    rw [h1_rnxt, harr_arr.1, hseg_hdr, hsg_seq]
    apply UInt32.toNat.inj
    have hcyc : seq.CYCLE.val = 4294967296 := seq.CYCLE_val
    have hsq_lt : decoded.fields.sequence.val < 4294967296 := decoded.fields.sequence.hBounds
    have h1 : (UInt32.ofNat decoded.fields.sequence.val).toNat = decoded.fields.sequence.val :=
      UInt32.toNat_ofNat_of_lt' hsq_lt
    simp only [UInt32.toNat_add, UInt32.toNat_ofNat, h1, hcyc]
    change (4294967296 + decoded.fields.sequence.val + 1) % 4294967296 =
      (decoded.fields.sequence.val + 1 % 4294967296) % 4294967296
    omega
  have hirs_u32 : rx.seg.header.seq = UInt32.ofNat row'.recv.irs.val := by
    dsimp only [rx, Rx.seg]
    rw [h1_irs, harr_arr.1, hseg_hdr, hsg_seq]
    apply UInt32.toNat.inj
    have hcyc : seq.CYCLE.val = 4294967296 := seq.CYCLE_val
    have hsq_lt : decoded.fields.sequence.val < 4294967296 := decoded.fields.sequence.hBounds
    simp only [UInt32.toNat_ofNat', hcyc]
    omega
  have hws_iff : decoded.options.window_scale.isSome = true ↔ !seg.wsValues.isEmpty = true := by
    cases hwo : decoded.options.window_scale with
    | none =>
      rw [hwo] at hws_oc
      cases hvs : seg.wsValues with
      | nil => simp
      | cons _ _ => rw [hvs] at hws_oc; simp [OptionChoice] at hws_oc
    | some w =>
      rw [hwo] at hws_oc
      cases hvs : seg.wsValues with
      | nil => rw [hvs] at hws_oc; simp [OptionChoice] at hws_oc
      | cons _ _ => simp
  have hbytes0 : ∀ t0, bytesSent [.received rx] t0 = 0 := fun _ => rfl
  have replies : owedReplies agreed' [.received rx] = [.synAck] := by rfl
  have noAcks : sentAcks agreed' [.received rx] = [] := by rfl
  have carriedEq : listenCarried agreed' (inc.log ++ [.entry (.received rx more)]) = inc.log := by
    rw [TcpLayerTopHandshakeSynRecvToListen.listenCarried_snoc_rx]
    · exact listenCarried_of_empty_protocol agreed' inc.log hproto0
    · have protocol : proj (entries (inc.log ++ [.entry (.received rx more)])) =
          [.received rx] := by
        rw [← show inc'.log = inc.log ++ [.entry (.received rx more)] from
          (List.append_assoc inc.carried inc.own [.entry (.received rx more)]).symm]
        exact hproto'
      rw [protocol]
      simp [phase, hest_f, peerSyn, ourSyns, rxs, txs, Event.rx?, Event.tx?,
        rx, Rx.taken, Rx.seg, Segment.isSyn, harr_arr.1, hsyn, hrst]
      split <;> intro impossible <;> cases impossible
  have peerSyns_single : peerSyns [.received rx] = [seg] := by
    simp [peerSyns, withPrefix, withPrefixAux, rxs, Event.rx?, rx, Rx.seg,
      Segment.isInitialSyn, Segment.isSynAck, Segment.isSyn, harr_arr.1, hsyn, hrst, hack]
  refine ⟨hproto', hinc'_ok, ?_⟩
  refine TcpLayerTopFrame.rowMatchesInc_of_states [.SynReceived] (List.mem_singleton.mpr h1_st) ?_
  fields_rest
  case in_names =>
        rw [toHostLog_append, TcpLayerTopHandshakeHostLog.names_append]
        exact List.mem_append_left _ hrm.in_names
  case not_ended => rw [hproto']; rfl
  case not_awaiting_rst => rw [hproto']; simp [awaitingRstClose, lastRxTx, rx, Rx.seg, harr_arr.1, hrst]
  case not_pending_abort => rw [hproto']; rfl
  case no_abort_call => rw [hlog', List.any_append, hrm.no_abort_call]; rfl
  case no_owed_rst =>
    exact fun reset impossible => by
        rw [hproto', replies] at impossible
        simp only [List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq] at impossible
  case no_pending_obl => rw [hlog', hreop_f']; exact (by exact_flag hnop')
  case sent_le_now =>
    exact fun time _ => by rw [hproto', hbytes0, hbytes0]
  case pair_eq =>
    exact fun _ => hpair_ends
  case phase_eq =>
        dsimp only [inc']
        rw [hproto', rowPhase, h1_st]
        simp [phase, established, sndState, withPrefix, withPrefixAux, sndStep, SndState.init,
          peerSyn, ourSyns, ourFinSeq, rxs, txs, Event.rx?, Event.tx?, rx, Rx.taken, Rx.seg,
          Segment.isSyn, harr_arr.1, hsyn, hrst]
  case release_orphaned =>
    -- the LISTEN log released no name, and the received SYN is no RELEASE
    intro h
    have hl : releasedIn inc'.log = releasedIn inc.log := by
      show releasedIn (inc.carried ++ (inc.own ++ [Ev.entry (.received rx more)])) = _
      rw [← List.append_assoc]
      exact TcpLayerLogReleased.releasedIn_snoc_entry _ _ (fun _ h => by cases h)
    rw [hl, TcpLayerLogReleased.releasedIn_false_of_noRelease
      (fun e he t h => by have hok := (hrm.listen_sync hlis).2.2.2.2.1 e he; subst h; simp [UserCall.isSetting] at hok)] at h
    cases h
  case passive_binding_sync =>
    -- the accepted row keeps the LISTEN row's binding, and the received SYN neither opens
    -- nor closes the record
    have hHas : TcpLayerOuter.Has row.bound row.listener_port row' := by
      refine (TcpLayerOuter.user_Conn_accept_syn_with_mtu_out _ _ _ _ _ _ _ _ _ _ _ _ ?_).run _ hacc
      exact ⟨rfl, rfl⟩
    have hlistens : listens inc'.log = listens inc.log := by
      show listens (inc.carried ++ (inc.own ++ [Ev.entry (.received rx more)])) = _
      rw [← List.append_assoc]
      exact TcpLayerTopDataArriveRfcCore.listens_snoc_rx _ rx more
    have haw : awaitsAt nm (toHostLog (l ++ [.host he])) = awaitsAt nm (toHostLog l) := by
      rw [toHostLog_append]
      exact TcpLayerTopHandshakeHostLog.awaitsAt_snoc_non_open _ _ _ rfl
    show (listens inc'.log = true → ∃ p, row'.listener_port = some p ∧
        awaitsAt nm (toHostLog (l ++ [.host he])) =
          some ⟨boundToAddr row'.bound, UInt16.ofNat p.val, none⟩) ∧
      (listens inc'.log = false → row'.listener_port = none)
    rw [haw, hlistens, hHas.1, hHas.2]
    exact hrm.passive_binding_sync
  case listening_eq =>
        rw [h1_st, hlog']
        unfold listening
        have hp_eq : proj (entries inc.log ++ [.received rx more]) = [.received rx] := by
          rw [← hlog']; exact hproto'
        rw [hp_eq]
        simp [peerSyn, rxs, Event.rx?, rx, Rx.taken, Rx.seg, Segment.isSyn, harr_arr.1, hsyn, hrst]
  case syn_recv_passive =>
    intro _
    rw [passiveOpen, firstPeer, h2_op, hr_opened]
    exact ⟨fun _ => rfl, fun _ => rfl⟩
  case syn_recv_reopened =>
    exact fun _ reopened => False.elim (hnot_reop reopened)
  case syn_recv_reopen_log =>
    intro _
    rw [reopenedLog, firstPeer]
    rfl
  case syn_recv_crossing_offer =>
    exact fun _ _ hpo => by
        rw [hproto'] at hpo
        simp [passiveOpen, ourSyns, txs, Event.tx?] at hpo
  case syn_recv_not_resumed =>
    exact fun _ => by
        rcases hstart with fresh | listen
        · change inc.start.isResumed = false
          rw [fresh]
          rfl
        · change inc.start.isResumed = false
          rw [listen]
          rfl
  case syn_recv_listen_carried =>
    exact fun _ _ => by
        have incarnationLog : inc'.log = inc.log ++ [.entry (.received rx more)] := by
          exact (List.append_assoc inc.carried inc.own [.entry (.received rx more)]).symm
        have incarnationAgreed : inc'.agreed = agreed' := rfl
        rw [incarnationAgreed, incarnationLog, carriedEq]
        have listened := hrm.listen_sync hlis
        refine ⟨hnot_reop, listened.1, listened.2.1, hproto0, ?_, ?_, ?_⟩
        · rw [toHostLog_append]
          change awaitsAt nm (toHostLog l ++ [he]) = _
          rw [awaitsAt_snoc_non_open nm (toHostLog l) ⟨some arr.pair, none, .entry (.received rx more)⟩ rfl]
          rw [h1_bound, h1_ends, hlisten_port]
          exact listened.2.2.2.1
        · intro entry member
          rw [h1_bound]
          exact listened.2.2.2.2.1 entry member
        · intro Secret cfgOf secret network agreed timestamps valid localBound
          exact endpointTraceUntimed_and_noPending_of_listen_prefix
            (tcpLocalConfigOf config.receive_bytes deviceMtu) key cfgOf secret net_old network
            inc.agreed agreed tcpEndpointConfig row.bound (entries inc.log)
            htr_old hproto0 hent_ok valid timestamps
            (fun address bound => localBound address (by rwa [h1_bound]))
  case agreed_scaling_sync =>
    exact fun _ _ => by
        rw [hproto', peerSyns_single]
        refine ⟨by rw [h2_scaling, hws_iff, TcpLayerTopPeerWsOffered.peerWsOffered_singleton]; simp,
          fun hon => ?_, fun hst_on => ?_⟩
        · obtain ⟨sh, hsh, hval⟩ := accept_syn_with_mtu_shift_on mem.coreconvertAsRefSelf_BufferSliceU8Inst
            mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
            mem.coreconvertAsMutSelf_RunsSliceRunInst (bufLaw laws) { row with now := eff } row'
            decoded.options.mss decoded.options.window_scale decoded.options.sack_permitted sg ends eff deviceMtu
            hlis hacc hon
          rw [hsh] at hws_oc
          refine ⟨seg, List.mem_singleton_self _, sh.val, hws_oc, ?_⟩
          rw [hval]; rfl
        · obtain ⟨v, e_ts, hsg_st, -, -⟩ := h2_stamps hst_on
          rw [hsg_stamps] at hsg_st
          cases hdo : decoded.options.timestamps with
          | none => rw [hdo] at hsg_st; cases hsg_st
          | some ts =>
            rw [hdo] at hts_oc
            cases hv : seg.tsValues with
            | nil => rw [hv] at hts_oc; cases hts_oc
            | cons _ _ => simp [hv]
  case agreed_sack_sync =>
    exact fun _ _ _ => by
        have hrx_seg : rx.seg = seg := harr_arr.1
        have hps : peerSyn inc'.proto = some rx := by
          rw [hproto']
          have hsyn_rx : rx.seg.isSyn = true := by
            rw [hrx_seg]; exact hsyn
          simp [peerSyn, rxs, Event.rx?, List.find?_cons, hsyn_rx, rx]
        have hos : ourSyns inc'.proto = [] := by
          rw [hproto']; rfl
        rw [hps, hos]
        refine ⟨?_, fun _ hne => absurd rfl hne⟩
        rw [h2_sack]
        show _ ↔ rx.seg.hasSackPermitted = true
        rw [hrx_seg, ← hsp_oc]
        cases decoded.options.sack_permitted <;> simp [TcpSegmentRfc.isYes]
  case repair_sack_sync =>
    exact fun _ =>
        (accept_syn_with_mtu_retrans_and_repair _ _ _ _ (bufLaw laws) { row with now := eff } row'
          decoded.options.mss decoded.options.window_scale decoded.options.sack_permitted
          sg ends eff deviceMtu hlis hacc).2.2.2
  case live_sync =>
    exact fun _ =>
        ⟨by
          rw [hlog', hreop_f']
          unfold connectionLive
          have hp_eq : proj (entries inc.log ++ [.received rx more]) = [.received rx] := by
            rw [← hlog']; exact hproto'
          rw [hp_eq, List.any_append, hopen_any]; rfl,
         fun h => by rw [h1_st] at h; cases h⟩
  case state_sync =>
    exact fun _ => by
        dsimp only [inc']
        rw [hproto', h1_st]
        exact ⟨by simp [timeWait, activeClose, ourFinSeq, withPrefix, withPrefixAux, txs, Event.tx?],
               by simp [closing, activeClose, ourFinSeq, withPrefix, withPrefixAux, txs, Event.tx?],
               by simp [lastAck, activeClose, ourFinSeq, withPrefix, withPrefixAux, txs, Event.tx?],
               by simp [ourFinAcked, ourFinSeq, txs, Event.tx?]⟩
  case fin_called_iff =>
    exact fun _ => by
        rw [h1_fin, hlog', List.any_append, closeCall_false_of_listenClean hent_ok]
        simp [Entry.closeCall]
  case fin_sent_iff =>
    exact fun _ => by
        constructor
        · intro at' hf
          rw [h1_fin] at hf
          cases hf
        · intro _
          rw [hproto']
          rfl
  case snd_sync =>
    exact fun _ hlt => by rw [h1_iss, h1_max] at hlt; omega
  case unsent_syn_no_syns =>
    exact fun _ _ => by
        have hrx_seg : rx.seg = seg := harr_arr.1
        have hsyn_rx : rx.seg.isSyn = true := by rw [hrx_seg]; exact hsyn
        have hps : peerSyn inc'.proto = some rx := by
          rw [hproto']
          simp [peerSyn, rxs, Event.rx?, List.find?_cons, hsyn_rx, rx]
        have hsend_sync := accept_syn_with_mtu_send_sync mem.coreconvertAsRefSelf_BufferSliceU8Inst
          mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
          mem.coreconvertAsMutSelf_RunsSliceRunInst (bufLaw laws) { row with now := eff } row'
          decoded.options.mss decoded.options.window_scale decoded.options.sack_permitted sg ends eff deviceMtu hacc
        rw [hps]
        refine ⟨by rw [hproto']; rfl, ?_, ?_⟩
        · show row'.send.max_window.val = peerWindow rx.seg 0
          rw [hsend_sync.1, hsg_window]
          unfold peerWindow
          simp only [hsyn_rx, ↓reduceIte]
          rw [hrx_seg, hseg_hdr]
          exact (UInt16.toNat_ofNat_of_lt' (by simpa using decoded.fields.window.hBounds)).symm
        · -- a passive open: WL1 = IRS, WL2 = ISS (`accept_syn_send_sync`), the SYN's
          -- sequence number is IRS
          intro p hp _
          obtain rfl := Option.some.inj hp
          refine ⟨hsend_sync.2.1, ?_, hirs_u32⟩
          rw [hsend_sync.2.2]
          unfold initialWl2
          rfl
  case rcv_sync =>
    exact fun _ _ => by
        refine ⟨{ next := rx.seg.header.seq + 1, queued := [], fin := none, finDone := false },
          ?_, hrnxt_u32.symm, h1_rfin.symm, (fun _ => (keptPeerFin_fresh row' marker).symm),
          ?_, ?_, ?_, ?_⟩
        · rw [hproto']
          exact hrs'
        · rw [hproto', h1_rfin]
          unfold peerFinSeq
          rw [hrs']
          rfl
        · intro window member
          rw [hproto', noAcks] at member
          cases member
        · intro window member
          rw [hproto', noAcks] at member
          cases member
        · intro position member
          cases member
  case rx_ack_window_sync =>
    exact fun _ => by
        rw [hproto', h2_hraw]
        simp [rxs, Event.rx?, rx, Rx.seg, harr_arr.1, hack]
  case rx_urgent_sync =>
    exact fun _ _ _ => by
        dsimp only [inc']
        rw [hproto']
        have hru : rcvUpOffset agreed' [.received rx] = none := by
          simp [rcvUpOffset, withPrefix, withPrefixAux,
            phase_ne_synchronized_of_no_fin hest_f rfl]
        rw [hru]
        exact ⟨fun _ => ⟨h2_urg, by rw [h2_rurg, h1_rnxt, h1_irs]⟩,
          fun _ h => by cases h⟩
  case agreed_sync =>
    exact fun _ _ =>
        ⟨by
          rw [h1_ends, hhen]
          dsimp only [inc', agreed']
          rw [hhen] at h2_smss
          revert h2_smss hacc
          cases decoded.options.mss <;> intro _ h2
          · cases net <;> (simp only [net', netSwap, netOf, defaultSendMss, swapNet, TcpProtoSpec.Network.version] at h2 ⊢; cases hst : row'.agreed.stamps <;> simp only [hst] at h2 ⊢ <;> omega)
          · exact h2,
         rfl, rfl, rfl, rfl,
         fun hest => by dsimp only [inc'] at hest; rw [hproto', hest_f] at hest; cases hest⟩
  case our_syns_ws =>
    exact fun _ s1 hs1 => by rw [hproto'] at hs1; simp [ourSyns, txs, Event.tx?] at hs1
  case syn_unacked_syn_acks =>
    exact fun _ _ _ _ s1 hs1 => by rw [hproto'] at hs1; simp [ourSyns, txs, Event.tx?] at hs1
  case orphan_release => exact fun _ _ hasFin _ => (hasFin h1_fin).elim
  case stream_closed =>
    exact StreamClosed.of_noCongEntries (by
        rw [hlog']
        intro e he
        rcases List.mem_append.1 he with h | h
        · have hok := hent_ok e h
          cases e <;> first
            | exact (show False from hok).elim
            | exact ⟨(by intro _ _ h; cases h), (by intro _ _ h; cases h)⟩
        · rw [List.mem_singleton] at h; subst h; simp) (by
        rw [hlog']
        intro e he t heq
        subst heq
        rcases List.mem_append.1 he with h | h
        · exact (show False from hent_ok _ h).elim
        · simp at h)
  case unacked_rx_le =>
        rw [hproto']
        intro _
        refine ⟨fun hs => (by rw [h1_st] at hs; cases hs), fun idx rx' q hlt hidx hn _ _ => ?_⟩
        have h0 : idx = 0 := by simp at hlt; omega
        subst h0
        simp only [List.getElem?_cons_zero, Option.some.injEq, TcpProtoSpec.Event.received.injEq] at hidx
        subst hidx
        simp only [List.take_zero] at hn
        rw [TcpLayerTopHandshakeListenSynTrace.needsAck_listen_syn _ _ rfl rfl] at hn
        cases hn
  case syn_ack_ts_offer =>
    exact fun _ _ _ _ syn hpi => by
        rw [hproto'] at hpi
        have hsyn_eq : syn = seg := by
          simp only [peerInitialSyn, rxs, List.filterMap_cons, List.filterMap_nil, Event.rx?,
            List.find?_cons, List.find?_nil] at hpi
          split at hpi
          · cases hpi; exact harr_arr.1
          · cases hpi
        subst syn
        have hseg : rx.seg = arr.arrival.segment := rfl
        refine ⟨entries inc.log, .received rx more, ?_, ?_⟩
        · rw [hlog']
          refine synTaken_find_snoc_of_proj_nil hproto0 ?_
          simp only [synTakenPe, hseg, harr_arr.1, Segment.isInitialSyn, hsyn, hack]
          rfl
        · have hs := accept_syn_with_mtu_stamps mem.coreconvertAsRefSelf_BufferSliceU8Inst
            mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
            mem.coreconvertAsMutSelf_RunsSliceRunInst (bufLaw laws) _ _ _ _ _ _ _ _ _ hlis hacc
          have hoff : row.settings.offer_timestamps =
              tsOfferSetting inc'.agreed (entries inc.log) inc'.start.isReopened := by
            rw [hrm.settings_reads.1]; rfl
          have hts : sg.stamps.isSome = !seg.tsValues.isEmpty := by
            rw [optionChoice_isEmpty hts_oc, hsg_stamps]
            cases decoded.options.timestamps <;> rfl
          change _ = (row.settings.offer_timestamps && sg.stamps.isSome) at hs
          rw [hoff, hts] at hs
          cases hst : row'.agreed.stamps <;> rw [hst] at hs <;> exact hs
  case crossing_offers =>
    exact fun _ _ hcr => by
        rw [hproto'] at hcr
        simp [crossingSyns, ourSyns, txs, Event.tx?] at hcr
  case ts_sync =>
    exact fun _ hst_on => by
        obtain ⟨v, e_ts, hsg_st, hts_r, hts_at⟩ := h2_stamps hst_on
        have hts_opt_v : decoded.options.timestamps.map (fun ts => UInt32.ofNat ts.value.val) = some (UInt32.ofNat v.val) := by
          rw [hsg_stamps] at hsg_st
          cases hdo : decoded.options.timestamps with
          | none => rw [hdo] at hsg_st; cases hsg_st
          | some ts =>
            rw [hdo] at hsg_st
            simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hsg_st
            simp [hsg_st.1]
        have hts_eq : tsState agreed' [.received rx] = some
            { st := { tsRecent := UInt32.ofNat v.val, tsRecentValid := true, lastAckSent := rx.seg.header.seq + 1 },
              lastSegmentMs := t, lastRecordMs := t } := by
          simp [tsState, withPrefix, withPrefixAux, tsStep, rxEffect, peerSyn, rxs, Event.rx?,
            tsInitFrom, rx, Rx.seg, Segment.isSyn, harr_arr.1, hsyn, hrst, hts_opt_v]
        refine ⟨fun _ => by dsimp only [inc']; rw [hproto', hts_eq]; rfl,
          by rw [h2_tsb]; decide,
          by rw [h2_tsba]; exact Nat.zero_le _,
          fun t0 => by rw [hproto', hbytes0]; split <;> simp [hbytes0],
          by rw [hproto', hbytes0]; split <;> simp [hbytes0],
          fun t0 _ => by rw [hproto', hbytes0]; split <;> simp [hbytes0],
          fun tc htc => by
            dsimp only [inc'] at htc; rw [hproto', hts_eq, Option.some.injEq] at htc; subst htc
            exact ⟨by rw [hts_r], by rw [h2_las, hrnxt_u32], by rw [hts_at, ht_eff],
              (fun h => by cases h), by rw [h2_las], by rw [h2_las]; exact h2_edge⟩⟩
  case settings_sync =>
        obtain ⟨newNagle, newCubic, newR2, newTimeout, newKeep, newReports, newClass, newHop, newOpened⟩ := hset_snoc
        refine ⟨by rw [hlog', newNagle, h2_nag]; exact oldNagle,
          by rw [hlog', newCubic, h2_alg]; exact oldCubic,
          by rw [hlog', newR2, h2_r2]; exact oldR2,
          by rw [hlog', newTimeout, h2_ut]; exact oldTimeout,
          by rw [hlog', newKeep, h2_ka]; exact oldKeepOn,
          fun h => by rw [hlog', newKeep, h2_ka]; exact oldKeepMs (by rwa [← h2_ka]),
          by rw [hlog', newReports, keepSettings]; exact oldReports,
          by rw [hlog', newClass, h2_tos]; exact oldClass,
          by rw [hlog', newHop, h2_hop]; exact oldHop,
          by rw [hlog', newOpened, h2_op]; exact oldOpened⟩
  case cong_sync =>
    exact fun _ hest => by dsimp only [inc'] at hest; rw [hproto', hest_f] at hest; cases hest
  case cubic_sync =>
    exact fun _ _ active => by rw [epoch] at active; cases active
  case ecn_sync =>
    exact fun _ => by
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro h
          rw [hproto'] at h
          simp [ectEver, txs, Event.tx?] at h
        · intro h
          rw [hproto'] at h
          simp [ecnMayMark, ourSyns, txs, Event.tx?] at h
        · intro h
          rw [hproto'] at h
          simp [ecnRequired, txs, Event.tx?] at h
        · rw [hproto', h2_ece]
          simp [eceOn, rxs, Event.rx?, rx]
        · intro h
          dsimp only [inc'] at h
          rw [hproto'] at h
          simp [cwrPending, withPrefix, withPrefixAux, rx] at h
        · intro h _
          rw [h2_cwr] at h
          cases h
        · intro h
          rw [h1_una, TcpLayerTier1.eceDataEnd_of_fin_none h1_fin, h1_max, h2_red] at h
          simp [seq.CYCLE_eq] at h
        · intro _ index received more read _ _ mayMark
          rw [hlog'] at read
          have boundary : index = (entries inc.log).length := by
            by_cases before : index < (entries inc.log).length
            · rw [List.getElem?_append_left before] at read
              have allowed := hent_ok (.received received more) (List.mem_of_getElem? read)
              cases allowed
            · have within := (List.getElem?_eq_some_iff.mp read).1
              simp only [List.length_append, List.length_singleton] at within
              omega
          subst index
          rw [hlog', List.take_append_of_le_length (le_refl _), List.take_length] at mayMark
          change ecnMayMark inc.proto = true at mayMark
          rw [hproto0] at mayMark
          cases mayMark
        · intro h
          rw [h1_una, TcpLayerTier1.eceDataEnd_of_fin_none h1_fin, h1_max, h2_red] at h
          simp [seq.CYCLE_eq] at h
        · simp [h2_red]
        · -- the new incarnation's log records no reduction: the listener's held none
          intro _ off hoff
          rw [hlog', TcpLayerTopInv.lro_snoc_received, lro_none_of_listenClean _ hent_ok] at hoff
          cases hoff
  case owed_sync =>
    exact fun _ reply member => by
        rw [hproto', replies] at member
        obtain rfl := List.mem_singleton.mp member
        exact Or.inr (Or.inr ⟨rfl, h1_nxt.trans h1_iss.symm⟩)
  case v6_device =>
    -- the accepted row is on the arriving datagram's family, which the device carries
    intro _
    rw [h1_ends, hhen]
    cases net <;> exact v6ev
  case receive_mss_ok =>
    intro _
    rw [h1_ends]
    exact (TcpLayerDeviceMss.accept_syn_with_mtu_mss _ _ _ _ _ _ _ _ _ _ _ _ deviceMtu hacc).2.1
  case device_mss_sync =>
    refine TcpLayerTopFrame.device_mss_sync_of_agreed (sendMss := agreed'.sendMss) (fun _ => ?_)
      (fun _ => room)
    rw [h1_ends, hhen]
    dsimp only [agreed']
    rw [hhen] at h2_smss
    revert h2_smss hacc
    cases decoded.options.mss <;> intro _ h2
    · cases net <;> (simp only [net', netSwap, netOf, defaultSendMss, swapNet, TcpProtoSpec.Network.version] at h2 ⊢; cases hst : row'.agreed.stamps <;> simp only [hst] at h2 ⊢ <;> omega)
    · exact h2
  case smss_le_send_mss =>
    obtain ⟨-, -, -, -, -, -, ⟨cmss, -⟩, -⟩ :=
      accept_syn_with_mtu_estimator_spec _ _ _ _ (bufLaw laws) _ _ _ _ _ _ _ _ _ hlis hacc
    exact TcpLayerTopFrame.smss_le_send_mss_of_eq cmss
  case invalid_ack_sync =>
    intro _ rb k
    rw [hproto', TcpLayerTopInv.invalidAckAt_singleton_received _ _ _]
    exact accept_syn_with_mtu_invalid_ack_at _ _ _ _ _ row' _ _ _ _ _ _ _ hacc
  case early_fin_below_edge =>
    exact fun _ _ => Or.inl marker
  case syn_ack_ts_stamps =>
    exact TcpLayerTopInv.syn_ack_ts_stamps_of_nil (by rw [hproto']; simp [ourSyns, txs, Event.tx?])
  case syn_ack_peer_sync =>
    exact fun _ _ _ => by
        refine ⟨rx, ?_, ?_⟩
        · rw [hproto']
          simp [peerSyn, rxs, Event.rx?, rx, Rx.seg, Segment.isSyn,
            harr_arr.1, hsyn, hrst]
        · exact hrnxt_u32
  case ecn_setup_syn_ack =>
    exact fun _ enabled _ => by
        obtain ⟨eceRead, cwrRead⟩ := h2_ecn_flags enabled
        have eceBit : sg.flags.val.testBit 6 = true := by
          obtain ⟨value, read, trueIff, _⟩ := TcpLayerHas.has_iff sg.flags arrive.ECE
          have valueTrue : value = true := ok_inj (read.symm.trans eceRead)
          apply (flag_test_iff sg.flags arrive.ECE 6 (by simp [arrive.ECE_eq]) (by decide)).mp
          simpa only [bne_iff_ne] using trueIff.mp valueTrue
        have cwrBit : sg.flags.val.testBit 7 = true := by
          obtain ⟨value, read, trueIff, _⟩ := TcpLayerHas.has_iff sg.flags arrive.CWR
          have valueTrue : value = true := ok_inj (read.symm.trans cwrRead)
          apply (flag_test_iff sg.flags arrive.CWR 7 (by simp [arrive.CWR_eq]) (by decide)).mp
          simpa only [bne_iff_ne] using trueIff.mp valueTrue
        rw [hsg_flags] at eceBit cwrBit
        have ece : seg.header.flags.ece = true := by
          rw [hseg_hdr]
          exact eceBit
        have cwr : seg.header.flags.cwr = true := by
          rw [hseg_hdr]
          exact cwrBit
        rw [hproto']
        simp [peerSyns, rxs, Event.rx?, rx, Rx.seg, Segment.isSyn,
          Segment.isInitialSyn, Segment.isEcnSetupSyn, harr_arr.1, hsyn, hrst, hack, ece, cwr]
  case path_room =>
        intro event member time mtu kind
        rw [hproto'] at member
        obtain rfl := List.mem_singleton.mp member
        rcases kind with impossible | impossible <;> cases impossible
  case urgent_sync =>
    exact fun _ => by
        rw [hlog', urgentEndOffset_listen_syn hent_ok rx more]; exact h2_urga
  case alive_sync =>
    exact fun _ =>
        ⟨by rw [h2_prb]; exact Nat.zero_le _,
         fun _ =>
          ⟨fun r0 hr0 => by
             rw [hproto'] at hr0; simp [rxs, Event.rx?, rx] at hr0; subst hr0
             rw [h2_lh, ← ht_eff],
           fun r0 hr0 => by
             rw [hproto'] at hr0; simp [rxs, Event.rx?, rx] at hr0; subst hr0
             rw [h2_kaf, ← ht_eff],
           fun t0 ht0 => by
             dsimp only [inc'] at ht0; rw [hproto'] at ht0
             simp [lastKeepAliveTime, withPrefix, withPrefixAux] at ht0⟩,
         fun _ => by dsimp only [inc']; rw [hproto', h2_pa]; simp [probesAnswered, withPrefix, withPrefixAux],
         fun _ t0 ht0 => by
           dsimp only [inc'] at ht0; rw [hproto'] at ht0
           simp [lastKeepAliveTime, withPrefix, withPrefixAux] at ht0⟩
  case ack_owed_read =>
    exact fun _ _ h => by rw [h1_ack_ow] at h; cases h
  case ack_allowance_sync =>
    exact fun _ _ =>
        ⟨by rw [h2_unack]; exact Nat.zero_le _,
         fun _ => h2_unack,
         fun h => by rw [h1_ack_ow] at h; cases h⟩
  case ack_timer_unacked =>
    exact fun _ _ active => False.elim (active h1_ta)
  case syn_probe_unanswered =>
    exact fun _ _ => h2_pa
  case settings_reads =>
        rw [hlog']
        exact settingsReads_of_append (by simp [Entry.setting]) (keepSettings) hrm.settings_reads
  case probe_at_sync =>
    exact TcpLayerTopFrame.probeAt_far (by
        rw [accept_syn_with_mtu_probe_at _ _ _ _ (bufLaw laws) { row with now := eff } row'
          decoded.options.mss decoded.options.window_scale decoded.options.sack_permitted
          sg ends eff deviceMtu hlis hacc (TcpLayerTopFrame.probeAt_listen_far hrm.probe_at_sync hlis)]
        exact TcpLayerTopFrame.probeAt_listen_far hrm.probe_at_sync hlis)
  case retrans_sync =>
    exact fun _ hlt => by rw [h1_una, h1_max] at hlt; omega
  case rto_sync =>
    exact fun _ => by
        dsimp only [inc']
        rw [hlog', rtoAfter_listen_syn tcpEndpointConfig.rto agreed' hent_ok rx more, h2_rto hnext_rtt, h2_sst]
        exact ⟨by simp [tcpEndpointConfig], rfl⟩
  case retrans_timer_ge_lastSend =>
    exact fun _ hne => False.elim (hne h1_tr)
  case last_send_rto =>
    exact fun _ hest => by
        dsimp only [inc'] at hest; rw [hproto', hest_f] at hest; cases hest
  case karn_sync =>
    exact fun _ => by
        refine ⟨?_, ?_⟩
        · intro active
          rw [h2_karn] at active
          cases active
        · intro _ _ index sent more _ read
          have member := List.mem_of_getElem? read
          rw [hlog', List.mem_append, List.mem_singleton] at member
          rcases member with old | impossible
          · have allowed := hent_ok (.sent sent more) old
            cases allowed
          · cases impossible
  case sent_before =>
    exact fun _ y _ h2 => by rw [h1_sbl] at h2; simp at h2; omega
  case written_eq =>
    exact fun _ => by
        unfold TcpProtoSpec.written
        rw [hss_nil, hlog', sentNew_zero_of_listenClean agreed' hent_ok rx more]
        unfold textStart
        rw [h1_iss, h1_una, h1_max, h1_sbl]
        simp
  case send_buf_bytes =>
    exact fun _ =>
        ⟨by rw [hss_nil, h1_fin, h1_sbl]; unfold textStart; rw [h1_iss, h1_una]; simp,
         fun k hk => by rw [h1_sbl] at hk; exact absurd hk (Nat.not_lt_zero _)⟩
  case recv_buf_bytes =>
    exact fun _ _ => by
        refine ⟨?_, ?_, ?_, ?_⟩
        · rw [hrs_nil, hproto', hrcvd0, h1_rbl]
          simp
        · rw [h1_rfin, h1_rnxt, h1_irs, hproto', hrcvd0]
          simp
        · intro hu _
          rw [h2_urg] at hu
          cases hu
        · intro k hk
          rw [h1_rbl] at hk
          exact absurd hk (Nat.not_lt_zero _)
  case recv_early_bytes =>
    exact fun _ _ r0 hr0 => by
        simp [TcpLayerSackInv.boardOf, h1_el] at hr0
  case early_above_next =>
    exact fun _ r0 hr0 => by
        simp [TcpLayerSackInv.boardOf, h1_el] at hr0
  case early_last_newest =>
    exact TcpLayerTopSackNewest.earlyLastNewest_of_len_zero (by rw [h1_el]; rfl)
  case ka_owed_rxs_due =>
    exact fun _ _ _ hp => by rw [h2_prb] at hp; cases hp
  case kept_fin_backed =>
    exact fun _ active => by
        rw [keptPeerFin_fresh row' marker] at active
        cases active
  case rx_urgent_floor =>
    exact fun _ _ _ => by
        dsimp only [inc']
        rw [hproto']
        have hru : rcvUpOffset agreed' [.received rx] = none := by
          simp [rcvUpOffset, withPrefix, withPrefixAux,
            phase_ne_synchronized_of_no_fin hest_f rfl]
        rw [hru]
        exact ⟨by rw [h2_rurg, h1_rnxt, h1_irs], fun _ _ h => by cases h⟩

/-- Recording the donor's send maximum and refreshing the cold mask preserves
the accepted listener's incarnation match. -/
theorem rowMatchesInc_finish_listener_handoff {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {l : List (CallsEv Msg)} {nm : Nat}
    {accepted recipient : conn.Conn Bf Rn} {inc : Inc Msg} {previousMax : U64}
    (matched : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l nm accepted inc)
    (refreshed : conn.Conn.refresh_cold_mask
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      { accepted with reopen := { from_tw := true, prev_max := previousMax } } = ok recipient) :
    RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l nm recipient inc := by
  obtain ⟨_, shape⟩ := TcpLayerTier1.refresh_cold_mask_result _ _ _ _ _ _ refreshed
  rw [shape]
  exact { matched with syn_recv_reopened := fun _ _ => rfl }

end TcpLayerTopHandshakeArriveListenSyn
