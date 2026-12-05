import TcpProtoSpec.WireRoundTrip
import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import AddressOctets
import Pool
import TcpProtoSpec.SackRecovery
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Effect.Tcp.StepClock
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Arrive.Over
import TcpLayer.Lemmas.Assembly.Phase3Close
import TcpLayer.Lemmas.Close.Spec.HostAbortSpec
import TcpLayer.Lemmas.Dispatch.AcceptSynZero
import TcpLayer.Lemmas.Handshake.Arrive.Base.ArriveTransportGroup
import TcpLayer.Lemmas.Handshake.Arrive.Dispatch.ReplaceListenRowNowRel
import TcpLayer.Lemmas.Handshake.Arrive.Dispatch.StepHostNonConnWithRec
import TcpLayer.Lemmas.Handshake.Conn.Specs.UserTimeoutDeadlineSpec
import TcpLayer.Lemmas.Handshake.Host.Specs.CallOpenActiveRefusedListen
import TcpLayer.Lemmas.Handshake.RowSpecs.CallSetRefused
import TcpLayer.Lemmas.Handshake.RowSpecs.SettingPreservesArmAfterSettle
import TcpLayer.Lemmas.Handshake.Specs.MatchesPeerSpec
import TcpLayer.Lemmas.Handshake.Specs.RowMatchesIncOfToHostLogEq
import TcpLayer.Lemmas.Handshake.Specs.StepNoopEvent
import TcpLayer.Lemmas.Handshake.SynRecv.Take
import TcpLayer.Lemmas.Handshake.SynSent.Specs
import TcpLayer.Lemmas.Handshake.TakeRow
import TcpLayer.Lemmas.Host.SendOfOwedOk
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Tier1.ListenSynWouldOweResetDecoded
import TcpLayer.Lemmas.Generation.Keep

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
open TcpLayerTopHandshakeSynSentSpecs
open TcpLayerTopHandshakeArriveBase
open TcpLayerTopHandshakeHostLog

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeArriveDispatch

open TcpLayerScoreboard (ok_inj bind_ok_inv)

/-! # Phase 1 (`Handshake`) transport dispatch: `held` bridge, `Closed`, `Listen` non-SYN, and `Untaken`

Provides:
* Exact bijection between `HostForm.held cs (toHostLog l)` and `SlotSome` (`mem_held_tcbs_iff`,
  `mem_held_listening_iff`, `recordAt_listen`, `recordAt_tcb`).
* Reset reply encoder (`build_owed_reset_seg`, `build_closed_rst_ok`, `build_listen_rst_ok`)
  constructing `(r, bs)` via `WireRoundTrip.encode` + `encode_encodes` without invoking
  `Tcp.write_reset`.
* Shared `step_host_reply_owe` stepper for `.closedOwe` and `.listenOwe` against `Tcp.owe_with`.
* Complete `ArriveObl` proofs for:
  - `arrive_transport_closed` (unmatched segment when `s.owed_len < cap`),
  - `arrive_transport_listen_non_syn` (LISTEN row receiving RST, ACK, or non-SYN),
  - `arrive_transport_untaken` (`s.owed_len = cap`, unmatched or `row_would_owe_reset = true`,
    discharging `ArriveObl`'s right disjunct via `OwesPrepare` + `controlOnly` + `[.clockTick t]`).
-/

private theorem bind_ok_congr {α β : Type} {x : Result α} {a : α} {f : α → Result β} {r : Result β}
    (hx : x = ok a) (hf : f a = r) : (Std.bind x f) = r := by
  rw [hx, bind_ok, hf]

theorem rstFormOk_of_reset_for (sg : arrive.Seg) (s_in : TcpProtoSpec.Segment)
    (rep : arrive.Reply) (item : Owed) (r : TcpProtoSpec.Segment)
    (hseq : s_in.header.seq = UInt32.ofNat sg.seq.val)
    (hack : s_in.header.ack = UInt32.ofNat sg.ack.val)
    (hf : s_in.header.flags = TcpProtoSpec.Flags.ofNat sg.flags.val)
    (ht : sg.text.val = s_in.data.length) (hlt : sg.text.val < 4294967296)
    (hrst : s_in.header.flags.rst = false)
    (hrep : arrive.reset_for sg = ok rep)
    (hitem : match rep with
      | .None => False
      | .Reset q => item.seq = q ∧ item.ack = 0#u32 ∧ item.flags = arrive.RST
      | .ResetAck a => item.seq = 0#u32 ∧ item.ack = a ∧ item.flags = (arrive.RST ||| arrive.ACK))
    (hsp : r.header.srcPort = s_in.header.dstPort)
    (hdp : r.header.dstPort = s_in.header.srcPort)
    (hsq : r.header.seq = UInt32.ofNat item.seq.val)
    (hak : r.header.ack = UInt32.ofNat item.ack.val)
    (hfl : r.header.flags = TcpProtoSpec.Flags.ofNat item.flags.val) :
    TcpProtoSpec.RstFormOk s_in r := by
  obtain ⟨rep', hrep', _, hrf_ack, hrf_noack⟩ :=
    TcpLayerDispatch.reset_for_spec sg s_in hseq hf ht hlt
  rw [hrep] at hrep'; obtain rfl := ok_inj hrep'
  unfold TcpProtoSpec.RstFormOk
  cases ha : s_in.header.flags.ack with
  | true =>
    have e := hrf_ack hrst ha; subst e
    obtain ⟨h1, -, h3⟩ := hitem
    have hfl' : r.header.flags = TcpProtoSpec.Flags.ofNat 4 := by
      rw [hfl, h3]; simp [arrive.RST]
    refine ⟨hsp, hdp, by rw [hfl']; rfl, by rw [hfl']; rfl,
      by rw [hfl']; rfl, by rw [hfl']; rfl, by rw [hfl']; rfl, ?_⟩
    simp only [↓reduceIte]
    exact ⟨by rw [hfl']; rfl, by rw [hsq, h1, hack]⟩
  | false =>
    obtain ⟨a, e, ha_eq⟩ := hrf_noack hrst ha; subst e
    obtain ⟨h1, h2, h3⟩ := hitem
    have hfl' : r.header.flags = TcpProtoSpec.Flags.ofNat 20 := by
      rw [hfl, h3]; simp [arrive.RST, arrive.ACK, UScalar.val_or]
    refine ⟨hsp, hdp, by rw [hfl']; rfl, by rw [hfl']; rfl,
      by rw [hfl']; rfl, by rw [hfl']; rfl, by rw [hfl']; rfl, ?_⟩
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact ⟨by rw [hfl']; rfl, by rw [hsq, h1]; rfl, by rw [hak, h2, ha_eq]⟩

variable {M Bf Rn Rw Ow : Type}

private theorem owe_with_ts_clock {mem : memory.Memory M Bf Rn Rw Ow}
    {s s' : Tcp M Bf Rn Rw Ow} {ends : conn.Ends} {reply : arrive.Reply}
    {tos : U8} {hop : Option U8} {tp : Bool} {tv te : U32}
    (howe : Tcp.owe_with_ts mem s ends reply tos hop tp tv te = ok s') :
    s'.clock = s.clock := by
  unfold Tcp.owe_with_ts at howe
  obtain ⟨⟨places, back⟩, -, howe⟩ := bind_ok_inv howe
  change (if s.owed_len >= Slice.len places then _ else _) = ok s' at howe
  split at howe
  · rw [← ok_inj howe]
  · cases reply with
    | None => rw [← ok_inj howe]
    | Reset sq =>
      obtain ⟨_, _, howe⟩ := bind_ok_inv howe
      obtain ⟨_, _, howe⟩ := bind_ok_inv howe
      obtain ⟨_, _, howe⟩ := bind_ok_inv howe
      obtain ⟨_, _, howe⟩ := bind_ok_inv howe
      rw [← ok_inj howe]
    | ResetAck ak =>
      simp only [lift, bind_ok] at howe
      obtain ⟨_, _, howe⟩ := bind_ok_inv howe
      obtain ⟨_, _, howe⟩ := bind_ok_inv howe
      obtain ⟨_, _, howe⟩ := bind_ok_inv howe
      obtain ⟨_, _, howe⟩ := bind_ok_inv howe
      rw [← ok_inj howe]

/-! ## Complete `ArriveObl` for `Closed` (unmatched port, `s.owed_len < cap`) -/

theorem arrive_transport_closed {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    (srcA dstA : fictionet_core.addresses.Address)
    (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8) (syns : Syns) (ce : Bool)
    (segIn : TcpProtoSpec.SegmentIn)
    (decoded : fictionet_proto_tcp.segment.Decoded) (seg : TcpProtoSpec.Segment)
    (hRel : TcpTopRel mem laws config key s l h)
    (hnet_of : network_of srcA dstA = ok (some net))
    (hdec : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (hsyns : syns_of dg = ok syns)
    (hign : syn_ignored decoded.fields.flags syns net = ok false)
    (hfind : Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port = ok none)
    (hlt_cap : s.owed_len.val < ((owedLaw laws).view s.owed).length)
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
    (hbytes_eq : segIn.bytes = tcpOcts bytes.val)
    (hloc_eq : segIn.ip.localAddress = tcpToAddr dstA)
    (hnot_broadcast : segIn.facts.broadcastDestination = false)
    (hbcast_eq : segIn.facts.broadcastDestination =
      (dg.directed_broadcast ||
        (match dg.link with | .Unicast => false | _ => true) ||
        (netSwap (netOf net)).localGroup))
    (hsrcv_eq : segIn.facts.sourceValid =
      (!dg.source_directed_broadcast &&
        !dg.source_anycast &&
        !(netSwap (netOf net)).remoteGroup))
    (hnet_pair : ∀ sp dp : UInt16,
      HostForm.network ⟨⟨tcpToAddr dstA, dp⟩, ⟨tcpToAddr srcA, sp⟩⟩ =
        some (netSwap (netOf net)))
    (hbelow_eq : tcpReading.below (downs h) (.record (.Upward (.Transport proto dg))) =
      .host (.segment (tcpToAddr srcA) (tcpToAddr dstA) segIn))
    (htake_arr : ∀ (r : Arrived) (s' : Tcp M Bf Rn Rw Ow),
      (if ce then Tcp.take_with_ce mem s net bytes syns true now
       else Tcp.take mem s net bytes syns now) = ok (r, s') →
      (tcpTakes mem).arrive s now (.Upward (.Transport proto dg)) = ok (.Done, s')) :
    let b : Bl := .Upward (.Transport proto dg)
    let form := tcpHostForm config.receive_bytes key
    ∃ next events,
      (tcpTakes mem).arrive s now b = ok (.Done, next) ∧
      (if ce then Tcp.take_with_ce mem s net bytes syns true now
       else Tcp.take mem s net bytes syns now) = ok (.Closed, next) ∧
      TcpTopRel mem laws config key next (l ++ events) (h ++ [.below b]) ∧
      form.At (form.clock l now) events ∧
      OnTime form l events (form.clock l now) (form.clock l now) := by
  obtain ⟨eff, s0, hclk, heq0, htk_eq⟩ := take_eq_take_general_of_phase1 now net bytes syns ce
    decoded seg hRel (fun _ _ hf _ => by rw [hfind] at hf; cases ok_inj hf) hrec_raw hseg_hdr
  obtain ⟨eff', hclk', heff, -, -⟩ := TcpLayerStepClock.step_clock_spec mem s now
  rw [hclk] at hclk'; obtain ⟨rfl, -⟩ := Prod.mk.inj (ok_inj hclk')
  let s1 : Tcp M Bf Rn Rw Ow := { s with clock := eff }
  obtain ⟨ho0, hos0, hol0, hk0, ht0, hp0, hb0, hrep0, hadv0, hdm0, hda0, hclk0_eq, hcnt0, hrow0_eq, hgen0⟩ := heq0
  dsimp only [s1] at ho0 hos0 hol0 hk0 ht0 hp0 hb0 hrep0 hadv0 hdm0 hda0 hclk0_eq hcnt0 hrow0_eq hgen0
  have hclk0 : Tcp.step_clock mem s0 eff = ok (eff, s0) :=
    TcpLayerStepClock.step_clock_at_clock mem hclk0_eq
  have h4do : 4 * decoded.fields.data_offset.val ≤ bytes.length := by
    have h1 := hrec_raw.2.2.2.1; rw [← hrec_raw.2.2.2.2.2.1, hseg_hdr] at h1
    simpa [Slice.length, tcpOcts] using h1
  have hdo_le : decoded.fields.data_offset.val ≤ 15 := by
    have hph := congrArg TcpProtoSpec.Header.dataOffset (hrec_raw.2.2.2.2.2.1.symm.trans hseg_hdr)
    dsimp only [TcpProtoSpec.parseHeader, TcpProtoSpec.byteAt] at hph
    have hlt : ((tcpOcts bytes.val).getD 12 0).toNat < 256 := UInt8.toNat_lt _
    omega
  obtain ⟨sg, hsg, gseq, gack, gfl, -, -, gat, gtxt, -⟩ := seg_of_spec decoded (Slice.len bytes)
    hdo_le (by simpa [Slice.len_val] using h4do)
  have hseg_data_len : sg.text.val = seg.data.length := by
    have hp := hrec_raw.2.2.2.2.2.2.1
    rw [hp, gtxt, Slice.len_val]
    unfold TcpProtoSpec.payload TcpProtoSpec.headerLen
    have hph := congrArg TcpProtoSpec.Header.dataOffset (hrec_raw.2.2.2.2.2.1.symm.trans hseg_hdr)
    dsimp only [TcpProtoSpec.parseHeader] at hph
    rw [List.length_drop, hph]
    simp only [tcpOcts, List.length_map, Slice.length]
  have hseg_txt_lt : sg.text.val < 4294967296 := by
    have hmax := hrec_raw.2.1
    have hmax_le : TcpProtoSpec.maxSegmentLen (netOf net) ≤ 65535 := by
      cases net <;> simp [netOf, TcpProtoSpec.maxSegmentLen]
    simp only [tcpOcts, List.length_map, Slice.length] at hmax
    rw [gtxt, Slice.len_val, Slice.length]; omega
  obtain ⟨ends, hends, hel, her, hen⟩ := ends_of_spec net decoded.fields.source_port decoded.fields.destination_port
  obtain ⟨rep, hrep, hrf_rst, hrf_ack, hrf_noack⟩ :=
    TcpLayerDispatch.reset_for_spec sg seg (by rw [hseg_hdr, gseq]) (by rw [hseg_hdr, gfl])
      hseg_data_len hseg_txt_lt
  have hfind0 : Tcp.find_for mem s0 net decoded.fields.source_port decoded.fields.destination_port = ok none := by
    obtain ⟨cs, -, hrows, -, -⟩ := hRel.witness
    obtain ⟨n_cnt, hcnt, -⟩ := hrows.count_ok
    obtain ⟨res, hres, hsome, -⟩ := find_for_spec laws.rows s0 n_cnt (hcnt0.trans hcnt) net
      decoded.fields.source_port decoded.fields.destination_port
    cases res with
    | none => exact hres
    | some j =>
      exfalso
      obtain ⟨rj, hsj, hm⟩ := hsome j rfl
      obtain ⟨n2, hn2, hj_lt, hrj⟩ := hsj
      rw [hcnt0] at hn2; rw [hrow0_eq j] at hrj
      obtain ⟨res1, hres1, -, hnone1⟩ := find_for_spec laws.rows s n_cnt hcnt net
        decoded.fields.source_port decoded.fields.destination_port
      rw [hfind] at hres1; obtain rfl := ok_inj hres1
      have hno := hnone1 rfl j rj ⟨n2, hn2, hj_lt, hrj⟩
      rcases hm with hc | ⟨hl, -⟩
      · exact hno.1 hc
      · exact hno.2 hl
  have howed_len_ne : s0.owed_len ≠ Slice.len ((owedLaw laws).view s0.owed) := by
    intro heq
    have hv := congrArg UScalar.val heq
    rw [Slice.len_val, hol0, ho0] at hv
    omega
  let seg_ts_present : Bool := sg.stamps.isSome
  let seg_ts_ecr : U32 := match sg.stamps with | none => 0#u32 | some (v, _) => v
  obtain ⟨s2, howe, hs2_rows, hs2_key, hs2_turn, hs2_prep, hs2_built, hs2_rep, hs2_adv, hs2_dm, hs2_da,
      hs2_st, hs2_cap, hs2_none, hs2_some⟩ :=
    owe_with_ts_spec laws s0
      (by rw [ho0]; exact hRel.clock_inv.owed_cap_pos)
      (by rw [ho0]; exact hRel.clock_inv.owed_cap_ok)
      (by rw [ho0, hos0]; exact hRel.clock_inv.owed_start_lt)
      (by rw [ho0, hol0]; exact hlt_cap)
      ends rep 0#u8 none seg_ts_present 0#u32 seg_ts_ecr
  have hs2_gen : s2.generation = s.generation :=
    (TcpLayerGeneration.owe_with_ts_generation howe).trans hgen0
  have hs2_clk : s2.clock = eff := (owe_with_ts_clock howe).trans hclk0_eq
  have htake_ok : (if ce then Tcp.take_with_ce mem s net bytes syns true now
      else Tcp.take mem s net bytes syns now) = ok (.Closed, s2) := by
    rw [htk_eq]
    unfold Tcp.take_general
    rw [hclk0, bind_ok]; simp only [uncurry_apply_pair]
    rw [hdec, bind_ok]; dsimp only
    have hign_sg : syn_ignored sg.flags syns net = ok false := by rw [gfl]; exact hign
    rw [hsg, bind_ok, hign_sg, bind_ok]; simp only [Bool.false_eq_true, ↓reduceIte]
    apply bind_ok_congr (a := (sg.stamps, seg_ts_present, seg_ts_ecr))
    · cases hs : sg.stamps with
      | none => simp [seg_ts_present, seg_ts_ecr, hs]
      | some p => rcases p with ⟨v, e⟩; simp [seg_ts_present, seg_ts_ecr, hs]
    · simp only [uncurry_apply_pair]
      rw [hfind0, bind_ok]; dsimp only
      rw [(owedLaw laws).as_ref, bind_ok]
      simp only [howed_len_ne, ↓reduceIte]
      rw [hends, bind_ok]
      have hsg_eta : ({ sg with stamps := sg.stamps } : arrive.Seg) = sg := rfl
      rw [hsg_eta, hrep, bind_ok, howe, bind_ok]
  have harr := htake_arr .Closed s2 htake_ok
  -- Build `Arriving` and prove `Dispatch = .closed`
  let arr : HostForm.Arriving :=
    { source := tcpToAddr srcA, destination := tcpToAddr dstA, s := segIn, seg := seg }
  have hrec_sw := received_swap (netOf net) (tcpOcts bytes.val) (.accept seg) hrec_raw
  have hacc : arr.Accepted := ⟨netSwap (netOf net), hnet_pair _ _, by rwa [hbytes_eq]⟩
  obtain ⟨syns', hsyns', hign_rfc⟩ := TcpLayerHost.syn_ignored_rfc dg net sg.flags seg (by rw [hseg_hdr, gfl])
  rw [hsyns] at hsyns'; obtain rfl := ok_inj hsyns'
  rw [gfl, hign] at hign_rfc
  have hdisc_false : TcpProtoSpec.discardsSyn arr.arrival = false := by
    have h1 : TcpProtoSpec.discardsSyn
        ({ segment := seg
           broadcastDestination :=
             dg.directed_broadcast ||
               (match dg.link with | .Unicast => false | _ => true) ||
               (netSwap (netOf net)).localGroup
           sourceValid :=
             !dg.source_directed_broadcast &&
               !dg.source_anycast &&
               !(netSwap (netOf net)).remoteGroup
           sourceUnspecified := unspecifiedSource (netOf net).localAddress } : TcpProtoSpec.Arrival) = false := by
      cases net <;> exact (ok_inj hign_rfc).symm
    rw [netOf_source_of_network hnet_of] at h1
    simpa [discardsSyn, HostForm.Arriving.arrival, arr, hbcast_eq, hsrcv_eq] using h1
  have notGroup : discardsBroadcast arr.arrival = false := hnot_broadcast
  have hpair_eq : arr.pair =
      ⟨⟨tcpToAddr dstA, UInt16.ofNat decoded.fields.destination_port.val⟩,
       ⟨tcpToAddr srcA, UInt16.ofNat decoded.fields.source_port.val⟩⟩ := by
    simp [HostForm.Arriving.pair, arr, hseg_hdr]
  have hno_match : ∀ cs,
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs →
      RowsInv mem laws config key s cs l →
      arr.pair ∉ (held cs (toHostLog l)).tcbs ∧
      ∀ w ∈ (held cs (toHostLog l)).listening, ¬ w.takes arr.pair := by
    intro cs hreads hrows
    obtain ⟨n_cnt, hcnt, -⟩ := hrows.count_ok
    obtain ⟨res, hres, -, hnone⟩ := find_for_spec laws.rows s n_cnt hcnt net
      decoded.fields.source_port decoded.fields.destination_port
    rw [hfind] at hres; obtain rfl := ok_inj hres
    constructor
    · intro hmem
      obtain ⟨j, rj, hsj, hft, hpeq⟩ := (mem_held_tcbs_iff hreads hrows arr.pair).mp hmem
      rw [hpair_eq] at hpeq
      exact (hnone rfl j rj hsj).1
        ((matchesPeerConn_iff_endsToPair rj srcA dstA net _ _ hnet_of).mpr ⟨hft, hpeq⟩)
    · intro w hw htk
      obtain ⟨j, rj, hsj, hlis, hweq⟩ := (mem_held_listening_iff hreads hrows w).mp hw
      rw [← hweq, hpair_eq] at htk
      exact (hnone rfl j rj hsj).2
        ((matchesPeerListen_iff_takes rj srcA dstA net _ _ hnet_of).mpr ⟨hlis, htk⟩)
  let t := (tcpHostForm config.receive_bytes key).clock l now
  cases hrst : seg.header.flags.rst with
  | true =>
    have hrep_none : rep = .None := hrf_rst hrst
    subst hrep_none
    obtain ⟨hs2_len, hs2_view⟩ := hs2_none rfl
    let he : HostEv Msg := .closed t arr none
    have hclosed_ok : TcpProtoSpec.ClosedOk arr.arrival none := by
      simp [TcpProtoSpec.ClosedOk, hdisc_false, notGroup, HostForm.Arriving.arrival, arr, hrst]
    obtain ⟨hRel1, hAt, hOT⟩ := step_host_non_conn_with_rec
      (xs := .below (.Upward (.Transport proto dg)) :: answer .Done)
      now eff he hRel heff
      (fun _ _ hc => by simp [he] at hc) rfl rfl
      (fun cs hreads hrows => by
        obtain ⟨hnt, hnl⟩ := hno_match cs hreads hrows
        exact ⟨hloc_eq, hacc, trivial, hnt, hnl, hclosed_ok⟩)
      (fun _ _ _ hc => by simp [he] at hc)
      (by simp [he, arr, CallsEv.below, HostEv.below, hostBelowToCalls, tookBelow, answer, hbelow_eq])
      (by simp [he, CallsEv.above, HostEv.above, tookAbove, answer])
      (by simp [he, CallsEv.up, HostEv.up, ups, answer])
      (by simp [he, CallsEv.down, HostEv.down, downs, answer])
    have hRel2 := tcpTopRel_of_owed_view_eq (s := s1) (by rw [hs2_view, ho0]) (hs2_st.trans hos0) (hs2_len.trans hol0)
      (hs2_key.trans hk0) (hs2_turn.trans ht0) (hs2_rep.trans hrep0) (hs2_adv.trans hadv0)
      (hs2_dm.trans hdm0) (hs2_da.trans hda0)
      hs2_clk (by rw [hs2_rows]; exact hcnt0) (fun j => by rw [hs2_rows]; exact hrow0_eq j) hRel1
    exact ⟨s2, [.host he], harr, htake_ok, hRel2, hAt, hOT⟩
  | false =>
    have hrep_ne : rep ≠ .None := by
      cases ha : seg.header.flags.ack with
      | true => rw [hrf_ack hrst ha]; simp
      | false => obtain ⟨a, heq, -⟩ := hrf_noack hrst ha; rw [heq]; simp
    obtain ⟨hs2_len, hs2_old, item, hs2_new, hitem_ends, hitem_tos, hitem_hop, -, -, -, hitem_rep⟩ := hs2_some hrep_ne
    have hitem_pair : endsToPair item.ends = arr.pair := by
      rw [hitem_ends, hpair_eq]
      cases srcA with
      | V4 a =>
        cases dstA with
        | V4 b =>
          simp only [network_of, lift, bind_ok, ok.injEq, Option.some.injEq] at hnet_of
          subst hnet_of; simp only [endsToPair, hen, hel, her, tcpToAddr]
        | V6 _ => simp [network_of] at hnet_of
      | V6 a =>
        cases dstA with
        | V4 _ => simp [network_of] at hnet_of
        | V6 b =>
          simp only [network_of, lift, bind_ok, ok.injEq, Option.some.injEq] at hnet_of
          subst hnet_of; simp only [endsToPair, hen, hel, her, tcpToAddr]
    have hnet_arr : HostForm.network arr.pair = some (netSwap (netOf net)) := by
      rw [hpair_eq]; exact hnet_pair _ _
    obtain ⟨r_seg, bs, hrep_ok, hmatch, hsp, hdp, hsq, hak, hfl, -, -⟩ :=
      build_owed_reset_seg arr (netSwap (netOf net)) item hnet_arr hitem_pair hitem_tos hitem_hop
    have hrst_ok : TcpProtoSpec.RstFormOk arr.seg r_seg :=
      rstFormOk_of_reset_for sg seg rep item r_seg (by rw [hseg_hdr, gseq]) (by rw [hseg_hdr, gack])
        (by rw [hseg_hdr, gfl]) hseg_data_len hseg_txt_lt hrst hrep
        (by cases rep <;> exact hitem_rep) hsp hdp hsq hak hfl
    let s2_base : Tcp M Bf Rn Rw Ow := { s2 with rows := s.rows }
    have heq2 : TcpRowsEquiv mem s2 s2_base :=
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by rw [hs2_rows]; exact hcnt0,
       fun j => by rw [hs2_rows]; exact hrow0_eq j, rfl⟩
    let ev : CallsEv Msg := .closedOwe t arr r_seg bs
    let he : HostEv Msg := .closed t arr (some (r_seg, bs))
    have hclosed_ok : TcpProtoSpec.ClosedOk arr.arrival (some r_seg) := by
      rw [TcpProtoSpec.ClosedOk, hdisc_false, notGroup]
      simp only [HostForm.Arriving.arrival, arr, hrst, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
      exact ⟨r_seg, rfl, hrst_ok⟩
    obtain ⟨hRel_base, hAt, hOT⟩ := step_host_reply_owe
      (s' := s2_base) (xs := .below (.Upward (.Transport proto dg)) :: answer .Done)
      now eff ev he arr r_seg bs item hRel heff
      rfl (fun _ _ hc => by simp [he] at hc) rfl rfl (fun _ => rfl) (fun _ => rfl)
      (fun _ _ hc => by simp [ev] at hc)
      (fun cs hreads hrows => by
        obtain ⟨hnt, hnl⟩ := hno_match cs hreads hrows
        exact ⟨hloc_eq, hacc, hrep_ok, hnt, hnl, hclosed_ok⟩)
      (fun _ _ _ hc => by simp [he] at hc)
      (by simp [ev, arr, CallsEv.below, tookBelow, answer, hbelow_eq])
      (by simp [ev, CallsEv.above, tookAbove, answer])
      (by simp [ev, CallsEv.up, ups, answer])
      (by simp [ev, CallsEv.down, downs, answer])
      rfl (hs2_key.trans hk0) (hs2_turn.trans ht0)
      (hs2_rep.trans hrep0) (hs2_adv.trans hadv0) (hs2_dm.trans hdm0)
      (hs2_da.trans hda0) hs2_clk (hs2_st.trans hos0)
      (by rw [hs2_cap, ho0]) (by rw [hs2_len, hol0]) hlt_cap
      (fun k hk => by
        have h1 := hs2_old k (by rw [hol0]; exact hk)
        rwa [ho0, hos0] at h1)
      (by rwa [ho0, hos0, hol0] at hs2_new)
      hmatch
    have hRel2 := tcpTopRel_of_rowsEquiv heq2 hRel_base
    exact ⟨s2, [ev], harr, htake_ok, hRel2, hAt, hOT⟩

/-! ## Complete `ArriveObl` for `Listen` non-SYN (`RST`, `ACK`, or non-`SYN`) -/

private theorem has_ok (flags flag : U8) :
    ∃ b : Bool, arrive.has flags flag = ok b ∧
      (b = true ↔ (flags &&& flag) ≠ 0#u8) ∧
      (b = false ↔ (flags &&& flag) = 0#u8) := by
  unfold arrive.has
  simp only [lift, bind_ok]
  refine ⟨((flags &&& flag) != 0#u8), rfl, ?_, ?_⟩ <;> simp

private theorem flag_test_iff (flags flag : U8) (k : Nat) (hfk : flag.val = 2 ^ k) (_hk : k < 8) :
    ((flags &&& flag) != 0#u8) = true ↔ flags.val.testBit k = true := by
  simp only [bne_iff_ne, ne_eq]
  constructor
  · intro hne
    by_contra hf
    apply hne
    apply UScalar.eq_of_val_eq
    simp only [UScalar.val_and, hfk, UScalar.ofNatCore_val_eq]
    apply Nat.eq_of_testBit_eq; intro j
    rw [Nat.testBit_and, Nat.testBit_two_pow, Nat.zero_testBit]
    by_cases hkj : k = j
    · subst hkj; simp_all
    · simp [hkj]
  · intro ht heq
    have hv := congrArg (fun x : U8 => x.val.testBit k) heq
    simp only [UScalar.val_and, hfk, Nat.testBit_and, Nat.testBit_two_pow_self, Bool.and_true,
      UScalar.ofNatCore_val_eq, Nat.zero_testBit] at hv
    rw [ht] at hv; cases hv

theorem arrive_transport_listen_non_syn {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    (srcA dstA : fictionet_core.addresses.Address)
    (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8) (syns : Syns) (ce : Bool)
    (segIn : TcpProtoSpec.SegmentIn)
    (decoded : fictionet_proto_tcp.segment.Decoded) (seg : TcpProtoSpec.Segment)
    (at_ : Usize) (row : conn.Conn Bf Rn)
    (hRel : TcpTopRel mem laws config key s l h)
    (hnet_of : network_of srcA dstA = ok (some net))
    (hdec : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (hsyns : syns_of dg = ok syns)
    (hign : syn_ignored decoded.fields.flags syns net = ok false)
    (hfind : Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port = ok (some at_))
    (hslot : SlotSome mem s at_ row)
    (hlis : row.state = .Listen)
    (hnon_syn : seg.header.flags.rst = true ∨ seg.header.flags.ack = true ∨ seg.header.flags.syn = false)
    (hnot_full : (seg.header.flags.rst = false ∧ seg.header.flags.ack = true) →
      s.owed_len.val < ((owedLaw laws).view s.owed).length)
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
    (hbytes_eq : segIn.bytes = tcpOcts bytes.val)
    (hloc_eq : segIn.ip.localAddress = tcpToAddr dstA)
    (hnot_broadcast : segIn.facts.broadcastDestination = false)
    (hbcast_eq : segIn.facts.broadcastDestination =
      (dg.directed_broadcast ||
        (match dg.link with | .Unicast => false | _ => true) ||
        (netSwap (netOf net)).localGroup))
    (hsrcv_eq : segIn.facts.sourceValid =
      (!dg.source_directed_broadcast &&
        !dg.source_anycast &&
        !(netSwap (netOf net)).remoteGroup))
    (hnet_pair : ∀ sp dp : UInt16,
      HostForm.network ⟨⟨tcpToAddr dstA, dp⟩, ⟨tcpToAddr srcA, sp⟩⟩ =
        some (netSwap (netOf net)))
    (hbelow_eq : tcpReading.below (downs h) (.record (.Upward (.Transport proto dg))) =
      .host (.segment (tcpToAddr srcA) (tcpToAddr dstA) segIn))
    (htake_arr : ∀ (r : Arrived) (s' : Tcp M Bf Rn Rw Ow),
      (if ce then Tcp.take_with_ce mem s net bytes syns true now
       else Tcp.take mem s net bytes syns now) = ok (r, s') →
      (tcpTakes mem).arrive s now (.Upward (.Transport proto dg)) = ok (.Done, s')) :
    ArriveObl mem laws config key s l h now (.Upward (.Transport proto dg)) := by
  have hnot_est : ∀ j rj,
      Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port = ok (some j) →
      SlotSome mem s j rj → rj.state ≠ .Established := by
    intro j rj hf hsj
    rw [hfind] at hf; obtain rfl := Option.some.inj (ok_inj hf)
    obtain ⟨_, _, _, hr1⟩ := hslot; obtain ⟨_, _, _, hr2⟩ := hsj
    rw [hr1] at hr2; obtain rfl := Option.some.inj (ok_inj hr2)
    rw [hlis]; intro hc; cases hc
  obtain ⟨eff, s0, hclk, heq0, htk_eq⟩ := take_eq_take_general_of_phase1 now net bytes syns ce
    decoded seg hRel hnot_est hrec_raw hseg_hdr
  obtain ⟨eff', hclk', heff, -, -⟩ := TcpLayerStepClock.step_clock_spec mem s now
  rw [hclk] at hclk'; obtain ⟨rfl, -⟩ := Prod.mk.inj (ok_inj hclk')
  let s1 : Tcp M Bf Rn Rw Ow := { s with clock := eff }
  obtain ⟨ho0, hos0, hol0, hk0, ht0, hp0, hb0, hrep0, hadv0, hdm0, hda0, hclk0_eq, hcnt0, hrow0_eq, hgen0⟩ := heq0
  dsimp only [s1] at ho0 hos0 hol0 hk0 ht0 hp0 hb0 hrep0 hadv0 hdm0 hda0 hclk0_eq hcnt0 hrow0_eq hgen0
  have hclk0 : Tcp.step_clock mem s0 eff = ok (eff, s0) :=
    TcpLayerStepClock.step_clock_at_clock mem hclk0_eq
  have h4do : 4 * decoded.fields.data_offset.val ≤ bytes.length := by
    have h1 := hrec_raw.2.2.2.1; rw [← hrec_raw.2.2.2.2.2.1, hseg_hdr] at h1
    simpa [Slice.length, tcpOcts] using h1
  have hdo_le : decoded.fields.data_offset.val ≤ 15 := by
    have hph := congrArg TcpProtoSpec.Header.dataOffset (hrec_raw.2.2.2.2.2.1.symm.trans hseg_hdr)
    dsimp only [TcpProtoSpec.parseHeader, TcpProtoSpec.byteAt] at hph
    have hlt : ((tcpOcts bytes.val).getD 12 0).toNat < 256 := UInt8.toNat_lt _
    omega
  obtain ⟨sg, hsg, gseq, gack, gfl, -, -, gat, gtxt, -⟩ := seg_of_spec decoded (Slice.len bytes)
    hdo_le (by simpa [Slice.len_val] using h4do)
  obtain ⟨ends, hends, hel, her, hen⟩ := ends_of_spec net decoded.fields.source_port decoded.fields.destination_port
  -- `s0` has the same `find_for = some at_` and `row` at `at_`
  obtain ⟨cs_w, hreads_w, hrows_w, hnb_w, -⟩ := hRel.witness
  obtain ⟨n_cnt, hcnt, -⟩ := hrows_w.count_ok
  have hrow_at : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows at_ = ok (some row) := by
    obtain ⟨_, _, _, hr⟩ := hslot; exact hr
  have hrow0 : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s0.rows at_ = ok (some row) := by
    rw [hrow0_eq at_]; exact hrow_at
  have hfind0 : Tcp.find_for mem s0 net decoded.fields.source_port decoded.fields.destination_port = ok (some at_) := by
    obtain ⟨res, hres, hsome, hnone⟩ := find_for_spec laws.rows s n_cnt hcnt net
      decoded.fields.source_port decoded.fields.destination_port
    rw [hfind] at hres; obtain rfl := ok_inj hres
    obtain ⟨row', hs', hm'⟩ := hsome at_ rfl
    obtain ⟨_, _, _, hr'⟩ := hs'
    rw [hrow_at] at hr'; obtain rfl := Option.some.inj (ok_inj hr')
    have hml : MatchesPeerListen row net decoded.fields.destination_port ∧
        ∀ j r', SlotSome mem s j r' → ¬ MatchesPeerConn r' net decoded.fields.source_port decoded.fields.destination_port := by
      rcases hm' with hc | hl
      · exact False.elim (by simp [MatchesPeerConn, HasFourTuple, hlis] at hc)
      · exact hl
    obtain ⟨res0, hres0, hsome0, hnone0⟩ := find_for_spec laws.rows s0 n_cnt (hcnt0.trans hcnt) net
      decoded.fields.source_port decoded.fields.destination_port
    cases res0 with
    | none =>
      exfalso
      exact (hnone0 rfl at_ row ⟨n_cnt, hcnt0.trans hcnt, by
        obtain ⟨n1, hn1, hlt1, -⟩ := hslot; rw [hcnt] at hn1; obtain rfl := ok_inj hn1; exact hlt1, hrow0⟩).2 hml.1
    | some j =>
      obtain ⟨rj, hsj0, hmj⟩ := hsome0 j rfl
      have hsj : SlotSome mem s j rj := by
        obtain ⟨n2, hn2, hj_lt, hrj⟩ := hsj0
        rw [hcnt0] at hn2; rw [hrow0_eq j] at hrj
        exact ⟨n2, hn2, hj_lt, hrj⟩
      rcases hmj with hc | ⟨hlj, -⟩
      · exact False.elim (hml.2 j rj hsj hc)
      · by_cases hja : j = at_
        · subst hja; exact hres0
        · exfalso
          have hnov := hrows_w.unique_listen j at_ rj row hja hsj hslot hlj.1 hlis (hlj.2.1.trans hml.1.2.1.symm)
          have hbd1 := hlj.2.2; have hbd2 := hml.1.2.2
          cases hrb1 : rj.bound <;> cases hrb2 : row.bound <;> cases hnn : net <;>
            simp [hrb1, hrb2, hnn, bounds_overlap] at hbd1 hbd2 hnov
          all_goals (subst hbd1; simp [hbd2] at hnov)
  -- `row.timers.wake = FAR` (from `slot_wf` for `Listen`) → `tick_row_for_take` only bumps `row.now := eff`
  have hwk_far : row.timers.wake = seq.FAR := (hrows_w.slot_wf at_ row hslot).listener hlis |>.1
  have htw_at_far : row.incarnation.tw_at_far = false :=
    (hnb_w.time_wait_only at_ row hslot (by rw [hlis]; intro h; cases h)).2
  have hrow_now_le : row.now.val ≤ eff.val :=
    Nat.le_trans (hRel.clock_inv.row_now_le at_ row hslot) (by rw [heff]; exact Nat.le_max_left _ _)
  have hi_eq : (if eff > row.now then ok eff else ok row.now) = ok eff := by
    split
    · rfl
    · congr 1; apply UScalar.eq_of_val_eq; rename_i hng; change ¬ (row.now.val < eff.val) at hng; omega
  have hwk_rch : seq.reached row.timers.wake eff = ok false := by
    unfold seq.reached; rw [hwk_far]; simp
  let row1 : conn.Conn Bf Rn := { row with now := eff }
  obtain ⟨o_mut, back, ho_mut, hmut⟩ := laws.rows.1 s0.rows at_
  rw [hrow0] at ho_mut; obtain rfl := ok_inj ho_mut
  obtain ⟨hcnt_b1, hrow_b1⟩ := laws.rows.2.1 s0.rows at_ row back hmut row1
  let s0_ticked : Tcp M Bf Rn Rw Ow := { s0 with rows := back (some row1) }
  obtain ⟨o_mut2, back2, ho_mut2, hmut2⟩ := laws.rows.1 s0_ticked.rows at_
  have ho_mut2_eq : o_mut2 = some row1 := by
    have h1 := hrow_b1 at_; simp only [↓reduceIte] at h1
    exact ok_inj (ho_mut2.symm.trans h1)
  subst ho_mut2_eq
  obtain ⟨hcnt_b2, hrow_b2⟩ := laws.rows.2.1 s0_ticked.rows at_ row1 back2 hmut2 row1
  have hcnt_b : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count (back2 (some row1)) =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s0.rows := hcnt_b2.trans hcnt_b1
  have hrow_b : ∀ j, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row (back2 (some row1)) j =
      if j = at_ then ok (some row1) else mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s0.rows j := fun j => by
    rw [hrow_b2 j]; by_cases hja : j = at_
    · simp [hja]
    · simp only [hja, ↓reduceIte]; dsimp only [s0_ticked]; rw [hrow_b1 j]; simp [hja]
  -- Replacing `.Listen` row `row` at slot `at_` with `row1 = { row with now := eff }` preserves `TcpTopRel`!
  have hrel_replace_row1 : ∀ (s_a s_b : Tcp M Bf Rn Rw Ow) (l' : List (CallsEv Msg)) (h' : List LayerEv),
      s_a.owed = s_b.owed → s_a.owed_start = s_b.owed_start → s_a.owed_len = s_b.owed_len →
      s_a.key = s_b.key → s_a.turn = s_b.turn →
      s_a.reports_owed = s_b.reports_owed → s_a.advice_owed = s_b.advice_owed →
      s_a.deferred_mask = s_b.deferred_mask → s_a.deferred_at = s_b.deferred_at →
      s_a.clock = eff → s_b.clock = eff →
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s_a.rows =
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows →
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s_b.rows =
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows →
      (∀ j, j ≠ at_ → mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s_a.rows j =
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s_b.rows j) →
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s_a.rows at_ = ok (some row1) →
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s_b.rows at_ = ok (some row) →
      s_a.generation = s_b.generation →
      TcpTopRel mem laws config key s_b l' h' →
      TcpTopRel mem laws config key s_a l' h' :=
    fun _ _ _ _ h_o h_os h_ol h_k h_t h_rep h_adv h_dm h_da h_ca h_cb h_cnta h_cntb h_rne h_rat_a h_rat_b h_g hR =>
      replace_listen_row_now_rel (hs'_gen := h_g) at_ eff row hlis
        h_o h_os h_ol h_k h_t h_rep h_adv h_dm h_da h_ca h_cb h_cnta h_cntb h_rne h_rat_a h_rat_b hR
  -- `Arriving` & `Dispatch = .listen w`
  let arr : HostForm.Arriving :=
    { source := tcpToAddr srcA, destination := tcpToAddr dstA, s := segIn, seg := seg }
  have hrec_sw := received_swap (netOf net) (tcpOcts bytes.val) (.accept seg) hrec_raw
  have hacc : arr.Accepted := ⟨netSwap (netOf net), hnet_pair _ _, by rwa [hbytes_eq]⟩
  obtain ⟨syns', hsyns', hign_rfc⟩ := TcpLayerHost.syn_ignored_rfc dg net sg.flags seg (by rw [hseg_hdr, gfl])
  rw [hsyns] at hsyns'; obtain rfl := ok_inj hsyns'
  rw [gfl, hign] at hign_rfc
  have hdisc_false : TcpProtoSpec.discardsSyn arr.arrival = false := by
    have h1 : TcpProtoSpec.discardsSyn
        ({ segment := seg
           broadcastDestination :=
             dg.directed_broadcast ||
               (match dg.link with | .Unicast => false | _ => true) ||
               (netSwap (netOf net)).localGroup
           sourceValid :=
             !dg.source_directed_broadcast &&
               !dg.source_anycast &&
               !(netSwap (netOf net)).remoteGroup
           sourceUnspecified := unspecifiedSource (netOf net).localAddress } : TcpProtoSpec.Arrival) = false := by
      cases net <;> exact (ok_inj hign_rfc).symm
    rw [netOf_source_of_network hnet_of] at h1
    simpa [discardsSyn, HostForm.Arriving.arrival, arr, hbcast_eq, hsrcv_eq] using h1
  have notGroup : discardsBroadcast arr.arrival = false := hnot_broadcast
  have hpair_eq : arr.pair =
      ⟨⟨tcpToAddr dstA, UInt16.ofNat decoded.fields.destination_port.val⟩,
       ⟨tcpToAddr srcA, UInt16.ofNat decoded.fields.source_port.val⟩⟩ := by
    simp [HostForm.Arriving.pair, arr, hseg_hdr]
  let nm := slotRecordId at_ row
  let w : Lookup.Awaits AddressesRoutes.Address :=
    ⟨boundToAddr row.bound, UInt16.ofNat row.ends.local_port.val, none⟩
  have hdisp_listen : ∀ cs,
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs →
      RowsInv mem laws config key s cs l →
      Lookup.Dispatch (held cs (toHostLog l)) arr.pair arr.arrival (.listen w) ∧
      Holds cs (toHostLog l) nm (.listen w) := by
    intro cs hreads hrows
    obtain ⟨n2, hn2, -⟩ := hrows.count_ok
    obtain ⟨res, hres, hsome, -⟩ := find_for_spec laws.rows s n2 hn2 net
      decoded.fields.source_port decoded.fields.destination_port
    rw [hfind] at hres; obtain rfl := ok_inj hres
    obtain ⟨row', hs', hm'⟩ := hsome at_ rfl
    obtain ⟨_, _, _, hr'⟩ := hs'
    rw [hrow_at] at hr'; obtain rfl := Option.some.inj (ok_inj hr')
    have hml : MatchesPeerListen row net decoded.fields.destination_port ∧
        ∀ j r', SlotSome mem s j r' → ¬ MatchesPeerConn r' net decoded.fields.source_port decoded.fields.destination_port := by
      rcases hm' with hc | hl
      · exact False.elim (by simp [MatchesPeerConn, HasFourTuple, hlis] at hc)
      · exact hl
    have hwtk : w.takes arr.pair := by
      rw [hpair_eq]
      exact ((matchesPeerListen_iff_takes row srcA dstA net _ _ hnet_of).mp hml.1).2
    have hnt : arr.pair ∉ (held cs (toHostLog l)).tcbs := by
      intro hmem
      obtain ⟨j, rj, hsj, hft, hpeq⟩ := (mem_held_tcbs_iff hreads hrows arr.pair).mp hmem
      rw [hpair_eq] at hpeq
      exact hml.2 j rj hsj ((matchesPeerConn_iff_endsToPair rj srcA dstA net _ _ hnet_of).mpr ⟨hft, hpeq⟩)
    have hw_mem : w ∈ (held cs (toHostLog l)).listening :=
      (mem_held_listening_iff hreads hrows w).mpr ⟨at_, row, hslot, hlis, rfl⟩
    exact ⟨⟨Bool.or_eq_false_iff.mpr ⟨notGroup, hdisc_false⟩, hnt, hw_mem, hwtk⟩, congrArg Lookup.Records.listening (recordAt_listen hreads hrows hslot hlis)⟩
  -- `reports_owed` and `advice_owed` are unchanged by ticking `row`
  have hrep_idem : (if row1.reports.pending = true then ok true else ok s0.reports_owed) = ok s0.reports_owed := by
    dsimp only [row1]
    cases hp : row.reports.pending with
    | false => rfl
    | true =>
      cases hro : s0.reports_owed with
      | true => rfl
      | false =>
        exfalso
        have := hRel.host_queue.reports_owed_sound (by rw [← hrep0, hro]) at_ row hslot
        rw [hp] at this; cases this
  -- The row's report and advice flags are already the host's.
  have hrep_b : (row.reports.pending || s0.reports_owed) = s0.reports_owed := by
    cases hp : row.reports.pending with
    | false => rfl
    | true =>
      have h1 := hrep_idem
      simp only [row1, hp, ↓reduceIte] at h1
      rw [Bool.true_or]; exact ok_inj h1
  have hadv_b : (row.retrans.negative_advice_owed || s0.advice_owed) = s0.advice_owed := by
    cases ha_adv : row.retrans.negative_advice_owed with
    | false => rfl
    | true =>
      cases hao : s0.advice_owed with
      | true => rfl
      | false =>
        exfalso
        have := hRel.host_queue.advice_owed_sound (by rw [← hadv0, hao]) at_ row hslot
        rw [ha_adv] at this; cases this
  have hnow_b : (if eff > row.now then eff else row.now) = eff := by
    split
    · rfl
    · apply UScalar.eq_of_val_eq; rename_i hng; change ¬ (row.now.val < eff.val) at hng; omega
  have htick_take : Tcp.tick_row_for_take mem s0 at_ eff = ok (false, s0_ticked) := by
    rw [TcpLayerTopHandshakeSynRecvTake.tick_row_for_take_quiet_spec mem s0 at_ eff row back hmut
      (by rw [hwk_far]; intro h0; exact Nat.lt_irrefl _ h0.2)
      (by rw [htw_at_far]; intro h0; cases h0.2)
      (by change row.state ≠ .Closed; rw [hlis]; intro h0; cases h0)]
    rw [hnow_b, hrep_b, hadv_b]
  have harr_row_listen1 : ∀ rep row',
      listen mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
        row1 s0.key decoded.options.mss decoded.options.window_scale decoded.options.sack_permitted
        sg ends eff = ok (rep, row') →
      arrive_row_with mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
        row1 s0.key decoded sg bytes net decoded.fields.source_port decoded.fields.destination_port ce eff =
        ok (rep, row') := by
    intro rep row' hl_ok
    unfold arrive_row_with
    have hng : ¬ (eff > row1.now) := by dsimp only [row1]; intro h; exact Nat.lt_irrefl _ h
    simp only [hng, ↓reduceIte, bind_ok]
    have hwk1 : seq.reached row1.timers.wake eff = ok false := hwk_rch
    rw [hwk1, bind_ok]
    simp only [Bool.false_eq_true, ↓reduceIte, bind_ok]
    have hr1_id : ({ row1 with now := row1.now } : conn.Conn Bf Rn) = row1 := rfl
    have hr1_st : row1.incarnation.state = .Listen := hlis
    rw [hr1_id, hr1_st]; dsimp only
    rw [hends, bind_ok]
    exact hl_ok
  let seg_ts_present : Bool := sg.stamps.isSome
  let seg_ts_ecr : U32 := match sg.stamps with | none => 0#u32 | some (v, _) => v
  have hsg_eta : ({ sg with stamps := sg.stamps } : arrive.Seg) = sg := rfl
  -- What `TcpLayerTopHandshakeTakeRow.take_general_listen_spec` reads.
  have hs0eta : ({ s0 with clock := eff } : Tcp M Bf Rn Rw Ow) = s0 := by rw [← hclk0_eq]
  have hclk0' : Tcp.step_clock mem s0 eff = ok (eff, { s0 with clock := eff }) := by
    rw [hs0eta]; exact hclk0
  have hfind0' : Tcp.find_for mem { s0 with clock := eff } net decoded.fields.source_port
      decoded.fields.destination_port = ok (some at_) := by
    rw [hs0eta]; exact hfind0
  have htick_take' : Tcp.tick_row_for_take mem { s0 with clock := eff } at_ eff = ok (false, s0_ticked) := by
    rw [hs0eta]; exact htick_take
  have hign_sg : syn_ignored sg.flags syns net = ok false := by rw [gfl]; exact hign
  have hmarks : TcpLayerTopHandshakeSynRecvTake.StampMarks sg seg_ts_present seg_ts_ecr := by
    cases hs : sg.stamps with
    | none => exact Or.inl ⟨hs, by simp [seg_ts_present, hs], by simp [seg_ts_ecr, hs]⟩
    | some p => exact Or.inr ⟨p.2, by simp [seg_ts_ecr, hs], by simp [seg_ts_present, hs]⟩
  have hrep_row1 : (row1.reports.pending || s0_ticked.reports_owed) = s0.reports_owed := hrep_b
  -- Flag bit bridges
  have hrst_iff : ((sg.flags &&& arrive.RST) != 0#u8) = true ↔ seg.header.flags.rst = true := by
    rw [flag_test_iff sg.flags arrive.RST 2 (by simp [arrive.RST]) (by omega), hseg_hdr, gfl]; rfl
  have hack_iff : ((sg.flags &&& arrive.ACK) != 0#u8) = true ↔ seg.header.flags.ack = true := by
    rw [flag_test_iff sg.flags arrive.ACK 4 (by simp [arrive.ACK]) (by omega), hseg_hdr, gfl]; rfl
  have hsyn_iff : ((sg.flags &&& arrive.SYN) != 0#u8) = true ↔ seg.header.flags.syn = true := by
    rw [flag_test_iff sg.flags arrive.SYN 1 (by simp [arrive.SYN]) (by omega), hseg_hdr, gfl]; rfl
  let t := (tcpHostForm config.receive_bytes key).clock l now
  -- Helper when `listen` returns `(.None, row1)` (RST = true, or RST = false ∧ ACK = false ∧ SYN = false)
  have hfinish_none : (seg.header.flags.rst = true ∨ (seg.header.flags.rst = false ∧ seg.header.flags.ack = false ∧ seg.header.flags.syn = false)) →
      ArriveObl mem laws config key s l h now (.Upward (.Transport proto dg)) := by
    intro hcase
    have hl_ok : listen mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
        row1 s0.key decoded.options.mss decoded.options.window_scale decoded.options.sack_permitted
        sg ends eff = ok (.None, row1) := by
      have hspec := listen_spec mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
        row1 s0.key decoded.options.mss decoded.options.window_scale decoded.options.sack_permitted sg ends eff
      rcases hcase with hr | ⟨hr, ha, hs⟩
      · exact hspec.1 (hrst_iff.mpr hr)
      · exact hspec.2.2.2
          (by by_contra hne; have := hrst_iff.mp (by simp [hne]); rw [hr] at this; cases this)
          (by by_contra hne; have := hack_iff.mp (by simp [hne]); rw [ha] at this; cases this)
          (by by_contra hne; have := hsyn_iff.mp (by simp [hne]); rw [hs] at this; cases this)
    have hrwor_false : Tcp.row_would_owe_reset mem s0_ticked at_ sg = ok false := by
      unfold Tcp.row_would_owe_reset
      have hrow_t : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s0_ticked.rows at_ = ok (some row1) := by
        dsimp only [s0_ticked]; rw [hrow_b1 at_]; simp
      rw [hrow_t, bind_ok]; dsimp only
      obtain ⟨br, hbr, hbr_t, hbr_f⟩ := has_ok sg.flags arrive.RST
      rw [hbr, bind_ok]
      rcases hcase with hr | ⟨hr, ha, -⟩
      · have hbt : br = true := by
          cases br with
          | true => rfl
          | false => exact absurd (hrst_iff.mpr hr) (by simp [hbr_f.mp rfl])
        simp [hbt]
      · have hbf : br = false := by
          cases br with
          | false => rfl
          | true => have := hrst_iff.mp (by simp [hbr_t.mp rfl]); rw [hr] at this; cases this
        simp only [hbf, Bool.false_eq_true, ↓reduceIte, row1, hlis]
        obtain ⟨ba, hba, hba_t, -⟩ := has_ok sg.flags arrive.ACK
        rw [hba]
        cases ba with
        | false => rfl
        | true => exfalso; have := hack_iff.mp (by simp [hba_t.mp rfl]); rw [ha] at this; cases this
    have opening : Tcp.listen_syn_would_owe_reset mem s0_ticked at_ sg decoded.options.mss =
        ok false := by
      have selected : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s0_ticked.rows at_ =
          ok (some row1) := by
        dsimp only [s0_ticked]
        rw [hrow_b1 at_]
        simp
      rw [TcpLayerTier1.listen_syn_would_owe_reset_spec mem s0_ticked at_ row1 sg
        decoded.options.mss selected hlis]
      have flags : TcpProtoSpec.Flags.ofNat sg.flags.val = seg.header.flags := by
        rw [hseg_hdr, gfl]
      rw [flags]
      rcases hcase with rst | ⟨_, _, syn⟩
      · simp [rst]
      · simp [syn]
    let s2 : Tcp M Bf Rn Rw Ow := { s0_ticked with rows := back2 (some row1), reports_owed := s0.reports_owed }
    have htake_ok : (if ce then Tcp.take_with_ce mem s net bytes syns true now
        else Tcp.take mem s net bytes syns now) = ok (.Row at_, s2) := by
      rw [htk_eq]
      have hgo := (TcpLayerTopHandshakeTakeRow.take_general_listen_spec mem laws s0 net bytes syns ce
        eff eff decoded sg at_ s0_ticked row1 back2 ends false seg_ts_present seg_ts_ecr hclk0' hdec
        hsg hign_sg hmarks hfind0' htick_take' hmut2 hlis hends (fun _ => hrwor_false) (fun _ => opening)).2
        (fun h0 => by cases h0.2) .None row1 0#u8 none (harr_row_listen1 .None row1 hl_ok)
        ⟨fun _ => ⟨rfl, rfl⟩, fun h0 => absurd hlis h0.2⟩
      rw [hgo.1 rfl, hrep_row1]
    have harr := htake_arr (.Row at_) s2 htake_ok
    let he : HostEv Msg := .listen t nm arr none
    have hlis_ok (offer : Bool) : TcpProtoSpec.ListenOk offer arr.arrival .ignore := by
      rcases hcase with hr | ⟨hr, ha, hs⟩
      · exact Or.inr (Or.inr (Or.inl hr))
      · exact Or.inr (Or.inr (Or.inr ⟨hr, ha, hs⟩))
    obtain ⟨hRel1, hAt, hOT⟩ := step_host_non_conn_with_rec
      (xs := .below (.Upward (.Transport proto dg)) :: answer .Done)
      now eff he hRel heff
      (fun _ _ hc => by simp [he] at hc) rfl rfl
      (fun cs hreads hrows => by
        obtain ⟨hd, hh⟩ := hdisp_listen cs hreads hrows
        exact ⟨hloc_eq, hacc, trivial, w, hd, hh, hlis_ok _⟩)
      (fun _ _ _ hc => by simp [he] at hc)
      (by simp [he, arr, CallsEv.below, HostEv.below, hostBelowToCalls, tookBelow, answer, hbelow_eq])
      (by simp [he, CallsEv.above, HostEv.above, tookAbove, answer])
      (by simp [he, CallsEv.up, HostEv.up, ups, answer])
      (by simp [he, CallsEv.down, HostEv.down, downs, answer])
    have hRel2 := hrel_replace_row1 s2 s1 _ _ ho0 hos0 hol0 hk0 ht0 hrep0 hadv0 hdm0 hda0 hclk0_eq rfl
      (hcnt_b.trans hcnt0) rfl
      (fun j hne => by dsimp only [s2, s1]; rw [hrow_b j]; simp [hne, hne.symm, hrow0_eq j])
      (by dsimp only [s2]; rw [hrow_b at_]; simp) hrow_at hgen0 hRel1
    exact ⟨.Done, s2, harr, trivial, Or.inl ⟨[.host he], hRel2, hAt, hOT,
      (fun h => by cases h), (fun _ h => by cases h)⟩⟩
  cases hrst : seg.header.flags.rst with
  | true => exact hfinish_none (Or.inl hrst)
  | false =>
    cases hack : seg.header.flags.ack with
    | false =>
      have hsyn : seg.header.flags.syn = false := by
        rcases hnon_syn with h1 | h1 | h1
        · rw [hrst] at h1; cases h1
        · rw [hack] at h1; cases h1
        · exact h1
      exact hfinish_none (Or.inr ⟨hrst, hack, hsyn⟩)
    | true =>
      have hlt_cap : s.owed_len.val < ((owedLaw laws).view s.owed).length := hnot_full ⟨hrst, hack⟩
      have hl_ok : listen mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
          mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
          row1 s0.key decoded.options.mss decoded.options.window_scale decoded.options.sack_permitted
          sg ends eff = ok (.Reset sg.ack, row1) :=
        (listen_spec mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
          mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
          row1 s0.key decoded.options.mss decoded.options.window_scale decoded.options.sack_permitted
          sg ends eff).2.1
          (by by_contra hne; have := hrst_iff.mp (by simp [hne]); rw [hrst] at this; cases this)
          (hack_iff.mpr hack)
      have howed_len_ne : s0_ticked.owed_len ≠ Slice.len ((owedLaw laws).view s0_ticked.owed) := by
        intro heq; have hv := congrArg UScalar.val heq
        dsimp only [s0_ticked] at hv
        rw [Slice.len_val, hol0, ho0] at hv; omega
      let s0_row : Tcp M Bf Rn Rw Ow := { s0_ticked with rows := back2 (some row1), reports_owed := s0.reports_owed }
      obtain ⟨s2, howe, hs2_rows, hs2_key, hs2_turn, hs2_prep, hs2_built, hs2_rep, hs2_adv, hs2_dm, hs2_da,
          hs2_st, hs2_cap, -, hs2_some⟩ :=
        owe_with_ts_spec laws s0_row
          (by rw [ho0]; exact hRel.clock_inv.owed_cap_pos)
          (by rw [ho0]; exact hRel.clock_inv.owed_cap_ok)
          (by rw [ho0, hos0]; exact hRel.clock_inv.owed_start_lt)
          (by rw [ho0, hol0]; exact hlt_cap)
          ends (.Reset sg.ack) 0#u8 none seg_ts_present 0#u32 seg_ts_ecr
      have hs2_clk : s2.clock = eff := (owe_with_ts_clock howe).trans hclk0_eq
      have hs2_gen : s2.generation = s.generation :=
        (TcpLayerGeneration.owe_with_ts_generation howe).trans hgen0
      obtain ⟨hs2_len, hs2_old, item, hs2_new, hitem_ends, hitem_tos, hitem_hop, -, -, -, hitem_rep⟩ :=
        hs2_some (by simp)
      have htake_ok : (if ce then Tcp.take_with_ce mem s net bytes syns true now
          else Tcp.take mem s net bytes syns now) = ok (.Row at_, s2) := by
        rw [htk_eq]
        have hgo := (TcpLayerTopHandshakeTakeRow.take_general_listen_spec mem laws s0 net bytes syns ce
          eff eff decoded sg at_ s0_ticked row1 back2 ends false seg_ts_present seg_ts_ecr hclk0' hdec
          hsg hign_sg hmarks hfind0' htick_take' hmut2 hlis hends
          (fun h0 => absurd h0 howed_len_ne) (fun h0 => absurd h0 howed_len_ne)).2
          (fun h0 => howed_len_ne h0.1) (.Reset sg.ack) row1 0#u8 none
          (harr_row_listen1 (.Reset sg.ack) row1 hl_ok)
          ⟨fun _ => ⟨rfl, rfl⟩, fun h0 => absurd hlis h0.2⟩
        have listenZero : TcpLayerTopCloseSpec.resetTimestampValue row1 = 0#u32 := by
          unfold TcpLayerTopCloseSpec.resetTimestampValue
          rw [show row1.incarnation.state = .Listen from hlis]
        exact hgo.2 s2 (fun h0 => by cases h0) (by rw [hrep_row1, listenZero]; exact howe)
      have harr := htake_arr (.Row at_) s2 htake_ok
      have hitem_pair : endsToPair item.ends = arr.pair := by
        rw [hitem_ends, hpair_eq]
        cases srcA with
        | V4 a =>
          cases dstA with
          | V4 b =>
            simp only [network_of, lift, bind_ok, ok.injEq, Option.some.injEq] at hnet_of
            subst hnet_of; simp only [endsToPair, hen, hel, her, tcpToAddr]
          | V6 _ => simp [network_of] at hnet_of
        | V6 a =>
          cases dstA with
          | V4 _ => simp [network_of] at hnet_of
          | V6 b =>
            simp only [network_of, lift, bind_ok, ok.injEq, Option.some.injEq] at hnet_of
            subst hnet_of; simp only [endsToPair, hen, hel, her, tcpToAddr]
      have hnet_arr : HostForm.network arr.pair = some (netSwap (netOf net)) := by
        rw [hpair_eq]; exact hnet_pair _ _
      obtain ⟨r_seg, bs, hrep_ok, hmatch, hsp, hdp, hsq, hak, hfl, -, -⟩ :=
        build_owed_reset_seg arr (netSwap (netOf net)) item hnet_arr hitem_pair hitem_tos hitem_hop
      have hrst_ok : TcpProtoSpec.RstFormOk arr.seg r_seg :=
        rstFormOk_of_listen_ack sg seg item r_seg (by rw [hseg_hdr, gack]) hack
          hitem_rep.1 hitem_rep.2.2 hsp hdp hsq hfl
      let s2_base : Tcp M Bf Rn Rw Ow := { s2 with rows := s.rows }
      let ev : CallsEv Msg := .listenOwe t nm arr r_seg bs
      let he : HostEv Msg := .listen t nm arr (some (r_seg, bs))
      obtain ⟨hRel_base, hAt, hOT⟩ := step_host_reply_owe
        (s' := s2_base) (xs := .below (.Upward (.Transport proto dg)) :: answer .Done)
        now eff ev he arr r_seg bs item hRel heff
        rfl (fun _ _ hc => by simp [he] at hc) rfl rfl (fun _ => rfl) (fun _ => rfl)
        (fun _ _ hc => by simp [ev] at hc)
        (fun cs hreads hrows => by
          obtain ⟨hd, hh⟩ := hdisp_listen cs hreads hrows
          exact ⟨hloc_eq, hacc, hrep_ok, w, hd, hh, ⟨hdisc_false, notGroup, hrst, Or.inl hack, hrst_ok⟩⟩)
        (fun _ _ _ hc => by simp [he] at hc)
        (by simp [ev, arr, CallsEv.below, tookBelow, answer, hbelow_eq])
        (by simp [ev, CallsEv.above, tookAbove, answer])
        (by simp [ev, CallsEv.up, ups, answer])
        (by simp [ev, CallsEv.down, downs, answer])
        rfl (hs2_key.trans hk0) (hs2_turn.trans ht0)
        (hs2_rep.trans hrep0) (hs2_adv.trans hadv0) (hs2_dm.trans hdm0)
        (hs2_da.trans hda0) hs2_clk (hs2_st.trans hos0)
        (by rw [hs2_cap, ho0]) (by rw [hs2_len, hol0]) hlt_cap
        (fun k hk => by
          have h1 := hs2_old k (by rw [hol0]; exact hk)
          rwa [ho0, hos0] at h1)
        (by rwa [ho0, hos0, hol0] at hs2_new)
        hmatch
      have hRel2 := hrel_replace_row1 s2 s2_base _ _ rfl rfl rfl rfl rfl rfl rfl rfl rfl hs2_clk hs2_clk
        (by rw [hs2_rows]; exact hcnt_b.trans hcnt0) rfl
        (fun j hne => by dsimp only [s2_base]; rw [hs2_rows, hrow_b j]; simp [hne, hne.symm, hrow0_eq j])
        (by rw [hs2_rows, hrow_b at_]; simp) hrow_at rfl hRel_base
      exact ⟨.Done, s2, harr, trivial, Or.inl ⟨[ev], hRel2, hAt, hOT,
        (fun h => by cases h), (fun _ h => by cases h)⟩⟩

/-! ## `controlOnly` from `row_would_owe_reset = true` and `ArriveObl` for `Untaken` -/

theorem controlOnly_of_row_would_owe_reset {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (srcA dstA : fictionet_core.addresses.Address)
    (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8)
    (segIn : TcpProtoSpec.SegmentIn)
    (decoded : fictionet_proto_tcp.segment.Decoded) (seg : TcpProtoSpec.Segment)
    (at_ : Usize) (sg : arrive.Seg)
    (hRel : TcpTopRel mem laws config key s l h)
    (hnet_of : network_of srcA dstA = ok (some net))
    (hsg : arrive.seg_of decoded (Slice.len bytes) = ok sg)
    (hfind : Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port = ok (some at_))
    (hrwor : Tcp.row_would_owe_reset mem s at_ sg = ok true)
    (hsyn_started : ∀ r, SlotSome mem s at_ r → r.state = .SynSent → r.send.iss.val < r.send.max.val)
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
    (hbytes_eq : segIn.bytes = tcpOcts bytes.val) :
    (tcpHostForm config.receive_bytes key).controlOnly l
      (.host (.segment (tcpToAddr srcA) (tcpToAddr dstA) segIn)) := by
  have h4do : 4 * decoded.fields.data_offset.val ≤ bytes.length := by
    have h1 := hrec_raw.2.2.2.1; rw [← hrec_raw.2.2.2.2.2.1, hseg_hdr] at h1
    simpa [Slice.length, tcpOcts] using h1
  have hdo_le : decoded.fields.data_offset.val ≤ 15 := by
    have hph := congrArg TcpProtoSpec.Header.dataOffset (hrec_raw.2.2.2.2.2.1.symm.trans hseg_hdr)
    dsimp only [TcpProtoSpec.parseHeader, TcpProtoSpec.byteAt] at hph
    have hlt : ((tcpOcts bytes.val).getD 12 0).toNat < 256 := UInt8.toNat_lt _
    omega
  obtain ⟨sg', hsg', -, -, gfl, -, -, -, -, -⟩ := seg_of_spec decoded (Slice.len bytes)
    hdo_le (by simpa [Slice.len_val] using h4do)
  rw [hsg] at hsg'; obtain rfl := ok_inj hsg'
  let cs := Classical.choose hRel.witness
  have hwit := Classical.choose_spec hRel.witness
  have hreads := hwit.1
  have hrows := hwit.2.1
  obtain ⟨n_cnt, hcnt, -⟩ := hrows.count_ok
  have hph_hdr : TcpProtoSpec.parseHeader segIn.bytes = seg.header := by
    rw [hbytes_eq]; exact hrec_raw.2.2.2.2.2.1.symm
  have hrst_iff : ((sg.flags &&& arrive.RST) != 0#u8) = true ↔ seg.header.flags.rst = true := by
    rw [flag_test_iff sg.flags arrive.RST 2 (by simp [arrive.RST]) (by omega), hseg_hdr, gfl]; rfl
  have hack_iff : ((sg.flags &&& arrive.ACK) != 0#u8) = true ↔ seg.header.flags.ack = true := by
    rw [flag_test_iff sg.flags arrive.ACK 4 (by simp [arrive.ACK]) (by omega), hseg_hdr, gfl]; rfl
  obtain ⟨res1, hres1, hsome1, -⟩ := find_for_spec laws.rows s n_cnt hcnt net
    decoded.fields.source_port decoded.fields.destination_port
  rw [hfind] at hres1; obtain rfl := ok_inj hres1
  obtain ⟨row, hslot, hmatch⟩ := hsome1 at_ rfl
  have hrow_at : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows at_ = ok (some row) := by
    obtain ⟨_, _, _, hr⟩ := hslot; exact hr
  rcases hmatch with hconn | ⟨hlis_m, hnoc⟩
  · have hf := (hrows.slot_wf at_ row hslot).connected hconn.1
    obtain ⟨inc, hlast, hrm, -⟩ := slot_tcb_inc hrows hslot hconn.1
    have huna_ok : ∀ r', mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows at_ = ok (some r') →
        r'.send.una.val < 2 ^ 62 := fun r' hr' => by
      rw [hrow_at] at hr'; obtain rfl := Option.some.inj (ok_inj hr')
      have hlim : seq.LIMIT.val = 4611686018427387904 := by simp [seq.LIMIT]
      have hmax_lt := hf.max_lt_limit
      have : row.send.una.val ≤ row.send.max.val := Nat.le_trans hf.una_le_next hf.next_le_max
      omega
    obtain ⟨b, hb, hb_t, -⟩ := row_would_owe_reset_spec mem s at_ sg huna_ok ⟨some row, hrow_at⟩
    rw [hrwor] at hb; obtain rfl := ok_inj hb
    obtain ⟨hrst0, hdisj⟩ := hb_t row hrow_at rfl
    have hrst_f : seg.header.flags.rst = false := by
      cases h1 : seg.header.flags.rst with
      | false => rfl
      | true => exfalso; have := hrst_iff.mpr h1; simp [hrst0] at this
    have hft_row : HasFourTuple row.state := hconn.1
    have hcur := current_of_active_row hreads hlast hrm
    have hpair_c := ((matchesPeerConn_iff_endsToPair row srcA dstA net _ _ hnet_of).mp hconn).2
    have hinc_pair : inc.pair =
        ⟨⟨tcpToAddr dstA, UInt16.ofNat decoded.fields.destination_port.val⟩,
         ⟨tcpToAddr srcA, UInt16.ofNat decoded.fields.source_port.val⟩⟩ := by
      rw [← hrm.pair_eq hconn.1, hpair_c]
    refine ⟨cs, hreads, Or.inr (Or.inr ⟨by rw [hph_hdr]; exact hrst_f,
      slotRecordId at_ row, hrm.in_names, inc, inc.log, hcur, hrm.not_ended,
      by rw [hinc_pair], by rw [hinc_pair],
      by rw [hinc_pair, hph_hdr, hseg_hdr], by rw [hinc_pair, hph_hdr, hseg_hdr], ?_⟩)⟩
    rcases hdisj with hcl | ⟨hlis, -⟩ | ⟨hss, hack_ne⟩ | ⟨hsr, hack_ne⟩
    · exact False.elim (by simp [HasFourTuple, hcl] at hft_row)
    · exact False.elim (by simp [HasFourTuple, hlis] at hft_row)
    · have hlt := hsyn_started row hslot hss
      have hph : phase inc.agreed inc.proto = .synSent := by
        rw [hrm.phase_eq, rowPhase, show row.state = .SynSent from hss]; simp [hlt]
      have hack_t : seg.header.flags.ack = true := hack_iff.mp (by simp [hack_ne])
      exact Or.inl ⟨Or.inl hph, by rw [hph_hdr]; exact hack_t⟩
    · have hph : phase inc.agreed inc.proto = .synReceived := by
        rw [hrm.phase_eq, rowPhase, show row.state = .SynReceived from hsr]
      have hack_t : seg.header.flags.ack = true := hack_iff.mp (by simp [hack_ne])
      exact Or.inl ⟨Or.inr (Or.inl hph), by rw [hph_hdr]; exact hack_t⟩
  · have hlis := hlis_m.1
    unfold Tcp.row_would_owe_reset at hrwor
    rw [hrow_at, bind_ok] at hrwor; dsimp only at hrwor
    obtain ⟨br, hbr, hbr_t, hbr_f⟩ := has_ok sg.flags arrive.RST
    rw [hbr, bind_ok] at hrwor
    have hbr_false : br = false := by
      cases br with
      | false => rfl
      | true => simp at hrwor
    have hrst_f : seg.header.flags.rst = false := by
      have hr0 := hbr_f.mp hbr_false
      cases h1 : seg.header.flags.rst with
      | false => rfl
      | true => exfalso; have := hrst_iff.mpr h1; simp [hr0] at this
    rw [hbr_false] at hrwor; simp only [Bool.false_eq_true, ↓reduceIte, hlis] at hrwor
    obtain ⟨ba, hba, hba_t, -⟩ := has_ok sg.flags arrive.ACK
    rw [hba] at hrwor; obtain rfl := ok_inj hrwor
    have hack_t : seg.header.flags.ack = true := hack_iff.mp (by simp [hba_t.mp rfl])
    refine ⟨cs, hreads, Or.inr (Or.inl (Or.inl ⟨by rw [hph_hdr]; exact hrst_f,
      by rw [hph_hdr]; exact hack_t, ?_, ?_⟩))⟩
    · intro p hp heqs
      obtain ⟨j, rj, hsj, hft, hpeq⟩ := (mem_held_tcbs_iff hreads hrows p).mp hp
      have hp_pair : endsToPair rj.ends =
          ⟨⟨tcpToAddr dstA, UInt16.ofNat decoded.fields.destination_port.val⟩,
           ⟨tcpToAddr srcA, UInt16.ofNat decoded.fields.source_port.val⟩⟩ := by
        rw [hpeq]
        obtain ⟨h1, h2, h3, h4⟩ := heqs
        rw [hph_hdr, hseg_hdr] at h3 h4
        cases p with
        | mk ls rs => cases ls; cases rs; simp only at h1 h2 h3 h4; subst h1 h2 h3 h4; rfl
      exact hnoc j rj hsj ((matchesPeerConn_iff_endsToPair rj srcA dstA net _ _ hnet_of).mpr ⟨hft, hp_pair⟩)
    · let w : Lookup.Awaits AddressesRoutes.Address :=
        ⟨boundToAddr row.bound, UInt16.ofNat row.ends.local_port.val, none⟩
      refine ⟨w, (mem_held_listening_iff hreads hrows w).mpr ⟨at_, row, hslot, hlis, rfl⟩, ?_, ?_⟩
      · dsimp only [w]; rw [hph_hdr, hseg_hdr, hlis_m.2.1]
      · have htk_w := ((matchesPeerListen_iff_takes row srcA dstA net
          decoded.fields.source_port decoded.fields.destination_port hnet_of).mp hlis_m).2
        unfold Lookup.Awaits.takes at htk_w
        cases ha_w : w.address with
        | none => exact Or.inl rfl
        | some a => exact Or.inr (congrArg some (htk_w.2.1 a ha_w))

/-- `arrive_transport_untaken` at a named witness `cs`: the row table and the witness
are kept (`RowsSameAt`). -/
theorem arrive_transport_untaken_with {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    (srcA dstA : fictionet_core.addresses.Address)
    (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8) (syns : Syns) (ce : Bool)
    (segIn : TcpProtoSpec.SegmentIn)
    (decoded : fictionet_proto_tcp.segment.Decoded) (seg : TcpProtoSpec.Segment)
    (hRel : TcpTopRel mem laws config key s l h)
    (hprep : 0 < s.owed_len.val → OwesPrepare (tcpTakes mem) s now)
    (hnet_of : network_of srcA dstA = ok (some net))
    (hdec : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (hign : syn_ignored decoded.fields.flags syns net = ok false)
    (hfull : s.owed_len.val = ((owedLaw laws).view s.owed).length)
    (hfind : Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port = ok none)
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
    (hbytes_eq : segIn.bytes = tcpOcts bytes.val)
    (hbelow_eq : tcpReading.below (downs h) (.record (.Upward (.Transport proto dg))) =
      .host (.segment (tcpToAddr srcA) (tcpToAddr dstA) segIn))
    (htake_arr : ∀ (r : Arrived) (s' : Tcp M Bf Rn Rw Ow),
      (if ce then Tcp.take_with_ce mem s net bytes syns true now
       else Tcp.take mem s net bytes syns now) = ok (r, s') →
      (tcpTakes mem).arrive s now (.Upward (.Transport proto dg)) = ok (.Done, s'))
    {cs : Nat → List (Inc Msg)}
    (hreads : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hrows : RowsInv mem laws config key s cs l)
    (hnb : NotBeforeInv mem laws s cs l) (hdue : DueInv mem laws s cs l) :
    TcpLayerTopArriveOver.ArriveOblOver mem config key
      (TcpLayerTopArriveOver.RowsSameAt mem laws config key s cs) s l h now
      (.Upward (.Transport proto dg)) := by
  obtain ⟨eff, s0, hclk, heq0, htk_eq⟩ := take_eq_take_general_of_phase1 now net bytes syns ce
    decoded seg hRel (fun _ _ hf _ => by rw [hfind] at hf; cases ok_inj hf) hrec_raw hseg_hdr
  obtain ⟨eff', hclk', heff, -, -⟩ := TcpLayerStepClock.step_clock_spec mem s now
  rw [hclk] at hclk'; obtain ⟨rfl, -⟩ := Prod.mk.inj (ok_inj hclk')
  let s1 : Tcp M Bf Rn Rw Ow := { s with clock := eff }
  obtain ⟨ho0, hos0, hol0, hk0, ht0, hp0, hb0, hrep0, hadv0, hdm0, hda0, hclk0_eq, hcnt0, hrow0_eq, hgen0⟩ := heq0
  dsimp only [s1] at ho0 hos0 hol0 hk0 ht0 hp0 hb0 hrep0 hadv0 hdm0 hda0 hclk0_eq hcnt0 hrow0_eq hgen0
  have heq0_full : TcpRowsEquiv mem s0 s1 :=
    ⟨ho0, hos0, hol0, hk0, ht0, hp0, hb0, hrep0, hadv0, hdm0, hda0, hclk0_eq, hcnt0, hrow0_eq, hgen0⟩
  have hclk0 : Tcp.step_clock mem s0 eff = ok (eff, s0) :=
    TcpLayerStepClock.step_clock_at_clock mem hclk0_eq
  have h4do : 4 * decoded.fields.data_offset.val ≤ bytes.length := by
    have h1 := hrec_raw.2.2.2.1; rw [← hrec_raw.2.2.2.2.2.1, hseg_hdr] at h1
    simpa [Slice.length, tcpOcts] using h1
  have hdo_le : decoded.fields.data_offset.val ≤ 15 := by
    have hph := congrArg TcpProtoSpec.Header.dataOffset (hrec_raw.2.2.2.2.2.1.symm.trans hseg_hdr)
    dsimp only [TcpProtoSpec.parseHeader, TcpProtoSpec.byteAt] at hph
    have hlt : ((tcpOcts bytes.val).getD 12 0).toNat < 256 := UInt8.toNat_lt _
    omega
  obtain ⟨sg, hsg, -, -, gfl, -, -, -, -, -⟩ := seg_of_spec decoded (Slice.len bytes)
    hdo_le (by simpa [Slice.len_val] using h4do)
  let seg_ts_present : Bool := sg.stamps.isSome
  let seg_ts_ecr : U32 := match sg.stamps with | none => 0#u32 | some (v, _) => v
  have hfull0 : s0.owed_len = Slice.len ((owedLaw laws).view s0.owed) := by
    apply UScalar.eq_of_val_eq
    rw [Slice.len_val, hol0, ho0]; exact hfull
  have howes_prep : OwesPrepare (tcpTakes mem) s now :=
    hprep (by rw [hfull]; exact hRel.clock_inv.owed_cap_pos)
  obtain ⟨n_cnt, hcnt, -⟩ := hrows.count_ok
  have hph_hdr : TcpProtoSpec.parseHeader segIn.bytes = seg.header := by
    rw [hbytes_eq]; exact hrec_raw.2.2.2.2.2.1.symm
  have hfind0 : Tcp.find_for mem s0 net decoded.fields.source_port decoded.fields.destination_port = ok none := by
    obtain ⟨res, hres, hsome, -⟩ := find_for_spec laws.rows s0 n_cnt (hcnt0.trans hcnt) net
      decoded.fields.source_port decoded.fields.destination_port
    cases res with
    | none => exact hres
    | some j =>
      exfalso
      obtain ⟨rj, hsj, hm⟩ := hsome j rfl
      obtain ⟨n2, hn2, hj_lt, hrj⟩ := hsj
      rw [hcnt0] at hn2; rw [hrow0_eq j] at hrj
      obtain ⟨res1, hres1, -, hnone1⟩ := find_for_spec laws.rows s n_cnt hcnt net
        decoded.fields.source_port decoded.fields.destination_port
      rw [hfind] at hres1; obtain rfl := ok_inj hres1
      rcases hm with hc | ⟨hl, -⟩
      · exact (hnone1 rfl j rj ⟨n2, hn2, hj_lt, hrj⟩).1 hc
      · exact (hnone1 rfl j rj ⟨n2, hn2, hj_lt, hrj⟩).2 hl
  have htk : (if ce then Tcp.take_with_ce mem s net bytes syns true now
      else Tcp.take mem s net bytes syns now) = ok (.Untaken, s0) := by
    rw [htk_eq]; unfold Tcp.take_general
    rw [hclk0, bind_ok]; simp only [uncurry_apply_pair]
    rw [hdec, bind_ok]; dsimp only
    have hign_sg : syn_ignored sg.flags syns net = ok false := by rw [gfl]; exact hign
    rw [hsg, bind_ok, hign_sg, bind_ok]; simp only [Bool.false_eq_true, ↓reduceIte]
    apply bind_ok_congr (a := (sg.stamps, seg_ts_present, seg_ts_ecr))
    · cases hs : sg.stamps with
      | none => simp [seg_ts_present, seg_ts_ecr, hs]
      | some p => rcases p with ⟨v, e⟩; simp [seg_ts_present, seg_ts_ecr, hs]
    · simp only [uncurry_apply_pair]
      rw [hfind0, bind_ok]; dsimp only
      rw [(owedLaw laws).as_ref, bind_ok]; simp only [hfull0, ↓reduceIte]
  have hctrl : (tcpHostForm config.receive_bytes key).controlOnly l
      (tcpReading.below (downs h) (.record (.Upward (.Transport proto dg)))) := by
    rw [hbelow_eq]
    refine ⟨cs, hreads, Or.inl ?_⟩
    obtain ⟨res1, hres1, -, hnone1⟩ := find_for_spec laws.rows s n_cnt hcnt net
      decoded.fields.source_port decoded.fields.destination_port
    rw [hfind] at hres1; obtain rfl := ok_inj hres1
    constructor
    · intro p hp heqs
      obtain ⟨j, rj, hsj, hft, hpeq⟩ := (mem_held_tcbs_iff hreads hrows p).mp hp
      have hp_pair : endsToPair rj.ends =
          ⟨⟨tcpToAddr dstA, UInt16.ofNat decoded.fields.destination_port.val⟩,
           ⟨tcpToAddr srcA, UInt16.ofNat decoded.fields.source_port.val⟩⟩ := by
        rw [hpeq]
        obtain ⟨h1, h2, h3, h4⟩ := heqs
        rw [hph_hdr, hseg_hdr] at h3 h4
        cases p with
        | mk ls rs => cases ls; cases rs; simp only at h1 h2 h3 h4; subst h1 h2 h3 h4; rfl
      exact (hnone1 rfl j rj hsj).1
        ((matchesPeerConn_iff_endsToPair rj srcA dstA net _ _ hnet_of).mpr ⟨hft, hp_pair⟩)
    · intro w hw heqs
      obtain ⟨j, rj, hsj, hlis, hweq⟩ := (mem_held_listening_iff hreads hrows w).mp hw
      obtain ⟨hp_w, ha_w⟩ := heqs
      rw [hph_hdr, hseg_hdr] at hp_w
      have htk_w : (⟨boundToAddr rj.bound, UInt16.ofNat rj.ends.local_port.val, none⟩ :
          Lookup.Awaits AddressesRoutes.Address).takes
          ⟨⟨tcpToAddr dstA, UInt16.ofNat decoded.fields.destination_port.val⟩,
           ⟨tcpToAddr srcA, UInt16.ofNat decoded.fields.source_port.val⟩⟩ := by
        unfold Lookup.Awaits.takes
        rw [hweq]
        refine ⟨hp_w, fun a ha => ?_, fun _ h => by rw [← hweq] at h; cases h⟩
        rcases ha_w with hnone_w | hsome_w
        · rw [hnone_w] at ha; cases ha
        · rw [hsome_w] at ha; exact (Option.some.inj ha).symm
      exact (hnone1 rfl j rj hsj).2
        ((matchesPeerListen_iff_takes rj srcA dstA net _ _ hnet_of).mpr ⟨hlis, htk_w⟩)
  have harr := htake_arr .Untaken s0 htk
  let t := (tcpHostForm config.receive_bytes key).clock l now
  let ev : CallsEv Msg := .clockTick t
  obtain ⟨hRel1, hAt, hOT, hreads1, hrows1, hnb1, hdue1⟩ := step_noop_event_with
    (xs := [.offered (.Upward (.Transport proto dg))]) now eff ev hRel heff
    rfl rfl (fun _ => rfl) (fun _ => rfl) (fun _ _ hc => by simp [ev] at hc)
    (unmatchedIcmpOk_append hRel.kept.allowed.2.2.2.2.1 (by simp [ev]))
    (by simp [ev, CallsEv.below, tookBelow])
    (by simp [ev, CallsEv.above, tookAbove])
    (by simp [ev, CallsEv.up, ups])
    (by simp [ev, CallsEv.down, downs]) hreads hrows hnb hdue
  obtain ⟨hRel0, hrows0, hnb0, hdue0⟩ :=
    tcpTopRel_of_rowsEquiv_with heq0_full hRel1 hrows1 hnb1 hdue1
  exact ⟨.Done, s0, harr, trivial, Or.inr ⟨rfl, howes_prep, hctrl, [ev],
    ⟨hRel0, hcnt0, hrow0_eq, hreads1, hrows0, hnb0, hdue0⟩, hAt, hOT⟩⟩

#print axioms arrive_transport_untaken_with

end TcpLayerTopHandshakeArriveDispatch
