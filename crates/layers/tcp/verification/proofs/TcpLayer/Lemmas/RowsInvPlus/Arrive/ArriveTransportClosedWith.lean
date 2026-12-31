import TcpLayer.Lemmas.RowsInvPlus.Arrive.WaitReceipt
import TcpLayer.Lemmas.Handshake.Cookie.Stash.RouteNone
import TcpLayer.Effect.Tcp.StepClock
import TcpLayer.Effect.Tcp.TakeGeneral
import TcpLayer.Effect.Tcp.OweWithTs
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Arrive.Over
import TcpLayer.Lemmas.Cookie.OverflowNone
import TcpLayer.Lemmas.Handshake.Arrive.Base.ArriveTransportGroup
import TcpLayer.Lemmas.Handshake.Arrive.Dispatch.ArriveTransportUntakenWith
import TcpLayer.Lemmas.Handshake.Arrive.Dispatch.ReplaceListenRowNowRel
import TcpLayer.Lemmas.Handshake.RowSpecs.CallSetRefused
import TcpLayer.Lemmas.Handshake.Specs.RowMatchesIncOfToHostLogEq
import TcpLayer.Lemmas.RowsInvPlus.Arrive.ArriveOblRecordsOfRowsSame
import TcpLayer.Lemmas.RowsInvPlus.Arrive.ObserveListenerIgnoredSegmentWith
import TcpLayer.Lemmas.RowsInvPlus.Arrive.ReplaceListenRowNowWith
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple

/-! # An unmatched segment answered as CLOSED, at a named witness

The first lookup found no row, the owed ring has room, and `cookie_overflow`
on the clocked host answers nothing (`OverflowNone`, at any cookie key): the
take reaches `.Closed`, the reset (if any) goes on the owed ring, and the row
table and the witness `cs` are kept (`RowsSameAt`).

The take is the arrival at the device MTU (`take_with_mtu` at `s.device_mtu`),
the general path at that MTU on a host whose rows read as the clocked host's
(`take_with_mtu_route_none`); `arrive_transport_closed_general` states that
general path from such a host `s0`.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTopHandshakeSpecs TcpLayerTopHandshakeRowSpecs TcpLayerTopHandshakeConnSpecs
open TcpLayerTopHandshakeHostSpecs TcpLayerTopHandshakeArriveBase
open TcpLayerTopHandshakeArriveDispatch
open TcpLayerTopRowsInvPlus TcpLayerTopArriveOver
open TcpLayerScoreboard (ok_inj bind_ok_inv ok_of_spec)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopRowsInvPlusArrive

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}
variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : TcpHostConfig} {key : Std.Array U8 32#usize}

/-- `arrive_transport_closed_with` on the general path at the device MTU, from a host `s0`
whose rows read as the clocked host's: the take there and the relation. -/
theorem arrive_transport_closed_general {s s0 : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
    {h : List LayerEv}
    (now eff : U64) (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    (srcA dstA : fictionet_core.addresses.Address)
    (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8) (syns : Syns) (ce : Bool)
    (segIn : TcpProtoSpec.SegmentIn)
    (decoded : fictionet_proto_tcp.segment.Decoded) (seg : TcpProtoSpec.Segment)
    (hRel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (hclk : Tcp.step_clock mem s now = ok (eff, { s with clock := eff }))
    (heq0 : TcpRowsEquiv mem s0 { s with clock := eff })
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
      ((match dg.delivery with | .Unicast => false | _ => true) ||
        (netSwap (netOf net)).localGroup))
    (hsrcv_eq : segIn.facts.sourceValid =
      ((match dg.source_class with | .Broadcast | .Anycast => false | _ => true) &&
        !(netSwap (netOf net)).remoteGroup))
    (hnet_pair : ∀ sp dp : UInt16,
      HostForm.network ⟨⟨tcpToAddr dstA, dp⟩, ⟨tcpToAddr srcA, sp⟩⟩ =
        some (netSwap (netOf net)))
    (hbelow_eq : tcpReading.below (downs h) (.record (.Upward (.Transport proto dg))) =
      .host (.segment (tcpToAddr srcA) (tcpToAddr dstA) segIn))
    (hnone : TcpLayerCookieCongr.OverflowNone mem s now net decoded bytes deviceMtu)
    {cs : Nat → List (Inc Msg)}
    (hreads : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (hrows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (hnb : NotBeforeInv deviceMtu mem laws s cs l) (hdue : DueInv deviceMtu mem laws s cs l) :

    let form := tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)
    ∃ next events,
      Tcp.take_general_with_mtu mem s0 net bytes syns ce eff deviceMtu = ok (.Closed, next) ∧
      RowsSameAt mem laws config key cookieKey deviceMtu s cs next (l ++ events)
        (h ++ [.below (.Upward (.Transport proto dg))]) ∧
      form.At (form.clock l now) events ∧
      OnTime form l events (form.clock l now) (form.clock l now) := by
  obtain ⟨eff', hclk', heff, -, -⟩ := TcpLayerStepClock.step_clock_spec mem s now
  rw [hclk] at hclk'; obtain ⟨rfl, -⟩ := Prod.mk.inj (ok_inj hclk')
  let s1 : Tcp M Bf Rn Rw Ow := { s with clock := eff }
  have heq0_full := heq0
  obtain ⟨ho0, hos0, hol0, hk0, ht0, hp0, hb0, hrep0, hadv0, hdm0, hda0, hclk0_eq, hcnt0, hrow0_eq, hgen0, hck0, ⟨-, ham0, hdev0, -⟩⟩ := heq0
  dsimp only [s1] at ho0 hos0 hol0 hk0 ht0 hp0 hb0 hrep0 hadv0 hdm0 hda0 hclk0_eq hcnt0 hrow0_eq hgen0 hck0 ham0
  have hclk0 : Tcp.step_clock mem s0 eff = ok (eff, s0) := TcpLayerStepClock.step_clock_at_clock mem hclk0_eq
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
    rw [List.length_drop, hph]; simp only [tcpOcts, List.length_map, Slice.length]
  have hseg_txt_lt : sg.text.val < 4294967296 := by
    have hmax := hrec_raw.2.1
    have hmax_le : TcpProtoSpec.maxSegmentLen (netOf net) ≤ 65535 := by
      cases net <;> simp [netOf, TcpProtoSpec.maxSegmentLen]
    simp only [tcpOcts, List.length_map] at hmax
    rw [gtxt, Slice.len_val, Slice.length]; omega
  obtain ⟨ends, hends, hel, her, hen⟩ := ends_of_spec net decoded.fields.source_port decoded.fields.destination_port
  obtain ⟨rep, hrep, hrf_rst, hrf_ack, hrf_noack⟩ :=
    TcpLayerDispatch.reset_for_spec sg seg (by rw [hseg_hdr, gseq]) (by rw [hseg_hdr, gfl])
      hseg_data_len hseg_txt_lt
  have hfind0 : Tcp.find_for mem s0 net decoded.fields.source_port decoded.fields.destination_port = ok none := by
    obtain ⟨n_cnt, hcnt, -⟩ := hrows.count_ok
    obtain ⟨res, hres, hsome, -⟩ := find_for_spec laws.rows s0 n_cnt (hcnt0.trans hcnt) net
      decoded.fields.source_port decoded.fields.destination_port
    cases res with
    | none => exact hres
    | some j =>
      exfalso
      obtain ⟨rj, ⟨n2, hn2, hj_lt, hrj⟩, hm⟩ := hsome j rfl
      rw [hcnt0] at hn2; rw [hrow0_eq j] at hrj
      obtain ⟨res1, hres1, -, hnone1⟩ := find_for_spec laws.rows s n_cnt hcnt net
        decoded.fields.source_port decoded.fields.destination_port
      rw [hfind] at hres1; obtain rfl := ok_inj hres1
      have hno := hnone1 rfl j rj ⟨n2, hn2, hj_lt, hrj⟩
      rcases hm with hc | ⟨hl, -⟩
      · exact hno.1 hc
      · exact hno.2 hl
  have howed_len_ne : s0.owed_len ≠ Slice.len ((owedLaw laws).view s0.owed) := by
    intro heq; have hv := congrArg UScalar.val heq
    rw [Slice.len_val, hol0, ho0] at hv; omega
  obtain ⟨s2, howe, hs2_rows, hs2_key, hs2_turn, hs2_prep, hs2_built, hs2_rep, hs2_adv, hs2_dm, hs2_da,
      hs2_st, hs2_cap, hs2_none, hs2_some⟩ :=
    owe_with_ts_spec laws s0
      (by rw [ho0]; exact hRel.clock_inv.owed_cap_pos)
      (by rw [ho0]; exact hRel.clock_inv.owed_cap_ok)
      (by rw [ho0, hos0]; exact hRel.clock_inv.owed_start_lt)
      (by rw [ho0, hol0]; exact hlt_cap)
      ends rep 0#u8 none sg.stamps.isSome 0#u32 (TcpLayerTakeGeneral.stampEcr sg)
      (TcpEffect.reset_for_not_advise hrep)
  have hs2_clk : s2.clock = eff := (owe_with_ts_clock howe).trans hclk0_eq
  have hs2_gen : s2.generation = s.generation :=
    (TcpLayerGeneration.owe_with_ts_generation howe).trans hgen0
  have htake_ok : Tcp.take_general_with_mtu mem s0 net bytes syns ce eff deviceMtu = ok (.Closed, s2) := by
    have hign_sg : syn_ignored sg.flags syns net = ok false := by rw [gfl]; exact hign
    exact TcpLayerTakeGeneral.of_run_with_mtu mem (.kept hclk0 hdec hsg hign_sg
      (.closed hfind0 (hnone eff s0 sg hclk heq0_full hsg) ((owedLaw laws).as_ref _) howed_len_ne hends hrep howe))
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
             (match dg.delivery with | .Unicast => false | _ => true) ||
               (netSwap (netOf net)).localGroup
           sourceValid :=
             (match dg.source_class with | .Broadcast | .Anycast => false | _ => true) &&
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
  have hno_match : ∀ cs0,
      HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs0 (tcpCookieTags cookieKey) →
      RowsInv mem laws config key cookieKey deviceMtu s cs0 l →
      arr.pair ∉ (held cs0 (toHostLog l)).tcbs ∧
      ∀ w ∈ (held cs0 (toHostLog l)).listening, ¬ w.takes arr.pair := by
    intro cs0 hreads0 hrows0
    obtain ⟨n_cnt, hcnt, -⟩ := hrows0.count_ok
    obtain ⟨res, hres, -, hnone⟩ := find_for_spec laws.rows s n_cnt hcnt net
      decoded.fields.source_port decoded.fields.destination_port
    rw [hfind] at hres; obtain rfl := ok_inj hres
    constructor
    · intro hmem
      obtain ⟨j, rj, hsj, hft, hpeq⟩ := (mem_held_tcbs_iff hreads0 hrows0 arr.pair).mp hmem
      rw [hpair_eq] at hpeq
      exact (hnone rfl j rj hsj).1
        ((matchesPeerConn_iff_endsToPair rj srcA dstA net _ _ hnet_of).mpr ⟨hft, hpeq⟩)
    · intro w hw htk
      obtain ⟨j, rj, hsj, hlis, hweq⟩ := (mem_held_listening_iff hreads0 hrows0 w).mp hw
      rw [← hweq, hpair_eq] at htk
      exact (hnone rfl j rj hsj).2
        ((matchesPeerListen_iff_takes rj srcA dstA net _ _ hnet_of).mpr ⟨hlis, htk⟩)
  let t := (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now
  have hcnt2 : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s2.rows =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows := by rw [hs2_rows]; exact hcnt0
  have hrow2 : ∀ j, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s2.rows j =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j := fun j => by
    rw [hs2_rows]; exact hrow0_eq j
  cases hrst : seg.header.flags.rst with
  | true =>
    have hrep_none : rep = .None := hrf_rst hrst
    subst hrep_none
    obtain ⟨hs2_len, hs2_view⟩ := hs2_none rfl
    let he : HostEv Msg := .closed t arr none
    have hclosed_ok : TcpProtoSpec.ClosedOk arr.arrival none := by
      simp [TcpProtoSpec.ClosedOk, HostForm.Arriving.arrival, arr, hrst]
    obtain ⟨hRel1, hAt, hOT, hreads1, hrows1, hnb1, hdue1⟩ := step_host_non_conn_with_rec_with
      (xs := .below (.Upward (.Transport proto dg)) :: answer .Done)
      now eff he hRel heff
      (fun _ _ hc => by simp [he] at hc) rfl rfl
      (fun cs0 hreads0 hrows0 => by
        obtain ⟨hnt, hnl⟩ := hno_match cs0 hreads0 hrows0
        exact ⟨hloc_eq, hacc, trivial, hnt, hnl, hclosed_ok⟩)
      (fun _ _ _ hc => by simp [he] at hc)
      (by simp [he, arr, CallsEv.below, HostEv.below, hostBelowToCalls, tookBelow, answer, hbelow_eq])
      (by simp [he, CallsEv.above, HostEv.above, tookAbove, answer])
      (by simp [he, CallsEv.up, HostEv.up, ups, answer])
      (by simp [he, CallsEv.down, HostEv.down, downs, answer])
      hreads hrows hnb hdue
    obtain ⟨hRel2, hrows2, hnb2, hdue2⟩ := tcpTopRel_of_owed_view_eq_with (s := s1)
      (hs'_ck := by obtain ⟨_, _, _, h⟩ := TcpEffect.owe_with_ts_frame mem howe; rw [h]; exact hck0) (hs'_am := by obtain ⟨_, _, _, h⟩ := TcpEffect.owe_with_ts_frame mem howe; rw [h]; exact ham0) (hs'_dev := by obtain ⟨_, _, _, h⟩ := TcpEffect.owe_with_ts_frame mem howe; rw [h]; exact hdev0)
      (by rw [hs2_view, ho0]) (hs2_st.trans hos0) (hs2_len.trans hol0)
      (hs2_key.trans hk0) (hs2_turn.trans ht0) (hs2_rep.trans hrep0) (hs2_adv.trans hadv0)
      (hs2_dm.trans hdm0) (hs2_da.trans hda0)
      hs2_clk hcnt2 hrow2 hRel1 hrows1 hnb1 hdue1
    exact ⟨s2, [.host he], htake_ok,
      ⟨hRel2, hcnt2, hrow2, hreads1, hrows2, hnb2, hdue2⟩, hAt, hOT⟩
  | false =>
    have hrep_ne : rep ≠ .None := by
      cases ha : seg.header.flags.ack with
      | true => rw [hrf_ack hrst ha]; simp
      | false => obtain ⟨a, heq, -⟩ := hrf_noack hrst ha; rw [heq]; simp
    obtain ⟨hs2_len, hs2_old, item, hs2_new, hitem_ends, hitem_tos, hitem_hop, -, -, -, hitem_rep⟩ := hs2_some hrep_ne
    have hitem_mss : item.syn_mss = 0#u16 :=
      owe_with_ts_item_syn_mss laws (by rw [ho0]; exact hRel.clock_inv.owed_cap_pos)
        (by rw [ho0]; exact hRel.clock_inv.owed_cap_ok) (by rw [ho0, hos0]; exact hRel.clock_inv.owed_start_lt)
        (by rw [ho0, hol0]; exact hlt_cap) howe hrep_ne hs2_new (by
          cases ha : seg.header.flags.ack with
          | true => rw [hrf_ack hrst ha]; simp
          | false => obtain ⟨a, heq, -⟩ := hrf_noack hrst ha; rw [heq]; simp)
    have hs2_ck : s2.cookies = s.cookies := by
      obtain ⟨_, _, _, h⟩ := TcpEffect.owe_with_ts_frame mem howe; rw [h]; exact hck0
    have hs2_am : s2.cookie_ack_mtu = s.cookie_ack_mtu := by
      obtain ⟨_, _, _, h⟩ := TcpEffect.owe_with_ts_frame mem howe; rw [h]; exact ham0
    have hs2_dev : s2.device_mtu = s.device_mtu := by
      obtain ⟨_, _, _, h⟩ := TcpEffect.owe_with_ts_frame mem howe; rw [h]; exact hdev0
    have hitem_pair : endsToPair item.ends = arr.pair := by
      rw [hitem_ends, hpair_eq]
      cases srcA with
      | V4 a =>
        cases dstA with
        | V4 b =>
          simp only [TcpEffect.network_of_eq, lift, bind_ok, ok.injEq, Option.some.injEq] at hnet_of
          subst hnet_of; simp only [endsToPair, hen, hel, her, tcpToAddr]
        | V6 _ => simp [TcpEffect.network_of_eq] at hnet_of
      | V6 a =>
        cases dstA with
        | V4 _ => simp [TcpEffect.network_of_eq] at hnet_of
        | V6 b =>
          simp only [TcpEffect.network_of_eq, lift, bind_ok, ok.injEq, Option.some.injEq] at hnet_of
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
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hcnt2, hrow2, rfl, rfl, rfl, rfl, rfl, rfl⟩
    let ev : CallsEv Msg := .closedOwe t arr r_seg bs
    let he : HostEv Msg := .closed t arr (some (r_seg, bs))
    have hclosed_ok : TcpProtoSpec.ClosedOk arr.arrival (some r_seg) := by
      rw [TcpProtoSpec.ClosedOk, hdisc_false, notGroup]
      simp only [HostForm.Arriving.arrival, arr, hrst, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
      exact ⟨r_seg, rfl, hrst_ok⟩
    obtain ⟨hRel_base, hAt, hOT, hreads1, hrows_base, hnb_base, hdue_base⟩ := step_host_reply_owe_with
      (s' := s2_base) (xs := .below (.Upward (.Transport proto dg)) :: answer .Done)
      now eff ev he arr r_seg bs item hRel heff
      rfl (fun _ _ hc => by simp [he] at hc) rfl rfl (fun _ => rfl) (fun _ => rfl)
      (fun _ _ hc => by simp [ev] at hc)
      (fun cs0 hreads0 hrows0 => by
        obtain ⟨hnt, hnl⟩ := hno_match cs0 hreads0 hrows0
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
      hmatch hreads hrows hnb hdue
    obtain ⟨hRel2, hrows2, hnb2, hdue2⟩ := tcpTopRel_of_rowsEquiv_with heq2 hRel_base hrows_base hnb_base hdue_base
    exact ⟨s2, [ev], htake_ok,
      ⟨hRel2, hcnt2, hrow2, hreads1, hrows2, hnb2, hdue2⟩, hAt, hOT⟩


/-- A segment for an unmatched port, with room in the
reply queue (`s.owed_len.val < cap`). The take on `s` itself reaches `.Closed` at `next`,
whose row table reads as that of `s` at the witness `cs` (`RowsSameAt`). It names the take,
not the public arrival, so it also serves a take on a host reached by an earlier step
(the due TIME-WAIT continuation). -/
theorem arrive_transport_closed_with {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
    {h : List LayerEv}
    (now : U64) (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    (srcA dstA : fictionet_core.addresses.Address)
    (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8) (syns : Syns) (ce : Bool)
    (segIn : TcpProtoSpec.SegmentIn)
    (decoded : fictionet_proto_tcp.segment.Decoded) (seg : TcpProtoSpec.Segment)
    (hRel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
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
      ((match dg.delivery with | .Unicast => false | _ => true) ||
        (netSwap (netOf net)).localGroup))
    (hsrcv_eq : segIn.facts.sourceValid =
      ((match dg.source_class with | .Broadcast | .Anycast => false | _ => true) &&
        !(netSwap (netOf net)).remoteGroup))
    (hnet_pair : ∀ sp dp : UInt16,
      HostForm.network ⟨⟨tcpToAddr dstA, dp⟩, ⟨tcpToAddr srcA, sp⟩⟩ =
        some (netSwap (netOf net)))
    (hbelow_eq : tcpReading.below (downs h) (.record (.Upward (.Transport proto dg))) =
      .host (.segment (tcpToAddr srcA) (tcpToAddr dstA) segIn))
    (hnone : TcpLayerCookieCongr.OverflowNone mem s now net decoded bytes deviceMtu)
    {cs : Nat → List (Inc Msg)}
    (hreads : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (hrows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (hnb : NotBeforeInv deviceMtu mem laws s cs l) (hdue : DueInv deviceMtu mem laws s cs l) :
    let form := tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)
    ∃ next events,
      Tcp.take_with_mtu mem s net bytes syns ce now s.device_mtu = ok (.Closed, next) ∧
      RowsSameAt mem laws config key cookieKey deviceMtu s cs next (l ++ events)
        (h ++ [.below (.Upward (.Transport proto dg))]) ∧
      form.At (form.clock l now) events ∧
      OnTime form l events (form.clock l now) (form.clock l now) := by
  obtain ⟨eff, s0, hclk, heq0, htk_eq⟩ := TcpLayerCookieStash.take_with_mtu_route_none now net bytes syns ce
    decoded seg hRel hdec hfind hrec_raw hseg_hdr
  obtain ⟨next, events, taken, rest⟩ := arrive_transport_closed_general now eff proto dg srcA dstA
    net bytes syns ce segIn decoded seg hRel hclk heq0 hnet_of hdec hsyns hign hfind hlt_cap
    hrec_raw hseg_hdr hbytes_eq hloc_eq hnot_broadcast hbcast_eq hsrcv_eq hnet_pair hbelow_eq
    hnone hreads hrows hnb hdue
  have took := htk_eq _ _ taken
  exact ⟨next, events, took, rest⟩

theorem arrive_transport_closed_records {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
    {h : List LayerEv}
    (now : U64) (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    (srcA dstA : fictionet_core.addresses.Address)
    (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8) (syns : Syns) (ce : Bool)
    (segIn : TcpProtoSpec.SegmentIn)
    (decoded : fictionet_proto_tcp.segment.Decoded) (seg : TcpProtoSpec.Segment)
    (hRel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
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
      ((match dg.delivery with | .Unicast => false | _ => true) ||
        (netSwap (netOf net)).localGroup))
    (hsrcv_eq : segIn.facts.sourceValid =
      ((match dg.source_class with | .Broadcast | .Anycast => false | _ => true) &&
        !(netSwap (netOf net)).remoteGroup))
    (hnet_pair : ∀ sp dp : UInt16,
      HostForm.network ⟨⟨tcpToAddr dstA, dp⟩, ⟨tcpToAddr srcA, sp⟩⟩ =
        some (netSwap (netOf net)))
    (hbelow_eq : tcpReading.below (downs h) (.record (.Upward (.Transport proto dg))) =
      .host (.segment (tcpToAddr srcA) (tcpToAddr dstA) segIn))
    (htake_arr : ∀ (r : Arrived) (s' : Tcp M Bf Rn Rw Ow),
      Tcp.take_with_mtu mem s net bytes syns ce now s.device_mtu = ok (r, s') →
      Tcp.arrive_ready mem s now (.Upward (.Transport proto dg)) = ok (.Done, s'))
    (hnone : TcpLayerCookieCongr.OverflowNone mem s now net decoded bytes deviceMtu)
    {cs : Nat → List (Inc Msg)}
    (hreads : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (hrows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (hnb : NotBeforeInv deviceMtu mem laws s cs l) (hdue : DueInv deviceMtu mem laws s cs l) :
    ArriveOblOver mem config key cookieKey deviceMtu
      (RowsSameAt mem laws config key cookieKey deviceMtu s cs) s l h now (.Upward (.Transport proto dg)) := by
  obtain ⟨next, events, took, same, atTime, onTime⟩ :=
    arrive_transport_closed_with now proto dg srcA dstA net bytes syns ce segIn decoded seg
      hRel hnet_of hdec hsyns hign hfind hlt_cap hrec_raw hseg_hdr hbytes_eq hloc_eq hnot_broadcast
      hbcast_eq hsrcv_eq hnet_pair hbelow_eq hnone hreads hrows hnb hdue
  exact ⟨.Done, next, htake_arr _ _ took, trivial,
    Or.inl ⟨events, same, atTime, onTime, (fun h => by cases h), (fun _ h => by cases h)⟩⟩

theorem arrive_transport_closed_waits {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
    {h : List LayerEv}
    (now : U64) (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    (srcA dstA : fictionet_core.addresses.Address)
    (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8) (syns : Syns) (ce : Bool)
    (segIn : TcpProtoSpec.SegmentIn)
    (decoded : fictionet_proto_tcp.segment.Decoded) (seg : TcpProtoSpec.Segment)
    (H : TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h)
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
      ((match dg.delivery with | .Unicast => false | _ => true) ||
        (netSwap (netOf net)).localGroup))
    (hsrcv_eq : segIn.facts.sourceValid =
      ((match dg.source_class with | .Broadcast | .Anycast => false | _ => true) &&
        !(netSwap (netOf net)).remoteGroup))
    (hnet_pair : ∀ sp dp : UInt16,
      HostForm.network ⟨⟨tcpToAddr dstA, dp⟩, ⟨tcpToAddr srcA, sp⟩⟩ =
        some (netSwap (netOf net)))
    (hbelow_eq : tcpReading.below (downs h) (.record (.Upward (.Transport proto dg))) =
      .host (.segment (tcpToAddr srcA) (tcpToAddr dstA) segIn))
    (htake_arr : ∀ (r : Arrived) (s' : Tcp M Bf Rn Rw Ow),
      Tcp.take_with_mtu mem s net bytes syns ce now s.device_mtu = ok (r, s') →
      Tcp.arrive_ready mem s now (.Upward (.Transport proto dg)) = ok (.Done, s'))
    (hnone : TcpLayerCookieCongr.OverflowNone mem s now net decoded bytes deviceMtu) :
    TcpLayerTopJoin.ArriveWithWaits mem laws config key cookieKey deviceMtu s l h now
      (.Upward (.Transport proto dg)) :=
  TcpLayerTopJoin.arrive_with_waits_of_rows_same H fun _ reads rows notBefore due =>
    arrive_transport_closed_records now proto dg srcA dstA net bytes syns ce segIn decoded seg
      H.toRel hnet_of hdec hsyns hign hfind hlt_cap hrec_raw hseg_hdr hbytes_eq hloc_eq
      hnot_broadcast hbcast_eq hsrcv_eq hnet_pair hbelow_eq htake_arr hnone reads rows notBefore due

#print axioms arrive_transport_closed_with
#print axioms arrive_transport_closed_records
#print axioms arrive_transport_closed_waits

end TcpLayerTopRowsInvPlusArrive
