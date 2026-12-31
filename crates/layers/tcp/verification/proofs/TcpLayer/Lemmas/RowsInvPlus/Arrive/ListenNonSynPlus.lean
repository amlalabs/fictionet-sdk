import TcpLayer.Lemmas.RowsInvPlus.Arrive.WaitReceipt
import TcpLayer.Lemmas.RowsInvPlus.Arrive.WaitRecords
import TcpLayer.Lemmas.Handshake.Listen.Still
import TcpLayer.Lemmas.Handshake.Listen.RowReads
import TcpLayer.Lemmas.Handshake.Cookie.Path2.Take
import TcpLayer.Lemmas.Handshake.Listen.ListenWithMtuAccept
import TcpLayer.Step.Handshake.Arrive.Cookie.ListenSeatedWith
import TcpLayer.Lemmas.Cookie.QuietOfFlags
import RfcFormTcpReading
import RttProofs
import TcpProtoSpec.SendStream
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Effect.Tcp.StepClock
import TcpLayer.Effect.Tcp.TakeGeneral
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Close.Spec.HostAbortSpec
import TcpLayer.Lemmas.Data.Take.FindForCongr
import TcpLayer.Lemmas.Handshake.Arrive.Base.ArriveTransportGroup
import TcpLayer.Lemmas.Handshake.Arrive.Dispatch.ArriveTransportUntakenWith
import TcpLayer.Lemmas.Handshake.Arrive.Dispatch.ReplaceListenRowNowRel
import TcpLayer.Lemmas.Handshake.Conn.Specs.UserTimeoutDeadlineSpec
import TcpLayer.Lemmas.Handshake.Host.Specs.CallOpenActiveRefusedListen
import TcpLayer.Lemmas.Handshake.RowSpecs.SettingPreservesArmAfterSettle
import TcpLayer.Lemmas.Handshake.Specs.MatchesPeerSpec
import TcpLayer.Lemmas.Handshake.Specs.RowMatchesIncOfToHostLogEq
import TcpLayer.Lemmas.Handshake.SynRecv.Take
import TcpLayer.Lemmas.Handshake.TakeRow
import TcpLayer.Lemmas.Host.SendOfOwedOk
import TcpLayer.Lemmas.RowsInvPlus.Arrive.ArriveOblRecordsOfRowsSame
import TcpLayer.Lemmas.RowsInvPlus.Arrive.ObserveListenerIgnoredSegmentWith
import TcpLayer.Lemmas.RowsInvPlus.Arrive.ReplaceListenRowNowWith
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Tier1.ListenSynWouldOweResetDecoded
import TcpLayer.Lemmas.Timers.Tick.Frame
import TcpLayer.Lemmas.Generation.Keep
import TcpLayer.Effect.Arrive.Constants
import TcpLayer.Effect.Tcp.RowWouldOweReset
import TcpLayer.Effect.Seq.Reached
import TcpLayer.Effect.Tcp.ArriveRowWith
import TcpLayer.Effect.Tcp.NetworkOf
import TcpLayer.Effect.Tcp.OweWithTs
import TcpLayer.Lemmas.Cookie.Tag
import TcpLayer.Step.Handshake.Arrive.Cookie.SeatsAt

/-! # A non-`<SYN>` segment at a `LISTEN` row over the carried relation

`arrive_transport_listen_non_syn_with`, `_records` and `_plus`: the arrival is taken
with the records step from `s` and the witness `cs`, at any cookie key. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTopHandshakeSpecs TcpLayerTopHandshakeRowSpecs TcpLayerTopHandshakeConnSpecs
open TcpLayerTopHandshakeHostSpecs TcpLayerTopHandshakeArriveBase
open TcpLayerTopHandshakeArriveDispatch
open TcpLayerTopHandshakeArriveListenSyn TcpLayerTopHandshakeListenBackpressure
open TcpLayerTopRowsInvPlus TcpLayerTopArriveOver TcpLayerTopRowReads
open TcpLayerTopJoin (WaitRecords ArriveWithWaits rowMarkers_of_bump RetiresWaits)
open TcpLayerTopRowRecovery TcpLayerTopRowPath TcpLayerTopRowSack
open TcpLayerScoreboard (ok_inj bind_ok_inv ok_of_spec)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopRowsInvPlusArrive

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

section

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}
variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : TcpHostConfig} {key : Std.Array U8 32#usize}

/-- A segment without SYN for a LISTEN row, at any cookie key: the
arrival is taken over the relation with the records step from `s` and `cs`. When the
confirm hook leaves the host as it was, the take bumps only the listener row's `now` to
`eff`; a confirming <ACK> it seats (RFC 4987 §3.6) is `listen_seated_taken`. -/
theorem arrive_transport_listen_non_syn_with {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
    {h : List LayerEv}
    (now : U64) (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    (srcA dstA : fictionet_core.addresses.Address)
    (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8) (syns : Syns) {traffic : U8}
    (mark : dg.traffic_class = traffic)
    (addresses : fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (srcA, dstA))
    (data : fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes)
    (segIn : TcpProtoSpec.SegmentIn)
    (decoded : fictionet_proto_tcp.segment.Decoded) (seg : TcpProtoSpec.Segment)
    (at_ : Usize) (row : conn.Conn Bf Rn)
    (hRel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (hnet_of : network_of srcA dstA = ok (some net))
    (hdec : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (hsyns : syns_of dg = ok syns)
    (hign : syn_ignored decoded.fields.flags syns net = ok false)
    (hfind : Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port = ok (some at_))
    (hslot : SlotSome mem s at_ row)
    (hlis : row.state = .Listen)
    (hnon_syn : seg.header.flags.rst = true ∨ seg.header.flags.ack = true ∨
      seg.header.flags.syn = false ∨ seg.header.flags.fin = true)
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
      Tcp.take mem s net bytes syns traffic now s.device_mtu = ok (r, s') →
      Tcp.arrive_ready mem s now (.Upward (.Transport proto dg)) = ok (.Done, s'))
    {cs : Nat → List (Inc Msg)}
    (hreads : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (hrows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (hnb : NotBeforeInv deviceMtu mem laws s cs l) (hdue : DueInv deviceMtu mem laws s cs l)
    (v6ev : TcpLayerCookieListenSplit.SeatsAt mem s now proto dg net bytes decoded deviceMtu →
      TcpEffect.V6Device net deviceMtu)
    (free : FreeToTick mem s (TcpLayerStepClock.effNow s now) (.Upward (.Transport proto dg)) := by assumption) :
    TakenOver mem config key cookieKey deviceMtu
      (WaitRecords mem laws config key cookieKey deviceMtu s cs l)
      s l h now (.Upward (.Transport proto dg)) := by
  have front : TcpLayerCookieListenSplit.ListenFront mem laws config key cookieKey deviceMtu s l h now proto dg
      srcA dstA net bytes syns traffic segIn decoded seg at_ row :=
    ⟨hRel, addresses, hnet_of, data, hdec, hsyns, hign, hfind, hslot, hlis, hnon_syn, hnot_full, hrec_raw, hseg_hdr,
      hbytes_eq, hloc_eq, hnot_broadcast, hbcast_eq, hsrcv_eq, hnet_pair, hbelow_eq, htake_arr⟩
  have hnot_est : ∀ j rj,
      Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port = ok (some j) →
      SlotSome mem s j rj → rj.state ≠ .Established := by
    intro j rj hf hsj
    rw [hfind] at hf; obtain rfl := Option.some.inj (ok_inj hf)
    obtain ⟨_, _, _, hr1⟩ := hslot; obtain ⟨_, _, _, hr2⟩ := hsj
    rw [hr1] at hr2; obtain rfl := Option.some.inj (ok_inj hr2)
    rw [hlis]; intro hc; cases hc
  obtain ⟨eff, s0, hclk, heq0, general⟩ := TcpLayerTopHandshakeArriveDispatch.take_eq_take_general_of_phase1 now net
      bytes syns traffic
    decoded seg hRel hnot_est (TcpLayerTopHandshakeArriveDispatch.dueAck_of_slot hfind hslot (by simp [hlis])) hrec_raw hseg_hdr
  have htk_eq (r : Arrived) (final : Tcp M Bf Rn Rw Ow)
      (run : TcpEffect.takeGeneral mem s0 net bytes syns traffic eff deviceMtu = ok (r, final)) :
      Tcp.take mem s net bytes syns traffic now s.device_mtu = ok (r, final) := by
    rw [hRel.clock_inv.device_mtu_eq]; exact general.trans run
  obtain ⟨eff', hclk', heff, -, -⟩ := TcpLayerStepClock.step_clock_spec mem s now
  rw [hclk] at hclk'; obtain ⟨rfl, -⟩ := Prod.mk.inj (ok_inj hclk')
  have heq0c := heq0
  let s1 : Tcp M Bf Rn Rw Ow := { s with clock := eff }
  obtain ⟨ho0, hos0, hol0, hk0, ht0, hp0, hb0, hrep0, hadv0, hdm0, hda0, hclk0_eq, hcnt0, hrow0_eq, hgen0, hck0,
      ⟨-, hdev0, -⟩⟩ := heq0
  dsimp only [s1] at ho0 hos0 hol0 hk0 ht0 hp0 hb0 hrep0 hadv0 hdm0 hda0 hclk0_eq hcnt0 hrow0_eq hgen0 hck0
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
  obtain ⟨ends, hends, hel, her, hen⟩ := ends_of_spec net decoded.fields.source_port decoded.fields.destination_port
  obtain ⟨n_cnt, hcnt, -⟩ := hrows.count_ok
  have hrow_at : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows at_ = ok (some row) := by
    obtain ⟨_, _, _, hr⟩ := hslot; exact hr
  have hrow0 : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s0.rows at_ = ok (some row) := by
    rw [hrow0_eq at_]; exact hrow_at
  have hfind0 : Tcp.find_for mem s0 net decoded.fields.source_port decoded.fields.destination_port = ok (some at_) :=
    TcpLayerTopDataTake.find_for_congr mem s s0 net _ _ hcnt0 hrow0_eq _ hfind
  have hwk_far : row.timers.wake = seq.FAR :=
    ((hrows.slot_wf at_ row hslot).listener hlis).1
  have htw_at_far : row.incarnation.tw_at_far = false :=
    (hnb.time_wait_only at_ row hslot (by simp [ClosingTimerInactive, hlis])).2
  have hrow_now_le : row.now.val ≤ eff.val :=
    Nat.le_trans (hRel.clock_inv.row_now_le at_ row hslot) (by rw [heff]; exact Nat.le_max_left _ _)
  have hwk_rch : seq.reached row.timers.wake eff = ok false := by
    rw [hwk_far]; exact TcpLayerTier1.reached_far _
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
  let nm := slotRecordId at_ row
  let w : Lookup.Awaits AddressesRoutes.Address :=
    ⟨boundToAddr row.bound, UInt16.ofNat row.ends.local_port.val, none⟩
  have hdisp_listen : ∀ cs0,
      HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs0 (tcpCookieTags cookieKey) →
      RowsInv mem laws config key cookieKey deviceMtu s cs0 l →
      Lookup.Dispatch (held cs0 (toHostLog l)) arr.pair arr.arrival (.listen w) ∧
      Holds cs0 (toHostLog l) nm (.listen w) := by
    intro cs0 hreads0 hrows0
    obtain ⟨n2, hn2, -⟩ := hrows0.count_ok
    obtain ⟨res, hres, hsome, -⟩ := find_for_spec laws.rows s n2 hn2 net
      decoded.fields.source_port decoded.fields.destination_port
    rw [hfind] at hres; obtain rfl := ok_inj hres
    obtain ⟨row', ⟨_, _, _, hr'⟩, hm'⟩ := hsome at_ rfl
    rw [hrow_at] at hr'; obtain rfl := Option.some.inj (ok_inj hr')
    have hml : MatchesPeerListen row net decoded.fields.destination_port ∧
        ∀ j r', SlotSome mem s j r' → ¬ MatchesPeerConn r' net decoded.fields.source_port decoded.fields.destination_port := by
      rcases hm' with hc | hl
      · exact False.elim (by simp [MatchesPeerConn, HasFourTuple, hlis] at hc)
      · exact hl
    have hwtk : w.takes arr.pair := by
      rw [hpair_eq]
      exact ((matchesPeerListen_iff_takes row srcA dstA net _ _ hnet_of).mp hml.1).2
    have hnt : arr.pair ∉ (held cs0 (toHostLog l)).tcbs := by
      intro hmem
      obtain ⟨j, rj, hsj, hft, hpeq⟩ := (mem_held_tcbs_iff hreads0 hrows0 arr.pair).mp hmem
      rw [hpair_eq] at hpeq
      exact hml.2 j rj hsj ((matchesPeerConn_iff_endsToPair rj srcA dstA net _ _ hnet_of).mpr ⟨hft, hpeq⟩)
    have hw_mem : w ∈ (held cs0 (toHostLog l)).listening :=
      (mem_held_listening_iff hreads0 hrows0 w).mpr ⟨at_, row, hslot, hlis, rfl⟩
    exact ⟨⟨Bool.or_eq_false_iff.mpr ⟨notGroup, hdisc_false⟩, hnt, hw_mem, hwtk⟩,
      congrArg Lookup.Records.listening (recordAt_listen hreads0 hrows0 hslot hlis)⟩
  have hrep_b : (row.reports.pending || s0.reports_owed) = s0.reports_owed := by
    cases hp : row.reports.pending with
    | false => rfl
    | true =>
      cases hro : s0.reports_owed with
      | true => rfl
      | false =>
        exfalso
        have := hRel.host_queue.reports_owed_sound (by rw [← hrep0, hro]) at_ row hslot
        rw [hp] at this; cases this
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
  have notTimeWait : row1.incarnation.state ≠ .TimeWait := by
    change row.state ≠ .TimeWait
    rw [hlis]; nofun
  have harr_row_listen1 : ∀ rep,
      listen_with_mtu mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
        row1 s0.key decoded.options.mss decoded.options.window_scale decoded.options.sack_permitted
        sg ends eff deviceMtu = ok (rep, row1) →
      arrive_row_with_mtu mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
        row1 s0.key s0.micros decoded sg bytes net decoded.fields.source_port decoded.fields.destination_port
        (TcpEffect.ceOf traffic) (TcpEffect.rowSynOffer row1 sg) eff deviceMtu =
        ok (rep, row1) :=
    fun _ => TcpLayerListenMtu.listener_row_reads _ _ _ _ row1 s0.key decoded sg bytes net (TcpEffect.ceOf traffic) eff
        deviceMtu ends hends hlis
      hwk_far le_rfl (TcpLayerListenMtu.listener_still (row := row) hrows hslot hlis)
  let seg_ts_present : Bool := sg.stamps.isSome
  let seg_ts_ecr : U32 := match sg.stamps with | none => 0#u32 | some (v, _) => v
  have hs0eta : ({ s0 with clock := eff } : Tcp M Bf Rn Rw Ow) = s0 := by rw [← hclk0_eq]
  have hclk0' : Tcp.step_clock mem s0 eff = ok (eff, { s0 with clock := eff }) := by rw [hs0eta]; exact hclk0
  have hfind0' : Tcp.find_for mem { s0 with clock := eff } net decoded.fields.source_port
      decoded.fields.destination_port = ok (some at_) := by rw [hs0eta]; exact hfind0
  have htick_take' : Tcp.tick_row_for_take mem { s0 with clock := eff } at_ eff = ok (false, s0_ticked) := by
    rw [hs0eta]; exact htick_take
  have hign_sg : syn_ignored sg.flags syns net = ok false := by rw [gfl]; exact hign
  have hmarks : TcpLayerTopHandshakeSynRecvTake.StampMarks sg seg_ts_present seg_ts_ecr := by
    cases hs : sg.stamps with
    | none => exact Or.inl ⟨hs, by simp [seg_ts_present, hs], by simp [seg_ts_ecr, hs]⟩
    | some p => exact Or.inr ⟨p.2, by simp [seg_ts_ecr, hs], by simp [seg_ts_present, hs]⟩
  have hrep_row1 : (row1.reports.pending || s0_ticked.reports_owed) = s0.reports_owed := hrep_b
  have hrow_ticked : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s0_ticked.rows at_ =
      ok (some row1) := by
    dsimp only [s0_ticked]; rw [hrow_b1 at_]; simp
  have flagsEq : TcpProtoSpec.Flags.ofNat sg.flags.val = seg.header.flags := by rw [hseg_hdr, gfl]
  -- The take on the listener when the confirm hook leaves the host as it was.
  have takeQuiet : ∀ {wr : Bool} {rep : arrive.Reply},
      listen_with_mtu mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
        row1 s0.key decoded.options.mss decoded.options.window_scale decoded.options.sack_permitted
        sg ends eff deviceMtu = ok (rep, row1) →
      fictionet_layer_tcp.cookie.Tcp.confirm_cookie mem s0_ticked at_ net decoded sg syns eff deviceMtu = ok s0_ticked →
      (s0_ticked.owed_len = Slice.len ((owedLaw laws).view s0_ticked.owed) →
        Tcp.row_would_owe_reset mem s0_ticked at_ sg = ok wr) →
      (s0_ticked.owed_len = Slice.len ((owedLaw laws).view s0_ticked.owed) →
        Tcp.syn_would_owe_reset mem s0_ticked at_ sg decoded.options.mss net deviceMtu = ok false) →
      TcpLayerTopHandshakeTakeRow.TakeOut mem laws s0 net bytes syns traffic eff eff deviceMtu decoded sg at_
        s0_ticked row1 back2 ends wr seg_ts_present seg_ts_ecr :=
    fun still quiet wouldReset opens =>
      TcpLayerCookieListenSplit.takeOut_of_lookup mem laws hclk0' hdec hsg hign_sg
        (.kept hfind0' htick_take') quiet hmarks hmut2 notTimeWait hends wouldReset opens
        (fun _ _ run => .inr
          ((Library.ok_pair_inj ((harr_row_listen1 _ still).symm.trans run)).2 ▸ TcpEffect.synUnsent_listen hlis))
  have hrst_iff : ((sg.flags &&& arrive.RST) != 0#u8) = true ↔ seg.header.flags.rst = true := by
    rw [flag_test_iff_bit sg.flags arrive.RST 2 (by simp [arrive.RST_eq]) (by omega), hseg_hdr, gfl]; rfl
  have hack_iff : ((sg.flags &&& arrive.ACK) != 0#u8) = true ↔ seg.header.flags.ack = true := by
    rw [flag_test_iff_bit sg.flags arrive.ACK 4 (by simp [arrive.ACK_eq]) (by omega), hseg_hdr, gfl]; rfl
  have hsyn_iff : ((sg.flags &&& arrive.SYN) != 0#u8) = true ↔ seg.header.flags.syn = true := by
    rw [flag_test_iff_bit sg.flags arrive.SYN 1 (by simp [arrive.SYN_eq]) (by omega), hseg_hdr, gfl]; rfl
  have hfin_iff : ((sg.flags &&& arrive.FIN) != 0#u8) = true ↔ seg.header.flags.fin = true := by
    rw [flag_test_iff_bit sg.flags arrive.FIN 0 (by simp [arrive.FIN_eq]) (by omega), hseg_hdr, gfl]; rfl
  let t := (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now
  have hfinish_none : (seg.header.flags.rst = true ∨
      (seg.header.flags.rst = false ∧ seg.header.flags.ack = false ∧
        (seg.header.flags.syn = false ∨ seg.header.flags.fin = true))) →
      TakenOver mem config key cookieKey deviceMtu
        (WaitRecords mem laws config key cookieKey deviceMtu s cs l)
        s l h now (.Upward (.Transport proto dg)) := by
    intro hcase
    have hl_ok : listen_with_mtu mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
        row1 s0.key decoded.options.mss decoded.options.window_scale decoded.options.sack_permitted
        sg ends eff deviceMtu = ok (.None, row1) := by
      have hspec := listen_spec mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
        row1 s0.key decoded.options.mss decoded.options.window_scale decoded.options.sack_permitted sg ends eff deviceMtu
      rcases hcase with hr | ⟨hr, ha, hdrop⟩
      · exact hspec.1 (hrst_iff.mpr hr)
      · exact hspec.2.2
          (by by_contra hne; have := hrst_iff.mp (by simp [hne]); rw [hr] at this; cases this)
          (by by_contra hne; have := hack_iff.mp (by simp [hne]); rw [ha] at this; cases this)
          (hdrop.imp (fun hs => by by_contra hne; have := hsyn_iff.mp (by simp [hne]); rw [hs] at this; cases this)
            (fun hf => hfin_iff.mpr hf))
    have hrwor_false : Tcp.row_would_owe_reset mem s0_ticked at_ sg = ok false := by
      have hrow_t : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s0_ticked.rows at_ = ok (some row1) := by
        dsimp only [s0_ticked]; rw [hrow_b1 at_]; simp
      rcases hcase with hr | ⟨hr, ha, -⟩
      · exact TcpLayerRowWouldOweReset.reset_eq mem hrow_t (by simpa using hrst_iff.mpr hr)
      · have noRst : (sg.flags &&& arrive.RST) = 0#u8 := by
          by_contra hne; have := hrst_iff.mp (by simp [hne]); rw [hr] at this; cases this
        have noAck : (sg.flags &&& arrive.ACK) = 0#u8 := by
          by_contra hne; have := hack_iff.mp (by simp [hne]); rw [ha] at this; cases this
        rw [TcpLayerRowWouldOweReset.listen_eq mem hrow_t hlis noRst, noAck]; simp
    have opening : Tcp.syn_would_owe_reset mem s0_ticked at_ sg decoded.options.mss net deviceMtu = ok false :=
      TcpLayerListenMtu.syn_would_owe_reset_listen_ignored mem hrow_ticked hlis sg _ net deviceMtu
        (hcase.imp (fun hr => bne_iff_ne.mp (hrst_iff.mpr hr)) (fun hdrop => hdrop.2.2.imp
          (fun hs => by by_contra hne; have := hsyn_iff.mp (by simp [hne]); rw [hs] at this; cases this)
          (fun hf => bne_iff_ne.mp (hfin_iff.mpr hf))))
    let s2 : Tcp M Bf Rn Rw Ow := { s0_ticked with rows := back2 (some row1), reports_owed := s0.reports_owed }
    have quiet : TcpLayerCookieQuiet.ConfirmQuiet s0_ticked row1 sg := by
      rcases hcase with hr | ⟨-, ha, -⟩
      · exact TcpLayerCookieQuiet.quiet_of_rst (by rw [flagsEq]; exact hr)
      · exact TcpLayerCookieQuiet.quiet_of_no_ack (by rw [flagsEq]; exact ha)
    have hgen : TcpEffect.takeGeneral mem s0 net bytes syns traffic eff deviceMtu = ok (.Row at_, s2) := by
      have hgo := (takeQuiet hl_ok (TcpLayerCookieQuiet.open_cookie_listener_quiet mem hrow_ticked quiet)
        (fun _ => hrwor_false) (fun _ => opening)).2
        (fun h0 => by cases h0.2) .None row1 (harr_row_listen1 .None hl_ok)
      rw [hgo.1 rfl, hrep_row1]
    have harr := htake_arr (.Row at_) s2 (htk_eq _ _ hgen)
    let he : HostEv Msg := .listen t nm arr none
    have hlis_ok (mmsS : Nat) (offer : Bool) : TcpProtoSpec.ListenOk mmsS offer arr.arrival .ignore true := by
      rcases hcase with hr | ⟨hr, ha, hdrop⟩
      · exact Or.inr (Or.inr (Or.inl hr))
      · exact Or.inr (Or.inr (Or.inr ⟨hr, ha, hdrop.imp id (fun hf => ⟨rfl, hf⟩)⟩))
    obtain ⟨hRel1, hAt, hOT, hreads1, hrows1, hnb1, hdue1⟩ := step_host_non_conn_with_rec_with
      (xs := .below (.Upward (.Transport proto dg)) :: answer .Done)
      now eff he hRel heff
      (fun _ _ hc => by simp [he] at hc) rfl rfl
      (fun cs0 hreads0 hrows0 => by
        obtain ⟨hd, hh⟩ := hdisp_listen cs0 hreads0 hrows0
        exact ⟨hloc_eq, hacc, trivial, w, hd, hh, hlis_ok _ _⟩)
      (fun _ _ _ hc => by simp [he] at hc)
      (by simp [he, arr, CallsEv.below, HostEv.below, hostBelowToCalls, tookBelow, answer, hbelow_eq])
      (by simp [he, CallsEv.above, HostEv.above, tookAbove, answer])
      (by simp [he, CallsEv.up, HostEv.up, ups, answer])
      (by simp [he, CallsEv.down, HostEv.down, downs, answer])
      hreads hrows hnb hdue
    have hcnt2 : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s2.rows =
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows := hcnt_b.trans hcnt0
    have hother2 : ∀ j, j ≠ at_ → mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s2.rows j =
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j := fun j hne => by
      dsimp only [s2]; rw [hrow_b j]; simp [hne, hrow0_eq j]
    have hat2 : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s2.rows at_ = ok (some row1) := by
      dsimp only [s2]; rw [hrow_b at_]; simp
    obtain ⟨hRel2, hrows2, hnb2, hdue2⟩ := replace_listen_row_now_with (s := s) (s_a := s2) (s_b := s1)
      at_ eff row hlis ho0 hos0 hol0 hk0 ht0 hrep0 hadv0 hdm0 hda0 hclk0_eq rfl
      hcnt2 rfl hother2 hat2 hslot hRel1 hreads1 hrows1 hnb1 hdue1
    have bump : RowBumpAt mem laws config key cookieKey deviceMtu s cs s2
        (l ++ [.host he]) (h ++ [.below (.Upward (.Transport proto dg))]) :=
      ⟨hRel2, hreads1, hrows2, hnb2, hdue2, hcnt2, at_, row, eff, hslot, hrow_now_le, hother2, hat2⟩
    exact ⟨s2, [.host he], harr, ⟨recordsStep_of_rowBump bump,
      RetiresWaits.of_stable ((rowMarkers_of_bump bump).mono (fun _ _ _ stable => stable.2))⟩, hAt, hOT⟩
  cases hrst : seg.header.flags.rst with
  | true => exact hfinish_none (Or.inl hrst)
  | false =>
    cases hack : seg.header.flags.ack with
    | false =>
      have hdrop : seg.header.flags.syn = false ∨ seg.header.flags.fin = true := by
        rcases hnon_syn with h1 | h1 | h1 | h1
        · rw [hrst] at h1; cases h1
        · rw [hack] at h1; cases h1
        · exact Or.inl h1
        · exact Or.inr h1
      exact hfinish_none (Or.inr ⟨hrst, hack, hdrop⟩)
    | true =>
      -- The confirm hook on the listener: a confirming <ACK> it seats, or the host as it was.
      rcases TcpLayerCookieListenSplit.confirm_cases laws (s := s0_ticked) (net := net) (decoded := decoded) (sg := sg)
          (syns := syns) (eff := eff) (mtu := deviceMtu) hrow_ticked with quietRun | seated
      rotate_left
      · exact TcpLayerCookieListenSplit.listen_seated_taken
          (v6ev := v6ev ⟨syns, traffic, at_, row, eff, s0, _, sg, hfind, hslot, hlis, hclk, heq0c,
            htick_take, hsg, hign_sg, seated, fun r final run => htake_arr r final (htk_eq r final run)⟩) front
          ⟨hclk, heq0c, htk_eq, hsg, htick_take⟩ seated hreads hrows hnb hdue
      have hlt_cap : s.owed_len.val < ((owedLaw laws).view s.owed).length := hnot_full ⟨hrst, hack⟩
      have hl_ok : listen_with_mtu mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
          mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
          row1 s0.key decoded.options.mss decoded.options.window_scale decoded.options.sack_permitted
          sg ends eff deviceMtu = ok (.Reset sg.ack, row1) :=
        (listen_spec mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
          mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
          row1 s0.key decoded.options.mss decoded.options.window_scale decoded.options.sack_permitted
          sg ends eff deviceMtu).2.1
          (by by_contra hne; have := hrst_iff.mp (by simp [hne]); rw [hrst] at this; cases this)
          (hack_iff.mpr hack)
      have howed_len_ne : s0_ticked.owed_len ≠ Slice.len ((owedLaw laws).view s0_ticked.owed) := by
        intro heq; have hv := congrArg UScalar.val heq
        dsimp only [s0_ticked] at hv; rw [Slice.len_val, hol0, ho0] at hv; omega
      let s0_row : Tcp M Bf Rn Rw Ow := { s0_ticked with rows := back2 (some row1), reports_owed := s0.reports_owed }
      obtain ⟨s2, howe, hs2_rows, hs2_key, hs2_turn, hs2_prep, hs2_built, hs2_rep, hs2_adv, hs2_dm, hs2_da,
          hs2_st, hs2_cap, -, hs2_some⟩ :=
        owe_with_ts_spec laws s0_row
          (by rw [ho0]; exact hRel.clock_inv.owed_cap_pos)
          (by rw [ho0]; exact hRel.clock_inv.owed_cap_ok)
          (by rw [ho0, hos0]; exact hRel.clock_inv.owed_start_lt)
          (by rw [ho0, hol0]; exact hlt_cap)
          ends (.Reset sg.ack) (traffic &&& 252#u8) none seg_ts_present 0#u32 seg_ts_ecr
      have hs2_clk : s2.clock = eff := (owe_with_ts_clock howe).trans hclk0_eq
      have hs2_gen : s2.generation = s.generation :=
        (TcpLayerGeneration.owe_with_ts_generation howe).trans hgen0
      obtain ⟨hs2_len, hs2_old, item, hs2_new, hitem_ends, hitem_tos, hitem_hop, -, -, -, hitem_rep⟩ :=
        hs2_some (by simp)
      have hitem_mss : item.syn_mss = 0#u16 :=
        owe_with_ts_item_syn_mss laws (by rw [ho0]; exact hRel.clock_inv.owed_cap_pos)
          (by rw [ho0]; exact hRel.clock_inv.owed_cap_ok) (by rw [ho0, hos0]; exact hRel.clock_inv.owed_start_lt)
          (by rw [ho0, hol0]; exact hlt_cap) howe (by simp) hs2_new
      have hs2_ck : s2.cookies = s.cookies := by
        obtain ⟨_, _, _, h⟩ := TcpEffect.owe_with_ts_frame mem howe; rw [h]; exact hck0
      have hs2_dev : s2.device_mtu = s.device_mtu := by
        obtain ⟨_, _, _, h⟩ := TcpEffect.owe_with_ts_frame mem howe; rw [h]; exact hdev0
      have hgen : TcpEffect.takeGeneral mem s0 net bytes syns traffic eff deviceMtu = ok (.Row at_, s2) := by
        have hgo := (takeQuiet (wr := false) hl_ok quietRun
          (fun h0 => absurd h0 howed_len_ne) (fun h0 => absurd h0 howed_len_ne)).2
          (fun h0 => howed_len_ne h0.1) (.Reset sg.ack) row1
          (harr_row_listen1 (.Reset sg.ack) hl_ok)
        exact hgo.2 nofun (.quiet (.inr (.inr hlis))) (by rw [hrep_row1]; exact howe)
      have harr := htake_arr (.Row at_) s2 (htk_eq _ _ hgen)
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
          (segment_service hbelow_eq mark)
      have hrst_ok : TcpProtoSpec.RstFormOk arr.seg r_seg :=
        rstFormOk_of_listen_ack sg seg item r_seg (by rw [hseg_hdr, gack]) hack
          hitem_rep.1 hitem_rep.2.2 hsp hdp hsq hfl
      let s2_base : Tcp M Bf Rn Rw Ow := { s2 with rows := s.rows }
      let ev : CallsEv Msg := .listenOwe t nm arr r_seg bs
      let he : HostEv Msg := .listen t nm arr (some (r_seg, bs))
      obtain ⟨hRel_base, hAt, hOT, hreads1, hrows_base, hnb_base, hdue_base⟩ := step_host_reply_owe_with
        (s' := s2_base) (xs := .below (.Upward (.Transport proto dg)) :: answer .Done)
        now eff ev he arr r_seg bs item hRel heff
        rfl (fun _ _ hc => by simp [he] at hc) rfl rfl (fun _ => rfl) (fun _ => rfl)
        (fun _ _ hc => by simp [ev] at hc)
        (fun cs0 hreads0 hrows0 => by
          obtain ⟨hd, hh⟩ := hdisp_listen cs0 hreads0 hrows0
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
        hmatch hreads hrows hnb hdue
      have hcnt2 : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s2.rows =
          mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows := by
        rw [hs2_rows]; exact hcnt_b.trans hcnt0
      have hother2 : ∀ j, j ≠ at_ → mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s2.rows j =
          mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j := fun j hne => by
        rw [hs2_rows, hrow_b j]; simp [hne, hrow0_eq j]
      have hat2 : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s2.rows at_ = ok (some row1) := by
        rw [hs2_rows, hrow_b at_]; simp
      obtain ⟨hRel2, hrows2, hnb2, hdue2⟩ := replace_listen_row_now_with (s := s) (s_a := s2) (s_b := s2_base)
        at_ eff row hlis rfl rfl rfl rfl rfl rfl rfl rfl rfl hs2_clk hs2_clk
        hcnt2 rfl hother2 hat2 hslot hRel_base hreads1 hrows_base hnb_base hdue_base
      have bump : RowBumpAt mem laws config key cookieKey deviceMtu s cs s2
          (l ++ [ev]) (h ++ [.below (.Upward (.Transport proto dg))]) :=
        ⟨hRel2, hreads1, hrows2, hnb2, hdue2, hcnt2, at_, row, eff, hslot, hrow_now_le, hother2, hat2⟩
      exact ⟨s2, [ev], harr, ⟨recordsStep_of_rowBump bump,
        RetiresWaits.of_stable ((rowMarkers_of_bump bump).mono (fun _ _ _ stable => stable.2))⟩, hAt, hOT⟩

theorem arrive_transport_listen_non_syn_records {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
    {h : List LayerEv}
    (now : U64) (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    (srcA dstA : fictionet_core.addresses.Address)
    (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8) (syns : Syns) {traffic : U8}
    (mark : dg.traffic_class = traffic)
    (addresses : fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (srcA, dstA))
    (data : fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes)
    (segIn : TcpProtoSpec.SegmentIn)
    (decoded : fictionet_proto_tcp.segment.Decoded) (seg : TcpProtoSpec.Segment)
    (at_ : Usize) (row : conn.Conn Bf Rn)
    (hRel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (hnet_of : network_of srcA dstA = ok (some net))
    (hdec : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (hsyns : syns_of dg = ok syns)
    (hign : syn_ignored decoded.fields.flags syns net = ok false)
    (hfind : Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port = ok (some at_))
    (hslot : SlotSome mem s at_ row)
    (hlis : row.state = .Listen)
    (hnon_syn : seg.header.flags.rst = true ∨ seg.header.flags.ack = true ∨
      seg.header.flags.syn = false ∨ seg.header.flags.fin = true)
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
      Tcp.take mem s net bytes syns traffic now s.device_mtu = ok (r, s') →
      Tcp.arrive_ready mem s now (.Upward (.Transport proto dg)) = ok (.Done, s'))
    {cs : Nat → List (Inc Msg)}
    (hreads : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (hrows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (hnb : NotBeforeInv deviceMtu mem laws s cs l) (hdue : DueInv deviceMtu mem laws s cs l)
    (v6ev : TcpLayerCookieListenSplit.SeatsAt mem s now proto dg net bytes decoded deviceMtu →
      TcpEffect.V6Device net deviceMtu)
    (free : FreeToTick mem s (TcpLayerStepClock.effNow s now) (.Upward (.Transport proto dg)) := by assumption) :
    ArriveOblRecords mem laws config key cookieKey deviceMtu s cs l h now (.Upward (.Transport proto dg)) :=
  ArriveOblOver.mono (fun _ _ _ kept => kept.1)
    ((arrive_transport_listen_non_syn_with (v6ev := v6ev) now proto dg srcA dstA net bytes syns mark addresses data segIn decoded seg
      at_ row hRel hnet_of hdec hsyns hign hfind hslot hlis hnon_syn hnot_full hrec_raw hseg_hdr
      hbytes_eq hloc_eq hnot_broadcast hbcast_eq hsrcv_eq hnet_pair hbelow_eq htake_arr hreads
      hrows hnb hdue).over)

theorem arrive_transport_listen_non_syn_plus {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
    {h : List LayerEv}
    (now : U64) (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    (srcA dstA : fictionet_core.addresses.Address)
    (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8) (syns : Syns) {traffic : U8}
    (mark : dg.traffic_class = traffic)
    (addresses : fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (srcA, dstA))
    (data : fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes)
    (segIn : TcpProtoSpec.SegmentIn)
    (decoded : fictionet_proto_tcp.segment.Decoded) (seg : TcpProtoSpec.Segment)
    (at_ : Usize) (row : conn.Conn Bf Rn)
    (H : TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h)
    (hnet_of : network_of srcA dstA = ok (some net))
    (hdec : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (hsyns : syns_of dg = ok syns)
    (hign : syn_ignored decoded.fields.flags syns net = ok false)
    (hfind : Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port = ok (some at_))
    (hslot : SlotSome mem s at_ row)
    (hlis : row.state = .Listen)
    (hnon_syn : seg.header.flags.rst = true ∨ seg.header.flags.ack = true ∨
      seg.header.flags.syn = false ∨ seg.header.flags.fin = true)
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
      Tcp.take mem s net bytes syns traffic now s.device_mtu = ok (r, s') →
      Tcp.arrive_ready mem s now (.Upward (.Transport proto dg)) = ok (.Done, s'))
    (v6ev : TcpLayerCookieListenSplit.SeatsAt mem s now proto dg net bytes decoded deviceMtu →
      TcpEffect.V6Device net deviceMtu)
    (free : FreeToTick mem s (TcpLayerStepClock.effNow s now) (.Upward (.Transport proto dg)) := by assumption) :
    ArriveWithWaits mem laws config key cookieKey deviceMtu s l h now (.Upward (.Transport proto dg)) :=
  TcpLayerTopJoin.arrive_with_waits_of_records H fun _ reads rows notBefore due =>
    (arrive_transport_listen_non_syn_with (v6ev := v6ev) now proto dg srcA dstA net bytes syns mark addresses data segIn decoded seg
      at_ row H.toRel hnet_of hdec hsyns hign hfind hslot hlis hnon_syn hnot_full hrec_raw hseg_hdr
      hbytes_eq hloc_eq hnot_broadcast hbcast_eq hsrcv_eq hnet_pair hbelow_eq htake_arr
      reads rows notBefore due).over

end

#print axioms arrive_transport_listen_non_syn_with
#print axioms arrive_transport_listen_non_syn_records
#print axioms arrive_transport_listen_non_syn_plus

end TcpLayerTopRowsInvPlusArrive
