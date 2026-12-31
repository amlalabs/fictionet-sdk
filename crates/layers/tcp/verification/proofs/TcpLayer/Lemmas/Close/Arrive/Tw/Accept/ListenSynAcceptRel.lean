import TcpLayer.Lemmas.Handshake.Arrive.ListenSyn.Accept.ArriveTransportListenSynWithRecords
import TcpLayer.Lemmas.RowsInvPlus.Arrive.ListenSynAcceptPlusOf
import TcpLayer.Lemmas.Cookie.Tag
import TcpLayer.Lemmas.Handshake.Listen.AcceptSynWithMtuNeZero

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopHandshakeSpecs TcpLayerTopHandshakeArriveBase
open TcpLayerTopHandshakeArriveListenSyn TcpLayerTopRowsInvPlus

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopCloseArriveTwAccept

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type}

/-- A listener selected after a timeout uses the ordinary SYN accept and
its records step. -/
theorem listen_syn_accept_rel {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : TcpHostConfig} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    (srcA dstA : fictionet_core.addresses.Address)
    (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8) (syns : Syns)
    (segIn : TcpProtoSpec.SegmentIn)
    (decoded : fictionet_proto_tcp.segment.Decoded) (seg : TcpProtoSpec.Segment)
    (at_ : Usize) (row : conn.Conn Bf Rn)
    (hRel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (hnet_of : network_of srcA dstA = ok (some net))
    (unmapped : TcpEffect.mappedOf net = false)
    (hdec : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (hign : syn_ignored decoded.fields.flags syns net = ok false)
    (htakes : ListenerTakes mem s row net decoded.fields.source_port decoded.fields.destination_port)
    (hslot : SlotSome mem s at_ row)
    (hlis : row.state = .Listen)
    (hrst : seg.header.flags.rst = false)
    (hack : seg.header.flags.ack = false)
    (hsyn : seg.header.flags.syn = true)
    (hfin : seg.header.flags.fin = false)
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
    (mssHead : decoded.options.mss.map (·.val) = seg.mssValues.head?)
    (wsHead : decoded.options.window_scale.map (·.val) = seg.wsValues.head?)
    (hts_oc : TcpProtoSpec.OptionChoice seg.tsValues
      (decoded.options.timestamps.map fun ts => (UInt32.ofNat ts.value.val, UInt32.ofNat ts.echo.val)))
    (hsp_oc : TcpSegmentRfc.isYes decoded.options.sack_permitted = seg.hasSackPermitted)
    (hsegIn_bytes : segIn.bytes = tcpOcts bytes.val)
    (hsegIn_loc : segIn.ip.localAddress = tcpToAddr dstA)
    (hsourceMatch : segIn.facts.sourceUnspecified = unspecifiedSource (tcpToAddr srcA))
    (hsegIn_ret : segIn.facts.returnRoute = none)
    (apart : NoneOwed l ⟨⟨tcpToAddr dstA, UInt16.ofNat decoded.fields.destination_port.val⟩,
      ⟨tcpToAddr srcA, UInt16.ofNat decoded.fields.source_port.val⟩⟩)
    (hdisc_false : TcpProtoSpec.discardsSyn
      ({ segment := seg, broadcastDestination := segIn.facts.broadcastDestination,
         sourceValid := segIn.facts.sourceValid, more := segIn.facts.more,
         ce := segIn.facts.ce, returnRoute := segIn.facts.returnRoute,
         sourceUnspecified := unspecifiedSource (tcpToAddr srcA) } : TcpProtoSpec.Arrival) = false)
    (hnotGroup : segIn.facts.broadcastDestination = false)
    (hloc_grp_false : (netSwap (netOf net)).localGroup = false)
    (hbelow_eq : tcpReading.below (downs h) (.record (.Upward (.Transport proto dg))) =
      .host (.segment (tcpToAddr srcA) (tcpToAddr dstA) segIn))
    (eff : U64) (ts_off : U32) (s2 : Tcp M Bf Rn Rw Ow) (row' : conn.Conn Bf Rn)
    (sg : arrive.Seg) (ends : conn.Ends)
    (heff : eff.val = max s.clock.val (callTime now))
    (hsg_seq : sg.seq = decoded.fields.sequence)
    (hsg_flags : sg.flags = decoded.fields.flags)
    (hsg_stamps : sg.stamps = (decoded.options.timestamps.map fun t => (t.value, t.echo)))
    (hsg_window : sg.window = decoded.fields.window)
    (hhel : ends.local_port = decoded.fields.destination_port)
    (hher : ends.remote_port = decoded.fields.source_port)
    (hhen : ends.network = swapNet net)
    (htsOffset : ts_offset s.key ends = ok ts_off)
    (hacc : user.Conn.accept_syn_with_mtu
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      { row with now := eff } decoded.options.mss decoded.options.window_scale decoded.options.sack_permitted
      sg ends eff deviceMtu = ok row')
    (usable : ListenSynMssUsable deviceMtu net row decoded)
    (finalOwed : s2.owed = s.owed) (finalOwedStart : s2.owed_start = s.owed_start)
    (finalOwedLen : s2.owed_len = s.owed_len)
    (finalKey : s2.key = s.key) (finalTurn : s2.turn = s.turn) (finalReports : s2.reports_owed = s.reports_owed)
    (finalAdvice : s2.advice_owed = s.advice_owed)
    (finalDeferred : s2.deferred_mask = s.deferred_mask) (finalDeferredAt : s2.deferred_at = s.deferred_at)
    (finalClock : s2.clock = eff)
    (finalCount : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s2.rows =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows)
    (finalSelected : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s2.rows at_ =
      ok (some { row' with incarnation.send_cold := { row'.send_cold with ts_offset := TcpLayerTopHandshakeConnSpecs.listenOffset row' ts_off } }))
    (finalOther : ∀ j, j ≠ at_ → mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s2.rows j =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j)
    {cs : Nat → List (Inc Msg)}
    (hreads : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (hrows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (hnb : NotBeforeInv deviceMtu mem laws s cs l) (hdue : DueInv deviceMtu mem laws s cs l)
    (hs'_gen : s2.generation = s.generation := by first | rfl | assumption)
    (hs'_ck : s2.cookies = s.cookies := by first | rfl | assumption)
    (hs'_dev : s2.device_mtu = s.device_mtu := by first | rfl | assumption)
    (v6ev : TcpEffect.V6Device net deviceMtu) {s' : Tcp M Bf Rn Rw Ow} {taken seated : conn.Conn Bf Rn}
    (numbered : TcpLayerSynNumbered.Numbered mem s2 s' at_ taken seated) :
    ∃ es, TcpTopRel mem laws config key cookieKey deviceMtu s' (l ++ es) (h ++ .below (.Upward (.Transport proto dg)) :: answer .Done) ∧
      (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).At ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now) es ∧
      OnTime (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)) l es
        ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now) ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now) ∧
      RecordsStep mem laws config key cookieKey deviceMtu s cs s' (l ++ es) := by
  have roomEnds : (if ({ row with now := eff } : conn.Conn Bf Rn).settings.offer_timestamps &&
      sg.stamps.isSome then 12 else 0) < (TcpEffect.deviceMss ends.network deviceMtu).val := by
    have same : sg.stamps.isSome = decoded.options.timestamps.isSome := by
      rw [hsg_stamps, Option.isSome_map]
    show (if row.settings.offer_timestamps && sg.stamps.isSome then 12 else 0) < _
    rw [same, hhen]
    revert usable; unfold ListenSynMssUsable; generalize net = n; cases n <;> exact id
  have positive : row'.agreed.send_mss ≠ 0#u64 :=
    TcpLayerListenMtu.accept_syn_with_mtu_ne_zero _ _ _ _ _ _ _ _ _ sg ends eff deviceMtu hacc roomEnds
  have accepted :=
    listen_syn_records_of_step (v6ev := v6ev) now proto dg srcA dstA net bytes syns segIn decoded seg at_ row
      hRel hnet_of unmapped hdec hign htakes hslot hlis hrst hack hsyn hfin hrec_raw hseg_hdr mssHead wsHead
      hts_oc hsp_oc hsegIn_bytes hsegIn_loc hsourceMatch hsegIn_ret apart hdisc_false hnotGroup
      hloc_grp_false hbelow_eq usable eff ts_off s2 row' sg ends heff hsg_seq hsg_flags hsg_window
      hsg_stamps hhel hher hhen htsOffset hacc positive finalOwed finalOwedStart finalOwedLen finalKey finalTurn
      finalReports finalAdvice finalDeferred finalDeferredAt finalClock finalCount finalSelected
      finalOther hs'_gen ⟨hreads, hrows, hnb, hdue⟩
  exact TcpLayerTopRowsInvPlusArrive.listenSynAccept_numbered hrows hslot hlis accepted numbered

#print axioms listen_syn_accept_rel

end TcpLayerTopCloseArriveTwAccept
