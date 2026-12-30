import TcpLayer.Top.Join.ResolutionTakeGeneral
import TcpLayer.Effect.Tcp.PlanRowWaiter
import TcpLayer.Lemmas.Handshake.Listen.Still
import TcpLayer.Lemmas.Handshake.Listen.MappedAfterTimeout
import TcpLayer.Lemmas.Handshake.Cookie.Compose.Seat
import TcpLayer.Lemmas.Handshake.Cookie.Path2.Front
import TcpLayer.Lemmas.Handshake.Cookie.Path2.ConfirmCases
import TcpLayer.Lemmas.Handshake.Cookie.Path2.Take
import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import TcpSegment
import Endpoints
import TcpLayer.Effect.Tcp.RowWouldOweReset
import TcpLayer.Effect.Tcp.StepClock
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Arrive.Over
import TcpLayer.Lemmas.Calls.TakeSegSpec
import TcpLayer.Lemmas.Close.Arrive.Common.CannotReopen
import TcpLayer.Lemmas.Close.Arrive.Tw.Listener.ListenerDispatch
import TcpLayer.Lemmas.Close.Arrive.Untaken.Be32HdrPortsFlags
import TcpLayer.Lemmas.Handshake.Arrive.Base.ArriveReadyOfTakeWithCe
import TcpLayer.Lemmas.Handshake.Arrive.Dispatch.ReplaceListenRowNowRel
import TcpLayer.Lemmas.Handshake.Arrive.ListenSyn.Accept.ArriveTransportListenSynWithRecords
import TcpLayer.Lemmas.Handshake.Arrive.ListenSyn.Step
import TcpLayer.Lemmas.Handshake.Arrive.ListenSyn.Timestamps
import TcpLayer.Lemmas.Handshake.Arrive.ListenSyn.ZeroMss.ReplaceListenerAfterZeroMss
import TcpLayer.Lemmas.Handshake.SynRecv.Due.RowsEquivSteps
import TcpLayer.Lemmas.Handshake.SynRecv.DuePlus.Observers.SynRecvEstablishedFalse
import TcpLayer.Lemmas.Handshake.SynRecv.Take
import TcpLayer.Lemmas.Handshake.TakeRow
import TcpLayer.Lemmas.Row.Reads.OpenedPassiveOfListen
import TcpLayer.Lemmas.RowsInvPlus.Arrive.ListenSynAcceptPlusOf
import TcpLayer.Lemmas.RowsInvPlus.Arrive.ObserveListenerIgnoredSegmentWith
import TcpLayer.Lemmas.RowsInvPlus.Arrive.ReplaceListenRowNowWith
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.Tier1.ListenSynWouldOweResetDecoded
import TcpLayer.Lemmas.Timers.Emit.Row.PlanRowResult
import TcpLayer.Lemmas.Generation.Keep
import TcpLayer.Effect.Arrive.Constants
import TcpLayer.Effect.Arrive.Has
import TcpLayer.Effect.Conn.TxTos
import TcpLayer.Lemmas.Cookie.NoKey
import TcpLayer.Lemmas.Cookie.Tag
import TcpLayer.Lemmas.Handshake.Cookie.ListenMtu
import TcpLayer.Lemmas.Handshake.Listen.UntakenMtu
import TcpLayer.Lemmas.Handshake.Listen.IgnoredMtuFree
import TcpLayer.Lemmas.Handshake.Listen.AcceptSynWithMtuNeZero
import TcpLayer.Lemmas.Handshake.Listen.ListenWithMtuAccept
import TcpLayer.Lemmas.Handshake.Listen.RowReadsMtu
import TcpLayer.Lemmas.Handshake.Listen.TakeOutMtu

/-! # A listener left by the arrival's tick takes the segment, at a named witness

The arrival's tick on `s0` returned the row at `slot` to `LISTEN` beside any other
listener on its port (`htick`, `ListenerTakes`), and the native receive keeps `slot`:
`take_general` does not look the segment up again after a tick that leaves the row open.
`listen_tick_records` follows that run on `s0` through every
listener outcome on the ticked host `after`, related at the witness `cs` of `after`: each
state the arrival reaches is related and is a records step from `after` and `cs`.

* `<RST>`, or no `<ACK>` and no `<SYN>`: ignored (`observe_listener_ignored_segment_with`);
* a full reset ring and a reset owed: untaken, offered (`listen_untaken_with_mtu`, at the device MTU);
* `<ACK>` with room: a queued `<RST>` (`step_host_reply_owe_with`, `replace_listen_row_now_with`);
* a usable `<SYN>`: accepted (`listen_syn_records_of_step`, `listenSynAccept_numbered`);
* a `<SYN>` whose MSS leaves no room: a queued `<RST,ACK>` (`take_listener_zero_mss_with_room`,
  `replace_listener_after_zero_mss_with`).

Each is lifted back to the arrival on `s`. The plain relation (`ArriveObl`) and the carried
one (`ArriveOblPlus`, `listen_tick_plus`) both follow (`ArriveOblOver.mono`).
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly TcpLayerTopHandshakeArriveBase
open TcpLayerTopRowsInvPlus
open TcpLayerTopArriveOver (ArriveOblOver)
open TcpLayerArrive (ok_inj)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopRowsInvPlusArriveListenTick

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-- **The listener at `slot` after the arrival's tick, at the witness `cs` of `after`.** -/
theorem listen_tick_records
    {s s0 after : Tcp M Bf Rn Rw Ow} {l events : List (CallsEv Msg)} {h : List LayerEv}
    {now eff : U64} {proto : U8} {dg : fictionet_interface_datagrams.Datagram (Slice U8)}
    {src dst : fictionet_core.addresses.Address} {net : fictionet_proto_tcp.segment.Network}
    {bytes : Slice U8} {decoded : fictionet_proto_tcp.segment.Decoded}
    {seg : arrive.Seg} {sy : Syns} {ce : Bool}
    {slot : Usize} {current : conn.Conn Bf Rn}
    (hprepare : 0 < s.owed_len.val → OwesReply mem s now)
    (haddr : fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst))
    (hnet : network_of src dst = ok (some net))
    (hbytes : fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes)
    (hdec : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (hseg : arrive.seg_of decoded (Slice.len bytes) = ok seg)
    (hsy : syns_of dg = ok sy)
    (hign : syn_ignored decoded.fields.flags sy net = ok false)
    (hign_seg : syn_ignored seg.flags sy net = ok false)
    (hunicast : ((match dg.delivery with | .Unicast => false | _ => true) || (netSwap (netOf net)).localGroup) = false)
    (hcontrol : ((seg.flags &&& arrive.RST) != 0#u8) = false →
      MayOweReset (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (tcpCookieTags cookieKey) l
        (tcpReading.below (downs h) (.record (.Upward (.Transport proto dg)))))
    (hs0_clk_eq : s0.clock = eff)
    (sameLen : after.owed_len = s.owed_len)
    (hfind_s0 : Tcp.find_for mem s0 net decoded.fields.source_port decoded.fields.destination_port =
      ok (some slot))
    (htick : Tcp.tick_row_for_take mem s0 slot eff = ok (false, after))
    (htakes_after : TcpLayerTopHandshakeSpecs.ListenerTakes mem after current net
      decoded.fields.source_port decoded.fields.destination_port)
    (hslot_after : SlotSome mem after slot current)
    (hlistens : current.state = .Listen)
    (hafter_clk : after.clock = eff)
    (heff_clk : eff.val = (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now)
    (hRel_after : TcpTopRel mem laws config key cookieKey deviceMtu after (l ++ events) h)
    {cs : Nat → List (Inc Msg)}
    (reads0 : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog (l ++ events)) cs (tcpCookieTags cookieKey))
    (rows0 : RowsInv mem laws config key cookieKey deviceMtu after cs (l ++ events))
    (nb0 : NotBeforeInv deviceMtu mem laws after cs (l ++ events)) (due0 : DueInv deviceMtu mem laws after cs (l ++ events))
    (hAt : (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).At eff.val events)
    (hOT : OnTime (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)) l events eff.val eff.val)
    (hpublic : ∀ r final, Tcp.take_general_with_mtu mem s0 net bytes sy ce eff deviceMtu = ok (r, final) →
      Tcp.arrive_ready mem s now (.Upward (.Transport proto dg)) = ok (.Done, final))
    (v6ev : TcpEffect.V6Device net deviceMtu) :
    ArriveOblOver mem config key cookieKey deviceMtu
      (fun s' l' h' => TcpTopRel mem laws config key cookieKey deviceMtu s' l' h' ∧
        RecordsStep mem laws config key cookieKey deviceMtu after cs s' l' ∧
        (∃ suffix, l' = l ++ events ++ suffix) ∧
        ∀ j, j ≠ slot → mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s'.rows j =
          mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row after.rows j)
      s l h now (.Upward (.Transport proto dg)) := by
  let bR := mem.coreconvertAsRefSelf_BufferSliceU8Inst
  let bM := mem.coreconvertAsMutSelf_BufferSliceU8Inst
  let eR := mem.coreconvertAsRefSelf_RunsSliceRunInst
  let eM := mem.coreconvertAsMutSelf_RunsSliceRunInst
  have hs0_self : ({ s0 with clock := eff } : Tcp M Bf Rn Rw Ow) = s0 := by
    have hclk : s0.clock = eff := hs0_clk_eq
    cases s0; simp only [Tcp.mk.injEq, true_and, and_true]; exact hclk.symm
  have hs0_clk : Tcp.step_clock mem s0 eff = ok (eff, { s0 with clock := eff }) := by
    rw [hs0_self]; exact TcpLayerStepClock.step_clock_at_clock mem hs0_clk_eq
  have hfind_s0' : Tcp.find_for mem { s0 with clock := eff } net decoded.fields.source_port
      decoded.fields.destination_port = ok (some slot) := by rw [hs0_self]; exact hfind_s0
  have htick' : Tcp.tick_row_for_take mem { s0 with clock := eff } slot eff = ok (false, after) := by
    rw [hs0_self]; exact htick
  have suffixClock : (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock (l ++ events) eff = eff.val := by
    unfold Rfc.clock; rw [← hRel_after.clock_inv.clock_eq, hafter_clk]; clock_max
  have effective : eff.val = max after.clock.val (Machines.callTime eff) := by
    rw [hafter_clk]; clock_max
  -- Lift a taken arrival on `after` back to `s`.
  have staysOutside {r : Arrived} {final : Tcp M Bf Rn Rw Ow}
      (run : Tcp.take_general_with_mtu mem s0 net bytes sy ce eff deviceMtu = ok (r, final)) :=
    TcpLayerTopJoin.take_other_of_retained_tick laws hs0_clk hdec hseg hign_seg hfind_s0' htick'
      hslot_after (fun timeWait => conn.State.noConfusion (hlistens.symm.trans timeWait)) run
  have finish (r : Arrived) (final : Tcp M Bf Rn Rw Ow) (suffix : List (CallsEv Msg))
      (run : Tcp.take_general_with_mtu mem s0 net bytes sy ce eff deviceMtu = ok (r, final))
      (related : TcpTopRel mem laws config key cookieKey deviceMtu final (l ++ events ++ suffix)
        (h ++ [.below (.Upward (.Transport proto dg))]))
      (step : RecordsStep mem laws config key cookieKey deviceMtu after cs final (l ++ events ++ suffix))
      (atSuf : (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).At eff.val suffix)
      (onSuf : OnTime (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)) (l ++ events) suffix eff.val eff.val) :
      ArriveOblOver mem config key cookieKey deviceMtu
        (fun s' l' h' => TcpTopRel mem laws config key cookieKey deviceMtu s' l' h' ∧
          RecordsStep mem laws config key cookieKey deviceMtu after cs s' l' ∧
          (∃ suffix, l' = l ++ events ++ suffix) ∧
        ∀ j, j ≠ slot → mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s'.rows j =
          mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row after.rows j)
        s l h now (.Upward (.Transport proto dg)) := by
    refine ⟨.Done, final, hpublic r final run, trivial, .inl ⟨events ++ suffix, ⟨?_, ?_, ⟨suffix, (List.append_assoc l events suffix).symm⟩, staysOutside run⟩, ?_, ?_, ?_, ?_⟩⟩
    · simpa only [answer, ← List.append_assoc] using related
    · simpa only [← List.append_assoc] using step
    · rw [← heff_clk]
      intro event member time recorded
      rcases List.mem_append.mp member with earlier | later
      · exact hAt event earlier time recorded
      · exact atSuf event later time recorded
    · rw [← heff_clk]
      intro recoverable
      simpa only [List.append_assoc] using onSuf (hOT recoverable)
    · intro impossible; cases impossible
    · intro x impossible; cases impossible
  have readRow : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row after.rows slot =
      ok (some current) := by obtain ⟨_, _, _, r⟩ := hslot_after; exact r
  obtain ⟨_, back, readAgain, mutate⟩ := laws.rows.1 after.rows slot
  rw [readRow] at readAgain; obtain rfl := Result.ok_injective readAgain
  obtain ⟨ends, readEnds, endsLocal, endsRemote, endsNet⟩ :=
    TcpLayerTopHandshakeRowSpecs.ends_of_spec net decoded.fields.source_port decoded.fields.destination_port
  obtain ⟨present, echo, stampMarks⟩ := TcpLayerTopHandshakeSynRecvTake.stampMarks_exists seg
  have localTime : current.now.val ≤ eff.val := by
    rw [← hafter_clk]; exact hRel_after.clock_inv.row_now_le slot current hslot_after
  have wakeFar : current.incarnation.timers.wake = seq.FAR :=
    ((rows0.slot_wf slot current hslot_after).listener hlistens).1
  have reportsKeep : (current.reports.pending || after.reports_owed) = after.reports_owed := by
    cases ho : after.reports_owed
    · rw [hRel_after.host_queue.reports_owed_sound ho slot current hslot_after]; rfl
    · exact Bool.or_true _
  obtain ⟨src', dst', net', bytes', _, _, input, addresses', network', data',
    _, _, inputBytes, inputLocal, broadcast, sourceValid, pairNet, below, _, _⟩ :=
    arrive_transport_setup mem proto dg h
  rw [haddr] at addresses'; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective addresses')
  rw [hnet] at network'; obtain rfl := Option.some.inj (Result.ok_injective network')
  rw [hbytes] at data'; obtain rfl := Result.ok_injective data'
  obtain ⟨wireSegment, received, header, options⟩ :=
    TcpLayerCalls.decode_received_rfc_with_options net bytes (.Ok decoded) hdec
  have wire : Received (TcpSegmentRfc.netOf net) (tcpOcts bytes.val) (.accept wireSegment) := by
    cases net <;> exact received
  obtain ⟨_, _, _, offset, _⟩ := TcpLayerTopCloseArriveUntaken.decode_received_ok_hdr_facts hdec
  obtain ⟨observedSeg, readSeg, seqField, ackField, flagsField, windowField, _, _, textField, stampsField⟩ :=
    TcpLayerTopCloseArriveUntaken.seg_of_spec decoded bytes offset
  rw [hseg] at readSeg; obtain rfl := Result.ok_injective readSeg
  have wireFlags : wireSegment.header.flags = Flags.ofNat seg.flags.val := by rw [header, flagsField]
  let arriving : HostForm.Arriving := ⟨tcpToAddr src, tcpToAddr dst, input, wireSegment⟩
  have accepted : arriving.Accepted := by
    refine ⟨netSwap (TcpSegmentRfc.netOf net), pairNet _ _, ?_⟩
    change Received (netSwap (TcpSegmentRfc.netOf net)) input.bytes (.accept wireSegment)
    rw [inputBytes]; exact TcpLayerTopCloseArriveCommon.received_netSwap wire
  have pair : arriving.pair = ⟨⟨tcpToAddr dst, UInt16.ofNat decoded.fields.destination_port.val⟩,
      ⟨tcpToAddr src, UInt16.ofNat decoded.fields.source_port.val⟩⟩ := by
    simp [HostForm.Arriving.pair, arriving, header]
  obtain ⟨mode, readMode, guard⟩ := TcpLayerHost.syn_ignored_rfc dg net seg.flags wireSegment wireFlags
  rw [hsy] at readMode; obtain rfl := Result.ok_injective readMode
  rw [hign_seg] at guard
  have noSynDiscard : discardsSyn arriving.arrival = false := by
    unfold HostForm.Arriving.arrival; dsimp only [arriving]
    rw [broadcast, sourceValid, ← netOf_source_of_network hnet]
    unfold discardsSyn
    cases net <;> exact (Result.ok_injective guard).symm
  have notGroup : discardsBroadcast arriving.arrival = false := broadcast.trans hunicast
  have resetBit : (Flags.ofNat seg.flags.val).rst = ((seg.flags &&& arrive.RST) != 0#u8) := by
    have test := TcpLayerArrive.has_rst seg.flags
    rw [TcpLayerHas.has_eq] at test
    exact (Result.ok_injective test).symm
  have ackBit : (Flags.ofNat seg.flags.val).ack = ((seg.flags &&& arrive.ACK) != 0#u8) := by
    have test := TcpLayerArrive.has_ack seg.flags
    rw [TcpLayerHas.has_eq] at test
    exact (Result.ok_injective test).symm
  have synBit : (Flags.ofNat seg.flags.val).syn = ((seg.flags &&& arrive.SYN) != 0#u8) := by
    have test := TcpLayerArrive.has_syn seg.flags
    rw [TcpLayerHas.has_eq] at test
    exact (Result.ok_injective test).symm
  have finBit : (Flags.ofNat seg.flags.val).fin = ((seg.flags &&& arrive.FIN) != 0#u8) := by
    have test := TcpLayerArrive.has_fin seg.flags
    rw [TcpLayerHas.has_eq] at test
    exact (Result.ok_injective test).symm
  -- The confirm hook on the listener: a confirming <ACK> it seats (RFC 4987 §3.6), or the host
  -- as it was.
  rcases TcpLayerCookieListenSplit.confirm_cases_with_mtu laws (mtu := deviceMtu) (net := net) (decoded := decoded) (sg := seg)
      (syns := sy) (eff := eff) readRow with quietRun | seated
  rotate_left
  · obtain ⟨r, final, suffix, run, related, atSuf, onSuf, step, _⟩ :=
      TcpLayerCookieListenSplit.seatOut_of_datagram (v6ev := v6ev) (ce := ce) TcpLayerCookieCompose.cookieSeatStep
        haddr hnet hbytes hsy hdec hseg hign_seg hunicast hs0_clk (.kept hfind_s0' htick') hslot_after
        hlistens htakes_after hafter_clk hRel_after reads0 rows0 nb0 due0 seated
    exact finish r final suffix run (by simpa only [answer] using related) step atSuf onSuf
  by_cases ignore : (seg.flags &&& arrive.RST) ≠ 0#u8 ∨ ((seg.flags &&& arrive.RST) = 0#u8 ∧
      (seg.flags &&& arrive.ACK) = 0#u8 ∧
      ((seg.flags &&& arrive.SYN) = 0#u8 ∨ (seg.flags &&& arrive.FIN) ≠ 0#u8))
  · -- Ignored segment (RST, or neither ACK nor SYN, or SYN+FIN).
    have hwrF : Tcp.row_would_owe_reset mem after slot seg = ok false := by
      rcases ignore with hr | ⟨hnr, hna, _⟩
      · exact TcpLayerRowWouldOweReset.reset_eq mem readRow hr
      · rw [TcpLayerRowWouldOweReset.listen_eq mem readRow hlistens hnr, hna]; rfl
    have howF : Tcp.syn_would_owe_reset mem after slot seg decoded.options.mss net deviceMtu = ok false :=
      TcpLayerListenIgnoredMtu.syn_would_owe_reset_listen_ignored mem readRow hlistens seg _ net deviceMtu
        ignore
    have take := TcpLayerListenTakeMtu.takeOut_of_lookup mem laws (ce := ce) (wr := false) hs0_clk hdec hseg
      hign_seg (.kept hfind_s0' htick') quietRun stampMarks mutate (fun timeWait => nomatch hlistens.symm.trans timeWait) readEnds (fun _ => hwrF) (fun _ _ => howF)
    let ready : conn.Conn Bf Rn := { current with now := eff }
    have answered0 : arrive_row_with bR bM eR eM current after.key after.micros decoded seg bytes net
        decoded.fields.source_port decoded.fields.destination_port ce (TcpEffect.rowSynOffer current seg) eff = ok (.None, ready) := by
      refine TcpLayerListenMtu.listener_row_reads bR bM eR eM current after.key decoded seg bytes net ce eff ends
        readEnds hlistens wakeFar localTime (TcpLayerListenMtu.listener_still (row := current) rows0 hslot_after hlistens) ?_
      have ls := TcpLayerTopHandshakeConnSpecs.listen_spec bR bM eR eM ready after.key
        decoded.options.mss decoded.options.window_scale decoded.options.sack_permitted seg ends eff
      rcases ignore with hr | ⟨hnr, hna, hdrop⟩
      · exact ls.1 (bne_iff_ne.mpr hr)
      · exact ls.2.2.2 hnr hna (hdrop.imp id (fun hf => bne_iff_ne.mpr hf))
    have answered : arrive_row_with_mtu bR bM eR eM current after.key after.micros decoded seg bytes net
        decoded.fields.source_port decoded.fields.destination_port ce (TcpEffect.rowSynOffer current seg) eff
        deviceMtu = ok (.None, ready) := by
      rw [TcpLayerListenIgnoredMtu.arrive_row_with_mtu_ignored _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ deviceMtu 0#u32
        ignore]
      exact answered0
    have marks : TcpLayerTopHandshakeSynRecvTake.ResetMarks bR bM eR eM ready 0#u8 none :=
      ⟨fun _ => ⟨rfl, rfl⟩, fun st => absurd hlistens st.2⟩
    have run := (take.2 (fun h0 => by cases h0.2) .None ready ready 0#u8 none answered
      (TcpEffect.settle_taken_syn_same (.inr (TcpEffect.synUnsent_listen hlistens))) marks).1 rfl
    have ignores (mmsS : Nat) (offer : Bool) : TcpProtoSpec.ListenOk mmsS offer arriving.arrival .ignore true := by
      rcases ignore with hr | ⟨hnr, hna, hdrop⟩
      · refine .inr (.inr (.inl ?_))
        change wireSegment.header.flags.rst = true; rw [wireFlags, resetBit]; exact bne_iff_ne.mpr hr
      · refine .inr (.inr (.inr ?_))
        refine ⟨by change wireSegment.header.flags.rst = false; rw [wireFlags, resetBit, hnr]; rfl,
          by change wireSegment.header.flags.ack = false; rw [wireFlags, ackBit, hna]; rfl, ?_⟩
        rcases hdrop with hns | hfin
        · left; change wireSegment.header.flags.syn = false; rw [wireFlags, synBit, hns]; rfl
        · right; refine ⟨rfl, ?_⟩
          change wireSegment.header.flags.fin = true; rw [wireFlags, finBit]; exact bne_iff_ne.mpr hfin
    obtain ⟨suffix, related, atSuf, onSuf, step⟩ :=
      TcpLayerTopRowsInvPlusArrive.observe_listener_ignored_segment_with eff proto dg hRel_after
        hafter_clk hslot_after hlistens mutate hnet htakes_after pair inputLocal accepted
        (Bool.or_eq_false_iff.mpr ⟨notGroup, noSynDiscard⟩) ignores below reads0 rows0 nb0 due0
    exact finish _ _ suffix run related step atSuf onSuf
  · have noRst : (seg.flags &&& arrive.RST) = 0#u8 := not_not.mp (fun h0 => ignore (.inl h0))
    have flagged : (seg.flags &&& arrive.ACK) ≠ 0#u8 ∨
        ((seg.flags &&& arrive.SYN) ≠ 0#u8 ∧ (seg.flags &&& arrive.FIN) = 0#u8) := by
      by_contra hnone; simp only [not_or, not_and, not_not] at hnone
      by_cases hsyn : (seg.flags &&& arrive.SYN) = 0#u8
      · exact ignore (.inr ⟨noRst, hnone.1, .inl hsyn⟩)
      · exact ignore (.inr ⟨noRst, hnone.1, .inr (hnone.2 hsyn)⟩)
    have wireRst : wireSegment.header.flags.rst = false := by
      rw [wireFlags, resetBit, noRst]; rfl
    have wouldReset : Tcp.row_would_owe_reset mem after slot seg =
        ok ((seg.flags &&& arrive.ACK) != 0#u8) := by
      exact TcpLayerRowWouldOweReset.listen_eq mem readRow hlistens noRst
    -- The listener owes a reset: to an ACK (RFC 9293 section 3.10.7.2), or to a SYN whose MSS at
    -- the device MTU leaves the SYN,ACK no room (RFC 9293 section 3.7.1).
    let Owes : Prop := (seg.flags &&& arrive.ACK) ≠ 0#u8 ∨ ((seg.flags &&& arrive.SYN) ≠ 0#u8 ∧
      (seg.flags &&& arrive.FIN) = 0#u8 ∧
      ¬ TcpLayerTopHandshakeArriveListenSyn.ListenSynMssUsable deviceMtu net current decoded)
    by_cases offered : after.owed_len = Slice.len ((owedLaw laws).view after.owed) ∧ Owes
    · -- A full reset ring and a reset owed: untaken, offered.
      have owesRun : Tcp.row_would_owe_reset mem after slot seg = ok true ∨
          (Tcp.row_would_owe_reset mem after slot seg = ok false ∧
            Tcp.syn_would_owe_reset mem after slot seg decoded.options.mss net deviceMtu = ok true) := by
        by_cases ackSet : (seg.flags &&& arrive.ACK) ≠ 0#u8
        · exact .inl (by rw [wouldReset, bne_iff_ne.mpr ackSet])
        · rcases offered.2 with ack | ⟨syn, noFin, rejected⟩
          · exact absurd ack ackSet
          · refine .inr ⟨by rw [wouldReset, not_not.mp ackSet]; rfl, ?_⟩
            exact TcpLayerListenMtu.syn_would_owe_reset_listen_rejected mem after readRow hlistens hdec hseg
              syn noRst noFin rejected
      have take := TcpLayerListenMtu.listen_untaken_with_mtu mem laws (ce := ce) (bytes := bytes) hs0_clk hdec
        hseg hign_seg (.kept hfind_s0' htick') quietRun readRow hlistens offered.1 owesRun
      have positive : 0 < s.owed_len.val := by
        rw [← sameLen, offered.1, Slice.len_val]; exact hRel_after.clock_inv.owed_cap_pos
      have offeredRel : TcpTopRel mem laws config key cookieKey deviceMtu after (l ++ events)
          (h ++ [.offered (.Upward (.Transport proto dg))]) := by
        refine { hRel_after with kept := { hRel_after.kept with
          below := ?_, above := ?_, up := ?_, down := ?_ } }
        · simpa [tookBelow_append, tookBelow] using hRel_after.kept.below
        · simpa [tookAbove_append, tookAbove] using hRel_after.kept.above
        · simpa only [ups_append, show ups ([.offered (.Upward (.Transport proto dg))] : List LayerEv) = []
            from rfl, List.append_nil] using hRel_after.kept.up
        · simpa only [downs_append, show downs ([.offered (.Upward (.Transport proto dg))] : List LayerEv) = []
            from rfl, List.append_nil] using hRel_after.kept.down
      refine ⟨.Done, after, hpublic _ _ take, trivial, Or.inr ⟨rfl, hprepare positive,
        hcontrol (by simp [noRst]), events, ⟨offeredRel, ⟨cs, reads0, rows0, nb0, due0, id⟩, ⟨[], (List.append_nil _).symm⟩, fun _ _ => rfl⟩, ?_, ?_⟩⟩
      · rw [← heff_clk]; exact hAt
      · rw [← heff_clk]; exact hOT
    · have roomOf (owes : Owes) :
          after.owed_len.val < ((owedLaw laws).view after.owed).length := by
        have le := hRel_after.clock_inv.owed_len_le
        have ne : after.owed_len.val ≠ ((owedLaw laws).view after.owed).length := fun same =>
          offered ⟨UScalar.eq_of_val_eq (by rw [Slice.len_val]; exact same), owes⟩
        omega
      by_cases ackSet : (seg.flags &&& arrive.ACK) ≠ 0#u8
      · -- A non-RST ACK with room: a queued reset.
        have room := roomOf (.inl ackSet)
        have roomNe : after.owed_len ≠ Slice.len ((owedLaw laws).view after.owed) := fun full =>
          (Nat.ne_of_lt room) (by rw [← Slice.len_val]; exact congrArg UScalar.val full)
        have take := TcpLayerListenTakeMtu.takeOut_of_lookup mem laws (ce := ce) (wr := true) hs0_clk hdec hseg
          hign_seg (.kept hfind_s0' htick') quietRun stampMarks mutate (fun timeWait => nomatch hlistens.symm.trans timeWait) readEnds (fun full => (roomNe full).elim)
          (fun full _ => (roomNe full).elim)
        let ready : conn.Conn Bf Rn := { current with now := eff }
        have answered : arrive_row_with_mtu bR bM eR eM current after.key after.micros decoded seg bytes net
            decoded.fields.source_port decoded.fields.destination_port ce (TcpEffect.rowSynOffer current seg) eff
            deviceMtu = ok (.Reset seg.ack, ready) := by
          rw [TcpLayerCookieListenMtu.arrive_row_with_mtu_free _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ deviceMtu 0#u32
            (.inr (.inl (bne_iff_ne.mpr ackSet))), TcpLayerTakeGeneral.arrive_row_with_mtu_zero]
          exact TcpLayerListenMtu.listener_row_reads bR bM eR eM current after.key decoded seg bytes net ce eff ends
            readEnds hlistens wakeFar localTime (TcpLayerListenMtu.listener_still (row := current) rows0 hslot_after hlistens)
            ((TcpLayerTopHandshakeConnSpecs.listen_spec bR bM eR eM ready after.key
              decoded.options.mss decoded.options.window_scale decoded.options.sack_permitted seg ends eff).2.1
              noRst (bne_iff_ne.mpr ackSet))
        let writes : Tcp M Bf Rn Rw Ow :=
          { after with rows := back (some ready), reports_owed := ready.reports.pending || after.reports_owed }
        obtain ⟨final, enqueue, finalRows, finalKey, finalTurn, _, _, finalReports, finalAdvice, finalMask,
          finalDeferred, finalStart, finalCap, _, queued⟩ :=
          TcpLayerTopHandshakeSpecs.owe_with_ts_spec_full laws writes hRel_after.clock_inv.owed_cap_pos
            hRel_after.clock_inv.owed_cap_ok hRel_after.clock_inv.owed_start_lt room ends
            (.Reset seg.ack) 0#u8 none present 0#u32 echo
        have marks : TcpLayerTopHandshakeSynRecvTake.ResetMarks bR bM eR eM ready 0#u8 none :=
          ⟨fun _ => ⟨rfl, rfl⟩, fun st => absurd hlistens st.2⟩
        have run := (take.2 (fun full => roomNe full.1) (.Reset seg.ack) ready ready 0#u8 none answered
          (TcpEffect.settle_taken_syn_same (.inr (TcpEffect.synUnsent_listen hlistens))) marks).2
          final (fun h0 => by cases h0)
          (by
            have listenZero : TcpLayerTopCloseSpec.resetTimestampValue ready = 0#u32 := by
              unfold TcpLayerTopCloseSpec.resetTimestampValue
              rw [show ready.incarnation.state = .Listen from hlistens]
            rw [listenZero]
            exact enqueue)
        have finalClock : final.clock = eff :=
          (TcpLayerTopHandshakeArriveBase.owe_with_ts_clock enqueue).trans hafter_clk
        obtain ⟨finalLen, finalOld, item, finalNew, itemEnds, itemTos, itemHop, _, _, _, itemMss, itemReply⟩ :=
          queued (fun h0 => by cases h0)
        have itemPair : endsToPair item.ends = arriving.pair := by
          rw [itemEnds, pair]; exact TcpLayerTopCloseArriveTwListener.ends_pair hnet readEnds
        obtain ⟨reply, replyBytes, replyOk, itemMatches, sp, dp, sq, _, replyFlags, _, _⟩ :=
          TcpLayerTopHandshakeArriveDispatch.build_owed_reset_seg arriving
            (netSwap (TcpSegmentRfc.netOf net)) item (by rw [pair]; exact pairNet _ _)
            itemPair itemTos itemHop
        have wireAck : wireSegment.header.flags.ack = true := by
          rw [wireFlags, ackBit]; exact bne_iff_ne.mpr ackSet
        have resetForm : RstFormOk arriving.seg reply :=
          TcpLayerTopHandshakeArriveDispatch.rstFormOk_of_listen_ack seg wireSegment item reply
            (by rw [header, ackField]) wireAck itemReply.1 itemReply.2.2 sp dp sq replyFlags
        let t := (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock (l ++ events) eff
        let record := slotRecordId slot current
        let ev : CallsEv Msg := .listenOwe t record arriving reply replyBytes
        let he : HostEv Msg := .listen t record arriving (some (reply, replyBytes))
        let base : Tcp M Bf Rn Rw Ow := { final with rows := after.rows }
        obtain ⟨baseRel, atSuf, onSuf, reads1, rows1, nb1, due1⟩ :=
          TcpLayerTopRowsInvPlusArrive.step_host_reply_owe_with
          (s' := base) (xs := [.below (.Upward (.Transport proto dg))])
          (hs'_gen := (TcpLayerGeneration.owe_with_ts_generation enqueue :))
          (hs'_ck := by
            obtain ⟨_, _, _, h⟩ := TcpEffect.owe_with_ts_frame mem enqueue
            show final.cookies = after.cookies
            rw [h])
          (hs'_am := by
            obtain ⟨_, _, _, h⟩ := TcpEffect.owe_with_ts_frame mem enqueue
            show final.cookie_ack_mtu = after.cookie_ack_mtu
            rw [h]) (hs'_dev := by
            obtain ⟨_, _, _, h⟩ := TcpEffect.owe_with_ts_frame mem enqueue
            show final.device_mtu = after.device_mtu
            rw [h])
          eff eff ev he arriving reply replyBytes item hRel_after effective
          rfl (fun _ _ h0 => by simp [he] at h0) rfl rfl (fun _ => rfl) (fun _ => rfl)
          (fun _ _ h0 => by simp [ev] at h0)
          (fun cs' reads rows => by
            obtain ⟨_, dispatch⟩ := TcpLayerTopCloseArriveTwListener.listener_dispatch
              reads rows hslot_after hlistens hnet htakes_after
            obtain ⟨listener, routes, holds⟩ := dispatch arriving pair noSynDiscard notGroup
            exact ⟨inputLocal, accepted, replyOk, listener, routes, holds,
              ⟨noSynDiscard, notGroup, wireRst, Or.inl wireAck, resetForm⟩⟩)
          (fun _ _ _ h0 => by simp [he] at h0)
          (by simp [ev, arriving, CallsEv.below, tookBelow, below])
          (by simp [ev, CallsEv.above, tookAbove])
          (by simp [ev, CallsEv.up, ups])
          (by simp [ev, CallsEv.down, downs])
          rfl finalKey finalTurn (finalReports.trans reportsKeep) finalAdvice finalMask finalDeferred
          finalClock finalStart finalCap finalLen room finalOld finalNew itemMatches
          reads0 rows0 nb0 due0
        obtain ⟨sameCount, rowReads⟩ := laws.rows.2.1 after.rows slot current back mutate ready
        have finalCount : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count final.rows =
            mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count after.rows := by
          rw [finalRows]; exact sameCount
        have finalOther : ∀ j, j ≠ slot → mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row final.rows j =
            mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row after.rows j := fun j other => by
          rw [finalRows, rowReads j, ite_eq_right other]
        have finalAt : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row final.rows slot =
            ok (some ready) := by rw [finalRows, rowReads slot, ite_eq_left rfl]
        obtain ⟨related, rows2, nb2, due2⟩ := TcpLayerTopRowsInvPlusArrive.replace_listen_row_now_with
          (s := after) (s_a := final) (s_b := base) slot eff current hlistens
          rfl rfl rfl rfl rfl rfl rfl rfl rfl finalClock finalClock finalCount rfl finalOther finalAt
          (show SlotSome mem base slot current from hslot_after) baseRel reads1 rows1 nb1 due1
        rw [suffixClock] at atSuf onSuf
        exact finish _ _ [ev] run related ⟨cs, reads1, rows2, nb2, due2, fun records0 =>
          recordsInv_gone records0 finalCount finalOther hslot_after finalAt
            (by change ¬ HasFourTuple current.state; rw [hlistens]; exact id) (fun _ _ => rfl)⟩
          atSuf onSuf
      · have noAck : (seg.flags &&& arrive.ACK) = 0#u8 := not_not.mp ackSet
        have ⟨synSet, noFin⟩ : (seg.flags &&& arrive.SYN) ≠ 0#u8 ∧ (seg.flags &&& arrive.FIN) = 0#u8 := by
          rcases flagged with h1 | h2
          · exact absurd h1 ackSet
          · exact h2
        have wireNoAck : wireSegment.header.flags.ack = false := by
          rw [wireFlags, ackBit, noAck]; rfl
        have wireSyn : wireSegment.header.flags.syn = true := by
          rw [wireFlags, synBit]; exact bne_iff_ne.mpr synSet
        have wireNoFin : wireSegment.header.flags.fin = false := by
          rw [wireFlags, finBit, noFin]; rfl
        have stampsPresent : seg.stamps.isSome = decoded.options.timestamps.isSome := by
          rw [stampsField]; cases decoded.options.timestamps <;> rfl
        have stampsMap : seg.stamps =
            Option.map (fun timestamp => (timestamp.value, timestamp.echo)) decoded.options.timestamps := by
          rw [stampsField]; cases decoded.options.timestamps <;> rfl
        by_cases usable : TcpLayerTopHandshakeArriveListenSyn.ListenSynMssUsable deviceMtu net current decoded
        · -- An accepted SYN (or dropped if from a mapped peer).
          by_cases hmap : TcpEffect.mappedOf net = true
          · obtain ⟨final, suffix, run, related, atSuf, onSuf, rec, _⟩ :=
              TcpLayerListenMappedAfterTimeout.listener_mapped_run_of_lookup eff eff proto dg haddr hnet
                hbytes hsy hdec hseg hign_seg hunicast hs0_clk (.kept hfind_s0' htick') htakes_after
                hslot_after hlistens noRst noAck synSet noFin hmap (.inr usable) hafter_clk hRel_after
                reads0 rows0 nb0 due0
            exact finish _ final suffix run related rec atSuf onSuf
          have unmapped : TcpEffect.mappedOf net = false := by simpa using hmap
          let row1 : conn.Conn Bf Rn := { current with now := eff }
          obtain ⟨offsetTs, offsetRun, _⟩ := TcpLayerTopTimersEmitRow.ts_offset_spec after.key ends
          obtain ⟨acceptedRow, acceptRun, acceptedState, _, _, _, _, _, _, _, _, _, _, acceptedReports, _⟩ :=
            TcpLayerTopHandshakeConnOps.accept_syn_with_mtu_spec bR bM eR eM (bufLaw laws) row1
              decoded.options.mss decoded.options.window_scale decoded.options.sack_permitted seg ends eff
              deviceMtu
          let stamped : conn.Conn Bf Rn :=
            { acceptedRow with incarnation.send_cold := { acceptedRow.send_cold with ts_offset := TcpLayerTopHandshakeConnSpecs.listenOffset acceptedRow offsetTs } }
          -- RFC 9293 section 3.7.1: the device MSS at `deviceMtu` leaves the SYN,ACK room.
          have roomNet : (if current.settings.offer_timestamps && seg.stamps.isSome then 12 else 0) <
              (TcpEffect.deviceMss net deviceMtu).val := by
            rw [stampsPresent]; exact usable
          have roomEnds : (if row1.settings.offer_timestamps && seg.stamps.isSome then 12 else 0) <
              (TcpEffect.deviceMss ends.network deviceMtu).val := by
            have sameNet : ends.network = TcpLayerTopHandshakeArriveListenSyn.swapNet net := by cases net <;> exact endsNet
            show (if current.settings.offer_timestamps && seg.stamps.isSome then 12 else 0) < _
            rw [sameNet]; revert roomNet; generalize net = n; cases n <;> exact id
          have nonzeroMss : acceptedRow.agreed.send_mss ≠ 0#u64 :=
            TcpLayerListenMtu.accept_syn_with_mtu_ne_zero _ _ _ _ _ _ _ _ _ seg ends eff deviceMtu acceptRun
              roomEnds
          have listened : listen_with_mtu bR bM eR eM row1 after.key decoded.options.mss
              decoded.options.window_scale decoded.options.sack_permitted seg ends eff deviceMtu =
                ok (.None, stamped) :=
            TcpLayerListenMtu.listen_with_mtu_initial_syn_of_accept _ _ _ _ offsetRun
              (TcpLayerMappedPeer.mapped_peer_of_source (by cases net <;> exact endsNet) unmapped) noRst noAck
              (bne_iff_ne.mpr synSet) noFin acceptRun nonzeroMss
          have answered : arrive_row_with_mtu bR bM eR eM current after.key after.micros decoded seg bytes net
              decoded.fields.source_port decoded.fields.destination_port ce (TcpEffect.rowSynOffer current seg) eff
              deviceMtu = ok (.None, stamped) :=
            TcpLayerListenMtu.listener_row_reads_with_mtu bR bM eR eM current after.key decoded seg bytes
              net ce eff deviceMtu ends readEnds hlistens wakeFar localTime
              (TcpLayerListenMtu.accepted_still laws (accepted := acceptedRow) acceptRun) listened
          have quietReset : Tcp.row_would_owe_reset mem after slot seg = ok false := by
            rw [wouldReset]; simp [noAck]
          have quietOpening : Tcp.syn_would_owe_reset mem after slot seg decoded.options.mss net deviceMtu =
              ok false :=
            TcpLayerListenMtu.syn_would_owe_reset_listen_room mem after readRow hlistens seg _ net deviceMtu
              roomNet
          have take := TcpLayerListenTakeMtu.takeOut_of_lookup mem laws (ce := ce) (wr := false) hs0_clk hdec hseg
            hign_seg (.kept hfind_s0' htick') quietRun stampMarks mutate (fun timeWait => nomatch hlistens.symm.trans timeWait) readEnds (fun _ => quietReset)
            (fun _ _ => quietOpening)
          have waits := TcpLayerSynNumbered.accepted_waits (bufLaw laws) acceptRun
          obtain ⟨seated, settled, sameReports, numbered⟩ := TcpLayerSynNumbered.numbered_accepted laws (row := stamped)
            hslot_after mutate waits hafter_clk
          obtain ⟨tos, tosRun⟩ : ∃ tos : U8,
              conn.Conn.tx_tos bR bM eR eM seated 0#u64 0#u64 arrive.RST = ok tos := by
            rewrite [conn.Conn.tx_tos_eq]
            cases seated.agreed.ecn <;> simp [arrive.RST_eq, arrive.SYN_eq, lift]
          have marks : TcpLayerTopHandshakeSynRecvTake.ResetMarks bR bM eR eM seated tos
              seated.hop_limit := by
            have st : seated.incarnation.state = .SynReceived :=
              (TcpEffect.seat_syn_iss_state numbered.run).trans acceptedState
            refine ⟨?_, fun _ => ⟨tosRun, rfl⟩⟩
            intro cl; rw [st] at cl; rcases cl with h0 | h0 <;> cases h0
          have run := (take.2 (fun h0 => by cases h0.2) .None stamped seated tos seated.hop_limit
            answered (by rw [show current.incarnation.state = .Listen from hlistens]; exact settled) marks).1 rfl
          have stampedKeep : (seated.reports.pending || after.reports_owed) = after.reports_owed := by
            rw [sameReports]
            change (acceptedRow.reports.pending || after.reports_owed) = after.reports_owed
            rw [acceptedReports]; exact reportsKeep
          rw [stampedKeep] at run
          let final : Tcp M Bf Rn Rw Ow := { after with rows := back (some stamped) }
          obtain ⟨sameCount, rowReads⟩ := laws.rows.2.1 after.rows slot current back mutate stamped
          obtain ⟨noOptions, noRoute, unspecified⟩ : input.ip.ipOptions = [] ∧
              input.facts.returnRoute = none ∧
              input.facts.sourceUnspecified = unspecifiedSource (tcpToAddr src) := by
            let P : CallsBelow Msg → Prop
              | .host (.segment src' _ si) => si.ip.ipOptions = [] ∧ si.facts.returnRoute = none ∧
                  si.facts.sourceUnspecified = unspecifiedSource src'
              | _ => True
            have : P (.host (.segment (tcpToAddr src) (tcpToAddr dst) input)) := by
              rw [← below]; exact ⟨rfl, rfl, rfl⟩
            exact this
          have inputAdmitted : discardsSyn
              ({ segment := wireSegment
                 broadcastDestination := input.facts.broadcastDestination
                 sourceValid := input.facts.sourceValid
                 more := input.facts.more
                 ce := input.facts.ce
                 returnRoute := input.facts.returnRoute
                 sourceUnspecified := unspecifiedSource (tcpToAddr src) } : Arrival) = false := by
            simpa only [HostForm.Arriving.arrival, arriving] using noSynDiscard
          have localUnicast : (netSwap (TcpSegmentRfc.netOf net)).localGroup = false :=
            (Bool.or_eq_false_iff.mp hunicast).2
          have choice {α : Type} (values : List α) : OptionChoice values values.head? := by
            cases values <;> simp [OptionChoice]
          have timestampChoice : OptionChoice wireSegment.tsValues (decoded.options.timestamps.map fun ts =>
              (UInt32.ofNat ts.value.val, UInt32.ofNat ts.echo.val)) := by
            change OptionChoice wireSegment.tsValues (decoded.options.timestamps.map TcpSegmentRfc.tsPair)
            rw [options.ts]; exact choice wireSegment.tsValues
          have accepted :=
            TcpLayerTopHandshakeArriveListenSyn.listen_syn_records_of_step (v6ev := v6ev) eff proto dg src dst net bytes
              sy input decoded wireSegment slot current hRel_after hnet unmapped hdec hign htakes_after
              hslot_after hlistens wireRst wireNoAck wireSyn wireNoFin wire header options.mss options.ws
              timestampChoice options.sp inputBytes inputLocal noOptions unspecified noRoute
              inputAdmitted notGroup localUnicast below usable eff offsetTs final acceptedRow seg ends
              effective seqField flagsField windowField stampsMap endsLocal endsRemote
              (by cases net <;> exact endsNet) offsetRun acceptRun nonzeroMss rfl rfl rfl rfl rfl rfl rfl rfl rfl
              hafter_clk sameCount (by rw [rowReads slot, ite_eq_left rfl])
              (fun j other => by rw [rowReads j, ite_eq_right other]) rfl ⟨reads0, rows0, nb0, due0⟩
          obtain ⟨suffix, related, atSuf, onSuf, step⟩ :=
            TcpLayerTopRowsInvPlusArrive.listenSynAccept_numbered rows0 hslot_after hlistens accepted numbered
          rw [suffixClock] at atSuf onSuf
          exact finish _ _ suffix run (by simpa only [answer] using related) step atSuf onSuf
        · -- A SYN whose MSS leaves no room: a queued reset (or dropped if from a mapped peer).
          have room := roomOf (.inr ⟨synSet, noFin, usable⟩)
          by_cases hmap : TcpEffect.mappedOf net = true
          · obtain ⟨final, suffix, run, related, atSuf, onSuf, rec, _⟩ :=
              TcpLayerListenMappedAfterTimeout.listener_mapped_run_of_lookup eff eff proto dg haddr hnet
                hbytes hsy hdec hseg hign_seg hunicast hs0_clk (.kept hfind_s0' htick') htakes_after
                hslot_after hlistens noRst noAck synSet noFin hmap (.inl room) hafter_clk hRel_after
                reads0 rows0 nb0 due0
            exact finish _ final suffix run related rec atSuf onSuf
          have unmapped : TcpEffect.mappedOf net = false := by simpa using hmap
          obtain ⟨_, inc, latest, matched, _⟩ :=
            (rows0.slot_wf slot current hslot_after).listener hlistens
          have rowOpen : current.opened = .Passive :=
            TcpLayerTopRowReads.opened_passive_of_listen matched hlistens
          have ordinary : current.reopen.from_tw = false := by
            cases read : current.reopen.from_tw
            · rfl
            · have conflicting := rows0.reopen_saved_sync slot current inc
                ⟨hslot_after, by rw [hlistens]; exact conn.State.noConfusion, latest, matched⟩ read
              rw [hlistens] at conflicting; cases conflicting.1
          obtain ⟨_, longest, _, _, _, parsed, payloadEq, _⟩ := wire
          have textWire : seg.text.val = wireSegment.data.length := by
            rw [payloadEq, textField]
            unfold TcpProtoSpec.payload TcpProtoSpec.headerLen
            have hdo := congrArg Header.dataOffset (parsed.symm.trans header)
            dsimp only [parseHeader] at hdo
            rw [List.length_drop, hdo]
            simp only [tcpOcts, List.length_map, Slice.length]
          have textBound : seg.text.val < 4294967296 := by
            have bound : TcpProtoSpec.maxSegmentLen (TcpSegmentRfc.netOf net) ≤ 65535 := by
              cases net <;> exact Nat.le_of_ble_eq_true rfl
            simp only [tcpOcts, List.length_map] at longest
            rw [textField, Slice.length]
            omega
          obtain ⟨final, listener', answerAck, item, taken, finalRows, listenerState, _, _, _, _, sameReports,
            _, _, cold, _, stored, itemEnds, itemSeq, itemAck, itemFlags, _, _, _, _, resetRun,
            acceptedRow, restored, _, _, accepts, restore, shape, clear, enqueue⟩ :=
            TcpLayerTopHandshakeArriveListenSyn.take_listener_zero_mss_with_room laws s0 after net unmapped bytes
              sy ce eff eff decoded seg wireSegment slot current back ends present echo
              (fun _ _ atRow => TcpLayerListenMtu.run_of_lookup_with_mtu mem hs0_clk hdec hseg hign_seg
                (.kept hfind_s0' htick') quietRun atRow) stampMarks mutate readEnds room hRel_after.clock_inv.owed_cap_ok hRel_after.clock_inv.owed_start_lt
              localTime wakeFar hlistens rowOpen ordinary usable stampsMap wireFlags
              (by rw [header, seqField]) textWire textBound wireRst wireNoAck wireSyn wireNoFin
          let writes : Tcp M Bf Rn Rw Ow :=
            { after with rows := back (some listener'),
                         reports_owed := listener'.reports.pending || after.reports_owed }
          obtain ⟨queued, enqueueRun, _, finalKey, finalTurn, _, _, finalReports, finalAdvice, finalMask,
            finalDeferred, finalStart, finalCap, _, queuedMarks⟩ :=
            TcpLayerTopHandshakeSpecs.owe_with_ts_spec_full laws writes hRel_after.clock_inv.owed_cap_pos
              hRel_after.clock_inv.owed_cap_ok hRel_after.clock_inv.owed_start_lt room ends
              (.ResetAck answerAck) 0#u8 none present 0#u32 echo
          have queuedEq := Result.ok_injective (enqueueRun.symm.trans enqueue)
          subst queued
          obtain ⟨finalLen, finalOld, queuedItem, itemStored, _, itemTos, itemHop, _, _, _, itemMss, _⟩ :=
            queuedMarks (fun h0 => by cases h0)
          have itemEq := Option.some.inj (itemStored.symm.trans stored)
          subst queuedItem
          have itemPair : endsToPair item.ends = arriving.pair := by
            rw [itemEnds, pair]; exact TcpLayerTopCloseArriveTwListener.ends_pair hnet readEnds
          obtain ⟨reply, replyBytes, replyOk, itemMatches, sp, dp, sq, ak, replyFlags, _, _⟩ :=
            TcpLayerTopHandshakeArriveDispatch.build_owed_reset_seg arriving
              (netSwap (TcpSegmentRfc.netOf net)) item (by rw [pair]; exact pairNet _ _)
              itemPair itemTos itemHop
          have exactReset : RstFormOk wireSegment reply :=
            TcpLayerTopHandshakeArriveDispatch.rstFormOk_of_reset_for seg wireSegment (.ResetAck answerAck)
              item reply (by rw [header, seqField]) (by rw [header, ackField]) wireFlags
              textWire textBound wireRst resetRun ⟨itemSeq, itemAck, itemFlags⟩ sp dp sq ak replyFlags
          have finalClock : final.clock = eff :=
            (TcpLayerTopHandshakeArriveBase.owe_with_ts_clock enqueue).trans hafter_clk
          have listenerKeep : final.reports_owed = after.reports_owed := by
            rw [finalReports]
            change (listener'.reports.pending || after.reports_owed) = after.reports_owed
            rw [sameReports]; exact reportsKeep
          let t := (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock (l ++ events) eff
          let record := slotRecordId slot current
          let ev : CallsEv Msg := .listenOwe t record arriving reply replyBytes
          let he : HostEv Msg := .listen t record arriving (some (reply, replyBytes))
          let base : Tcp M Bf Rn Rw Ow := { final with rows := after.rows }
          obtain ⟨baseRel, atSuf, onSuf, reads1, rows1, nb1, due1⟩ :=
            TcpLayerTopRowsInvPlusArrive.step_host_reply_owe_with
            (s' := base) (xs := [.below (.Upward (.Transport proto dg))])
            (hs'_gen := (TcpLayerGeneration.owe_with_ts_generation enqueue :))
            (hs'_ck := by
              obtain ⟨_, _, _, h⟩ := TcpEffect.owe_with_ts_frame mem enqueue
              show final.cookies = after.cookies
              rw [h])
            (hs'_am := by
              obtain ⟨_, _, _, h⟩ := TcpEffect.owe_with_ts_frame mem enqueue
              show final.cookie_ack_mtu = after.cookie_ack_mtu
              rw [h]) (hs'_dev := by
              obtain ⟨_, _, _, h⟩ := TcpEffect.owe_with_ts_frame mem enqueue
              show final.device_mtu = after.device_mtu
              rw [h])
            eff eff ev he arriving reply replyBytes item hRel_after effective
            rfl (fun _ _ h0 => by simp [he] at h0) rfl rfl (fun _ => rfl) (fun _ => rfl)
            (fun _ _ h0 => by simp [ev] at h0)
            (fun cs' reads rows => by
              obtain ⟨_, dispatch⟩ := TcpLayerTopCloseArriveTwListener.listener_dispatch
                reads rows hslot_after hlistens hnet htakes_after
              obtain ⟨awaits, routes, holds⟩ := dispatch arriving pair noSynDiscard notGroup
              have offer : current.settings.offer_timestamps =
                  tsForNewAt cs' (toHostLog (l ++ events)) (slotRecordId slot current) :=
                TcpLayerTopHandshakeArriveListenSyn.listener_timestamp_of_row_readback slot current
                  hslot_after hlistens reads rows (fun _ hm => hm.settings_reads.1)
              exact ⟨inputLocal, accepted, replyOk, awaits, routes, holds,
                TcpLayerTopHandshakeArriveListenSyn.listen_zero_mss_reply_ok current decoded
                  arriving.arrival reply _ usable options offer noSynDiscard notGroup wireSyn
                  wireRst wireNoFin exactReset
          (TcpLayerTopHandshakeArriveListenSyn.mmsSAtOpen_of_network _ _ _ hnet)⟩)
            (fun _ _ _ h0 => by simp [he] at h0)
            (by simp [ev, arriving, CallsEv.below, tookBelow, below])
            (by simp [ev, CallsEv.above, tookAbove])
            (by simp [ev, CallsEv.up, ups])
            (by simp [ev, CallsEv.down, downs])
            rfl finalKey finalTurn listenerKeep finalAdvice finalMask finalDeferred finalClock finalStart
            finalCap finalLen room finalOld stored itemMatches reads0 rows0 nb0 due0
          obtain ⟨sameCount, rowReads⟩ := laws.rows.2.1 after.rows slot current back mutate listener'
          have replaced : TcpLayerTopTimersTickFrame.SlotUpdate mem base final slot listener' := by
            refine { clock := rfl, owed := rfl, owed_start := rfl, owed_len := rfl, key_eq := rfl,
                     turn := rfl, deferred_mask := rfl, deferred_at := rfl, count := ?_, other := ?_,
                     at_row := ?_ }
            · rw [finalRows]; exact sameCount
            · intro j different; rw [finalRows, rowReads j, ite_eq_right different]
            · rw [finalRows, rowReads slot, ite_eq_left rfl]
          have port : ends.local_port = current.ends.local_port :=
            endsLocal.trans (TcpLayerTopCloseArriveTwListener.listener_dispatch
              reads0 rows0 hslot_after hlistens hnet htakes_after).1.symm
          obtain ⟨related, rows2, nb2, due2⟩ :=
            TcpLayerTopRowsInvPlusArrive.replace_listener_after_zero_mss_with baseRel reads1 rows1 nb1 due1
              (show SlotSome mem base slot current from hslot_after) hlistens port finalClock
              accepts restore shape cold clear replaced rfl rfl
          rw [suffixClock] at atSuf onSuf
          exact finish _ _ [ev] taken related ⟨cs, reads1, rows2, nb2, due2, fun records0 =>
            recordsInv_gone records0 replaced.count replaced.other hslot_after replaced.at_row
              (by change ¬ HasFourTuple listener'.incarnation.state; rw [listenerState]; exact id)
              (fun _ _ => rfl) (fun _ => .of_listen listenerState)⟩ atSuf onSuf

end TcpLayerTopRowsInvPlusArriveListenTick
