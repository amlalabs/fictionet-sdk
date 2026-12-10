import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpProtoSpec.SendStream
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Endpoints
import Sockets.Spec.Core
import TcpLayer.Effect.Tcp.StepClock
import TcpLayer.Effect.Tcp.TakeGeneral
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Calls.TakeSegSpec
import TcpLayer.Lemmas.Close.Arrive.Spec.ArriveOpenWithReopenZeroMss
import TcpLayer.Lemmas.Close.Arrive.Untaken.Be32HdrPortsFlags
import TcpLayer.Lemmas.Close.Arrive.Untaken.TakeWithCePhase3ToGeneralReceived
import TcpLayer.Lemmas.Data.General.Defs
import TcpLayer.Lemmas.Data.PhaseSelect.Plus
import TcpLayer.Lemmas.Dispatch.AcceptSynZero
import TcpLayer.Lemmas.Handshake.Arrive.Base.ArriveTransportGroup
import TcpLayer.Lemmas.Handshake.Arrive.Base.TakesArriveOfTakeWithCe
import TcpLayer.Lemmas.Handshake.Arrive.Dispatch.ArriveTransportUntakenWith
import TcpLayer.Lemmas.Handshake.Arrive.Dispatch.ReplaceListenRowNowRel
import TcpLayer.Lemmas.Handshake.Host.Specs.CallOpenActiveRefusedListen
import TcpLayer.Lemmas.Handshake.RowSpecs.SettingPreservesArmAfterSettle
import TcpLayer.Lemmas.Handshake.Specs.MatchesPeerSpec
import TcpLayer.Lemmas.Handshake.Specs.RowMatchesIncOfToHostLogEq
import TcpLayer.Lemmas.Handshake.SynRecv.Take
import TcpLayer.Lemmas.Handshake.SynSent.Due.ArriveSynSentDue
import TcpLayer.Lemmas.Handshake.SynSent.Due.SynSentSentControlOnly
import TcpLayer.Lemmas.Host.SendOfOwedOk
import TcpLayer.Lemmas.RowsInvPlus.Arrive.ObserveListenerIgnoredSegmentWith
import TcpLayer.Lemmas.RowsInvPlus.Arrive.OpenData.ArriveOpenTickClosedPlus
import TcpLayer.Lemmas.RowsInvPlus.Arrive.ReplaceListenRowNowWith
import TcpLayer.Lemmas.RowsInvPlus.Arrive.SynSentSteps.RecordsInvSynSentConnRst
import TcpLayer.Lemmas.RowsInvPlus.Arrive.SynSentSteps.SynSentCrossingStepRecords
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Tick.Rel.Out
import TcpLayer.Lemmas.Generation.Keep
import TcpLayer.Effect.Arrive.Has
import TcpLayer.Effect.Tcp.NetworkOf
import TcpLayer.Lemmas.Cookie.NoKey
import TcpLayer.Lemmas.Cookie.Tag

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv TcpLayerTopAssembly TcpLayerTopHandshakeArriveBase
open TcpLayerTopCloseArriveCommon
open TcpLayerTopCloseArriveUntaken (toAddr dg_addresses_ok dg_datagram_ok
  accepted_syn_transport_unicast below_transport_eq decode_ok_hdr_facts decode_received_ok_hdr_facts
  seg_of_spec SameRows find_for_congr_ok NetMatches find_for_conn_ends
  be32_hdr_ports_flags take_with_ce_phase3_to_general_received take_with_ce_no_match_eq)
open TcpLayerTopRowsInvPlus TcpLayerTopRowsInvPlusArrive TcpLayerTopRowsInvPlusSteps
open TcpLayerTopRowsInvPlusProc TcpLayerTopDataPhaseSelectPlus
open TcpLayerTopRowRecovery TcpLayerTopRowReads TcpLayerTopRowPath TcpLayerTopRowSack
open TcpLayerTopHandshakeSynSentFolded TcpLayerTopHandshakeSynSentDue
open TcpLayerTopHandshakeSynSentDuePlus
open TcpLayerTopHandshakeSynSentCrossingArrive TcpLayerTopHandshakeSynSentCrossingStep
open TcpLayerTopHandshakeSynSentDropStep TcpLayerTopHandshakeSynSentResetStep
open TcpLayerTopHandshakeSynSentDropRow TcpLayerTopHandshakeSynSentConnRstRow
open TcpLayerTopHandshakeConnRstStep
open TcpLayerTopHandshakeSynRecvRstObs (QuietRst quietRst_replyRst quietRst_rstTx rstHeld rstHeld_ok)
open TcpLayerTopHandshakeSynRecvRstRfc (replyRstTx rstTx)
open TcpLayerTopHandshakeSynRecvArmRstItem (rstStamp rstMore tx_tos_rst_spec owedItem_replyRst)
open TcpLayerTopDataGeneralRx (rxRcvNxt rxRcvWnd)
open TcpLayerStepClock (effNow stepped stepped_clock step_clock_eq)
open TcpLayerTopTimersTickRelOut (TickFrame)
open TcpLayerAcceptable (lift_seq_spec ok_of_spec lifted)
open TcpLayerTopHandshakeRowSpecs (TcpRowsEquiv tcpTopRel_of_rowsEquiv)
open TcpLayerTopDataGeneralDefs (TcpObsEq)
open TcpLayerArrive (ok_inj)

set_option autoImplicit false

namespace TcpLayerTopRowsInvPlusArriveSynSent

variable {cookieKey : Option TcpCookieKey}

section

variable {cookieKey : Option TcpCookieKey}
variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : memory.Config} {key : Std.Array U8 32#usize}

/-- Lift `TakenArriveOblPlus` on the open-ticked host `after` (at `eff`, log `l ++ events`)
back to `ArriveOblPlus` on `s` (at `now`, log `l`). -/
theorem arriveOblPlus_of_open_tick_taken [noCookie : NoCookieKey cookieKey]
    {s s0 after : Tcp M Bf Rn Rw Ow} {l events : List (CallsEv Msg)} {h : List LayerEv}
    {now eff : U64} {proto : U8} {dg : fictionet_interface_datagrams.Datagram (Slice U8)}
    {src dst : fictionet_core.addresses.Address} {net : fictionet_proto_tcp.segment.Network}
    {bytes : Slice U8} {decoded : fictionet_proto_tcp.segment.Decoded}
    {seg : TcpProtoSpec.Segment} {sg : arrive.Seg} {sy : Syns} {ce : Bool}
    {slot : Usize} {current : conn.Conn Bf Rn}
    (hs0_clk : Tcp.step_clock mem s0 eff = ok (eff, s0))
    (hafter_clk : after.clock = eff)
    (heff_clk : eff.val = (tcpHostForm config.receive_bytes key (tcpCookieTags cookieKey)).clock l now)
    (haddr : fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst))
    (hnet : network_of src dst = ok (some net))
    (hunicast : (dg.directed_broadcast ||
      (match dg.link with | .Unicast => false | _ => true) || (netSwap (netOf net)).localGroup) = false)
    (hbytes : fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes)
    (hdec : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (hseg : arrive.seg_of decoded (Slice.len bytes) = ok sg)
    (hsy : syns_of dg = ok sy) (hce : ce_of net dg = ok ce)
    (hign : syn_ignored sg.flags sy net = ok false)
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
    (hfind_s0 : Tcp.find_for mem s0 net decoded.fields.source_port decoded.fields.destination_port =
      ok (some slot))
    (htick_s0 : Tcp.tick_row_for_take mem s0 slot eff = ok (false, after))
    (hfind_after : Tcp.find_for mem after net decoded.fields.source_port decoded.fields.destination_port =
      ok (some slot))
    (hslot_after : SlotSome mem after slot current)
    (hnotEst : current.state ≠ .Established)
    (hneClosed : current.state ≠ .Closed)
    (hnotWake : ¬ (current.timers.wake.val ≤ eff.val ∧ current.timers.wake.val < seq.FAR.val))
    (hnotFar : ¬ (eff = seq.FAR ∧ current.incarnation.tw_at_far = true))
    (hnow : current.now = eff)
    (hPlus_after : TcpTopInvPlus mem laws config key cookieKey after (l ++ events) h)
    (hAt_tick : (tcpHostForm config.receive_bytes key (tcpCookieTags cookieKey)).At eff.val events)
    (hOT_tick : OnTime (tcpHostForm config.receive_bytes key (tcpCookieTags cookieKey)) l events eff.val eff.val)
    (hpublic : ∀ r final, Tcp.take_general mem s0 net bytes sy ce eff = ok (r, final) →
      (tcpTakes mem).arrive s now (.Upward (.Transport proto dg)) = ok (.Done, final))
    (htaken : TakenArriveOblPlus mem laws config key cookieKey after (l ++ events) h eff (.Upward (.Transport proto dg))) :
    ArriveOblPlus mem laws config key cookieKey s l h now (.Upward (.Transport proto dg)) := by
  have noCookieEq := noCookie.eq
  subst noCookieEq
  have hRel_after := hPlus_after.toRel
  obtain ⟨final_after, suffix, harr_after, hPlus_final, hAt_suf, hOT_suf⟩ := htaken
  obtain ⟨_, res, after0, hobs0, htg_after0⟩ :=
    arrive_take_unicast_inv hRel_after hafter_clk haddr hnet hunicast hbytes hsy hce hfind_after
      hslot_after hnotEst hrec_raw hseg_hdr harr_after
  have hrep : current.reports.pending = true → after.reports_owed = true := by
    intro hp; cases hro : after.reports_owed with
    | true => rfl
    | false => have := hRel_after.host_queue.reports_owed_sound hro slot current hslot_after; rw [hp] at this; cases this
  have hadv : current.retrans.negative_advice_owed = true → after.advice_owed = true := by
    intro ha; cases hao : after.advice_owed with
    | true => rfl
    | false => have := hRel_after.host_queue.advice_owed_sound hao slot current hslot_after; rw [ha] at this; cases this
  have htick_after0 := tick_row_for_take_quiet_of_open laws hobs0 hslot_after hnotWake hnotFar
    hnow hneClosed hrep hadv
  obtain ⟨final_s0, htg_s0, hobs_final⟩ :=
    take_general_obsEq_of_open_tick (read := by obtain ⟨_, _, _, r⟩ := hslot_after; exact r)
      (quiet := TcpLayerCookieQuiet.quiet_of_no_key ((TcpLayerCookie.tick_row_for_take_cookies mem htick_s0).symm.trans (TcpLayerTopInv.ClockInv.cookies_none_of hPlus_after.clock_inv rfl :)))
      laws hs0_clk hafter_clk hobs0 hdec hseg hign hfind_s0
      htick_s0 hfind_after htick_after0 htg_after0
  have harr_s := hpublic res final_s0 htg_s0
  have hPlus_s := tcpTopInvPlus_of_rowsEquiv hobs_final hPlus_final
  have hclkAfter : (tcpHostForm config.receive_bytes key (tcpCookieTags none)).clock (l ++ events) eff = eff.val := by
    unfold Rfc.clock; rw [← hRel_after.clock_inv.clock_eq, hafter_clk]; clock_max
  rw [hclkAfter] at hAt_suf hOT_suf
  exact finish_after_tick_plus now eff _ heff_clk hAt_tick hOT_tick harr_s hPlus_s hAt_suf hOT_suf

/-- Lift ANY `ArriveOblPlus` (taken or offered) on the open-ticked host `after` when
`0 < s.owed_len.val` back to `ArriveOblPlus` on `s`; an offered segment reads as
control only on `s` (`hctrl_s`: the selected `SYN-SENT` row, its SYN sent or not). -/
theorem arriveOblPlus_of_open_tick_owed_pos [noCookie : NoCookieKey cookieKey]
    {s s0 after : Tcp M Bf Rn Rw Ow} {l events : List (CallsEv Msg)} {h : List LayerEv}
    {now eff : U64} {proto : U8} {dg : fictionet_interface_datagrams.Datagram (Slice U8)}
    {src dst : fictionet_core.addresses.Address} {net : fictionet_proto_tcp.segment.Network}
    {bytes : Slice U8} {decoded : fictionet_proto_tcp.segment.Decoded}
    {seg : TcpProtoSpec.Segment} {sg : arrive.Seg} {sy : Syns} {ce : Bool}
    {slot : Usize} {current : conn.Conn Bf Rn}
    (howed_pos : 0 < s.owed_len.val)
    (hprep : 0 < s.owed_len.val → OwesPrepare (tcpTakes mem) s now)
    (hctrl_s : (tcpHostForm config.receive_bytes key (tcpCookieTags cookieKey)).controlOnly l
      (tcpReading.below (downs h) (.record (.Upward (.Transport proto dg)))))
    (hs0_clk : Tcp.step_clock mem s0 eff = ok (eff, s0))
    (hafter_clk : after.clock = eff)
    (heff_clk : eff.val = (tcpHostForm config.receive_bytes key (tcpCookieTags cookieKey)).clock l now)
    (haddr : fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst))
    (hnet : network_of src dst = ok (some net))
    (hunicast : (dg.directed_broadcast ||
      (match dg.link with | .Unicast => false | _ => true) || (netSwap (netOf net)).localGroup) = false)
    (hbytes : fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes)
    (hdec : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (hseg : arrive.seg_of decoded (Slice.len bytes) = ok sg)
    (hsy : syns_of dg = ok sy) (hce : ce_of net dg = ok ce)
    (hign : syn_ignored sg.flags sy net = ok false)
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
    (hfind_s0 : Tcp.find_for mem s0 net decoded.fields.source_port decoded.fields.destination_port =
      ok (some slot))
    (htick_s0 : Tcp.tick_row_for_take mem s0 slot eff = ok (false, after))
    (hfind_after : Tcp.find_for mem after net decoded.fields.source_port decoded.fields.destination_port =
      ok (some slot))
    (hslot_after : SlotSome mem after slot current)
    (hnotEst : current.state ≠ .Established)
    (hneClosed : current.state ≠ .Closed)
    (hnotWake : ¬ (current.timers.wake.val ≤ eff.val ∧ current.timers.wake.val < seq.FAR.val))
    (hnotFar : ¬ (eff = seq.FAR ∧ current.incarnation.tw_at_far = true))
    (hnow : current.now = eff)
    (hPlus_after : TcpTopInvPlus mem laws config key cookieKey after (l ++ events) h)
    (hAt_tick : (tcpHostForm config.receive_bytes key (tcpCookieTags cookieKey)).At eff.val events)
    (hOT_tick : OnTime (tcpHostForm config.receive_bytes key (tcpCookieTags cookieKey)) l events eff.val eff.val)
    (hpublic : ∀ r final, Tcp.take_general mem s0 net bytes sy ce eff = ok (r, final) →
      (tcpTakes mem).arrive s now (.Upward (.Transport proto dg)) = ok (.Done, final))
    (hobl : ArriveOblPlus mem laws config key cookieKey after (l ++ events) h eff (.Upward (.Transport proto dg))) :
    ArriveOblPlus mem laws config key cookieKey s l h now (.Upward (.Transport proto dg)) := by
  have noCookieEq := noCookie.eq
  subst noCookieEq
  have hRel_after := hPlus_after.toRel
  obtain ⟨a, final_after, harr_after, _, hbranch⟩ := hobl
  obtain ⟨rfl, res, after0, hobs0, htg_after0⟩ :=
    arrive_take_unicast_inv hRel_after hafter_clk haddr hnet hunicast hbytes hsy hce hfind_after
      hslot_after hnotEst hrec_raw hseg_hdr harr_after
  have hrep : current.reports.pending = true → after.reports_owed = true := by
    intro hp; cases hro : after.reports_owed with
    | true => rfl
    | false => have := hRel_after.host_queue.reports_owed_sound hro slot current hslot_after; rw [hp] at this; cases this
  have hadv : current.retrans.negative_advice_owed = true → after.advice_owed = true := by
    intro ha; cases hao : after.advice_owed with
    | true => rfl
    | false => have := hRel_after.host_queue.advice_owed_sound hao slot current hslot_after; rw [ha] at this; cases this
  have htick_after0 := tick_row_for_take_quiet_of_open laws hobs0 hslot_after hnotWake hnotFar
    hnow hneClosed hrep hadv
  obtain ⟨final_s0, htg_s0, hobs_final⟩ :=
    take_general_obsEq_of_open_tick (read := by obtain ⟨_, _, _, r⟩ := hslot_after; exact r)
      (quiet := TcpLayerCookieQuiet.quiet_of_no_key ((TcpLayerCookie.tick_row_for_take_cookies mem htick_s0).symm.trans (TcpLayerTopInv.ClockInv.cookies_none_of hPlus_after.clock_inv rfl :)))
      laws hs0_clk hafter_clk hobs0 hdec hseg hign hfind_s0
      htick_s0 hfind_after htick_after0 htg_after0
  have harr_s := hpublic res final_s0 htg_s0
  have hclkAfter : (tcpHostForm config.receive_bytes key (tcpCookieTags none)).clock (l ++ events) eff = eff.val := by
    unfold Rfc.clock; rw [← hRel_after.clock_inv.clock_eq, hafter_clk]; clock_max
  rcases hbranch with ⟨suffix, hPlus_final, hAt_suf, hOT_suf, _, _⟩ | ⟨_, _, _, suffix, hPlus_off, hAt_off, hOT_off⟩
  · have hPlus_s' := tcpTopInvPlus_of_rowsEquiv hobs_final hPlus_final
    rw [hclkAfter] at hAt_suf hOT_suf
    exact finish_after_tick_plus now eff _ heff_clk hAt_tick hOT_tick harr_s
      (by simpa only [answer, List.append_nil] using hPlus_s') hAt_suf hOT_suf
  · have hPlus_s' := tcpTopInvPlus_of_rowsEquiv hobs_final hPlus_off
    rw [hclkAfter] at hAt_off hOT_off
    refine ⟨.Done, final_s0, harr_s, trivial, Or.inr ⟨rfl, hprep howed_pos, hctrl_s,
      events ++ suffix, by simpa only [← List.append_assoc] using hPlus_s', ?_, ?_⟩⟩
    · rw [← heff_clk]
      intro ev hev t0 ht0
      rcases List.mem_append.mp hev with h1 | h2
      · exact hAt_tick ev h1 t0 ht0
      · exact hAt_off ev h2 t0 ht0
    · rw [← heff_clk]
      intro hrec; simpa only [List.append_assoc] using hOT_off (hOT_tick hrec)

/-- After a due tick closes the four-tuple row at `slot` (`SYN-SENT`, `SYN-RECEIVED`;
`outcome = .closed`), discharge every
second-lookup arm over `ArriveOblPlus`: the closed-port arms (full-queue untaken, room
non-RST, RST) here, and every redispatched-listener arm through
`TcpLayerTopRowsInvPlusArriveOpenData.finish_after_closing_tick_listener_plus`. A non-RST
segment offered reads as control only on `s` (`hctrl_s`: the selected row). -/
theorem finish_synSent_due_closed_plus [noCookie : NoCookieKey cookieKey]
    {s s0 after : Tcp M Bf Rn Rw Ow} {cs0 : Nat → List (Inc Msg)}
    {l events : List (CallsEv Msg)} {h : List LayerEv}
    {now eff : U64} {proto : U8} {dg : fictionet_interface_datagrams.Datagram (Slice U8)}
    {src dst : fictionet_core.addresses.Address} {net : fictionet_proto_tcp.segment.Network}
    {bytes : Slice U8} {decoded : fictionet_proto_tcp.segment.Decoded}
    {seg : arrive.Seg} {sy : Syns} {ce : Bool}
    {slot : Usize} {row current : conn.Conn Bf Rn}
    (hRel_s : TcpTopRel mem laws config key cookieKey s l h)
    (hprepare : 0 < s.owed_len.val → OwesPrepare (tcpTakes mem) s now)
    (haddr : fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst))
    (hnet : network_of src dst = ok (some net))
    (hbytes : fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes)
    (hdec : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (hseg : arrive.seg_of decoded (Slice.len bytes) = ok seg)
    (hsy : syns_of dg = ok sy) (hce : ce_of net dg = ok ce)
    (hign : syn_ignored decoded.fields.flags sy net = ok false)
    (hign_seg : syn_ignored seg.flags sy net = ok false)
    (hunicast : (dg.directed_broadcast ||
      (match dg.link with | .Unicast => false | _ => true) || (netSwap (netOf net)).localGroup) = false)
    (hctrl_s : ((seg.flags &&& arrive.RST) != 0#u8) = false →
      (tcpHostForm config.receive_bytes key (tcpCookieTags cookieKey)).controlOnly l
        (tcpReading.below (downs h) (.record (.Upward (.Transport proto dg)))))
    (hfour : HasFourTuple row.state)
    (hnow_le : callTime now ≤ eff.val)
    (hs0_clk_eq : s0.clock = eff)
    (hs0_owed : s0.owed = s.owed) (hs0_owed_len : s0.owed_len = s.owed_len)
    (hs0_rows : RowsInv mem laws config key cookieKey s0 cs0 (l ++ (if TcpLayerStepClock.clockAt now > s.clock then [.clockTick (TcpLayerStepClock.clockAt now).val] else [])))
    (hfind_s0 : Tcp.find_for mem s0 net decoded.fields.source_port decoded.fields.destination_port =
      ok (some slot))
    (hslot_s0 : SlotSome mem s0 slot row)
    (htick : Tcp.tick_row_for_take mem s0 slot eff = ok (true, after))
    (hframe : TickFrame mem s0 after slot)
    (hslot_after : SlotSome mem after slot current)
    (hclosed : current.state = .Closed)
    (hafter_clk : after.clock = eff)
    (heff_clk : eff.val = (tcpHostForm config.receive_bytes key (tcpCookieTags cookieKey)).clock l now)
    (hPlus_after : TcpTopInvPlus mem laws config key cookieKey after (l ++ events) h)
    (hAt : (tcpHostForm config.receive_bytes key (tcpCookieTags cookieKey)).At eff.val events)
    (hOT : OnTime (tcpHostForm config.receive_bytes key (tcpCookieTags cookieKey)) l events eff.val eff.val)
    (hpublic : ∀ r final, Tcp.take_general mem s0 net bytes sy ce eff = ok (r, final) →
      (tcpTakes mem).arrive s now (.Upward (.Transport proto dg)) = ok (.Done, final)) :
    ArriveOblPlus mem laws config key cookieKey s l h now (.Upward (.Transport proto dg)) := by
  have noCookieEq := noCookie.eq
  subst noCookieEq
  have hRel_after := hPlus_after.toRel
  have hs0_clk : Tcp.step_clock mem s0 eff = ok (eff, s0) :=
    TcpLayerStepClock.step_clock_at_clock mem hs0_clk_eq
  have sameLen : after.owed_len = s.owed_len := hframe.owed_len.trans hs0_owed_len
  have sameOwed : after.owed = s.owed := hframe.owed.trans hs0_owed
  have fullBefore (full : after.owed_len = Slice.len ((owedLaw laws).view after.owed)) :
      s.owed_len = Slice.len ((owedLaw laws).view s.owed) := by
    rw [← sameLen, ← sameOwed]; exact full
  have hAt' : (tcpHostForm config.receive_bytes key (tcpCookieTags none)).At
      ((tcpHostForm config.receive_bytes key (tcpCookieTags none)).clock l now) events := by rw [← heff_clk]; exact hAt
  have hOT' : OnTime (tcpHostForm config.receive_bytes key (tcpCookieTags none)) l events
      ((tcpHostForm config.receive_bytes key (tcpCookieTags none)).clock l now)
      ((tcpHostForm config.receive_bytes key (tcpCookieTags none)).clock l now) := by rw [← heff_clk]; exact hOT
  have finishUntaken (full : s.owed_len = Slice.len ((owedLaw laws).view s.owed))
      (control : (tcpHostForm config.receive_bytes key (tcpCookieTags none)).controlOnly l
        (tcpReading.below (downs h) (.record (.Upward (.Transport proto dg)))))
      (arrived : (tcpTakes mem).arrive s now (.Upward (.Transport proto dg)) = ok (.Done, after)) :
      ArriveOblPlus mem laws config key none s l h now (.Upward (.Transport proto dg)) := by
    have pos : 0 < s.owed_len.val := by
      rw [show s.owed_len.val = ((owedLaw laws).view s.owed).length from
        (congrArg UScalar.val full).trans (Slice.len_val _)]
      exact hRel_s.clock_inv.owed_cap_pos
    exact ⟨.Done, after, arrived, trivial,
      Or.inr ⟨rfl, hprepare pos, control, events, tcpTopInvPlus_of_offered hPlus_after, hAt', hOT'⟩⟩
  rcases TcpLayerTopHandshakeSynRecvTake.find_after_tick_spec laws after slot current true net
      decoded.fields.source_port decoded.fields.destination_port hslot_after with
      ⟨index, listener, listenerSlot, found⟩ | ⟨_, unmatched⟩
  · -- Redispatched listener at `index ≠ slot`.
    obtain ⟨_, listening⟩ := synSent_next_listener hs0_rows hframe hslot_s0 hfour hslot_after
      hclosed listenerSlot hfind_s0 found
    exact TcpLayerTopRowsInvPlusArriveOpenData.finish_after_closing_tick_listener_plus now eff eff
      proto dg hRel_s hprepare (fun _ _ _ _ hm => hm.settings_reads.1) haddr hnet hbytes hsy hce
      hdec hseg hign_seg (by cases net <;> exact hunicast) hs0_clk hfind_s0 htick found
      listenerSlot listening sameOwed sameLen hafter_clk heff_clk hPlus_after hAt hOT
      (fun r final run => ⟨final, hpublic r final run, TcpLayerTopDataGeneralDefs.TcpObsEq.refl mem final⟩)
      (fun _ noRst => hctrl_s noRst)
  · -- No match after tick: CLOSED port path (RST, full-ring offered, or room).
    cases resetFlag : ((seg.flags &&& arrive.RST) != 0#u8)
    · by_cases full : after.owed_len = Slice.len ((owedLaw laws).view after.owed)
      · obtain ⟨present, echo, stamps⟩ := TcpLayerTopHandshakeSynRecvTake.stampMarks_exists seg
        have untaken := (TcpLayerTopHandshakeSynRecvTake.take_general_after_tick_no_match_spec
          (noKey := (TcpLayerCookie.tick_row_for_take_cookies mem htick).symm.trans
            (TcpLayerTopInv.ClockInv.cookies_none_of hPlus_after.clock_inv rfl :))
          mem laws s0 s0 after net bytes sy ce eff eff decoded seg slot present echo
          hs0_clk hdec hseg hign_seg stamps hfind_s0 htick unmatched).1 full resetFlag
        have control := hctrl_s resetFlag
        exact finishUntaken (fullBefore full) control (hpublic .Untaken after untaken)
      · have roomAfter : after.owed_len.val < ((owedLaw laws).view after.owed).length := by
          have le := hRel_after.clock_inv.owed_len_le
          have ne : after.owed_len.val ≠ ((owedLaw laws).view after.owed).length := fun same =>
            full (UScalar.eq_of_val_eq (by rw [Slice.len_val]; exact same))
          omega
        have stepAfter : Tcp.step_clock mem after eff = ok (eff, after) :=
          TcpLayerStepClock.step_clock_at_clock mem hafter_clk
        have hrestart := TcpLayerTopHandshakeSynRecvTake.take_general_after_tick_no_match_eq mem laws
          s0 s0 after net bytes sy ce eff eff decoded seg slot hs0_clk stepAfter hdec hseg
          hign_seg hfind_s0 htick unmatched (Or.inl resetFlag)
        obtain ⟨src'', dst'', net'', bytes'', _, _, inputSpec, addresses'', network'', data'',
          _, _, inputBytes, inputLocal, broadcast, sourceValid, pairNet, below, _, _⟩ :=
          arrive_transport_setup mem proto dg h
        rw [haddr] at addresses''; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj addresses'')
        rw [hnet] at network''; obtain rfl := Option.some.inj (ok_inj network'')
        rw [hbytes] at data''; obtain rfl := ok_inj data''
        obtain ⟨wireSegment, received, header, _⟩ :=
          TcpLayerCalls.decode_received_rfc_with_options net bytes (.Ok decoded) hdec
        have wire : Received (netOf net) (tcpOcts bytes.val) (.accept wireSegment) := by
          cases net <;> exact received
        have hclkAfter : (tcpHostForm config.receive_bytes key (tcpCookieTags none)).clock (l ++ events) eff = eff.val := by
          unfold Rfc.clock; rw [← hRel_after.clock_inv.clock_eq, hafter_clk]; clock_max
        obtain ⟨_, _, _, offset, _⟩ := TcpLayerTopCloseArriveUntaken.decode_received_ok_hdr_facts hdec
        obtain ⟨rawSeg, readSeg, gseq, gack, gfl, -, -, _, gtxt, -⟩ :=
          TcpLayerTopCloseArriveUntaken.seg_of_spec decoded bytes offset
        rw [hseg] at readSeg; obtain rfl := ok_inj readSeg
        have hseg_data_len : seg.text.val = wireSegment.data.length := by
          have hp := wire.2.2.2.2.2.2.1
          rw [hp, gtxt]
          unfold TcpProtoSpec.payload TcpProtoSpec.headerLen
          have hph := congrArg TcpProtoSpec.Header.dataOffset (wire.2.2.2.2.2.1.symm.trans header)
          dsimp only [TcpProtoSpec.parseHeader] at hph
          rw [List.length_drop, hph]; simp only [tcpOcts, List.length_map, Slice.length]
        have hseg_txt_lt : seg.text.val < 4294967296 := by
          have hmax := wire.2.1
          have hmax_le : TcpProtoSpec.maxSegmentLen (netOf net) ≤ 65535 := by
            cases net <;> simp [netOf, TcpProtoSpec.maxSegmentLen]
          simp only [tcpOcts, List.length_map] at hmax
          rw [gtxt, Slice.length]; omega
        obtain ⟨ends, hends, hel, her, hen⟩ :=
          TcpLayerTopHandshakeRowSpecs.ends_of_spec net decoded.fields.source_port decoded.fields.destination_port
        obtain ⟨rep, hrep, hrf_rst, hrf_ack, hrf_noack⟩ :=
          TcpLayerDispatch.reset_for_spec seg wireSegment (by rw [header, gseq]) (by rw [header, gfl])
            hseg_data_len hseg_txt_lt
        have hrst : wireSegment.header.flags.rst = false := by
          have nativeRst := TcpLayerArrive.has_rst seg.flags
          rw [TcpLayerHas.has_eq, resetFlag] at nativeRst
          rw [header, ← gfl]; exact (ok_inj nativeRst).symm
        have hrep_ne : rep ≠ .None := by
          cases ha : wireSegment.header.flags.ack with
          | true => rw [hrf_ack hrst ha]; simp
          | false => obtain ⟨a, heq, -⟩ := hrf_noack hrst ha; rw [heq]; simp
        obtain ⟨s2, howe, hs2_rows, hs2_key, hs2_turn, _, _, hs2_rep, hs2_adv, hs2_dm, hs2_da,
            hs2_st, hs2_cap, _, hs2_some⟩ :=
          TcpLayerTopHandshakeSpecs.owe_with_ts_spec_full laws after
            hRel_after.clock_inv.owed_cap_pos hRel_after.clock_inv.owed_cap_ok
            hRel_after.clock_inv.owed_start_lt roomAfter ends rep 0#u8 none seg.stamps.isSome 0#u32
            (TcpLayerTakeGeneral.stampEcr seg)
            (TcpEffect.reset_for_not_advise hrep)
        have hs2_clk : s2.clock = eff := (TcpLayerTopHandshakeArriveBase.owe_with_ts_clock howe).trans hafter_clk
        have howed_len_ne : after.owed_len ≠ Slice.len ((owedLaw laws).view after.owed) := by
          intro heq; have hv := congrArg UScalar.val heq
          rw [Slice.len_val] at hv; omega
        have htake_after : Tcp.take_general mem after net bytes sy ce eff = ok (.Closed, s2) :=
          TcpLayerTakeGeneral.of_run mem (.kept stepAfter hdec hseg hign_seg
            (.closed unmatched (TcpLayerCookie.cookie_overflow_no_key mem _ _ _ _ _
              (TcpLayerCookie.key_after_clock mem (TcpLayerTopInv.ClockInv.cookies_none_of hPlus_after.clock_inv rfl :) stepAfter))
              ((owedLaw laws).as_ref _) howed_len_ne hends hrep howe))
        have harr_f := hpublic .Closed s2 (hrestart.trans htake_after)
        obtain ⟨hs2_len, hs2_old, item, hs2_new, hitem_ends, hitem_tos, hitem_hop, -, -, -, hitem_mss, hitem_rep⟩ :=
          hs2_some hrep_ne
        let arr : HostForm.Arriving := ⟨tcpToAddr src, tcpToAddr dst, inputSpec, wireSegment⟩
        have hacc : arr.Accepted :=
          ⟨netSwap (netOf net), pairNet _ _, by rw [inputBytes]; exact received_swap _ _ _ wire⟩
        obtain ⟨syns', hsyns', hign_rfc⟩ :=
          TcpLayerHost.syn_ignored_rfc dg net seg.flags wireSegment (by rw [header, gfl])
        rw [hsy] at hsyns'; obtain rfl := ok_inj hsyns'
        rw [gfl, hign] at hign_rfc
        have hdisc_false : TcpProtoSpec.discardsSyn arr.arrival = false := by
          let actual : TcpProtoSpec.Arrival :=
            { segment := wireSegment
              broadcastDestination :=
                   dg.directed_broadcast ||
                     (match dg.link with | .Unicast => false | _ => true) ||
                     (netSwap (netOf net)).localGroup
              sourceValid :=
                   !dg.source_directed_broadcast &&
                     !dg.source_anycast &&
                     !(netSwap (netOf net)).remoteGroup
              sourceUnspecified := unspecifiedSource (netOf net).localAddress }
          have h1 : TcpProtoSpec.discardsSyn actual = false := by
            cases net <;> exact (ok_inj hign_rfc).symm
          have hdisc_congr : ∀ a1 a2 : TcpProtoSpec.Arrival,
              a1.segment = a2.segment → a1.broadcastDestination = a2.broadcastDestination →
              a1.sourceValid = a2.sourceValid → a1.sourceUnspecified = a2.sourceUnspecified →
              TcpProtoSpec.discardsSyn a1 = TcpProtoSpec.discardsSyn a2 := by
            intro a1 a2 h1s h1b h1v h1u
            unfold TcpProtoSpec.discardsSyn
            rw [h1s, h1b, h1v, h1u]
          exact (hdisc_congr arr.arrival actual rfl broadcast sourceValid
            (congrArg unspecifiedSource (netOf_source_of_network hnet).symm)).trans h1
        have hnot_bcast : inputSpec.facts.broadcastDestination = false := broadcast.trans hunicast
        have hpair_eq : arr.pair =
            ⟨⟨tcpToAddr dst, UInt16.ofNat decoded.fields.destination_port.val⟩,
             ⟨tcpToAddr src, UInt16.ofNat decoded.fields.source_port.val⟩⟩ := by
          simp [HostForm.Arriving.pair, arr, header]
        have hitem_pair : endsToPair item.ends = arr.pair := by
          rw [hitem_ends, hpair_eq]
          cases src with
          | V4 a =>
            cases dst with
            | V4 b =>
              simp only [TcpEffect.network_of_eq, lift, bind_ok, ok.injEq, Option.some.injEq] at hnet
              subst hnet; simp only [endsToPair, hen, hel, her, tcpToAddr]
            | V6 _ => simp [TcpEffect.network_of_eq] at hnet
          | V6 a =>
            cases dst with
            | V4 _ => simp [TcpEffect.network_of_eq] at hnet
            | V6 b =>
              simp only [TcpEffect.network_of_eq, lift, bind_ok, ok.injEq, Option.some.injEq] at hnet
              subst hnet; simp only [endsToPair, hen, hel, her, tcpToAddr]
        have hnet_arr : HostForm.network arr.pair = some (netSwap (netOf net)) := by
          rw [hpair_eq]; exact pairNet _ _
        obtain ⟨r_seg, bs, hrep_ok, hmatch, hsp, hdp, hsq, hak, hfl, -, -⟩ :=
          TcpLayerTopHandshakeArriveDispatch.build_owed_reset_seg arr (netSwap (netOf net)) item
            hnet_arr hitem_pair hitem_tos hitem_hop
        have hrst_ok : TcpProtoSpec.RstFormOk arr.seg r_seg :=
          TcpLayerTopHandshakeArriveDispatch.rstFormOk_of_reset_for seg wireSegment rep item r_seg
            (by rw [header, gseq]) (by rw [header, gack]) (by rw [header, gfl]) hseg_data_len
            hseg_txt_lt hrst hrep (by cases rep <;> exact hitem_rep) hsp hdp hsq hak hfl
        have hclosed_ok : TcpProtoSpec.ClosedOk arr.arrival (some r_seg) := by
          rw [TcpProtoSpec.ClosedOk, hdisc_false]
          simp only [discardsBroadcast, HostForm.Arriving.arrival, arr, hnot_bcast, hrst,
            Bool.or_false, Bool.false_eq_true, ↓reduceIte]
          exact ⟨r_seg, rfl, hrst_ok⟩
        obtain ⟨csA, readsA, rowsA, nbA, dueA, recA⟩ := hPlus_after.witness_records
        let tA := (tcpHostForm config.receive_bytes key (tcpCookieTags none)).clock (l ++ events) eff
        let ev : CallsEv Msg := .closedOwe tA arr r_seg bs
        let he : HostEv Msg := .closed tA arr (some (r_seg, bs))
        obtain ⟨hRel2, hAt_f, hOT_f, hreads1, hrows2, hnb2, hdue2⟩ := step_host_reply_owe_with
          (s' := s2) (xs := [.below (.Upward (.Transport proto dg))])
          (hs'_gen := (TcpLayerGeneration.owe_with_ts_generation howe :))
          (hs'_ck := by
            obtain ⟨_, _, _, h⟩ := TcpEffect.owe_with_ts_frame mem howe
            rw [h])
          eff eff ev he arr r_seg bs item hRel_after (by rw [hafter_clk]; clock_max)
          rfl (fun _ _ hc => by simp [he] at hc) rfl rfl (fun _ => rfl) (fun _ => rfl)
          (fun _ _ hc => by simp [ev] at hc)
          (fun cs0 hreads0 hrows0 => by
            obtain ⟨n_cnt, hcnt, -⟩ := hrows0.count_ok
            obtain ⟨res, hres, -, hnone⟩ :=
              TcpLayerTopHandshakeSpecs.find_for_spec laws.rows after n_cnt hcnt net
                decoded.fields.source_port decoded.fields.destination_port
            rw [unmatched] at hres; obtain rfl := ok_inj hres
            refine ⟨inputLocal, hacc, hrep_ok, ?_, ?_, hclosed_ok⟩
            · intro hmem
              obtain ⟨j, rj, hsj, hft, hpeq⟩ :=
                (TcpLayerTopHandshakeArriveDispatch.mem_held_tcbs_iff hreads0 hrows0 arr.pair).mp hmem
              rw [hpair_eq] at hpeq
              exact (hnone rfl j rj hsj).1
                ((TcpLayerTopHandshakeArriveDispatch.matchesPeerConn_iff_endsToPair rj src dst net _ _ hnet).mpr ⟨hft, hpeq⟩)
            · intro w hw htk
              obtain ⟨j, rj, hsj, hlis, hweq⟩ :=
                (TcpLayerTopHandshakeArriveDispatch.mem_held_listening_iff hreads0 hrows0 w).mp hw
              rw [← hweq, hpair_eq] at htk
              exact (hnone rfl j rj hsj).2
                ((TcpLayerTopHandshakeArriveDispatch.matchesPeerListen_iff_takes rj src dst net _ _ hnet).mpr ⟨hlis, htk⟩))
          (fun _ _ _ hc => by simp [he] at hc)
          (by simp [ev, arr, CallsEv.below, tookBelow, below])
          (by simp [ev, CallsEv.above, tookAbove])
          (by simp [ev, CallsEv.up, ups])
          (by simp [ev, CallsEv.down, downs])
          hs2_rows hs2_key hs2_turn hs2_rep hs2_adv hs2_dm hs2_da hs2_clk hs2_st hs2_cap hs2_len
          roomAfter hs2_old hs2_new hmatch readsA rowsA nbA dueA
        have hPlus_f : TcpTopInvPlus mem laws config key none s2 (l ++ events ++ [ev])
            (h ++ [.below (.Upward (.Transport proto dg))]) :=
          ⟨hRel2.kept, hRel2.clock_inv, hRel2.host_queue,
            ⟨csA, hreads1, ⟨hrows2, recordsInv_of_rows_eq recA hs2_rows⟩, hnb2, hdue2⟩,
            hRel2.no_wire_close, hRel2.no_rtt_cleared, hRel2.open_first⟩
        rw [hclkAfter] at hAt_f hOT_f
        exact finish_after_tick_plus now eff _ heff_clk hAt hOT harr_f hPlus_f hAt_f hOT_f
    · obtain ⟨owed', view, raw⟩ :=
        TcpLayerTopHandshakeSynRecvTake.take_general_after_tick_no_match_rst_spec
          (noKey := (TcpLayerCookie.tick_row_for_take_cookies mem htick).symm.trans
            (TcpLayerTopInv.ClockInv.cookies_none_of hPlus_after.clock_inv rfl :)) mem laws
          s0 s0 after net bytes sy ce eff eff decoded seg slot hs0_clk hdec hseg hign_seg
          hfind_s0 htick unmatched resetFlag
      have arrived := hpublic .Closed { after with owed := owed' } raw
      obtain ⟨src'', dst'', net'', bytes'', _, _, inputSpec, addresses'', network'', data'',
        _, _, inputBytes, inputLocal, broadcast, _, pairNet, below, _, _⟩ :=
        arrive_transport_setup mem proto dg h
      rw [haddr] at addresses''; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj addresses'')
      rw [hnet] at network''; obtain rfl := Option.some.inj (ok_inj network'')
      rw [hbytes] at data''; obtain rfl := ok_inj data''
      obtain ⟨wireSegment, received, header, _⟩ :=
        TcpLayerCalls.decode_received_rfc_with_options net bytes (.Ok decoded) hdec
      have wire : Received (netOf net) (tcpOcts bytes.val) (.accept wireSegment) := by
        cases net <;> exact received
      obtain ⟨_, _, _, offset, _⟩ := TcpLayerTopCloseArriveUntaken.decode_received_ok_hdr_facts hdec
      obtain ⟨rawSeg, readSeg, _, _, flags, _⟩ := TcpLayerTopCloseArriveUntaken.seg_of_spec decoded bytes offset
      rw [hseg] at readSeg; obtain rfl := ok_inj readSeg
      have nativeRst := TcpLayerArrive.has_rst seg.flags
      rw [TcpLayerHas.has_eq, resetFlag] at nativeRst
      have wireRst : wireSegment.header.flags.rst = true := by
        rw [header, ← flags]; exact (ok_inj nativeRst).symm
      obtain ⟨csA, readsA, rowsA, nbA, dueA, recA⟩ := hPlus_after.witness_records
      have hclkAfter : (tcpHostForm config.receive_bytes key (tcpCookieTags none)).clock (l ++ events) eff = eff.val := by
        unfold Rfc.clock; rw [← hRel_after.clock_inv.clock_eq, hafter_clk]; clock_max
      let arriving : HostForm.Arriving := ⟨tcpToAddr src, tcpToAddr dst, inputSpec, wireSegment⟩
      have hacc : arriving.Accepted :=
        ⟨netSwap (netOf net), pairNet _ _, by rw [inputBytes]; exact received_swap _ _ _ wire⟩
      have hpair_eq : arriving.pair =
          ⟨⟨tcpToAddr dst, UInt16.ofNat decoded.fields.destination_port.val⟩,
           ⟨tcpToAddr src, UInt16.ofNat decoded.fields.source_port.val⟩⟩ := by
        simp [HostForm.Arriving.pair, arriving, header]
      have hclosed_ok : TcpProtoSpec.ClosedOk arriving.arrival none := by
        unfold TcpProtoSpec.ClosedOk
        simp [HostForm.Arriving.arrival, arriving, wireRst]
      let ev : CallsEv Msg := .host (.closed eff.val arriving none)
      have hev_time : (HostEv.closed eff.val arriving none : HostEv Msg).time =
          some ((tcpHostForm config.receive_bytes key (tcpCookieTags none)).clock (l ++ events) eff) := by
        rw [hclkAfter]; rfl
      have hhost_closed := step_host_non_conn_with_rec_with (s := after) (l := l ++ events)
        (h := h) (xs := [.below (.Upward (.Transport proto dg))]) eff eff (.closed eff.val arriving none)
        hRel_after (by rw [hafter_clk]; clock_max) (fun _ _ h0 => by cases h0) rfl hev_time
        (fun cs0 rds0 rws0 => by
          obtain ⟨count, counted, _⟩ := rws0.count_ok
          obtain ⟨found, read, _, absent⟩ :=
            TcpLayerTopHandshakeSpecs.find_for_spec laws.rows after count counted net
              decoded.fields.source_port decoded.fields.destination_port
          rw [unmatched] at read; obtain rfl := ok_inj read
          refine ⟨inputLocal, hacc, trivial, ?_, ?_, hclosed_ok⟩
          · intro live
            obtain ⟨i, rw0, sl0, four0, ends0⟩ :=
              (TcpLayerTopHandshakeArriveDispatch.mem_held_tcbs_iff rds0 rws0 arriving.pair).mp live
            rw [hpair_eq] at ends0
            exact (absent rfl i rw0 sl0).1
              ((TcpLayerTopHandshakeArriveDispatch.matchesPeerConn_iff_endsToPair rw0 src dst net _ _ hnet).mpr ⟨four0, ends0⟩)
          · intro w hw takes
            obtain ⟨i, rw0, sl0, lis0, bnd0⟩ :=
              (TcpLayerTopHandshakeArriveDispatch.mem_held_listening_iff rds0 rws0 w).mp hw
            rw [← bnd0, hpair_eq] at takes
            exact (absent rfl i rw0 sl0).2
              ((TcpLayerTopHandshakeArriveDispatch.matchesPeerListen_iff_takes rw0 src dst net _ _ hnet).mpr ⟨lis0, takes⟩))
        (fun _ _ _ h0 => by cases h0)
        (by simp [arriving, CallsEv.below, HostEv.below, hostBelowToCalls, tookBelow, below])
        (by simp [CallsEv.above, HostEv.above, tookAbove])
        (by simp [CallsEv.up, HostEv.up, ups])
        (by simp [CallsEv.down, HostEv.down, downs])
        readsA rowsA nbA dueA
      obtain ⟨rel1, at1, ot1, reads1, rows1, nb1, due1⟩ := hhost_closed
      have hstep_eq : ({ after with clock := eff } : Tcp M Bf Rn Rw Ow) = after := by
        cases after; simp at hafter_clk; subst hafter_clk; rfl
      rw [hstep_eq] at rel1 rows1 nb1 due1
      obtain ⟨rel2, rows2, nb2, due2⟩ := tcpTopRel_of_owed_view_eq_with
        (s0 := { after with owed := owed' }) (s := after)
        view rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (fun _ => rfl) rel1 rows1 nb1 due1
      have hPlus2 : TcpTopInvPlus mem laws config key none { after with owed := owed' }
          (l ++ events ++ [ev]) (h ++ [.below (.Upward (.Transport proto dg))]) :=
        ⟨rel2.kept, rel2.clock_inv, rel2.host_queue,
          ⟨csA, reads1, ⟨rows2, recordsInv_of_rows_eq recA rfl⟩, nb2, due2⟩,
          rel2.no_wire_close, rel2.no_rtt_cleared, rel2.open_first⟩
      rw [hclkAfter] at at1 ot1
      exact finish_after_tick_plus now eff _ heff_clk hAt hOT arrived hPlus2 at1 ot1

end

#print axioms arrive_selected_of_general_step_unicast_taken_plus
#print axioms arriveOblPlus_of_open_tick_taken
#print axioms arriveOblPlus_of_open_tick_owed_pos
#print axioms finish_synSent_due_closed_plus

end TcpLayerTopRowsInvPlusArriveSynSent
