import TcpLayer.Effect.Tcp.ArriveAnswer
import TcpLayer.Top.Join.ResolutionTakeGeneral
import TcpLayer.Lemmas.RowsInvPlus.Arrive.AfterTickNoRowObs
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
import TcpLayer.Lemmas.Handshake.Arrive.Base.ArriveTakeUnicastInv
import TcpLayer.Lemmas.Handshake.SynRecv.Due.RowsInvOfRowsEquiv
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
import TcpLayer.Lemmas.Close.Arrive.Untaken.TakePhase3
import TcpLayer.Lemmas.Data.General.Defs
import TcpLayer.Lemmas.Data.PhaseSelect.Plus
import TcpLayer.Lemmas.Dispatch.AcceptSynZero
import TcpLayer.Lemmas.Handshake.Arrive.Base.ArriveTransportGroup
import TcpLayer.Lemmas.Handshake.Arrive.Base.ArriveReadyOfTake
import TcpLayer.Lemmas.Handshake.Arrive.Dispatch.ArriveTransportUntakenWith
import TcpLayer.Lemmas.Handshake.Arrive.Dispatch.ReplaceListenRowNowRel
import TcpLayer.Lemmas.Handshake.Host.Specs.CallOpenActiveRefusedListen
import TcpLayer.Lemmas.Handshake.RowSpecs.SettingPreservesArmAfterSettle
import TcpLayer.Lemmas.Handshake.Specs.MatchesPeerSpec
import TcpLayer.Lemmas.Handshake.Specs.RowMatchesIncOfToHostLogEq
import TcpLayer.Lemmas.Handshake.SynRecv.Take
import TcpLayer.Lemmas.Handshake.SynSent.Due.DueClosedCase
import TcpLayer.Lemmas.Handshake.SynSent.Due.OpenTickObl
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
import TcpLayer.Lemmas.RowsInvPlus.Arrive.AfterTickNoRow
import TcpLayer.Effect.Tcp.TransportNetwork
import TcpLayer.Lemmas.Dispatch.FreeKept

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv TcpLayerTopAssembly TcpLayerTopHandshakeArriveBase
open TcpLayerTopCloseArriveCommon
open TcpLayerTopCloseArriveUntaken (toAddr dg_addresses_ok dg_datagram_ok
  accepted_syn_transport_unicast below_transport_eq decode_ok_hdr_facts decode_received_ok_hdr_facts
  seg_of_spec SameRows find_for_congr_ok NetMatches find_for_conn_ends
  be32_hdr_ports_flags take_phase3_to_general take_no_match_eq)
open TcpLayerTopRowsInvPlus TcpLayerTopRowsInvPlusArrive TcpLayerTopRowsInvPlusSteps
open TcpLayerTopRowsInvPlusProc TcpLayerTopDataPhaseSelectPlus
open TcpLayerTopRowRecovery TcpLayerTopRowReads TcpLayerTopRowPath TcpLayerTopRowSack
open TcpLayerTopHandshakeSynSentFolded TcpLayerTopHandshakeSynSentDue
open TcpLayerTopHandshakeSynSentDuePlus
open TcpLayerTopHandshakeSynRecvDue (take_general_obsEq_of_open_tick)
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

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopRowsInvPlusArriveSynSent

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

section

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}
variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : TcpHostConfig} {key : Std.Array U8 32#usize}

/-- Read the public arrival after a tick from the same run on the ticked host. -/
theorem public_take_of_open_tick
    {s s0 after final_after : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {now eff : U64} {proto : U8} {dg : fictionet_interface_datagrams.Datagram (Slice U8)}
    {src dst : fictionet_core.addresses.Address} {net : fictionet_proto_tcp.segment.Network}
    {bytes : Slice U8} {decoded : fictionet_proto_tcp.segment.Decoded} {sg : arrive.Seg}
    {sy : Syns} {traffic : U8} {slot : Usize} {current : conn.Conn Bf Rn}
    (hRel_after : TcpTopRel mem laws config key cookieKey deviceMtu after l h)
    (hs0_clk : Tcp.step_clock mem s0 eff = ok (eff, s0))
    (hafter_clk : after.clock = eff)
    (haddr : fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst))
    (hnet : network_of src dst = ok (some net))
    (hunicast : ((match dg.delivery with | .Unicast => false | _ => true) || (netSwap (netOf net)).localGroup) = false)
    (hbytes : fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes)
    (hdec : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (hseg : arrive.seg_of decoded (Slice.len bytes) = ok sg)
    (hsy : syns_of dg = ok sy) (hce : dg.traffic_class = traffic)
    (hign : syn_ignored sg.flags sy net = ok false)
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
    (hpublic : ∀ r final, TcpEffect.takeGeneral mem s0 net bytes sy traffic eff deviceMtu = ok (r, final) →
      Tcp.arrive_ready mem s now (.Upward (.Transport proto dg)) = ok (.Done, final))
    (harr_after : Tcp.arrive_ready mem after eff (.Upward (.Transport proto dg)) = ok (.Done, final_after)) :
    ∃ final, Tcp.arrive_ready mem s now (.Upward (.Transport proto dg)) = ok (.Done, final) ∧
      TcpRowsEquiv mem final final_after := by
  obtain ⟨_, res, after0, sgA, hobs0, htg_after0, hfinA⟩ :=
    arrive_take_unicast_inv hRel_after hafter_clk haddr hnet hunicast hbytes hsy hce hfind_after
      hslot_after hnotEst hdec harr_after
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
    take_general_obsEq_of_open_tick
      laws hs0_clk hafter_clk hobs0 hdec hseg hign hfind_s0
      htick_s0 hfind_after htick_after0 htg_after0
  exact ⟨final_s0, hpublic res final_s0 htg_s0, rowsEquiv_trans' hobs_final hfinA⟩

/-- Lift `TakenArriveOblPlus` on the open-ticked host `after` (at `eff`, log `l ++ events`)
back to `ArriveOblPlus` on `s` (at `now`, log `l`). -/
theorem arriveOblPlus_of_open_tick_taken
    {s s0 after : Tcp M Bf Rn Rw Ow} {l events : List (CallsEv Msg)} {h : List LayerEv}
    {now eff : U64} {proto : U8} {dg : fictionet_interface_datagrams.Datagram (Slice U8)}
    {src dst : fictionet_core.addresses.Address} {net : fictionet_proto_tcp.segment.Network}
    {bytes : Slice U8} {decoded : fictionet_proto_tcp.segment.Decoded}
    {seg : TcpProtoSpec.Segment} {sg : arrive.Seg} {sy : Syns} {traffic : U8}
    {slot : Usize} {current : conn.Conn Bf Rn}
    (hs0_clk : Tcp.step_clock mem s0 eff = ok (eff, s0))
    (hafter_clk : after.clock = eff)
    (heff_clk : eff.val = (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now)
    (haddr : fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst))
    (hnet : network_of src dst = ok (some net))
    (hunicast : ((match dg.delivery with | .Unicast => false | _ => true) || (netSwap (netOf net)).localGroup) = false)
    (hbytes : fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes)
    (hdec : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (hseg : arrive.seg_of decoded (Slice.len bytes) = ok sg)
    (hsy : syns_of dg = ok sy) (hce : dg.traffic_class = traffic)
    (hign : syn_ignored sg.flags sy net = ok false)
    (_hrec_raw : TcpProtoSpec.Received (netOf net) (tcpOcts bytes.val) (.accept seg))
    (_hseg_hdr : seg.header =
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
    (hPlus_after : TcpTopInvPlus mem laws config key cookieKey deviceMtu after (l ++ events) h)
    (hAt_tick : (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).At eff.val events)
    (hOT_tick : OnTime (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)) l events eff.val eff.val)
    (hpublic : ∀ r final, TcpEffect.takeGeneral mem s0 net bytes sy traffic eff deviceMtu = ok (r, final) →
      Tcp.arrive_ready mem s now (.Upward (.Transport proto dg)) = ok (.Done, final))
    (htaken : TakenArriveOblPlus mem laws config key cookieKey deviceMtu after (l ++ events) h eff (.Upward (.Transport proto dg))) :
    ArriveOblPlus mem laws config key cookieKey deviceMtu s l h now (.Upward (.Transport proto dg)) := by
  have hRel_after := hPlus_after.toRel
  obtain ⟨final_after, suffix, harr_after, hPlus_final, hAt_suf, hOT_suf⟩ := htaken
  obtain ⟨final_s0, harr_s, observed⟩ :=
    public_take_of_open_tick hRel_after hs0_clk hafter_clk haddr hnet hunicast hbytes hdec hseg hsy hce hign
      hfind_s0 htick_s0 hfind_after hslot_after hnotEst hneClosed hnotWake hnotFar hnow hpublic harr_after
  have hPlus_s := tcpTopInvPlus_of_rowsEquiv observed hPlus_final
  have hclkAfter : (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock (l ++ events) eff = eff.val := by
    unfold Rfc.clock; rw [← hRel_after.clock_inv.clock_eq, hafter_clk]; clock_max
  rw [hclkAfter] at hAt_suf hOT_suf
  exact finish_after_tick_plus now eff _ heff_clk hAt_tick hOT_tick harr_s hPlus_s hAt_suf hOT_suf

/-- Lift ANY `ArriveOblPlus` (taken or offered) on the open-ticked host `after` when
`0 < s.owed_len.val` back to `ArriveOblPlus` on `s`; an offered segment reads as
control only on `s` (`hctrl_s`: the selected `SYN-SENT` row, its SYN sent or not). -/
theorem arriveOblPlus_of_open_tick_owed_pos
    {s s0 after : Tcp M Bf Rn Rw Ow} {l events : List (CallsEv Msg)} {h : List LayerEv}
    {now eff : U64} {proto : U8} {dg : fictionet_interface_datagrams.Datagram (Slice U8)}
    {src dst : fictionet_core.addresses.Address} {net : fictionet_proto_tcp.segment.Network}
    {bytes : Slice U8} {decoded : fictionet_proto_tcp.segment.Decoded}
    {seg : TcpProtoSpec.Segment} {sg : arrive.Seg} {sy : Syns} {traffic : U8}
    {slot : Usize} {current : conn.Conn Bf Rn}
    (howed_pos : 0 < s.owed_len.val)
    (hprep : 0 < s.owed_len.val → OwesReply mem s now)
    (hctrl_s : MayOweReset (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (tcpCookieTags cookieKey) l
      (tcpReading.below (downs h) (.record (.Upward (.Transport proto dg)))))
    (hs0_clk : Tcp.step_clock mem s0 eff = ok (eff, s0))
    (hafter_clk : after.clock = eff)
    (heff_clk : eff.val = (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now)
    (haddr : fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst))
    (hnet : network_of src dst = ok (some net))
    (hunicast : ((match dg.delivery with | .Unicast => false | _ => true) || (netSwap (netOf net)).localGroup) = false)
    (hbytes : fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes)
    (hdec : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (hseg : arrive.seg_of decoded (Slice.len bytes) = ok sg)
    (hsy : syns_of dg = ok sy) (hce : dg.traffic_class = traffic)
    (hign : syn_ignored sg.flags sy net = ok false)
    (_hrec_raw : TcpProtoSpec.Received (netOf net) (tcpOcts bytes.val) (.accept seg))
    (_hseg_hdr : seg.header =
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
    (hPlus_after : TcpTopInvPlus mem laws config key cookieKey deviceMtu after (l ++ events) h)
    (hAt_tick : (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).At eff.val events)
    (hOT_tick : OnTime (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)) l events eff.val eff.val)
    (hpublic : ∀ r final, TcpEffect.takeGeneral mem s0 net bytes sy traffic eff deviceMtu = ok (r, final) →
      Tcp.arrive_ready mem s now (.Upward (.Transport proto dg)) = ok (.Done, final))
    (hobl : ArriveOblPlus mem laws config key cookieKey deviceMtu after (l ++ events) h eff (.Upward (.Transport proto dg))) :
    ArriveOblPlus mem laws config key cookieKey deviceMtu s l h now (.Upward (.Transport proto dg)) := by
  have hRel_after := hPlus_after.toRel
  obtain ⟨a, final_after, harr_after, _, hbranch⟩ := hobl
  have done := TcpEffect.arrive_ready_answer_done mem harr_after
  subst a
  obtain ⟨final_s0, harr_s, observed⟩ :=
    public_take_of_open_tick hRel_after hs0_clk hafter_clk haddr hnet hunicast hbytes hdec hseg hsy hce hign
      hfind_s0 htick_s0 hfind_after hslot_after hnotEst hneClosed hnotWake hnotFar hnow hpublic harr_after
  have hclkAfter : (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock (l ++ events) eff = eff.val := by
    unfold Rfc.clock; rw [← hRel_after.clock_inv.clock_eq, hafter_clk]; clock_max
  rcases hbranch with ⟨suffix, hPlus_final, hAt_suf, hOT_suf, _, _⟩ | ⟨_, _, _, suffix, hPlus_off, hAt_off, hOT_off⟩
  · have hPlus_s' := tcpTopInvPlus_of_rowsEquiv observed hPlus_final
    rw [hclkAfter] at hAt_suf hOT_suf
    exact finish_after_tick_plus now eff _ heff_clk hAt_tick hOT_tick harr_s
      (by simpa only [answer, List.append_nil] using hPlus_s') hAt_suf hOT_suf
  · have hPlus_s' := tcpTopInvPlus_of_rowsEquiv observed hPlus_off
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
theorem finish_synSent_due_closed_plus
    {s s0 after : Tcp M Bf Rn Rw Ow} {cs0 : Nat → List (Inc Msg)}
    {l events : List (CallsEv Msg)} {h : List LayerEv}
    {now eff : U64} {proto : U8} {dg : fictionet_interface_datagrams.Datagram (Slice U8)}
    {src dst : fictionet_core.addresses.Address} {net : fictionet_proto_tcp.segment.Network}
    {bytes : Slice U8} {decoded : fictionet_proto_tcp.segment.Decoded}
    {seg : arrive.Seg} {sy : Syns} {traffic : U8}
    {slot : Usize} {row current : conn.Conn Bf Rn}
    (hRel_s : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (hprepare : 0 < s.owed_len.val → OwesReply mem s now)
    (haddr : fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst))
    (hnet : network_of src dst = ok (some net))
    (hbytes : fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes)
    (hdec : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (hseg : arrive.seg_of decoded (Slice.len bytes) = ok seg)
    (hsy : syns_of dg = ok sy) (hce : dg.traffic_class = traffic)
    (hign : syn_ignored decoded.fields.flags sy net = ok false)
    (hign_seg : syn_ignored seg.flags sy net = ok false)
    (hunicast : ((match dg.delivery with | .Unicast => false | _ => true) || (netSwap (netOf net)).localGroup) = false)
    (hctrl_s : ((seg.flags &&& arrive.RST) != 0#u8) = false →
      MayOweReset (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (tcpCookieTags cookieKey) l
        (tcpReading.below (downs h) (.record (.Upward (.Transport proto dg)))))
    (hfour : HasFourTuple row.state)
    (hs0_clk_eq : s0.clock = eff)
    (hs0_owed : s0.owed = s.owed) (hs0_owed_len : s0.owed_len = s.owed_len)
    (hs0_rows : RowsInv mem laws config key cookieKey deviceMtu s0 cs0 (l ++ (if TcpLayerStepClock.clockAt now > s.clock then [.clockTick (TcpLayerStepClock.clockAt now).val] else [])))
    (hfind_s0 : Tcp.find_for mem s0 net decoded.fields.source_port decoded.fields.destination_port =
      ok (some slot))
    (hslot_s0 : SlotSome mem s0 slot row)
    (htick : Tcp.tick_row_for_take mem s0 slot eff = ok (true, after))
    (hframe : TickFrame mem s0 after slot)
    (hslot_after : SlotSome mem after slot current)
    (hclosed : current.state = .Closed)
    (hafter_clk : after.clock = eff)
    (heff_clk : eff.val = (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now)
    (hPlus_after : TcpTopInvPlus mem laws config key cookieKey deviceMtu after (l ++ events) h)
    (hAt : (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).At eff.val events)
    (hOT : OnTime (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)) l events eff.val eff.val)
    (hpublic : ∀ r final, TcpEffect.takeGeneral mem s0 net bytes sy traffic eff deviceMtu = ok (r, final) →
      Tcp.arrive_ready mem s now (.Upward (.Transport proto dg)) = ok (.Done, final))
    (v6ev : TcpEffect.V6Device net deviceMtu)
    (free : FreeToTick mem s0 eff (.Upward (.Transport proto dg)) := by assumption) :
    TcpLayerTopArriveOver.ArriveOblOver mem config key cookieKey deviceMtu
      (fun final log crossings => TcpTopInvPlus mem laws config key cookieKey deviceMtu final log crossings ∧
        TcpLayerTopJoin.RedispatchWaits mem after final (log.drop l.length))
      s l h now (.Upward (.Transport proto dg)) := by
  have free := free.after_tick laws htick
  have hs0_clk : Tcp.step_clock mem s0 eff = ok (eff, s0) :=
    TcpLayerStepClock.step_clock_at_clock mem hs0_clk_eq
  have sameLen : after.owed_len = s.owed_len := hframe.owed_len.trans hs0_owed_len
  have sameOwed : after.owed = s.owed := hframe.owed.trans hs0_owed
  have fullBefore (full : after.owed_len = Slice.len ((owedLaw laws).view after.owed)) :
      s.owed_len = Slice.len ((owedLaw laws).view s.owed) := by
    rw [← sameLen, ← sameOwed]; exact full
  rcases TcpLayerTopHandshakeSynRecvTake.find_after_tick_spec laws after slot current true net
      decoded.fields.source_port decoded.fields.destination_port hslot_after with
      ⟨index, listener, listenerSlot, found⟩ | ⟨_, unmatched⟩
  · -- Redispatched listener at `index ≠ slot`.
    obtain ⟨_, listening⟩ := synSent_next_listener hs0_rows hframe hslot_s0 hfour hslot_after
      hclosed listenerSlot hfind_s0 found
    exact TcpLayerTopRowsInvPlusArriveOpenData.finish_after_closing_tick_listener_plus (v6ev := v6ev) now eff eff
      proto dg hRel_s hprepare (fun _ _ _ _ hm => hm.settings_reads.1) haddr hnet hbytes hsy hce
      hdec hseg hign_seg (by cases net <;> exact hunicast) hs0_clk hfind_s0 htick found
      listenerSlot listening sameOwed sameLen hafter_clk heff_clk hPlus_after hAt hOT
      (fun r final run => ⟨final, hpublic r final run, ⟨by cases final; rfl, rfl, fun _ => rfl⟩⟩)
      (fun _ noRst => hctrl_s noRst)
  · -- No match after tick: CLOSED port path (RST, full-ring offered, or room).
    cases resetFlag : ((seg.flags &&& arrive.RST) != 0#u8)
    · have stepAfter : Tcp.step_clock mem after eff = ok (eff, after) :=
        TcpLayerStepClock.step_clock_at_clock mem hafter_clk
      have hrestart := TcpLayerTopHandshakeSynRecvTake.take_general_after_tick_no_match_eq mem laws
        s0 s0 after net bytes sy traffic eff eff deviceMtu decoded seg slot hs0_clk stepAfter hdec hseg
        hign_seg hfind_s0 htick unmatched (Or.inl resetFlag)
      refine TcpLayerTopRowsInvPlusArrive.finish_after_tick_no_row_plus_obs now eff proto dg haddr hnet
        hbytes hdec hsy hce hign (by cases net <;> exact hunicast) unmatched hafter_clk heff_clk
        hPlus_after hAt hOT (fun r next run => ⟨next, hpublic r next (hrestart.trans run),
          ⟨by cases next; rfl, rfl, fun _ => rfl⟩⟩) fun full => ?_
      have fs := fullBefore (UScalar.eq_of_val_eq (by rw [Slice.len_val]; exact full))
      refine ⟨hprepare ?_, hctrl_s resetFlag⟩
      rw [fs, Slice.len_val]; exact hRel_s.clock_inv.owed_cap_pos
    · obtain ⟨owed', view, raw⟩ :=
        TcpLayerTopHandshakeSynRecvTake.take_general_after_tick_no_match_rst_spec mem laws
          s0 s0 after net bytes sy traffic eff eff deviceMtu decoded seg slot hs0_clk hdec hseg hign_seg
          hfind_s0 htick unmatched resetFlag
      exact TcpLayerTopRowsInvPlusArriveOpenData.finish_open_due_closed_rst_plus now eff proto dg haddr hnet
        hbytes hdec hseg (by cases net <;> exact hunicast) resetFlag unmatched view hafter_clk heff_clk
        hPlus_after hAt hOT (hpublic .Closed { after with owed := owed' } raw)
        ⟨rfl, rfl, fun _ => rfl⟩

end

#print axioms arrive_selected_of_general_step_unicast_taken_plus
#print axioms arriveOblPlus_of_open_tick_taken
#print axioms arriveOblPlus_of_open_tick_owed_pos
#print axioms finish_synSent_due_closed_plus

end TcpLayerTopRowsInvPlusArriveSynSent
