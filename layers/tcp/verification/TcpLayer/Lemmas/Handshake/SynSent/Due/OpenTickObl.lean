import TcpLayer.Lemmas.Cookie.OpenCookieListenerEquiv
import RfcFormTcpReading
import RttProofs
import Pool
import Sockets.Spec.Core
import TcpLayer.Lemmas.Handshake.Arrive.Base.ArriveTakeUnicastInv
import TcpLayer.Effect.Tcp.StepClock
import TcpLayer.Effect.Tcp.TakeGeneral
import TcpLayer.Inv.TopInv.DeferredRtoOriginSnocReceivedNp
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Lemmas.TakeGeneral.RowsEquiv
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Assembly.Phase3Close
import TcpLayer.Lemmas.Close.Arrive.Common.CannotReopen
import TcpLayer.Lemmas.Close.Arrive.Common.OwedRepliesHeadSynAckOfIssNone
import TcpLayer.Lemmas.Close.Arrive.Tw.Listener.ListenerDispatch
import TcpLayer.Lemmas.Close.Arrive.Untaken.Be32HdrPortsFlags
import TcpLayer.Lemmas.Frame.Reads.KeptTo
import TcpLayer.Lemmas.Frame.Trans
import TcpLayer.Lemmas.Handshake.Arrive.Base.ArriveTransportGroup
import TcpLayer.Lemmas.Handshake.RowSpecs.CallSetRefused
import TcpLayer.Lemmas.Handshake.RowSpecs.SettingPreservesArmAfterSettle
import TcpLayer.Lemmas.Handshake.SynRecv.Rst.Obs
import TcpLayer.Lemmas.Handshake.SynSent.Drop.Step.PhaseSynSentOfRow
import TcpLayer.Lemmas.Handshake.SynSent.Due.SynSentSentControlOnly
import TcpLayer.Lemmas.Handshake.SynSent.Folded.ArriveSynSentQuietOfStampsOff
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Tick.Calm
import TcpLayer.Lemmas.Timers.Tick.Calm.Idle
import TcpLayer.Lemmas.Timers.Tick.Rel.Out
import TcpLayer.Lemmas.Timers.Tick.Return.Run
import TcpLayer.Lemmas.Timers.Tick.Rto.Shape.TickRtoShape
import TcpLayer.Lemmas.Timers.Tick.Rto.Shape.TickUnheldRetransmitShape
import TcpLayer.Lemmas.Timers.Tick.Slot
import TcpLayer.Effect.Tcp.TickRowForTake
import TcpLayer.Effect.Tcp.RowWouldOweReset
import TcpLayer.Lemmas.Cookie.Tag
import TcpLayer.Lemmas.Handshake.Arrive.Dispatch.ArriveTransportUntakenWith
import TcpLayer.Effect.Tcp.TransportNetwork

/-! # Lifting arrival obligations across an open tick

`take_general_obsEq_of_open_tick` transfers a run of `Tcp.take_general` across an open
tick (`closed = false`); `arriveObl_of_open_tick_taken` and
`arriveObl_of_open_tick_owed_pos` lift a `TakenArriveObl` (or, with `0 < owed_len`,
any `ArriveObl`) on the ticked host back to `ArriveObl` on `s`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly TcpLayerTopHandshakeArriveBase
open TcpLayerTopHandshakeSynSentFolded
open TcpLayerTopCloseArriveCommon TcpLayerTopCloseArriveUntaken
open TcpLayerTopDataGeneralDefs (TcpObsEq tcpTopRel_of_obsEq)
open TcpLayerTopDataGeneralRx (rxRcvNxt rxRcvWnd)
open TcpLayerTopHandshakeSynSentDropStep (SynSentDropGuard)
open TcpLayerAcceptable (lift_seq_spec ok_of_spec lifted)
open TcpLayerTopHandshakeArriveDispatch (take_eq_take_general_of_phase1 controlOnly_of_row_would_owe_reset)
open TcpLayerTopHandshakeSpecs (step_noop_event)
open TcpLayerTopHandshakeRowSpecs (TcpRowsEquiv tcpTopRel_of_rowsEquiv)
open TcpLayerTopHandshakeSynRecvArmRstItem (rstStamp rstMore tx_tos_rst_spec owedItem_replyRst)
open TcpLayerTopHandshakeSynRecvRstObs (rstHeld rstHeld_ok)
open TcpLayerTopTimersTickRelOut (TickFrame)
open TcpLayerStepClock (effNow stepped stepped_clock step_clock_eq)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopHandshakeSynSentDue

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

open TcpLayerArrive (ok_inj)

variable {M Bf Rn Rw Ow : Type}

/-- Pure Aeneas `TcpRowsEquiv` transfer across an open tick (`closed = false`):
if `tick_row_for_take mem s0 slot eff = ok (false, after)` and `after0` is
`TcpRowsEquiv` to `after` with `current` quiet at `eff`, then any run of
`Tcp.take_general mem after0 net bytes sy ce eff = ok (res, final_after)`
induces `Tcp.take_general mem s0 net bytes sy ce eff = ok (res, final_s0)` with
`TcpRowsEquiv mem final_s0 final_after`. -/
theorem take_general_obsEq_of_open_tick
    {mem : memory.Memory M Bf Rn Rw Ow} (laws : TcpStorageLaws mem)
    {s0 after after0 final_after : Tcp M Bf Rn Rw Ow}
    {net : fictionet_proto_tcp.segment.Network} {bytes : Slice U8} {sy : Syns} {ce : Bool}
    {eff : U64} {decoded : fictionet_proto_tcp.segment.Decoded} {sg : arrive.Seg}
    {slot : Usize} {res : Arrived}
    (hs0_clk : Tcp.step_clock mem s0 eff = ok (eff, s0))
    (hafter_clk : after.clock = eff)
    (hobs : TcpRowsEquiv mem after0 after)
    (hdec : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (hseg : arrive.seg_of decoded (Slice.len bytes) = ok sg)
    (hign : syn_ignored sg.flags sy net = ok false)
    (hfind_s0 : Tcp.find_for mem s0 net decoded.fields.source_port decoded.fields.destination_port =
      ok (some slot))
    (htick_s0 : Tcp.tick_row_for_take mem s0 slot eff = ok (false, after))
    (hfind_after : Tcp.find_for mem after net decoded.fields.source_port decoded.fields.destination_port =
      ok (some slot))
    (htick_after0 : ∃ after1, Tcp.tick_row_for_take mem after0 slot eff = ok (false, after1) ∧
      TcpRowsEquiv mem after1 after)
    (htg_after0 : Tcp.take_general mem after0 net bytes sy ce eff = ok (res, final_after)) :
    ∃ final_s0, Tcp.take_general mem s0 net bytes sy ce eff = ok (res, final_s0) ∧
      TcpRowsEquiv mem final_s0 final_after := by
  obtain ⟨after1, htick1, hobs1⟩ := htick_after0
  have hafter0_clk : Tcp.step_clock mem after0 eff = ok (eff, after0) := by
    have hc0 : after0.clock = eff := hobs.2.2.2.2.2.2.2.2.2.2.2.1.trans hafter_clk
    exact TcpLayerStepClock.step_clock_at_clock mem hc0
  have hfind0 : Tcp.find_for mem after0 net decoded.fields.source_port decoded.fields.destination_port =
      ok (some slot) := by
    have hrowsSame : SameRows mem after0.rows after.rows :=
      ⟨hobs.2.2.2.2.2.2.2.2.2.2.2.2.1, hobs.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
    exact find_for_congr_ok mem hrowsSame net _ _ hfind_after
  have hobsA : TcpRowsEquiv mem after after1 := tcpRowsEquiv_symm hobs1
  cases TcpLayerTakeGeneral.to_run mem htg_after0 with
  | dropped clock decode => cases Result.ok_injective (hdec.symm.trans decode)
  | ignored clock decode seg ignore =>
    cases Result.ok_injective (hdec.symm.trans decode)
    cases Result.ok_injective (hseg.symm.trans seg)
    cases Result.ok_injective (hign.symm.trans ignore)
  | kept clock decode seg keep found =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective (hafter0_clk.symm.trans clock))
    cases Result.ok_injective (hdec.symm.trans decode)
    cases Result.ok_injective (hseg.symm.trans seg)
    cases found with
    | untaken find => cases Result.ok_injective (hfind0.symm.trans find)
    | closed find => cases Result.ok_injective (hfind0.symm.trans find)
    | cookie find => cases Result.ok_injective (hfind0.symm.trans find)
    | row find tick confirm atRow =>
      obtain rfl := Option.some.inj (Result.ok_injective (hfind0.symm.trans find))
      obtain rfl := (Prod.mk.inj (Result.ok_injective (htick1.symm.trans tick))).2
      -- The confirm hook on hosts with the same rows: the same answer, at any key.
      obtain ⟨confirmed, confirmA, equivConfirm⟩ :=
        TcpLayerCookieCongr.open_cookie_listener_of_rowsEquiv laws hobsA confirm
      obtain ⟨final_s0, atRow0, equiv⟩ := TcpLayerTakeGeneral.atRow_of_rowsEquiv laws equivConfirm atRow
      exact ⟨final_s0, TcpLayerTakeGeneral.of_run mem
        (.kept hs0_clk hdec hseg hign (.row hfind_s0 htick_s0 confirmA atRow0)), equiv⟩
    | gone find tick =>
      obtain rfl := Option.some.inj (Result.ok_injective (hfind0.symm.trans find))
      cases (Prod.mk.inj (Result.ok_injective (htick1.symm.trans tick))).1
    | goneClosed find tick =>
      obtain rfl := Option.some.inj (Result.ok_injective (hfind0.symm.trans find))
      cases (Prod.mk.inj (Result.ok_injective (htick1.symm.trans tick))).1
    | moved find tick =>
      obtain rfl := Option.some.inj (Result.ok_injective (hfind0.symm.trans find))
      cases (Prod.mk.inj (Result.ok_injective (htick1.symm.trans tick))).1
    | goneCookie find tick =>
      obtain rfl := Option.some.inj (Result.ok_injective (hfind0.symm.trans find))
      cases (Prod.mk.inj (Result.ok_injective (htick1.symm.trans tick))).1

/-- Lift a `TakenArriveObl` on the open-ticked host `after` (at `eff`, log `l ++ events`)
back to `ArriveObl` on `s` (at `now`, log `l`). -/
theorem arriveObl_of_open_tick_taken
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s s0 after : Tcp M Bf Rn Rw Ow} {l events : List (CallsEv Msg)} {h : List LayerEv}
    {now eff : U64} {proto : U8} {dg : fictionet_interface_datagrams.Datagram (Slice U8)}
    {src dst : fictionet_core.addresses.Address} {net : fictionet_proto_tcp.segment.Network}
    {bytes : Slice U8} {decoded : fictionet_proto_tcp.segment.Decoded}
    {seg : TcpProtoSpec.Segment} {sg : arrive.Seg} {sy : Syns} {ce : Bool}
    {slot : Usize} {current : conn.Conn Bf Rn}
    (hs0_clk : Tcp.step_clock mem s0 eff = ok (eff, s0))
    (hafter_clk : after.clock = eff)
    (heff_clk : eff.val = (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now)
    (haddr : fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst))
    (hnet : network_of src dst = ok (some net))
    (hunicast : ((match dg.delivery with | .Unicast => false | _ => true) || (TcpLayerTopHandshakeArriveBase.netSwap (netOf net)).localGroup) = false)
    (hbytes : fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes)
    (hdec : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (hseg : arrive.seg_of decoded (Slice.len bytes) = ok sg)
    (hsy : syns_of dg = ok sy) (hce : TcpEffect.dgCe dg = ce)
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
    (hRel_after : TcpTopRel mem laws config key cookieKey deviceMtu after (l ++ events) h)
    (hAt_tick : (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).At eff.val events)
    (hOT_tick : OnTime (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)) l events eff.val eff.val)
    (hpublic : ∀ r final, Tcp.take_general mem s0 net bytes sy ce eff = ok (r, final) →
      (tcpTakes mem).arrive s now (.Upward (.Transport proto dg)) = ok (.Done, final))
    (htaken : TakenArriveObl mem laws config key cookieKey deviceMtu after (l ++ events) h eff (.Upward (.Transport proto dg))) :
    ArriveObl mem laws config key cookieKey deviceMtu s l h now (.Upward (.Transport proto dg)) := by
  obtain ⟨final_after, suffix, harr_after, hRel_final, hAt_suf, hOT_suf⟩ := htaken
  obtain ⟨_, res, after0, sgA, hobs0, htg_after0, hfinA⟩ :=
    arrive_take_unicast_inv (route := sorry /- NOT PROVED: at a nonzero device MTU this arrival's `take_with_mtu` is `take_with_ce` (CeRoute); open. -/) hRel_after hafter_clk haddr hnet hunicast hbytes hsy hce hfind_after
      hslot_after hnotEst hdec harr_after
  have hrep : current.reports.pending = true → after.reports_owed = true := by
    intro hp
    cases hro : after.reports_owed with
    | true => rfl
    | false =>
      have := hRel_after.host_queue.reports_owed_sound hro slot current hslot_after
      rw [hp] at this; cases this
  have hadv : current.retrans.negative_advice_owed = true → after.advice_owed = true := by
    intro ha
    cases hao : after.advice_owed with
    | true => rfl
    | false =>
      have := hRel_after.host_queue.advice_owed_sound hao slot current hslot_after
      rw [ha] at this; cases this
  have htick_after0 := tick_row_for_take_quiet_of_open laws hobs0 hslot_after hnotWake hnotFar
    hnow hneClosed hrep hadv
  obtain ⟨final_s0, htg_s0, hobs_final⟩ :=
    take_general_obsEq_of_open_tick
      laws hs0_clk hafter_clk hobs0 hdec hseg hign hfind_s0
      htick_s0 hfind_after htick_after0 htg_after0
  have harr_s := hpublic res final_s0 htg_s0
  have hRel_s := tcpTopRel_of_rowsEquiv (rowsEquiv_trans' hobs_final hfinA) hRel_final
  have hclkAfter : (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock (l ++ events) eff = eff.val := by
    unfold Rfc.clock
    rw [← hRel_after.clock_inv.clock_eq, hafter_clk]; clock_max
  rw [hclkAfter] at hAt_suf hOT_suf
  exact TcpLayerTopCloseArriveTwListener.finish_after_listener now eff _ heff_clk hAt_tick hOT_tick
    harr_s (by simpa only [answer] using hRel_s) hAt_suf hOT_suf

/-- When `0 < s.owed_len.val`, lift ANY `ArriveObl` (both `Taken` and `Offered`)
on the open-ticked host `after` back to `ArriveObl` on `s`. -/
theorem arriveObl_of_open_tick_owed_pos
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s s0 after : Tcp M Bf Rn Rw Ow} {l events : List (CallsEv Msg)} {h : List LayerEv}
    {now eff : U64} {proto : U8} {dg : fictionet_interface_datagrams.Datagram (Slice U8)}
    {src dst : fictionet_core.addresses.Address} {net : fictionet_proto_tcp.segment.Network}
    {bytes : Slice U8} {decoded : fictionet_proto_tcp.segment.Decoded}
    {seg : TcpProtoSpec.Segment} {sg : arrive.Seg} {sy : Syns} {ce : Bool}
    {slot : Usize} {row current : conn.Conn Bf Rn}
    (hRel_s : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (hfind_s : Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port =
      ok (some slot))
    (hslot_s : SlotSome mem s slot row)
    (hss_s : row.state = .SynSent) (hsent_s : row.send.iss.val < row.send.max.val)
    (howed_pos : 0 < s.owed_len.val)
    (hprep : 0 < s.owed_len.val → (OwesPrepare (tcpTakes mem) s now ∨ HeldBack (tcpTakes mem) s now))
    (hs0_clk : Tcp.step_clock mem s0 eff = ok (eff, s0))
    (hafter_clk : after.clock = eff)
    (heff_clk : eff.val = (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now)
    (haddr : fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst))
    (hnet : network_of src dst = ok (some net))
    (hunicast : ((match dg.delivery with | .Unicast => false | _ => true) || (TcpLayerTopHandshakeArriveBase.netSwap (netOf net)).localGroup) = false)
    (hbytes : fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes)
    (hdec : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (hseg : arrive.seg_of decoded (Slice.len bytes) = ok sg)
    (hsy : syns_of dg = ok sy) (hce : TcpEffect.dgCe dg = ce)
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
    (hRel_after : TcpTopRel mem laws config key cookieKey deviceMtu after (l ++ events) h)
    (hAt_tick : (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).At eff.val events)
    (hOT_tick : OnTime (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)) l events eff.val eff.val)
    (hpublic : ∀ r final, Tcp.take_general mem s0 net bytes sy ce eff = ok (r, final) →
      (tcpTakes mem).arrive s now (.Upward (.Transport proto dg)) = ok (.Done, final))
    (hnoRst : ((sg.flags &&& arrive.RST) != 0#u8) = false)
    (hobl : ArriveObl mem laws config key cookieKey deviceMtu after (l ++ events) h eff (.Upward (.Transport proto dg))) :
    ArriveObl mem laws config key cookieKey deviceMtu s l h now (.Upward (.Transport proto dg)) := by
  obtain ⟨a, final_after, harr_after, _, hbranch⟩ := hobl
  obtain ⟨rfl, res, after0, sgA, hobs0, htg_after0, hfinA⟩ :=
    arrive_take_unicast_inv (route := sorry /- NOT PROVED: at a nonzero device MTU this arrival's `take_with_mtu` is `take_with_ce` (CeRoute); open. -/) hRel_after hafter_clk haddr hnet hunicast hbytes hsy hce hfind_after
      hslot_after hnotEst hdec harr_after
  have hrep : current.reports.pending = true → after.reports_owed = true := by
    intro hp
    cases hro : after.reports_owed with
    | true => rfl
    | false =>
      have := hRel_after.host_queue.reports_owed_sound hro slot current hslot_after
      rw [hp] at this; cases this
  have hadv : current.retrans.negative_advice_owed = true → after.advice_owed = true := by
    intro ha
    cases hao : after.advice_owed with
    | true => rfl
    | false =>
      have := hRel_after.host_queue.advice_owed_sound hao slot current hslot_after
      rw [ha] at this; cases this
  have htick_after0 := tick_row_for_take_quiet_of_open laws hobs0 hslot_after hnotWake hnotFar
    hnow hneClosed hrep hadv
  obtain ⟨final_s0, htg_s0, hobs_final⟩ :=
    take_general_obsEq_of_open_tick
      laws hs0_clk hafter_clk hobs0 hdec hseg hign hfind_s0
      htick_s0 hfind_after htick_after0 htg_after0
  have harr_s := hpublic res final_s0 htg_s0
  have hclkAfter : (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock (l ++ events) eff = eff.val := by
    unfold Rfc.clock
    rw [← hRel_after.clock_inv.clock_eq, hafter_clk]; clock_max
  rcases hbranch with ⟨suffix, hRel_final, hAt_suf, hOT_suf, _, _⟩ | ⟨_, _, _, suffix, hRel_off, hAt_off, hOT_off⟩
  · have hRel_s' := tcpTopRel_of_rowsEquiv (rowsEquiv_trans' hobs_final hfinA) hRel_final
    rw [hclkAfter] at hAt_suf hOT_suf
    exact TcpLayerTopCloseArriveTwListener.finish_after_listener now eff _ heff_clk hAt_tick hOT_tick
      harr_s (by simpa only [answer] using hRel_s') hAt_suf hOT_suf
  · have hctrl_s := synSent_sent_controlOnly (proto := proto) hRel_s hslot_s hss_s hsent_s haddr hnet hbytes hdec
      hseg hfind_s hnoRst
    have hRel_s' := tcpTopRel_of_rowsEquiv (rowsEquiv_trans' hobs_final hfinA) hRel_off
    rw [hclkAfter] at hAt_off hOT_off
    refine ⟨.Done, final_s0, harr_s, trivial, Or.inr ⟨rfl, hprep howed_pos, hctrl_s,
      events ++ suffix, by simpa only [← List.append_assoc] using hRel_s', ?_, ?_⟩⟩
    · rw [← heff_clk]
      intro ev hev t ht
      rcases List.mem_append.mp hev with h1 | h2
      · exact hAt_tick ev h1 t ht
      · exact hAt_off ev h2 t ht
    · rw [← heff_clk]
      intro hrec
      simpa only [List.append_assoc] using hOT_off (hOT_tick hrec)

#print axioms arriveObl_of_open_tick_taken
#print axioms arriveObl_of_open_tick_owed_pos

end TcpLayerTopHandshakeSynSentDue
