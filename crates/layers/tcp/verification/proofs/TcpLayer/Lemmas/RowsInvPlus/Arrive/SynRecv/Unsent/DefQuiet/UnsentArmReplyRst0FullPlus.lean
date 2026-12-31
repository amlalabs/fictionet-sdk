import TcpLayer.Lemmas.RowsInvPlus.Arrive.SynRecv.QuietWaits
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
import TcpLayer.Lemmas.Flow.FlowsObs
import TcpLayer.Lemmas.Timers.Tick.Rel.Out
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Arrive.Over
import TcpLayer.Lemmas.Close.Spec.HostAbortSpec
import TcpLayer.Lemmas.Handshake.Arrive.Base.ArriveTransportGroup
import TcpLayer.Lemmas.Handshake.Host.Specs.CallOpenActiveRefusedListen
import TcpLayer.Lemmas.Handshake.Specs.StepNoopEvent
import TcpLayer.Lemmas.Handshake.SynRecv.DuePlus.Observers.SynRecvEstablishedFalse
import TcpLayer.Lemmas.Handshake.SynRecv.Front
import TcpLayer.Lemmas.Handshake.SynRecv.Front.Now
import TcpLayer.Lemmas.Handshake.SynRecv.Take
import TcpLayer.Lemmas.Handshake.SynRecv.Unsent.Arms.UnsentArmReplyRst0
import TcpLayer.Lemmas.RowsInvPlus.Arrive.ReplaceListenRowNowWith
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Tick.Frame
import TcpLayer.Lemmas.Cookie.Tag
import TcpLayer.Lemmas.Timers.Waited

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv TcpLayerTopAssembly TcpLayerTopHandshakeArriveBase
open TcpLayerTopHandshakeSynRecvFront TcpLayerTopHandshakeSynRecvClassifyEnv
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge
open TcpLayerTopHandshakeSynRecvUnsentRfc TcpLayerTopHandshakeSynRecvUnsentEnv
open TcpLayerTopHandshakeSynRecvEndNextListen (listenRow)
open TcpLayerTopTimersTickFrame (SlotUpdate slotInv_host)
open TcpLayerTickRowForTake (raiseFlags)
open TcpLayerTopHandshakeSynRecvArmOtherRx
open TcpLayerTopHandshakeSynRecvArmRstItem
open TcpLayerTopHandshakeSynRecvRstRfc (replyRstTx)
open TcpLayerTopRowsInvPlus TcpLayerTopRowsInvPlusSteps
open TcpLayerTopRowsInvPlusArrive (tcpTopRel_of_owed_view_eq_with recordsStep_of_rowBump)
open TcpLayerTopRowsInvPlusArriveSynRecv (QuietArrive clears_waits_of_write)
open TcpLayerTopHandshakeSynRecvDuePlus
open TcpLayerTopHandshakeSynRecvDue
open TcpLayerTopCloseArriveCommon
open TcpLayerTopCloseArriveUntaken hiding netSwap
open TcpLayerTopHandshakeRowSpecs (TcpRowsEquiv tcpTopRel_of_rowsEquiv)
open TcpLayerTopTimersTickRelOut (TickFrame TickRowOut)
open TcpLayerStepClock (effNow stepped stepped_clock step_clock_eq)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace TcpLayerTopRowsInvPlusArriveSynRecvUnsentDefQuiet

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

open TcpLayerArrive (ok_inj)

variable {M Bf Rn Rw Ow : Type}

/-- **Carried `<SEQ=0>` reset with the ring full**: the reset is dropped, the row's clock moves,
the witness stays. -/
theorem unsent_arm_replyRst0_full_plus {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : TcpHostConfig} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64}
    {proto : U8} {dg : fictionet_interface_datagrams.Datagram (Slice U8)}
    {srcA dstA : fictionet_core.addresses.Address}
    {net : fictionet_proto_tcp.segment.Network} {bytes : Slice U8} {syns : Syns} {ce : Bool}
    {segIn : TcpProtoSpec.SegmentIn} {decoded : fictionet_proto_tcp.segment.Decoded}
    {seg : TcpProtoSpec.Segment} {at_ : Usize} {row : conn.Conn Bf Rn}
    {eff : U64} {s0 s2 : Tcp M Bf Rn Rw Ow} {back2 : Option (conn.Conn Bf Rn) → Rw}
    {sg : arrive.Seg} {ends : conn.Ends}
    (F : SynRecvFront mem laws config key cookieKey deviceMtu s l now srcA dstA net bytes syns ce segIn decoded seg at_ row
      eff s0 s2 back2 sg ends)
    (H : TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h)
    (hslot : SlotSome mem s at_ row)
    (hsr : row.state = .SynReceived)
    (hprep : 0 < s.owed_len.val → OwesReply mem s now)
    (hfull : s2.owed_len = Slice.len ((owedLaw laws).view s2.owed))
    (hwr : Tcp.row_would_owe_reset mem s2 at_ sg = ok false)
    (hrec_raw : TcpProtoSpec.Received (netOf net) (tcpOcts bytes.val) (.accept seg))
    (hflags : seg.header.flags = TcpProtoSpec.Flags.ofNat sg.flags.val)
    (hbytes_eq : segIn.bytes = tcpOcts bytes.val)
    (hbelow_eq : tcpReading.below (downs h) (.record (.Upward (.Transport proto dg))) =
      .host (.segment (tcpToAddr srcA) (tcpToAddr dstA) segIn))
    (htake_arr : ∀ (r : Arrived) (s' : Tcp M Bf Rn Rw Ow),
      (if ce then Tcp.take_with_ce mem s net bytes syns true now
       else Tcp.take mem s net bytes syns now) = ok (r, s') →
      Tcp.arrive_ready mem s now (.Upward (.Transport proto dg)) = ok (.Done, s'))
    (hrstF : (TcpProtoSpec.Flags.ofNat sg.flags.val).rst = false)
    (hackF : (TcpProtoSpec.Flags.ofNat sg.flags.val).ack = true)
    (hopen : arrive.Conn.arrive_open_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst { row with now := eff } decoded sg bytes ce (TcpEffect.rowSynOffer row sg) =
        ok (.Reset 0#u32, { row with now := eff })) :
    QuietArrive mem laws config key cookieKey deviceMtu s l h now (.Upward (.Transport proto dg)) := by
  have hRel := H.toRel
  obtain ⟨_, hreads, hrows, hnb, hdue, records⟩ := H.witness_records
  have hft : HasFourTuple row.state := by rw [hsr]; trivial
  have hclk := hRel.clock_inv
  have hle : row.now.val ≤ eff.val := by
    have := hclk.row_now_le at_ row hslot
    rw [F.eff_eq]; omega
  obtain ⟨present, ecr, hmarks⟩ := TcpLayerTopHandshakeSynRecvTake.stampMarks_exists sg
  let c1' : conn.Conn Bf Rn := { row with now := eff }
  let s3 : Tcp M Bf Rn Rw Ow := { s2 with rows := back2 (some c1') }
  let s3' : Tcp M Bf Rn Rw Ow := { s3 with reports_owed := c1'.reports.pending || s3.reports_owed }
  -- The take: the row's step, then the full ring drops the reset.
  have hnot_full : ¬ (s2.owed_len = Slice.len ((owedLaw laws).view s2.owed) ∧ false = true) :=
    fun h0 => by cases h0.2
  have hmarksR : TcpLayerTopHandshakeSynRecvTake.ResetMarks mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c1' (row.tos &&& 252#u8) row.hop_limit := by
    have hst1 : c1'.incarnation.state = .SynReceived := hsr
    refine ⟨fun h0 => ?_, fun _ => ⟨tx_tos_rst_spec _ _ _ _ c1', rfl⟩⟩
    rw [hst1] at h0
    rcases h0 with h0 | h0 <;> cases h0
  have hfull3 : s3'.owed_len = Slice.len ((owedLaw laws).view s3'.owed) := hfull
  obtain ⟨o, howe, hview⟩ := TcpLayerTopHandshakeSynRecvUnsentArms.owe_with_ts_full laws s3' hfull3 ends (.Reset 0#u32) (row.tos &&& 252#u8)
    row.hop_limit present (TcpLayerTopCloseSpec.resetTimestampValue c1') ecr
  obtain ⟨sfT, htake, hobsT⟩ := ((SynRecvFront.take_spec F hsr false present ecr hmarks (fun _ => hwr)).2 hnot_full
    (.Reset 0#u32) c1' (row.tos &&& 252#u8) row.hop_limit
    (by rw [hopen, TcpEffect.thenWaits_ok, waitedRow_syn (row := c1')
      ((hrows.1.syn_una_iss_sync at_ row hslot hft).1 (Or.inr hsr))]) hmarksR).2
    { s3' with owed := o } (fun h0 => by cases h0) howe
  have harr := htake_arr _ _ htake
  -- The host owes resets.
  have hlen_eq : s.owed_len.val = ((owedLaw laws).view s.owed).length := by
    have hv := congrArg UScalar.val hfull
    rw [Slice.len_val, F.owed_len, F.owed] at hv
    exact hv
  have howes_prep : OwesReply mem s now :=
    hprep (by rw [hlen_eq]; exact hclk.owed_cap_pos)
  -- Only the control path reads the segment: an <ACK> with no RST in SYN-RECEIVED.
  have hctrl : MayOweReset (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (tcpCookieTags cookieKey) l
      (tcpReading.below (downs h) (.record (.Upward (.Transport proto dg)))) := by
    rw [hbelow_eq]
    obtain ⟨cs, reads, rows, _, _⟩ := hRel.witness
    obtain ⟨inc, last, rowMatches, _⟩ := TcpLayerTopHandshakeArriveDispatch.slot_tcb_inc rows hslot hft
    have current := TcpLayerTopHandshakeArriveDispatch.current_of_active_row reads last rowMatches
    have pair : (arrOf srcA dstA segIn seg).pair = inc.pair :=
      F.pair_eq.trans (rowMatches.pair_eq hft)
    have parsed : parseHeader segIn.bytes = seg.header := by
      rw [hbytes_eq]
      exact hrec_raw.2.2.2.2.2.1.symm
    have decodeFlags : seg.header.flags = Flags.ofNat sg.flags.val := hflags
    have localAddr : inc.pair.localSocket.address = tcpToAddr dstA := by rw [← pair]; rfl
    have remoteAddr : inc.pair.remoteSocket.address = tcpToAddr srcA := by rw [← pair]; rfl
    have localPort : inc.pair.localSocket.port = (parseHeader segIn.bytes).dstPort := by
      rw [← pair, parsed]; rfl
    have remotePort : inc.pair.remoteSocket.port = (parseHeader segIn.bytes).srcPort := by
      rw [← pair, parsed]; rfl
    have phaseEq : phase inc.agreed inc.proto = .synReceived := by
      rw [rowMatches.phase_eq, rowPhase, hsr]
    exact ⟨cs, reads, Or.inr (Or.inr
      ⟨by rw [parsed, decodeFlags]; exact hrstF, _, rowMatches.in_names, inc, inc.log, current,
        rowMatches.not_ended, localAddr, remoteAddr, localPort, remotePort,
        Or.inl ⟨Or.inr (Or.inl phaseEq), by rw [parsed, decodeFlags]; exact hackF⟩⟩)⟩
  -- The log gains a clock tick; the host is `s` at clock `eff` with the row's clock moved.
  let t := (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now
  let ev : CallsEv Msg := .clockTick t
  have heff : eff.val = max s.clock.val (callTime now) := by rw [F.eff_eq, Nat.max_comm]
  obtain ⟨hRel1, hAt, hOT, reads1, rows1, nb1, due1⟩ := TcpLayerTopHandshakeSpecs.step_noop_event_with
    (xs := [.offered (.Upward (.Transport proto dg))]) now eff ev hRel heff
    rfl rfl (fun _ => rfl) (fun _ => rfl) (fun _ _ hc => by simp [ev] at hc)
    (unmatchedIcmpOk_append hRel.kept.allowed.2.2.2.2.1 (by simp [ev]))
    (by simp [ev, CallsEv.below, tookBelow])
    (by simp [ev, CallsEv.above, tookAbove])
    (by simp [ev, CallsEv.up, ups])
    (by simp [ev, CallsEv.down, downs]) hreads hrows hnb hdue
  have hrep : s3'.reports_owed = s.reports_owed := by
    show (row.reports.pending || s2.reports_owed) = s.reports_owed
    rw [F.reports_owed]
    cases hp : row.reports.pending with
    | false => rfl
    | true =>
      cases hro : s.reports_owed with
      | true => rfl
      | false =>
        have := hRel.host_queue.reports_owed_sound hro at_ row hslot
        rw [hp] at this; cases this
  have hup : TcpLayerTopTimersTickFrame.SlotUpdate mem { s with clock := eff } s3' at_ c1' :=
    { clock := F.clock2, owed := F.owed, owed_start := F.owed_start, owed_len := F.owed_len,
      key_eq := F.key_eq, generation := F.generation, turn := F.turn, deferred_mask := F.deferred_mask,
      deferred_at := F.deferred_at, count := F.back_count c1', other := F.back_other c1',
      at_row := F.back_at c1', cookies := F.cookies2, cookie_ack_mtu := F.cookie_ack_mtu2, device_mtu := F.device_mtu2 }
  obtain ⟨hRel3, rows3, nb3, due3⟩ := TcpLayerTopHandshakeSynRecvFrontNow.rel_row_now_bump_with
    hRel1 reads1 rows1 nb1 due1 hslot hup hrep F.advice_owed hle (Nat.le_refl _)
  obtain ⟨hRel4, rows4, nb4, due4⟩ := tcpTopRel_of_owed_view_eq_with
    (s0 := { s3' with owed := o }) (s := s3') hview rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    (fun _ => rfl) hRel3 rows3 nb3 due3
  have bumped := TcpLayerFlow.rowBumpAt_of_flowsObs hobsT
    ⟨hRel4, reads1, rows4, nb4, due4, F.back_count c1', at_, row, eff, hslot, hle, F.back_other c1',
      F.back_at c1'⟩
  obtain ⟨related, step⟩ := recordsStep_of_rowBump bumped
  exact ⟨.Done, _, harr, trivial, Or.inr ⟨rfl, howes_prep, hctrl, [ev],
    ⟨TcpTopInvPlus.of_step related step records,
      clears_waits_of_write hslot ((hobsT.2.2 at_).trans (F.back_at c1'))
        (fun j ne => (hobsT.2.2 j).trans (F.back_other c1' j ne)) (fun _ => rfl)⟩, hAt, hOT⟩⟩

/-! ## Routes 7 and 5 -/

theorem slot_row_eq {mem : memory.Memory M Bf Rn Rw Ow} {s : Tcp M Bf Rn Rw Ow}
    {i : Usize} {a b : conn.Conn Bf Rn}
    (first : SlotSome mem s i a) (second : SlotSome mem s i b) : a = b := by
  obtain ⟨_, _, _, readA⟩ := first
  obtain ⟨_, _, _, readB⟩ := second
  rw [readA] at readB
  exact Option.some.inj (Result.ok_injective readB)

end TcpLayerTopRowsInvPlusArriveSynRecvUnsentDefQuiet
