import TcpLayer.Lemmas.RowsInvPlus.Arrive.SynRecv.Arms
import TcpLayer.Effect.Tcp.StepClock
import TcpLayer.Lemmas.Handshake.SynRecv.DuePlus.Observers
import TcpLayer.Lemmas.Handshake.SynRecv.DuePlus.CalmTick
import TcpLayer.Lemmas.Handshake.SynRecv.DuePlus.RtoBackoff
import TcpLayer.Lemmas.Handshake.SynRecv.DuePlus.SavedTw
import TcpLayer.Lemmas.Handshake.SynRecv.DuePlus.EcnRelease
import TcpLayer.Lemmas.Handshake.SynRecv.DuePlus.SentDue
import TcpLayer.Lemmas.Handshake.SynRecv.DuePlus.Unsent.Steps
import TcpLayer.Lemmas.Handshake.SynRecv.DuePlus.Unsent.Due
import TcpLayer.Lemmas.Handshake.SynRecv.DuePlus.ArmTaken
import TcpLayer.Lemmas.Handshake.SynRecv.DuePlus.OutcomeTaken
import TcpLayer.Lemmas.Handshake.SynRecv.DuePlus.Inputs
import TcpLayer.Lemmas.Handshake.SynRecv.DuePlus.Selected
import TcpLayer.Lemmas.Handshake.SynRecv.DuePlus.Unsent.Quiet
import TcpLayer.Lemmas.Handshake.SynRecv.DuePlus.Unsent.Arrive
import TcpLayer.Step.Handshake.SynRecv.DuePlusConnected
import TcpLayer.Lemmas.Handshake.SynRecv.Arm.Listen
import TcpLayer.Lemmas.Handshake.SynRecv.Arm.Listen.Restore
import TcpLayer.Lemmas.RowsInvPlus.Folds
import TcpLayer.Lemmas.RowsInvPlus.Arrive
import TcpLayer.Lemmas.RowsInvPlus.Arrive.SynSentSteps
/-! # The unsent SYN-RECEIVED arrival over the carried relation (routes 5 and 7)

The unsent route of the matched SYN-RECEIVED arrival (SND.MAX <= ISS) over the carried
relation (`ArriveOblPlus`), for `TcpLayerTopRowsInvPlusArriveSynRecvJoin`:

* the carried arms of `TcpLayerTopHandshakeSynRecvUnsentRoute.unsent_of_outcome_selected` that
  `TcpLayerTopRowsInvPlusArriveSynRecvArms` does not have yet: the passive return to LISTEN
  and the return to the saved TIME-WAIT (`arm_toListen_passive_records` and
  `arm_toListen_restore_records`, shared with route 14), the `<SEQ=0>` reset with room
  (`unsent_arm_replyRst0_taken_plus`, `synRecv_connRst_step_plus`) and with the ring full
  (`unsent_arm_replyRst0_full_plus`, a row clock bump at the old witness);
* `unsent_of_outcome_selected_plus` and `synRecv_unsent_quiet_selected_plus`: the dispatch;
* route 7 (`synRecv_unsent_quiet_carried_of`, no due wake) and route 5
  (`synRecv_unsent_deferred_waiting_carried_of`, a deferred retry below R2, then the arrival on
  the row the tick leaves, `unsent_quiet_tick_carried`).
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv TcpLayerTopAssembly TcpLayerTopHandshakeArriveBase
open TcpLayerTopHandshakeSynRecvFront TcpLayerTopHandshakeSynRecvClassifyEnv
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge
open TcpLayerTopHandshakeSynRecvUnsentRfc TcpLayerTopHandshakeSynRecvUnsentEnv
open TcpLayerTopHandshakeSynRecvUnsentClassify
open TcpLayerTopHandshakeSynRecvArmListenBase TcpLayerTopHandshakeSynRecvArmListenTimes
open TcpLayerTopHandshakeSynRecvEndNextResumed
open TcpLayerTopHandshakeSynRecvEndNextListen (listenRow)
open TcpLayerTopHandshakeSynRecvClose (closeListenRow)
open TcpLayerTopTimersTickFrame (SlotUpdate slotInv_host)
open TcpLayerTopTimersTickTake (raiseFlags)
open TcpLayerTopHandshakeSynRecvArmOtherRx
open TcpLayerTopHandshakeSynRecvArmRstItem
open TcpLayerTopHandshakeSynRecvRstRfc (replyRstTx)
open TcpLayerTopRowsInvPlus TcpLayerTopRowsInvPlusSteps
open TcpLayerTopRowsInvPlusArriveSynRecv (TakenArriveOblPlus synRecv_connRst_step_plus close_step_plus
  endNext_step_plus)
open TcpLayerTopRowsInvPlusArriveSynRecvArms
open TcpLayerTopRowsInvPlusArrive (tcpTopRel_of_owed_view_eq_with arriveOblRecords_of_rowBump)
open TcpLayerTopRowsInvPlusArriveSynSent (arriveOblPlus_of_open_tick_taken
  arriveOblPlus_of_open_tick_owed_pos)
open TcpLayerTopHandshakeSynRecvDuePlus
open TcpLayerTopHandshakeSynRecvDue
open TcpLayerTopCloseArriveCommon
open TcpLayerTopCloseArriveUntaken hiding netSwap
open TcpLayerTopHandshakeRowSpecs (TcpRowsEquiv tcpTopRel_of_rowsEquiv)
open TcpLayerTopTimersTickRelOut (TickFrame TickRowOut)
open TcpLayerStepClock (effNow stepped stepped_clock step_clock_eq)
open TcpLayerTopTimersTickRtoOk
open TcpLayerTopTimersTickRtoShape (RtoR2Hit)
open TcpLayerTopHandshakeSynSentDuePlus (recordsInv_of_rowsEquiv rowsInvPlus_of_rowsEquiv)
open TcpLayerTopHandshakeSynSentDue (rowsInv_of_rowsEquiv)

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace TcpLayerTopRowsInvPlusArriveSynRecvUnsentDefQuiet

open TcpLayerArrive (ok_inj)

variable {M Bf Rn Rw Ow : Type}

/-! ## The `<SEQ=0>` reset -/

/-- **Carried `<SEQ=0>` reset with room in the ring** (`synRecv_connRst_step_plus`). -/
theorem unsent_arm_replyRst0_taken_plus {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64}
    {proto : U8} {dg : fictionet_interface_datagrams.Datagram (Slice U8)}
    {srcA dstA : fictionet_core.addresses.Address}
    {net : fictionet_proto_tcp.segment.Network} {bytes : Slice U8} {syns : Syns} {ce : Bool}
    {segIn : TcpProtoSpec.SegmentIn} {decoded : fictionet_proto_tcp.segment.Decoded}
    {seg : TcpProtoSpec.Segment} {at_ : Usize} {row : conn.Conn Bf Rn}
    {eff : U64} {s0 s2 : Tcp M Bf Rn Rw Ow} {back2 : Option (conn.Conn Bf Rn) → Rw}
    {sg : arrive.Seg} {ends : conn.Ends}
    {cs : Nat → List (Inc Msg)} {init : List (Inc Msg)} {inc : Inc Msg}
    {netR : Network} {rs : ReceiveState}
    (hrel : TcpTopRel mem laws config key s l h)
    (F : SynRecvFront mem laws config key s l now srcA dstA net bytes syns ce segIn decoded seg at_ row
      eff s0 s2 back2 sg ends)
    (hsr : row.state = .SynReceived)
    (hslot : SlotSome mem s at_ row)
    (haddr : fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (srcA, dstA))
    (hnet_of : network_of srcA dstA = ok (some net))
    (hbytes : fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes)
    (hsyns : syns_of dg = ok syns)
    (hce : ce_of net dg = ok ce)
    (hunicast : (dg.directed_broadcast || (match dg.link with | .Unicast => false | _ => true) ||
      (netSwap (netOf net)).localGroup) = false)
    (hbelow : tcpReading.below (downs h) (.record (.Upward (.Transport proto dg))) =
      .host (.segment (tcpToAddr srcA) (tcpToAddr dstA) segIn))
    (hloc_eq : segIn.ip.localAddress = tcpToAddr dstA)
    (hroute : segIn.facts.returnRoute.isSome → segIn.ip.ipOptions.any ipOptionUnderstood)
    (hseg_ack : seg.header.ack = UInt32.ofNat decoded.fields.acknowledgment.val)
    (hroom : s.owed_len.val < ((owedLaw laws).view s.owed).length)
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRowsPlus : RowsInvPlus mem laws config key s cs l)
    (hNB : NotBeforeInv mem laws s cs l)
    (hDue : DueInv mem laws s cs l)
    (hcs_nm : cs (slotRecordId at_ row) = init ++ [inc])
    (hm : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ row) row inc)
    (hnetR : network inc.pair = some netR)
    (uenv : UnsentEnv { row with now := eff } inc.agreed inc.proto rs)
    (hack0 : sg.ack = 0#u32)
    (hopen : arrive.Conn.arrive_open_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst { row with now := eff } decoded sg bytes ends ce eff =
        ok (.Reset 0#u32, { row with now := eff }))
    (hrecv : RecvOk netR (tcpLocalConfigOf config.receive_bytes key) inc.agreed inc.proto
      (openRx (offRow { row with now := eff }) eff.val segIn.bytes (arrOf srcA dstA segIn seg).arrival
        .replyRst false rs.queued none))
    (hack : seg.header.flags.ack = true) :
    TakenArriveOblPlus mem laws config key s l h now (.Upward (.Transport proto dg)) := by
  have hRows := hRowsPlus.1
  rw [← hack0] at hopen
  have hft : HasFourTuple row.state := by rw [hsr]; trivial
  have hclk := hrel.clock_inv
  have heff_le : s.clock.val ≤ eff.val := by rw [F.eff_eq]; exact Nat.le_max_right _ _
  have hn : row.now.val ≤ eff.val := Nat.le_trans (hclk.row_now_le at_ row hslot) heff_le
  have hpair : (arrOf srcA dstA segIn seg).pair = inc.pair := F.pair_eq.trans (hm.pair_eq hft)
  obtain ⟨present, ecr, hmarks⟩ := TcpLayerTopHandshakeSynRecvTake.stampMarks_exists sg
  let c1' : conn.Conn Bf Rn := { row with now := eff }
  let s3 : Tcp M Bf Rn Rw Ow := { s2 with rows := back2 (some c1') }
  let s3' : Tcp M Bf Rn Rw Ow := { s3 with reports_owed := c1'.reports.pending || s3.reports_owed }
  have hcap_pos : 0 < ((owedLaw laws).view s3'.owed).length := by
    show 0 < ((owedLaw laws).view s2.owed).length
    rw [F.owed]; exact hclk.owed_cap_pos
  have hcap_ok : ((owedLaw laws).view s3'.owed).length ≤ Usize.max / 2 := by
    show ((owedLaw laws).view s2.owed).length ≤ Usize.max / 2
    rw [F.owed]; exact hclk.owed_cap_ok
  have hstart_lt : s3'.owed_start.val < ((owedLaw laws).view s3'.owed).length := by
    show s2.owed_start.val < ((owedLaw laws).view s2.owed).length
    rw [F.owed, F.owed_start]; exact hclk.owed_start_lt
  have hlen_lt : s3'.owed_len.val < ((owedLaw laws).view s3'.owed).length := by
    show s2.owed_len.val < ((owedLaw laws).view s2.owed).length
    rw [F.owed, F.owed_len]; exact hroom
  obtain ⟨s4, howe, rowsEq, keyEq, turnEq, _, _, reportsEq, adviceEq, maskEq, atEq, startEq,
    hcap4, _, hsome4⟩ :=
    TcpLayerTopHandshakeSpecs.owe_with_ts_spec laws s3' hcap_pos hcap_ok hstart_lt hlen_lt ends
      (.Reset sg.ack) (row.tos &&& 252#u8) row.hop_limit present
      (TcpLayerTopCloseSpec.resetTimestampValue c1') ecr
  have hsome4' := hsome4 (fun h0 => by cases h0)
  dsimp only at hsome4'
  obtain ⟨hlen4, hold4, item, hnew4, hie, hit, hih, hip, hiv, hiec, hseqf⟩ := hsome4'
  obtain ⟨hiseq, hiack, hifl⟩ := hseqf
  have hnot_full : ¬ (s2.owed_len = Slice.len ((owedLaw laws).view s2.owed) ∧ false = true) :=
    fun h0 => by cases h0.2
  have hrw : s2.owed_len = Slice.len ((owedLaw laws).view s2.owed) →
      Tcp.row_would_owe_reset mem s2 at_ sg = ok false := by
    intro h0
    exfalso
    have h1 := congrArg UScalar.val h0
    rw [Slice.len_val, F.owed, F.owed_len] at h1
    omega
  have hmarksR : TcpLayerTopHandshakeSynRecvTake.ResetMarks mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c1' (row.tos &&& 252#u8) row.hop_limit := by
    have hst1 : c1'.incarnation.state = .SynReceived := hsr
    refine ⟨fun h0 => ?_, fun _ => ⟨tx_tos_rst_spec _ _ _ _ c1', rfl⟩⟩
    rw [hst1] at h0
    rcases h0 with h0 | h0 <;> cases h0
  have hsettle : TcpLayerTopHandshakeSynRecvTake.SettleStep mem s3 at_ { row with now := eff } c1' s3 :=
    ⟨fun h0 => absurd h0.2 (by show row.state ≠ .Listen; rw [hsr]; intro h1; cases h1), fun _ => rfl⟩
  have htake := ((SynRecvFront.take_spec F hsr false present ecr hmarks hrw).2 hnot_full
    (.Reset sg.ack) c1' (row.tos &&& 252#u8) row.hop_limit s3 hopen hmarksR hsettle).2 s4
    (fun h0 => by cases h0) howe
  have harr : (tcpTakes mem).arrive s now (.Upward (.Transport proto dg)) = ok (.Done, s4) :=
    TcpLayerTopCloseArriveUntaken.takes_arrive_of_take_with_ce mem s s4 now proto dg haddr hnet_of
      hbytes hsyns hce (by rw [TcpLayerTopHandshakeSynRecvArmRst.take_with_ce_spec]; exact htake)
      hunicast
  have h4clk : s4.clock = eff := (owe_with_ts_clock howe).trans F.clock2
  have h4rows : s4.rows = back2 (some c1') := rowsEq
  have h4start : s4.owed_start = s.owed_start := startEq.trans F.owed_start
  have h4key : s4.key = s.key := keyEq.trans F.key_eq
  have h4turn : s4.turn = s.turn := turnEq.trans F.turn
  have h4adv : s4.advice_owed = s.advice_owed := adviceEq.trans F.advice_owed
  have h4dm : s4.deferred_mask = s.deferred_mask := maskEq.trans F.deferred_mask
  have h4da : s4.deferred_at = s.deferred_at := atEq.trans F.deferred_at
  have h4rep : s4.reports_owed = s.reports_owed := by
    rw [reportsEq]
    show (row.reports.pending || s2.reports_owed) = s.reports_owed
    rw [F.reports_owed]
    cases hp : row.reports.pending with
    | false => rfl
    | true =>
      cases hro : s.reports_owed with
      | true => rfl
      | false =>
        have := hrel.host_queue.reports_owed_sound hro at_ row hslot
        rw [hp] at this; cases this
  have hview : (owedLaw laws).view s3'.owed = (owedLaw laws).view s.owed := by
    show (owedLaw laws).view s2.owed = (owedLaw laws).view s.owed
    rw [F.owed]
  have hstart3 : s3'.owed_start = s.owed_start := F.owed_start
  have hlen3 : s3'.owed_len = s.owed_len := F.owed_len
  rw [hview, hstart3, hlen3] at hold4 hnew4
  rw [hview] at hcap4
  rw [hlen3] at hlen4
  let x : Rx := openRx (offRow { row with now := eff }) eff.val segIn.bytes
    (arrOf srcA dstA segIn seg).arrival .replyRst false rs.queued none
  have hxt : x.t = (tcpHostForm config.receive_bytes key).clock l now := F.clock_eq.symm
  have hb : tcpReading.below (downs h) (.record (.Upward (.Transport proto dg))) =
      .host (.segment inc.pair.remoteSocket.address inc.pair.localSocket.address (x.input segIn.ip)) := by
    rw [hbelow, ← hpair, show x.input segIn.ip = segIn from
      TcpLayerTopHandshakeSynRecvArmOtherRx.input_arrOf _ _ _ _ _ _ _ _ _ _ F.source_eq]; rfl
  have hfits : x.seg.header.dstPort = inc.pair.localSocket.port ∧
      x.seg.header.srcPort = inc.pair.remoteSocket.port ∧
      segIn.ip.localAddress = inc.pair.localSocket.address := by
    rw [← hpair]; exact ⟨rfl, rfl, hloc_eq⟩
  have hdispatch : Lookup.Dispatch (held cs (toHostLog l)) inc.pair x.arrival (.tcb inc.pair) := by
    have hd := (F.dispatch cs hR hRows).1
    rw [hpair] at hd
    exact hd
  have hq : ∀ rs', receiveState inc.agreed inc.proto = some rs' → x.d.queued = rs'.queued := by
    intro rs' h0
    rw [uenv.rcv] at h0
    obtain rfl := Option.some.inj h0
    rfl
  have hece : eceOn (inc.proto ++ [.received x]) = true ↔ row.ecn.ece_owed = true := by
    have h0 : eceOn (inc.proto ++ [.received x]) = eceOn inc.proto := by
      rw [TcpLayerTopCloseArriveOpenFinRfc.eceOn_snoc_received_open]
      have hce0 : x.d.ceHonored = false := rfl
      have hpr : (x.d.action == RxAction.process) = false := rfl
      simp only [hce0, hpr, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
    rw [h0]
    exact (hm.ecn_sync hft).2.2.2.1
  have htsv := TcpLayerTopHandshakeSynRecvArmRstItem.resetTsval_ok (c := c1')
    (t := (tcpHostForm config.receive_bytes key).clock l now)
    hRows hslot hm hft (by rw [hsr]; intro h0; cases h0) hnetR hfits.1 hfits.2.1 rfl rfl rfl
    F.clock_eq.symm
  have hitem := TcpLayerTopHandshakeSynRecvArmRstItem.owedItem_replyRst_ts item x segIn.ip
    ((tcpHostForm config.receive_bytes key).clock l now)
    present ecr (TcpLayerTopHandshakeSynRecvRstObs.rstHeld inc.agreed (inc.proto ++ [.received x]))
    hm hft hnetR (by rw [hie]; exact F.row_ends.symm) hit hih hip hiv hiec
    (by
      show seg.header.ack = UInt32.ofNat item.seq.val
      rw [hseg_ack, hiseq, F.sg_fields.2.1])
    hiack hifl hfits.1 hfits.2.1
  have hipf := TcpLayerTopDataReclaim.abortRstMore_ipFields tcpEndpointConfig
    inc.pair.localSocket.address (entries inc.log ++ [.received x segIn.ip])
  have hstep := synRecv_connRst_step_plus
    (s' := s4) (x := x) (m := segIn.ip) (stamp := rstStamp present ecr)
    (more := rstMore inc x segIn.ip) (item := item) (b := .Upward (.Transport proto dg))
    (tsval := UInt32.ofNat (TcpLayerTopCloseSpec.resetTimestampValue c1').val)
    hrel hR hRowsPlus hNB hDue hslot hsr hcs_nm hm hnetR rfl hack (fun _ => htsv.1.imp id fun h0 => ⟨h0.1, h0.2 _⟩) (fun _ => htsv.2)
    (crossingSynAck_unsent _ _ uenv.syns) hq
    hxt hb hfits hroute hdispatch (by simp [x, ChallengeArrivalOk, openRx]) hrecv eff row.owes hn
    (Nat.le_of_eq (by rw [h4clk])) id (fun hst => TcpLayerTopHandshakeSynRecvUnsentArms.tsSync_unsent hm hsr uenv.syns x eff.val hn hst) hece rfl
    hipf
    (by rw [h4clk]; exact F.eff_eq) h4start hcap4 hlen4 hroom hold4 hnew4 hitem
    h4key h4turn h4rep h4adv h4dm h4da
    (by rw [h4rows]; exact F.back_count c1') (fun j hj => by rw [h4rows]; exact F.back_other c1' j hj)
    (by rw [h4rows]; exact F.back_at c1')
  obtain ⟨hrel4, hat4, hon4⟩ := hstep
  exact ⟨s4, _, harr, hrel4, hat4, hon4⟩


/-- **Carried `<SEQ=0>` reset with the ring full**: the reset is dropped, the row's clock moves,
the witness stays. -/
theorem unsent_arm_replyRst0_full_plus {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64}
    {proto : U8} {dg : fictionet_interface_datagrams.Datagram (Slice U8)}
    {srcA dstA : fictionet_core.addresses.Address}
    {net : fictionet_proto_tcp.segment.Network} {bytes : Slice U8} {syns : Syns} {ce : Bool}
    {segIn : TcpProtoSpec.SegmentIn} {decoded : fictionet_proto_tcp.segment.Decoded}
    {seg : TcpProtoSpec.Segment} {at_ : Usize} {row : conn.Conn Bf Rn}
    {eff : U64} {s0 s2 : Tcp M Bf Rn Rw Ow} {back2 : Option (conn.Conn Bf Rn) → Rw}
    {sg : arrive.Seg} {ends : conn.Ends}
    (F : SynRecvFront mem laws config key s l now srcA dstA net bytes syns ce segIn decoded seg at_ row
      eff s0 s2 back2 sg ends)
    (H : TcpTopInvPlus mem laws config key s l h)
    (hslot : SlotSome mem s at_ row)
    (hsr : row.state = .SynReceived)
    (hprep : 0 < s.owed_len.val → OwesPrepare (tcpTakes mem) s now)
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
      (tcpTakes mem).arrive s now (.Upward (.Transport proto dg)) = ok (.Done, s'))
    (hrstF : (TcpProtoSpec.Flags.ofNat sg.flags.val).rst = false)
    (hackF : (TcpProtoSpec.Flags.ofNat sg.flags.val).ack = true)
    (hopen : arrive.Conn.arrive_open_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst { row with now := eff } decoded sg bytes ends ce eff =
        ok (.Reset 0#u32, { row with now := eff })) :
    ArriveOblPlus mem laws config key s l h now (.Upward (.Transport proto dg)) := by
  have hRel := H.toRel
  refine arriveOblPlus_of_records H fun cs hreads hrows hnb hdue => arriveOblRecords_of_rowBump ?_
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
  have hsettle : TcpLayerTopHandshakeSynRecvTake.SettleStep mem s3 at_ { row with now := eff } c1' s3 :=
    ⟨fun h0 => absurd h0.2 (by show row.state ≠ .Listen; rw [hsr]; intro h1; cases h1), fun _ => rfl⟩
  have hfull3 : s3'.owed_len = Slice.len ((owedLaw laws).view s3'.owed) := hfull
  obtain ⟨o, howe, hview⟩ := TcpLayerTopHandshakeSynRecvUnsentArms.owe_with_ts_full laws s3' hfull3 ends (.Reset 0#u32) (row.tos &&& 252#u8)
    row.hop_limit present (TcpLayerTopCloseSpec.resetTimestampValue c1') ecr
  have htake := ((SynRecvFront.take_spec F hsr false present ecr hmarks (fun _ => hwr)).2 hnot_full
    (.Reset 0#u32) c1' (row.tos &&& 252#u8) row.hop_limit s3 hopen hmarksR hsettle).2
    { s3' with owed := o } (fun h0 => by cases h0) howe
  have harr := htake_arr _ _ htake
  -- The host owes resets.
  have hlen_eq : s.owed_len.val = ((owedLaw laws).view s.owed).length := by
    have hv := congrArg UScalar.val hfull
    rw [Slice.len_val, F.owed_len, F.owed] at hv
    exact hv
  have howes_prep : OwesPrepare (tcpTakes mem) s now :=
    hprep (by rw [hlen_eq]; exact hclk.owed_cap_pos)
  -- Only the control path reads the segment: an <ACK> with no RST in SYN-RECEIVED.
  have hctrl : (tcpHostForm config.receive_bytes key).controlOnly l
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
  let t := (tcpHostForm config.receive_bytes key).clock l now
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
      key_eq := F.key_eq, turn := F.turn, deferred_mask := F.deferred_mask,
      deferred_at := F.deferred_at, count := F.back_count c1', other := F.back_other c1',
      at_row := F.back_at c1' }
  obtain ⟨hRel3, rows3, nb3, due3⟩ := TcpLayerTopHandshakeSynRecvFrontNow.rel_row_now_bump_with
    hRel1 reads1 rows1 nb1 due1 hslot hup hrep F.advice_owed hle (Nat.le_refl _)
  obtain ⟨hRel4, rows4, nb4, due4⟩ := tcpTopRel_of_owed_view_eq_with
    (s0 := { s3' with owed := o }) (s := s3') hview rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    (fun _ => rfl) hRel3 rows3 nb3 due3
  exact ⟨.Done, _, harr, trivial, Or.inr ⟨rfl, howes_prep, hctrl, [ev],
    ⟨hRel4, reads1, rows4, nb4, due4, F.back_count c1', at_, row, eff, hslot, hle, F.back_other c1',
      F.back_at c1'⟩, hAt, hOT⟩⟩


/-! ## The dispatch -/

/-- A taken segment on an unsent SYN-RECEIVED row: from `classify_unsent`'s
outcome to a taken receipt or a full reset queue and arrival obligation. -/
theorem unsent_of_outcome_selected_plus {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {now : U64} {proto : U8} {dg : fictionet_interface_datagrams.Datagram (Slice U8)}
    {srcA dstA : fictionet_core.addresses.Address}
    {net : fictionet_proto_tcp.segment.Network} {bytes : Slice U8} {syns : Syns} {ce : Bool}
    {segIn : TcpProtoSpec.SegmentIn} {decoded : fictionet_proto_tcp.segment.Decoded}
    {seg : TcpProtoSpec.Segment} {at_ : Usize} {row : conn.Conn Bf Rn}
    {eff : U64} {s0 s2 : Tcp M Bf Rn Rw Ow} {back2 : Option (conn.Conn Bf Rn) → Rw}
    {sg : arrive.Seg} {ends : conn.Ends}
    {cs : Nat → List (Inc Msg)} {init : List (Inc Msg)} {inc : Inc Msg}
    {rs : ReceiveState} {reply : arrive.Reply} {c' : conn.Conn Bf Rn}
    (F : SynRecvFront mem laws config key s l now srcA dstA net bytes syns ce segIn decoded seg at_ row
      eff s0 s2 back2 sg ends)
    (hRel : TcpTopRel mem laws config key s l h)
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRowsPlus : RowsInvPlus mem laws config key s cs l)
    (hNB : NotBeforeInv mem laws s cs l)
    (hDue : DueInv mem laws s cs l)
    (hslot : SlotSome mem s at_ row)
    (hsr : row.state = .SynReceived)
    (unsent : row.send.max.val ≤ row.send.iss.val)
    (hcs_nm : cs (slotRecordId at_ row) = init ++ [inc])
    (hm : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ row) row inc)
    (haddr : fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (srcA, dstA))
    (hnet_of : network_of srcA dstA = ok (some net))
    (hbytes : fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes)
    (hsyns : syns_of dg = ok syns)
    (hce : ce_of net dg = ok ce)
    (hunicast : (dg.directed_broadcast || (match dg.link with | .Unicast => false | _ => true) ||
      (netSwap (netOf net)).localGroup) = false)
    (hseg_hdr : seg.header.ack = UInt32.ofNat decoded.fields.acknowledgment.val)
    (hloc_eq : segIn.ip.localAddress = tcpToAddr dstA)
    (hret : segIn.facts.returnRoute = none)
    (hbelow_eq : tcpReading.below (downs h) (.record (.Upward (.Transport proto dg))) =
      .host (.segment (tcpToAddr srcA) (tcpToAddr dstA) segIn))
    (hnet_pair : ∀ sp dp : UInt16,
      HostForm.network ⟨⟨tcpToAddr dstA, dp⟩, ⟨tcpToAddr srcA, sp⟩⟩ = some (netSwap (netOf net)))
    (htake_arr : ∀ (r : Arrived) (s' : Tcp M Bf Rn Rw Ow),
      (if ce then Tcp.take_with_ce mem s net bytes syns true now
       else Tcp.take mem s net bytes syns now) = ok (r, s') →
      (tcpTakes mem).arrive s now (.Upward (.Transport proto dg)) = ok (.Done, s'))
    (wr : Bool)
    (hrw : s2.owed_len = Slice.len ((owedLaw laws).view s2.owed) →
      Tcp.row_would_owe_reset mem s2 at_ sg = ok wr)
    (hnot : ¬ (s2.owed_len = Slice.len ((owedLaw laws).view s2.owed) ∧ wr = true))
    (uenv : UnsentEnv { row with now := eff } inc.agreed inc.proto rs)
    (hprep : 0 < s.owed_len.val → OwesPrepare (tcpTakes mem) s now)
    (hrec_raw : TcpProtoSpec.Received (netOf net) (tcpOcts bytes.val) (.accept seg))
    (hbytes_eq : segIn.bytes = tcpOcts bytes.val)
    (hsegrel : SegRel sg seg)
    (hopen : arrive.Conn.arrive_open_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst { row with now := eff } decoded sg bytes ends ce eff =
        ok (reply, c'))
    (hO : UnsentOutcome mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst config.receive_bytes key (netSwap (netOf net))
      { row with now := eff } c' inc.agreed inc.proto rs eff.val segIn.bytes
      (arrOf srcA dstA segIn seg).arrival sg reply)
    (hchallenge : row.settings.challenge_limit.val = challengeLimitNow tcpEndpointConfig (entries inc.log) ∧
      row.settings.challenge_interval_ms.val = challengeIntervalNow tcpEndpointConfig (entries inc.log) ∧
      row.incarnation.challenge.count.val ≤ TcpLayerTopDataRfcRx.challengeCountSince
        (tcpLocalConfigOf config.receive_bytes key) inc.agreed (entries inc.log) row.incarnation.challenge.window_ms.val)
    -- the run as the classifier read it, and the segment's SYN discard reading
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce' : Bool}
    (hgen : arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst { row with now := eff } sg bytes sack sack_len ce' =
        ok (reply, c'))
    (hdisc : (discardsSyn (arrOf srcA dstA segIn seg).arrival ||
        ((arrOf srcA dstA segIn seg).arrival.segment.header.flags.syn &&
          (netSwap (netOf net)).localGroup)) = false) :
    TakenArriveOblPlus mem laws config key s l h now (.Upward (.Transport proto dg)) ∨
      (0 < s.owed_len.val ∧
       (TcpProtoSpec.Flags.ofNat decoded.fields.flags.val).rst = false ∧
       (TcpProtoSpec.Flags.ofNat decoded.fields.flags.val).ack = true ∧
       ArriveOblPlus mem laws config key s l h now (.Upward (.Transport proto dg))) := by
  have hRows := hRowsPlus.1
  have hft : HasFourTuple row.state := by rw [hsr]; trivial
  have hnetI : network inc.pair = some (netSwap (netOf net)) := by
    rw [TcpLayerTopHandshakeSynRecvArmOtherRx.pair_of_front F hft hm]
    exact hnet_pair _ _
  have hrecvAll : ∀ {x : Rx},
      RecvOk (netSwap (netOf net)) (tcpLocalConfigOf config.receive_bytes key) inc.agreed inc.proto x →
      ∀ net', network inc.pair = some net' →
        RecvOk net' (tcpLocalConfigOf config.receive_bytes key) inc.agreed inc.proto x := by
    intro x hx net' hn'
    rw [hnetI] at hn'
    obtain rfl := Option.some.inj hn'
    exact hx
  have hretRoute : segIn.facts.returnRoute.isSome → segIn.ip.ipOptions.any ipOptionUnderstood := by
    intro hs; rw [hret] at hs; cases hs
  have hwr : s2.owed_len = Slice.len ((owedLaw laws).view s2.owed) →
      Tcp.row_would_owe_reset mem s2 at_ sg = ok false := by
    intro hfull
    cases wr with
    | false => exact hrw hfull
    | true => exact absurd ⟨hfull, rfl⟩ hnot
  cases hO with
  | nonProc act throttled hnone hact hrecv hrow hece hreply hwithheld =>
    subst hnone
    have checkedThrottle := TcpLayerTopHandshakeSynRecvUnsentArms.challengeArrivalOk_off
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      { row with now := eff } segIn.bytes (arrOf srcA dstA segIn seg).arrival act rs.queued throttled
      (tcpLocalConfigOf config.receive_bytes key) tcpEndpointConfig inc.agreed (entries inc.log)
      hchallenge.1 hchallenge.2.1 hchallenge.2.2 (fun hs => (hwithheld hs).2)
    exact Or.inl (unsent_arm_nonProc_taken_plus F hRel hR hRowsPlus hNB hDue hslot hsr hcs_nm hm hloc_eq
      hret hbelow_eq hnet_pair htake_arr wr hrw hnot uenv hopen hgen hsegrel hdisc act throttled hact
      checkedThrottle hrecv hrow hece hreply hwithheld)
  | reset hnone hrecv _ _ hrow =>
    subst hnone
    obtain ⟨_, hcold, m, rs', hc', hm0, _, _⟩ := hrow
    subst hc'
    exact Or.inl (unsent_arm_reset_taken_plus F hRel hR hRowsPlus hNB hDue hslot hsr hcs_nm hm hloc_eq hret hbelow_eq
      hnet_pair htake_arr wr hrw hnot uenv hopen hrecv hcold hm0)
  | toListenPassive hnone hrecv hpassive hnotw hrow =>
    subst hnone
    obtain ⟨final, es, run, rel', at', on', step⟩ :=
      TcpLayerTopHandshakeSynRecvArmListen.arm_toListen_passive_records F hRel hR hRowsPlus.1 hNB hDue
        hslot hsr (unsent.trans (Nat.le_succ _))
        hpassive hnotw hcs_nm hm hbelow_eq hloc_eq hretRoute htake_arr hwr hopen
        (x := openRx (offRow { row with now := eff }) eff.val segIn.bytes (arrOf srcA dstA segIn seg).arrival
          .toListen false rs.queued none) rfl rfl rfl rfl (by simp [ChallengeArrivalOk, openRx])
        (hrecvAll hrecv) (by exact hrow)
    exact Or.inl ⟨final, es, run, TcpTopInvPlus.of_step rel' step hRowsPlus.2, at', on'⟩
  | toListenRestore hnone hrecv hreopen hrow =>
    subst hnone
    obtain ⟨final, es, run, rel', step, at', on'⟩ :=
      TcpLayerTopHandshakeSynRecvArmListenRestore.arm_toListen_restore_records F hRel hR hRowsPlus.1 hNB
        hDue hslot hsr hreopen hcs_nm hm hbelow_eq hloc_eq hretRoute htake_arr hwr hopen
        (x := openRx (offRow { row with now := eff }) eff.val segIn.bytes (arrOf srcA dstA segIn seg).arrival
          .toListen false rs.queued none) rfl rfl rfl rfl (by simp [ChallengeArrivalOk, openRx])
        (hrecvAll hrecv) hrow
    exact Or.inl ⟨final, es, run, TcpTopInvPlus.of_step rel' step hRowsPlus.2, at', on'⟩
  | replyRst0 hreply hrecv hrow hack hrst0 hack0 =>
    subst hreply
    subst hrow
    have hflags := hsegrel.flags
    have hrstF : (TcpProtoSpec.Flags.ofNat sg.flags.val).rst = false := by
      rw [← hflags]; exact hrst0
    have hackF : (TcpProtoSpec.Flags.ofNat sg.flags.val).ack = true := by
      rw [← hflags]; exact hack
    have hle2 : s2.owed_len.val ≤ ((owedLaw laws).view s2.owed).length := by
      rw [F.owed_len, F.owed]; exact hRel.clock_inv.owed_len_le
    by_cases hroom2 : s2.owed_len.val < ((owedLaw laws).view s2.owed).length
    · have hroom : s.owed_len.val < ((owedLaw laws).view s.owed).length := by
        rw [F.owed_len, F.owed] at hroom2; exact hroom2
      exact Or.inl (unsent_arm_replyRst0_taken_plus hRel F hsr hslot haddr hnet_of hbytes hsyns hce hunicast hbelow_eq
        hloc_eq hretRoute hseg_hdr hroom hR hRowsPlus hNB hDue hcs_nm hm hnetI uenv hack0 (by exact hopen)
        hrecv hack)
    · -- The ring is full and the take's check answered `false`: the reset is dropped.
      have hfull : s2.owed_len = Slice.len ((owedLaw laws).view s2.owed) := by
        apply UScalar.eq_of_val_eq
        rw [Slice.len_val]
        omega
      have hwr0 : Tcp.row_would_owe_reset mem s2 at_ sg = ok false := by
        cases wr with
        | false => exact hrw hfull
        | true => exact absurd ⟨hfull, rfl⟩ hnot
      have positive : 0 < s.owed_len.val := by
        have len := congrArg UScalar.val hfull
        rw [Slice.len_val, F.owed_len, F.owed] at len
        rw [len]
        exact hRel.clock_inv.owed_cap_pos
      refine Or.inr ⟨positive, ?_, ?_, ?_⟩
      · rw [← F.sg_fields.2.2.1]; exact hrstF
      · rw [← F.sg_fields.2.2.1]; exact hackF
      · exact unsent_arm_replyRst0_full_plus F ⟨hRel.kept, hRel.clock_inv, hRel.host_queue,
          ⟨cs, hR, hRowsPlus, hNB, hDue⟩, hRel.no_wire_close, hRel.no_rtt_cleared, hRel.open_first⟩ hslot hsr hprep hfull hwr0 hrec_raw hflags hbytes_eq
          hbelow_eq htake_arr hrstF hackF hopen


/-- The carried unsent arrival on a row whose wake is not due. -/
theorem synRecv_unsent_quiet_selected_plus {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64}
    (H : TcpTopInvPlus mem laws config key s l h)
    (prepare : 0 < s.owed_len.val → OwesPrepare (tcpTakes mem) s now) :
    ∀ (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    (src dst : fictionet_core.addresses.Address) (net : fictionet_proto_tcp.segment.Network)
    (bytes : Slice U8) (decoded : fictionet_proto_tcp.segment.Decoded)
    (sy : Syns) (slot : Usize) (row : conn.Conn Bf Rn),
    fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst) →
    network_of src dst = ok (some net) →
    fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes →
    fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded) →
    (dg.directed_broadcast ||
      (match dg.link with | .Unicast => false | _ => true) || (netSwap (netOf net)).localGroup) = false →
    syns_of dg = ok sy →
    syn_ignored decoded.fields.flags sy net = ok false →
    Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port = ok (some slot) →
    SlotSome mem s slot row → row.state = .SynReceived →
    (row.send.max.val ≤ row.send.iss.val ∧
      ¬ (row.timers.wake.val ≤ max (callTime now) s.clock.val ∧ row.timers.wake < seq.FAR)) →
    (TakenArriveOblPlus mem laws config key s l h now (.Upward (.Transport proto dg)) ∨
      (0 < s.owed_len.val ∧
       (TcpProtoSpec.Flags.ofNat decoded.fields.flags.val).rst = false ∧
       (TcpProtoSpec.Flags.ofNat decoded.fields.flags.val).ack = true ∧
       ArriveOblPlus mem laws config key s l h now (.Upward (.Transport proto dg)))) := by
  intro proto dg src dst net bytes decoded sy slot row addresses network datagram decode unicast
    syns ignore find selected state ⟨unsent, wake⟩
  have hRel := H.toRel
  obtain ⟨cs, hR, hRowsPlus, hNB, hDue⟩ := H.witness
  have hRows := hRowsPlus.1
  have hft : HasFourTuple row.state := by rw [state]; trivial
  have hwf := (hRows.slot_wf slot row selected).connected hft
  have hmax : row.send.max = row.send.iss := by
    apply UScalar.eq_of_val_eq
    have h1 := hwf.iss_le_una; have h2 := hwf.una_le_next; have h3 := hwf.next_le_max; omega
  obtain ⟨hwnd, pending⟩ := synRecv_unsent_fresh_of_rowsInvPlus hRowsPlus selected state hmax
  obtain ⟨actualSrc, actualDst, actualNet, actualBytes, actualSy, ce, input, addrRead, netRead,
    dataRead, synsRead, ceRead, inputBytes, inputLocal, broadcast, sourceValid, pairNet, below,
    _, _⟩ := arrive_transport_setup mem proto dg h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj (addresses.symm.trans addrRead))
  obtain rfl := Option.some.inj (ok_inj (network.symm.trans netRead))
  obtain rfl := ok_inj (datagram.symm.trans dataRead)
  obtain rfl := ok_inj (syns.symm.trans synsRead)
  let metadata : CallsBelow Msg → Prop
    | .host (.segment source _ item) =>
        item.facts.returnRoute = none ∧
        item.facts.sourceUnspecified = unspecifiedSource source ∧
        item.facts.ce =
          (if dg.packet.val.length < 2 then false
           else if (dg.packet.val.getD 0 0#u8).val / 16 = 6 then
             ((((dg.packet.val.getD 0 0#u8).val % 16 * 16 + (dg.packet.val.getD 1 0#u8).val / 16) % 4) == 3)
           else (((dg.packet.val.getD 1 0#u8).val % 4) == 3))
    | _ => True
  have inputMetadata : metadata (.host (.segment (tcpToAddr src) (tcpToAddr dst) input)) := by
    rw [← below]; exact ⟨rfl, rfl, rfl⟩
  obtain ⟨returnRoute, sourceMatch, ceInput⟩ := inputMetadata
  have ceSpec := TcpLayerTopDataArrivePrep.ce_of_spec net dg
    (TcpLayerTopHandshakeSynRecvConnected.ipVersion dg src dst net addresses network)
  have ceEq : input.facts.ce = ce := by rw [ceInput]; exact ok_inj (ceSpec.symm.trans ceRead)
  set wireSeg := TcpLayerTopDataGeneralGoHost.takeSeg decode
  have hspec := Classical.choose_spec (TcpLayerCalls.decode_received_rfc_with_options net bytes _ decode)
  have hrec_raw : TcpProtoSpec.Received (netOf net) (tcpOcts bytes.val) (.accept wireSeg) := by
    have h1 := hspec.1; revert h1; cases net <;> exact id
  have hseg_hdr : wireSeg.header =
      { srcPort := UInt16.ofNat decoded.fields.source_port.val
        dstPort := UInt16.ofNat decoded.fields.destination_port.val
        seq := UInt32.ofNat decoded.fields.sequence.val
        ack := UInt32.ofNat decoded.fields.acknowledgment.val
        dataOffset := decoded.fields.data_offset.val
        reserved := decoded.fields.reserved.val
        flags := TcpProtoSpec.Flags.ofNat decoded.fields.flags.val
        window := UInt16.ofNat decoded.fields.window.val
        checksum := UInt16.ofNat decoded.fields.checksum.val
        urgent := UInt16.ofNat decoded.fields.urgent.val } := hspec.2.1
  obtain ⟨eff, s0, s2, back2, sg, ends, F⟩ :=
    TcpLayerTopHandshakeSynRecvFrontStep.synRecv_front now dg src dst net bytes sy ce input
      decoded wireSeg slot row hRel network decode syns ignore find selected state wake hrec_raw
      hseg_hdr inputBytes sourceMatch (broadcast.trans unicast) broadcast sourceValid pairNet
  have htake_arr : ∀ (r : Arrived) (s' : Tcp M Bf Rn Rw Ow),
      (if ce then Tcp.take_with_ce mem s net bytes sy true now
       else Tcp.take mem s net bytes sy now) = ok (r, s') →
      (tcpTakes mem).arrive s now (.Upward (.Transport proto dg)) = ok (.Done, s') := by
    intro r s' ht
    refine TcpLayerTopCloseArriveUntaken.takes_arrive_of_take_with_ce (r := r) mem s s' now
      proto dg addresses network datagram syns ceRead ?_ unicast
    rw [TcpLayerTopHandshakeSynRecvArmRst.take_with_ce_spec]; exact ht
  obtain ⟨inc, hgl, hm, -⟩ :=
    TcpLayerTopHandshakeArriveDispatch.slot_tcb_inc hRows selected hft
  obtain ⟨init, hcs_nm⟩ := List.getLast?_eq_some_iff.mp hgl
  have huna : row.send.una.val < 2 ^ 62 := by
    have hlim : seq.LIMIT.val = 4611686018427387904 := by simp [seq.LIMIT]
    have hmax_lt := hwf.max_lt_limit
    have : row.send.una.val ≤ row.send.max.val := Nat.le_trans hwf.una_le_next hwf.next_le_max
    omega
  obtain ⟨wr, hwr_ok, resetFlags⟩ :=
    TcpLayerTopHandshakeSynRecvArmOtherUntaken.synRecv_row_would_owe_reset_spec
      mem s2 slot { row with now := eff } sg F.at2 state huna
  have hrw : s2.owed_len = Slice.len ((owedLaw laws).view s2.owed) →
      Tcp.row_would_owe_reset mem s2 slot sg = ok wr := fun _ => hwr_ok
  by_cases hU : s2.owed_len = Slice.len ((owedLaw laws).view s2.owed) ∧ wr = true
  · obtain ⟨hfull, rfl⟩ := hU
    have positive : 0 < s.owed_len.val := by
      have len := congrArg UScalar.val hfull
      rw [Slice.len_val, F.owed_len, F.owed] at len
      rw [len]
      exact hRel.clock_inv.owed_cap_pos
    obtain ⟨notReset, ack⟩ := resetFlags rfl
    refine Or.inr ⟨positive, ?_, ?_, ?_⟩
    · rw [← F.sg_fields.2.2.1]; exact notReset
    · rw [← F.sg_fields.2.2.1]; exact ack
    · exact TcpLayerTopRowsInvPlusFolds.synRecv_arm_untaken_plus F H selected state
        prepare hfull hwr_ok hrec_raw hseg_hdr inputBytes below htake_arr
  · have hn : row.now.val ≤ eff.val := by
      rw [F.eff_eq]
      exact Nat.le_trans (hRel.clock_inv.row_now_le slot row selected) (Nat.le_max_right _ _)
    obtain ⟨rs, uenv⟩ := TcpLayerTopHandshakeSynRecvUnsentEnv.unsentEnv_of_slot hRows hR
      selected state hgl hm unsent hwnd eff
    have timedSlot := TcpLayerTopHandshakeSynRecvEndNextListenSlot.slotWf_now_bump
      (TcpLayerTopHandshakeSynRecvEndNextDefs.slotWf_of_rowsInv hRows selected) hn
    obtain ⟨reply, c', hopen⟩ :=
      TcpLayerTopHandshakeSynRecvTotal.arrive_open_with_syn_received_total_spec
        { row with now := eff } decoded sg bytes ends ce eff state timedSlot F.text_fit F.text_limit
    obtain ⟨sack, sackLen, ce', hgen_eq, _⟩ :=
      TcpLayerTopHandshakeSynRecvOpen.arrive_open_with_synReceived_spec
        mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
        { row with now := eff } decoded sg bytes ends ce eff state pending
    have hgen : arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst { row with now := eff } sg bytes sack sackLen ce' =
          ok (reply, c') := by rw [← hgen_eq]; exact hopen
    obtain ⟨hseq, hack, hflags, hwin, hurg, _, htext, hstamp⟩ := F.sg_fields
    have hseg := TcpLayerTopHandshakeSynRecvFrontStep.segRel_of_front_fields decoded sg bytes wireSeg
      (netOf net) hrec_raw hseg_hdr (TcpLayerTopDataGeneralGoHost.takeSeg_spec decode).2
      hseq hack hflags hwin hurg htext hstamp F.text_limit
    have hrecvR : Received (netSwap (netOf net)) input.bytes
        (.accept (arrOf src dst input wireSeg).arrival.segment) := by
      rw [inputBytes]; exact received_swap _ _ _ hrec_raw
    have hdisc : (discardsSyn (arrOf src dst input wireSeg).arrival ||
        ((arrOf src dst input wireSeg).arrival.segment.header.flags.syn &&
          (netSwap (netOf net)).localGroup)) = false := by
      rw [F.disc, Bool.false_or]
      have localUnicast := (Bool.or_eq_false_iff.mp unicast).2
      rw [localUnicast, Bool.and_false]
    have hO := TcpLayerTopHandshakeSynRecvUnsentClassify.classify_unsent config.receive_bytes key
      (netSwap (netOf net)) uenv eff.val input.bytes (arrOf src dst input wireSeg).arrival
      hseg rfl hrecvR hdisc hgen
    exact unsent_of_outcome_selected_plus F hRel hR hRowsPlus hNB hDue
      selected state (congrArg UScalar.val hmax).le hcs_nm hm addresses network datagram syns ceRead unicast
      (by rw [hseg_hdr]) inputLocal returnRoute below pairNet htake_arr wr hrw hU uenv
      prepare hrec_raw inputBytes hseg hopen hO
      (synRecv_challenge_of_rowsInvPlus hRowsPlus selected state hgl hm) hgen hdisc


/-! ## Routes 7 and 5 -/

private theorem slot_row_eq {mem : memory.Memory M Bf Rn Rw Ow} {s : Tcp M Bf Rn Rw Ow}
    {i : Usize} {a b : conn.Conn Bf Rn}
    (first : SlotSome mem s i a) (second : SlotSome mem s i b) : a = b := by
  obtain ⟨_, _, _, readA⟩ := first
  obtain ⟨_, _, _, readB⟩ := second
  rw [readA] at readB
  exact Option.some.inj (Result.ok_injective readB)

/-- An unsent row's due tick that leaves it SYN-RECEIVED and quiet, then the carried arrival. -/
theorem unsent_quiet_tick_carried {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64}
    (H : TcpTopInvPlus mem laws config key s l h)
    (prepare : 0 < s.owed_len.val → OwesPrepare (tcpTakes mem) s now)
    (prepareTotal : ∀ {s' : Tcp M Bf Rn Rw Ow} {l' : List (CallsEv Msg)} {h' : List LayerEv}
      (clock : U64), TcpTopInvPlus mem laws config key s' l' h' →
      ∃ o s'', (tcpTakes mem).LayerInst.prepare s' clock = ok (o, s''))
    (condition : conn.Conn Bf Rn → Prop)
    (quietTick : ∀ {s0 after : Tcp M Bf Rn Rw Ow} {l0 : List (CallsEv Msg)}
      {cs : Nat → List (Inc Msg)} {slot : Usize} {row : conn.Conn Bf Rn} {closed : Bool},
      TcpTopRel mem laws config key s0 l0 h →
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l0) cs →
      RowsInvPlus mem laws config key s0 cs l0 →
      NotBeforeInv mem laws s0 cs l0 → DueInv mem laws s0 cs l0 →
      s0.clock = effNow s now → SlotSome mem s0 slot row → row.state = .SynReceived →
      row.send.max = row.send.iss →
      (row.timers.wake.val ≤ (effNow s now).val ∧ row.timers.wake < seq.FAR) →
      Tcp.tick_row_for_take mem s0 slot (effNow s now) = ok (closed, after) →
      condition row →
      TickRowOut mem laws config key s0 l0 h slot row (effNow s now) closed after ∧
      ∃ events, TcpTopInvPlus mem laws config key after (l0 ++ events) h ∧
      (tcpHostForm config.receive_bytes key).At (effNow s now).val events ∧
      OnTime (tcpHostForm config.receive_bytes key) l0 events (effNow s now).val (effNow s now).val ∧
      closed = false ∧ after.clock = effNow s now ∧
      ∃ current, SlotSome mem after slot current ∧
        current.state = .SynReceived ∧ current.now = effNow s now ∧
        current.send = row.send ∧ current.ends = row.ends ∧
        ¬ (current.timers.wake.val ≤ (effNow s now).val ∧ current.timers.wake < seq.FAR) ∧
        current.incarnation.tw_at_far = false) :
    ∀ (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
      (src dst : fictionet_core.addresses.Address) (net : fictionet_proto_tcp.segment.Network)
      (bytes : Slice U8) (decoded : fictionet_proto_tcp.segment.Decoded)
      (sy : Syns) (slot : Usize) (row : conn.Conn Bf Rn),
      fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst) →
      network_of src dst = ok (some net) →
      fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes →
      fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded) →
      (dg.directed_broadcast ||
        (match dg.link with | .Unicast => false | _ => true) || (netSwap (netOf net)).localGroup) = false →
      syns_of dg = ok sy →
      syn_ignored decoded.fields.flags sy net = ok false →
      Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port = ok (some slot) →
      SlotSome mem s slot row → row.state = .SynReceived →
      (row.send.max.val ≤ row.send.iss.val ∧
        (row.timers.wake.val ≤ max (callTime now) s.clock.val ∧ row.timers.wake < seq.FAR) ∧
        condition row) →
      ArriveOblPlus mem laws config key s l h now (.Upward (.Transport proto dg)) := by
  intro proto dg src dst net bytes decoded sy slot row haddr hnet hbytes hdec hunicast
    hsy hign hfind hslot hsr ⟨unsent, hwake, conditionRow⟩
  have rel : TcpTopRel mem laws config key s l h := H.toRel
  obtain ⟨actualSrc, actualDst, actualNet, actualBytes, actualSy, ce, input, addrRead, netRead,
    dataRead, synsRead, ceRead, inputBytes, inputLocal, broadcast, sourceValid, pairNet, below,
    _, _⟩ := arrive_transport_setup mem proto dg h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj (haddr.symm.trans addrRead))
  obtain rfl := Option.some.inj (ok_inj (hnet.symm.trans netRead))
  obtain rfl := ok_inj (hbytes.symm.trans dataRead)
  obtain rfl := ok_inj (hsy.symm.trans synsRead)
  set wireSeg := TcpLayerTopDataGeneralGoHost.takeSeg hdec
  have hspec := Classical.choose_spec (TcpLayerCalls.decode_received_rfc_with_options net bytes _ hdec)
  have hrec_raw : TcpProtoSpec.Received (netOf net) (tcpOcts bytes.val) (.accept wireSeg) := by
    have h1 := hspec.1; revert h1; cases net <;> exact id
  have hseg_hdr : wireSeg.header =
      { srcPort := UInt16.ofNat decoded.fields.source_port.val
        dstPort := UInt16.ofNat decoded.fields.destination_port.val
        seq := UInt32.ofNat decoded.fields.sequence.val
        ack := UInt32.ofNat decoded.fields.acknowledgment.val
        dataOffset := decoded.fields.data_offset.val
        reserved := decoded.fields.reserved.val
        flags := TcpProtoSpec.Flags.ofNat decoded.fields.flags.val
        window := UInt16.ofNat decoded.fields.window.val
        checksum := UInt16.ofNat decoded.fields.checksum.val
        urgent := UInt16.ofNat decoded.fields.urgent.val } := hspec.2.1
  obtain ⟨_, _, _, offset, _⟩ := TcpLayerTopCloseArriveUntaken.decode_received_ok_hdr_facts hdec
  obtain ⟨sg, hsg, _, _, hsg_fl, _, _, _, _⟩ :=
    TcpLayerTopCloseArriveUntaken.seg_of_spec decoded bytes offset
  have hign_sg : syn_ignored sg.flags sy net = ok false := by rw [hsg_fl]; exact hign
  obtain ⟨eff, s0, hstep_s, heq0, htk_eq⟩ :=
    TcpLayerTopHandshakeArriveDispatch.take_eq_take_general_of_phase1 now net bytes sy ce decoded
      wireSeg rel
      (fun j rj hfj hsj => by
        rw [hfind] at hfj; obtain rfl := Option.some.inj (ok_inj hfj)
        obtain rfl := slot_row_eq hsj hslot
        rw [hsr]; exact conn.State.noConfusion)
      hrec_raw hseg_hdr
  have heff_eq : eff = effNow s now := by
    have hs1 := step_clock_eq mem s now
    rw [hstep_s] at hs1
    exact (Prod.mk.inj (ok_inj hs1)).1
  subst heff_eq
  have heff_val : (effNow s now).val = max (callTime now) s.clock.val :=
    TcpLayerStepClock.effNow_val s now
  have heff_clk : (effNow s now).val = (tcpHostForm config.receive_bytes key).clock l now :=
    TcpLayerTopTimersReset.effNow_eq_clock now rel.clock_inv
  have hpublic : ∀ r final, Tcp.take_general mem s0 net bytes sy ce (effNow s now) = ok (r, final) →
      (tcpTakes mem).arrive s now (.Upward (.Transport proto dg)) = ok (.Done, final) := by
    intro r final htg
    exact TcpLayerHost.arrive_take_unicast mem s now proto dg src dst net bytes sy ce r final
      haddr hnet (by cases net <;> exact hunicast) hbytes hsy ceRead (htk_eq.trans htg)
  let clockEvents : List (CallsEv Msg) := if TcpLayerStepClock.clockAt now > s.clock then [.clockTick (TcpLayerStepClock.clockAt now).val] else []
  obtain ⟨cs, reads, rowsPlus, nb, due⟩ := H.witness
  have rows := rowsPlus.1
  have records := rowsPlus.2
  obtain ⟨_, sameRowsS, sameClockS, clockTimeS, steppedRel, steppedReads, steppedRows,
    steppedNB, steppedDue, atClock, onTimeClock⟩ :=
    TcpLayerTopTimersReset.step_clock_rel_with_reads now rel reads rows nb due
  have steppedRec : RecordsInv laws (stepped s now) cs :=
    recordsInv_of_rows_eq records sameRowsS
  have hsteppedEq : stepped s now = { s with clock := effNow s now } := by
    unfold stepped effNow; split <;> rfl
  have heq0_stepped : TcpRowsEquiv mem s0 (stepped s now) := by
    rw [hsteppedEq]; exact heq0
  have s0Rel := tcpTopRel_of_rowsEquiv heq0_stepped steppedRel
  have s0RowsPlus : RowsInvPlus mem laws config key s0 cs (l ++ clockEvents) :=
    rowsInvPlus_of_rowsEquiv heq0_stepped ⟨steppedRows, steppedRec⟩
  have s0Rows := s0RowsPlus.1
  have s0NB := notBeforeInv_of_rowsEquiv heq0_stepped steppedNB
  have s0Due := dueInv_of_rowsEquiv heq0_stepped steppedDue
  have hs0_clk_eq : s0.clock = effNow s now :=
    heq0_stepped.2.2.2.2.2.2.2.2.2.2.2.1.trans (stepped_clock s now)
  have hs0_clk : Tcp.step_clock mem s0 (effNow s now) = ok (effNow s now, s0) :=
    TcpLayerStepClock.step_clock_at_clock mem hs0_clk_eq
  have hs0_owed_len : s0.owed_len = s.owed_len := heq0_stepped.2.2.1.trans (by rw [hsteppedEq])
  have hrowsSame0 : SameRows mem s0.rows s.rows :=
    ⟨heq0_stepped.2.2.2.2.2.2.2.2.2.2.2.2.1.trans (by rw [sameRowsS]),
      fun j => (heq0_stepped.2.2.2.2.2.2.2.2.2.2.2.2.2 j).trans (by rw [sameRowsS])⟩
  have hfind_s0 : Tcp.find_for mem s0 net decoded.fields.source_port decoded.fields.destination_port =
      ok (some slot) :=
    find_for_congr_ok mem hrowsSame0 net _ _ hfind
  have hslot_s0 : SlotSome mem s0 slot row := by
    obtain ⟨n, hn, hlt, hr⟩ := hslot
    exact ⟨n, hrowsSame0.1.trans hn, hlt, (hrowsSame0.2 slot).trans hr⟩
  have four : HasFourTuple row.state := by rw [hsr]; trivial
  have maxIss : row.send.max = row.send.iss := by
    apply UScalar.eq_of_val_eq
    have wf := (s0Rows.slot_wf slot row hslot_s0).connected four
    have hi := wf.iss_le_una
    have hu := wf.una_le_next
    have hn := wf.next_le_max
    omega
  have wake : row.timers.wake.val ≤ (effNow s now).val ∧ row.timers.wake < seq.FAR := by
    rw [heff_val]
    exact hwake
  have inv := TcpLayerTopTimersTickSlot.slotInv_of_invs s0Rel.clock_inv s0Rel.host_queue
    s0Rows s0NB s0Due hslot_s0
  obtain ⟨_, _, closed, after, _, _, tick, _⟩ :=
    TcpLayerTopTimersTickRelCalm.tick_row_for_take_due_exists s0 (effNow s now) inv hslot_s0
      (Or.inl ⟨wake.1, wake.2⟩)
  obtain ⟨out, events, afterInv, atTick, onTimeTick, rfl, clockAfter, current,
    selected, state, rowClock, send, ends, quiet, noFar⟩ :=
    quietTick s0Rel steppedReads s0RowsPlus s0NB s0Due hs0_clk_eq hslot_s0 hsr maxIss wake tick
      conditionRow
  obtain ⟨_, _, afterRows, _, _⟩ := afterInv.witness
  have findAfter := find_for_after_same_ends afterRows.1 hslot_s0 four selected
    (show HasFourTuple current.state from by rw [state]; trivial) ends hfind_s0
  have prepareAfter : 0 < after.owed_len.val → OwesPrepare (tcpTakes mem) after (effNow s now) :=
    fun positive => TcpLayerTopTimersProgressWrap.owes_prepare_of_owed_pos_of_prepare_total mem
      (effNow s now) afterInv.toRel positive (prepareTotal (effNow s now) afterInv)
  have quietArrival := synRecv_unsent_quiet_selected_plus afterInv prepareAfter
    proto dg src dst net bytes decoded sy slot current haddr hnet hbytes hdec
    hunicast hsy hign findAfter selected state
    ⟨by rw [send]; exact unsent, by rw [clockAfter]; clock_max; exact quiet⟩
  have atAll : (tcpHostForm config.receive_bytes key).At (effNow s now).val
      (clockEvents ++ events) := by
    intro event member time recorded
    rcases List.mem_append.mp member with earlier | later
    · exact (atClock event earlier time recorded).trans clockTimeS.symm
    · exact atTick event later time recorded
  have onTimeAll : OnTime (tcpHostForm config.receive_bytes key) l
      (clockEvents ++ events) (effNow s now).val (effNow s now).val := by
    rw [← clockTimeS] at onTimeClock
    intro recoverable
    simpa only [List.append_assoc] using onTimeTick (onTimeClock recoverable)
  have afterPlus : TcpTopInvPlus mem laws config key after (l ++ (clockEvents ++ events)) h := by
    simpa only [List.append_assoc] using afterInv
  rcases quietArrival with taken | ⟨positive, notReset, ack, offered⟩
  · exact arriveOblPlus_of_open_tick_taken hs0_clk clockAfter heff_clk
      haddr hnet hunicast hbytes hdec hsg hsy ceRead hign_sg hrec_raw hseg_hdr
      hfind_s0 tick findAfter selected (by rw [state]; exact conn.State.noConfusion)
      (by rw [state]; exact conn.State.noConfusion) (fun due => quiet ⟨due.1, due.2⟩)
      (fun far => by rw [noFar] at far; cases far.2) rowClock afterPlus atAll onTimeAll hpublic (by
        obtain ⟨final, suffix, arrived, plus, atNow, onTime⟩ := taken
        exact ⟨final, suffix, arrived, by simpa only [List.append_assoc, answer] using plus,
          by simpa only [List.append_assoc] using atNow, by simpa only [List.append_assoc] using onTime⟩)
  · obtain ⟨_, _, _, _, frame, _, _, _, _, _⟩ := id out
    have owed : 0 < s.owed_len.val := by
      rwa [frame.owed_len.trans hs0_owed_len] at positive
    have nativeAck : ((sg.flags &&& arrive.ACK) != 0#u8) = true := by
      apply ok_inj
      rw [← TcpLayerTopCloseArriveSpec.arrive_has_spec, TcpLayerArrive.has_ack, hsg_fl, ack]
    have nativeNotReset : ((sg.flags &&& arrive.RST) != 0#u8) = false := by
      apply ok_inj
      rw [← TcpLayerTopCloseArriveSpec.arrive_has_spec, TcpLayerArrive.has_rst, hsg_fl, notReset]
    have control := synRecv_controlOnly_of_sent_or_ack (proto := proto) rel hslot hsr
      haddr hnet hbytes hdec hsg hfind (Or.inr nativeAck) nativeNotReset
    exact arriveOblPlus_of_open_tick_owed_pos owed prepare control hs0_clk clockAfter heff_clk
      haddr hnet hunicast hbytes hdec hsg hsy ceRead hign_sg hrec_raw hseg_hdr
      hfind_s0 tick findAfter selected (by rw [state]; exact conn.State.noConfusion)
      (by rw [state]; exact conn.State.noConfusion) (fun due => quiet ⟨due.1, due.2⟩)
      (fun far => by rw [noFar] at far; cases far.2) rowClock afterPlus atAll onTimeAll hpublic
      (by simpa only [List.append_assoc] using offered)


/-- **Route 5** (unsent, deferred retry below R2): the tick, then the carried arrival. -/
theorem synRecv_unsent_deferred_waiting_carried_of {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64}
    (H : TcpTopInvPlus mem laws config key s l h)
    (prepare : 0 < s.owed_len.val → OwesPrepare (tcpTakes mem) s now)
    (prepareTotal : ∀ {s' : Tcp M Bf Rn Rw Ow} {l' : List (CallsEv Msg)} {h' : List LayerEv}
      (clock : U64), TcpTopInvPlus mem laws config key s' l' h' →
      ∃ o s'', (tcpTakes mem).LayerInst.prepare s' clock = ok (o, s''))
    (deferred : TcpLayerTopRowsInvPlusPrepare.TickDeferredReceiptPlus laws config key) :
    ∀ (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
      (src dst : fictionet_core.addresses.Address) (net : fictionet_proto_tcp.segment.Network)
      (bytes : Slice U8) (decoded : fictionet_proto_tcp.segment.Decoded)
      (sy : Syns) (slot : Usize) (row : conn.Conn Bf Rn),
      fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst) →
      network_of src dst = ok (some net) →
      fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes →
      fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded) →
      (dg.directed_broadcast ||
        (match dg.link with | .Unicast => false | _ => true) || (netSwap (netOf net)).localGroup) = false →
      syns_of dg = ok sy →
      syn_ignored decoded.fields.flags sy net = ok false →
      Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port = ok (some slot) →
      SlotSome mem s slot row → row.state = .SynReceived →
      ( row.send.max.val ≤ row.send.iss.val ∧
        (row.timers.wake.val ≤ max (callTime now) s.clock.val ∧ row.timers.wake < seq.FAR) ∧
        (row.timers.retransmit.val ≤ max (callTime now) s.clock.val ∧
          row.timers.retransmit.val < seq.FAR) ∧
        ¬ (row.ecn.timer_hold = true ∧ (row.retrans.first_handoff = .None ∨
          (row.retrans.first_handoff = .Deferred ∧ ¬ DeferredDeadlineDue row (effNow s now)))) ∧
        ¬ (3 ≤ row.retrans.retransmissions.val ∧
          row.retrans.retry_since.val + 180000 ≤ max (callTime now) s.clock.val)) →
      ArriveOblPlus mem laws config key s l h now (.Upward (.Transport proto dg)) := by
  have clock : (effNow s now).val = max (callTime now) s.clock.val :=
    TcpLayerStepClock.effNow_val s now
  refine unsent_quiet_tick_carried H prepare prepareTotal _ ?_
  intro s0 after l0 cs slot row closed rel reads rows nb due clock0 selected state maxIss wake tick
    ⟨retry, notPacingOnly, belowR2⟩
  have reached : row.timers.retransmit.val ≤ (effNow s now).val ∧
      row.timers.retransmit.val < seq.FAR.val := by rwa [clock]
  have expiry := synRecv_deferred_expiry_of_reached reached notPacingOnly
  have four : HasFourTuple row.state := by rw [state]; trivial
  have empty : row.send.una = row.send.max :=
    ((rows.1.syn_una_iss_sync slot row selected four).1 (.inr state)).trans maxIss.symm
  have noTimeout : ¬ (row.user_timeout_at.val ≤ (effNow s now).val ∧
      row.user_timeout_at.val < seq.FAR.val) := by
    rw [synRecv_unsent_user_timeout_far rows.1 nb selected state empty]
    exact fun timeout => (Nat.lt_irrefl _) timeout.2
  have guard := synRecv_unsent_deferred_retry_guard rows.1 selected state maxIss wake expiry noTimeout
  have notR2 : ¬ RtoR2Hit row (effNow s now) := fun hit =>
    belowR2 (by rw [← clock]; exact (synRecv_r2_hit_iff rows.1 selected state).mp hit)
  obtain ⟨out, events, _, afterInv, _, afterRows, afterNb, _, atTick, onTimeTick⟩ :=
    synRecv_unsent_deferred_retry_tick_plus deferred rel reads rows nb due clock0
      selected state maxIss wake tick expiry noTimeout
  have stays := synRecv_unsent_after_deferred_retry rel rows.1 nb due selected state maxIss
    (by rw [clock0]; exact guard) (by rw [clock0]; exact notR2)
    (by rw [clock0]; exact tick) (by rw [clock0]; exact out) afterRows.1 afterNb
  rw [clock0] at stays
  exact ⟨out, events, afterInv, atTick, onTimeTick, stays⟩


end TcpLayerTopRowsInvPlusArriveSynRecvUnsentDefQuiet
