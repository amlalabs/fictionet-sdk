import TcpLayer.Lemmas.RowsInvPlus.Arrive.SynSent.WaitReceipt
import RfcFormTcpReading
import RttProofs
import TcpProtoSpec.SendStream
import TcpProtoSpec.Cubic
import TcpProtoSpec.NewReno
import Pool
import Sockets.Spec.Core
import TcpLayer.Effect.Tcp.StepClock
import TcpLayer.Inv.TopInv.DeferredRtoOriginSnocReceivedNp
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Assembly.Phase3Close
import TcpLayer.Lemmas.Calls.TakeSegSpec
import TcpLayer.Lemmas.Close.Arrive.Untaken.Be32HdrPortsFlags
import TcpLayer.Lemmas.Close.Arrive.Untaken.TakePhase3
import TcpLayer.Lemmas.Data.PhaseSelect.Plus
import TcpLayer.Lemmas.Handshake.Arrive.Base.ArriveTransportGroup
import TcpLayer.Lemmas.Handshake.Arrive.Base.ArriveReadyOfTake
import TcpLayer.Lemmas.Handshake.Host.Specs.CallOpenActiveRefusedListen
import TcpLayer.Lemmas.Handshake.RowSpecs.CallSetRefused
import TcpLayer.Lemmas.Handshake.RowSpecs.SettingPreservesArmAfterSettle
import TcpLayer.Lemmas.Handshake.Opening.IdleClose
import TcpLayer.Lemmas.Handshake.Opening.Tick
import TcpLayer.Lemmas.Handshake.SynSent.Compose.SynSentUnsentAckControlOnly
import TcpLayer.Lemmas.Handshake.SynSent.Due.DueClosedCase
import TcpLayer.Lemmas.Handshake.SynSent.Due.SynSentSentControlOnly
import TcpLayer.Lemmas.Handshake.SynSent.DuePlus.RowsInvPlusOfRowsEquiv
import TcpLayer.Lemmas.Handshake.SynSent.DuePlus.SynSentRemainderOfPlus
import TcpLayer.Lemmas.Handshake.SynSent.Est.Arrive
import TcpLayer.Lemmas.Handshake.SynSent.Folded.ArriveSynSentQuietOfStampsOff
import TcpLayer.Lemmas.Handshake.SynSent.PlusJoin.ArriveSynSentUnsentCrossingTaken
import TcpLayer.Lemmas.Handshake.SynSent.PlusJoin.ArriveSynSentUnsentQuietTakenOfRoom
import TcpLayer.Lemmas.Handshake.SynSent.PlusJoin.SlotInvSeatSynIssUnsentSynSent
import TcpLayer.Lemmas.Handshake.SynSent.PlusJoin.SynSentUnsentIdleFar
import TcpLayer.Lemmas.Handshake.SynSent.Process.PathRoomOkOfPlus
import TcpLayer.Lemmas.Host.SendOfOwedOk
import TcpLayer.Lemmas.Row.Reads.OpenedPassiveOfListen
import TcpLayer.Lemmas.RowsInvPlus.Arrive.SynSentSteps.ArriveSynSentQuietPlus
import TcpLayer.Lemmas.RowsInvPlus.Arrive.SynSentSteps.FinishSynSentDueClosedPlus
import TcpLayer.Lemmas.RowsInvPlus.Folds.SynRecvArmUntakenPlus
import TcpLayer.Lemmas.RowsInvPlus.Prepare.Receipts
import TcpLayer.Lemmas.RowsInvPlus.Prepare.Tick.Calm
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Tier1.OfferWakeActiveIff
import TcpLayer.Lemmas.Timers.Reset.OweWithResetExact
import TcpLayer.Lemmas.Timers.Reset.PopOwedRelCore
import TcpLayer.Lemmas.Timers.Tick.Calm
import TcpLayer.Lemmas.Timers.Tick.Calm.Idle
import TcpLayer.Lemmas.Timers.Tick.Close.Row
import TcpLayer.Lemmas.Timers.Tick.DeferredReceipt.Keep
import TcpLayer.Lemmas.Timers.Tick.Frame
import TcpLayer.Lemmas.Timers.Tick.Rel.Calm
import TcpLayer.Lemmas.Timers.Tick.Rel.Out
import TcpLayer.Lemmas.Timers.Tick.Return.Run
import TcpLayer.Lemmas.Timers.Tick.Rto
import TcpLayer.Lemmas.Timers.Tick.Rto.Ok.IdleBoundsBackoff
import TcpLayer.Lemmas.Timers.Tick.Rto.Ok.RetransmitsOfPlan
import TcpLayer.Lemmas.Timers.Tick.Rto.Shape.TickUnheldRetransmitShape
import TcpLayer.Lemmas.Timers.Tick.Slot
import TcpLayer.Effect.Tcp.TickRowForTake
import TcpLayer.Lemmas.Cookie.Tag
import TcpLayer.Lemmas.Handshake.SynSent.PlusJoin.ZeroMssBareFullReset
import TcpLayer.Lemmas.Dispatch.FreeKept

/-! # Unsent `SYN-SENT` arrivals over `TcpTopInvPlus`

The quiet and the due-timer arms (the user timeout, the retry, neither) for a `SYN-SENT` row whose SYN is unsent
(`send.max ≤ send.iss`), and their dispatcher `arrive_synSent_unsent_plus`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTopCloseArriveCommon TcpLayerTopCloseArriveUntaken
open TcpLayerTopHandshakeSynSentFolded
open TcpLayerStepClock (effNow)
open TcpLayerTopRowsInvPlus
open TcpLayerArrive (ok_inj)
open TcpLayerTopHandshakeArriveBase (netOf)
open TcpLayerTopDataGeneralDefs (TcpObsEq)
open TcpLayerTopHandshakeSynSentDropStep (SynSentDropGuard)
open TcpLayerTopHandshakeSynRecvArmRstItem (rstStamp rstMore tx_tos_rst_spec owedItem_replyRst)
open TcpLayerTopHandshakeSynRecvRstObs (rstHeld rstHeld_ok)
open TcpLayerTopHandshakeSpecs (step_noop_event_with)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopHandshakeSynSentPlusJoin

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}
variable {M Bf Rn Rw Ow : Type}

private theorem arrive_synSent_unsent_quiet_plus
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : TcpHostConfig} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64}
    (H : TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h)
    (prepare : 0 < s.owed_len.val → OwesReply mem s now)
    {proto : U8} {dg : fictionet_interface_datagrams.Datagram (Slice U8)}
    {src dst : fictionet_core.addresses.Address} {net : fictionet_proto_tcp.segment.Network}
    {bytes : Slice U8} {decoded : fictionet_proto_tcp.segment.Decoded}
    {sy : Syns} {slot : Usize} {row : conn.Conn Bf Rn}
    (addresses : fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst))
    (network : network_of src dst = ok (some net))
    (datagram : fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes)
    (decode : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (unicast : ((match dg.delivery with | .Unicast => false | _ => true) ||
      (TcpLayerTopHandshakeArriveBase.netSwap (TcpLayerTopHandshakeArriveBase.netOf net)).localGroup) = false)
    (syns : syns_of dg = ok sy)
    (admitted : syn_ignored decoded.fields.flags sy net = ok false)
    (find : Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port =
      ok (some slot))
    (selected : SlotSome mem s slot row) (state : row.state = .SynSent)
    (notSent : row.send.max.val ≤ row.send.iss.val)
    (quiet : ¬ (row.timers.wake.val ≤ (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now ∧
      row.timers.wake < seq.FAR)) :
    ArriveOblPlus mem laws config key cookieKey deviceMtu s l h now (.Upward (.Transport proto dg)) := by
  by_cases full : s.owed_len.val = ((owedLaw laws).view s.owed).length
  · let hasFin := ((decoded.fields.flags.val &&& arrive.FIN.val) != 0)
    have target : TargetsRow mem s (.Upward (.Transport proto dg)) slot row hasFin :=
      ⟨proto, dg, src, dst, net, bytes, decoded, sy, rfl, addresses, network, datagram, decode,
        syns, admitted, find, selected, rfl⟩
    have sameDecoded : ∀ {P : fictionet_proto_tcp.segment.Decoded → Prop}, P decoded →
        ∀ {proto' dg' src' dst' net' bytes' decoded'},
        (.Upward (.Transport proto dg) : Bl) = .Upward (.Transport proto' dg') →
        fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg' = ok (src', dst') →
        network_of src' dst' = ok (some net') →
        fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg' = ok bytes' →
        fictionet_proto_tcp.segment.decode_received net' bytes' = ok (.Ok decoded') →
        P decoded' := by
      intro P hp _ dg' _ _ _ _ decoded' transport addresses' network' datagram' decode'
      have sameDatagram : dg' = dg := by cases transport; rfl
      subst dg'
      rw [addresses] at addresses'; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj addresses')
      rw [network] at network'; obtain rfl := Option.some.inj (TcpLayerArrive.ok_inj network')
      rw [datagram] at datagram'; obtain rfl := TcpLayerArrive.ok_inj datagram'
      rw [decode] at decode'
      have sameDecode : decoded = decoded' := by cases TcpLayerArrive.ok_inj decode'; rfl
      subst decoded'
      exact hp
    have invalidAck (ack : U64) : ((ack <= row.send.iss) || (ack > row.send.max)) = true := by
      apply Bool.or_eq_true_iff.mpr
      by_cases below : ack.val ≤ row.send.iss.val
      · exact Or.inl (decide_eq_true below)
      · exact Or.inr (decide_eq_true (show row.send.max.val < ack.val by omega))
    by_cases rst : ((decoded.fields.flags &&& arrive.RST) != 0#u8) = true
    · exact TcpLayerTopRowsInvPlusArriveSynSent.arriveOblPlus_of_takenArriveOblPlus
        (TcpLayerTopRowsInvPlusArriveSynSent.arrive_synSent_quiet_taken_plus H target state
          (Or.inr (Or.inr rfl)) quiet (sameDecoded (P := fun dec =>
            SynSentQuietOutcome laws s ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now) row
              dec.fields.flags dec.fields.acknowledgment (decodedStamps dec) .dropSilent)
            ⟨.inr rst, fun _ ack _ => by rw [invalidAck ack, Bool.true_or, rst]⟩))
    have noRst := Bool.eq_false_iff.mpr rst
    by_cases ack : ((decoded.fields.flags &&& arrive.ACK) != 0#u8) = true
    · have owe := prepare (by rw [full]; exact H.toRel.clock_inv.owed_cap_pos)
      exact TcpLayerTopRowsInvPlusFolds.synSent_unsent_quiet_ack_arriveObl_plus H owe full
        addresses network datagram decode unicast syns admitted find selected state notSent quiet
        noRst ack
    have noAck := Bool.eq_false_iff.mpr ack
    by_cases syn : ((decoded.fields.flags &&& arrive.SYN) != 0#u8) = true
    · obtain ⟨v, mssRead⟩ := TcpLayerTopHandshakeSynSentProcess.send_mss_for_total
        mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
        row decoded.options.mss (core.option.Option.is_some decoded.options.timestamps)
      by_cases zero : v = 0#u64
      · subst zero
        obtain ⟨_, _, _, offset, _⟩ := TcpLayerTopCloseArriveUntaken.decode_received_ok_hdr_facts decode
        obtain ⟨sg, segRead, _, _, flags, _⟩ :=
          TcpLayerTopCloseArriveUntaken.seg_of_spec decoded bytes offset
        have ctrl := synSent_unsent_zeroMss_controlOnly (proto := proto) H selected state notSent
          addresses network datagram decode segRead find
          (by rw [flags]; exact noAck) (by rw [flags]; exact noRst) (by rw [flags]; exact syn) mssRead
        exact (arrive_synSent_zeroMss_bare_full_reset_of_controlOnly H prepare addresses network
          datagram decode unicast syns admitted find selected state quiet noAck noRst syn mssRead
          full ctrl)
      · exact TcpLayerTopRowsInvPlusArriveSynSent.arriveOblPlus_of_takenArriveOblPlus
          (arrive_synSent_unsent_crossing_taken H target state notSent quiet
            (sameDecoded ⟨noAck, noRst, syn, v, mssRead, zero⟩))
    · exact TcpLayerTopRowsInvPlusArriveSynSent.arriveOblPlus_of_takenArriveOblPlus
        (TcpLayerTopRowsInvPlusArriveSynSent.arrive_synSent_quiet_taken_plus H target state
          (Or.inr (Or.inr rfl)) quiet (sameDecoded (P := fun dec =>
            SynSentQuietOutcome laws s ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now) row
              dec.fields.flags dec.fields.acknowledgment (decodedStamps dec) .dropSilent)
            ⟨.inl (Bool.eq_false_iff.mpr syn), fun ackSet => absurd ackSet ack⟩))
  · have room := lt_of_le_of_ne H.toRel.clock_inv.owed_len_le full
    exact TcpLayerTopRowsInvPlusArriveSynSent.arriveOblPlus_of_takenArriveOblPlus
      (arrive_synSent_unsent_quiet_taken_of_room H room addresses network datagram decode
        syns admitted find selected state notSent quiet)

private theorem arrive_synSent_unsent_due_plus
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : TcpHostConfig} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64}
    (H : TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h)
    (prepare : 0 < s.owed_len.val → OwesReply mem s now)
    (prepareAfter : ∀ {after : Tcp M Bf Rn Rw Ow} {l' : List (CallsEv Msg)},
      TcpTopInvPlus mem laws config key cookieKey deviceMtu after l' h →
      0 < after.owed_len.val → OwesReply mem after (effNow s now))
    (unheld : TcpLayerTopRowsInvPlusPrepare.SelectedDeferredTickReceiptPlus laws config key cookieKey deviceMtu
      TcpLayerTopTimersTickRtoOk.TickDeferredDue)
    {proto : U8} {dg : fictionet_interface_datagrams.Datagram (Slice U8)}
    {src dst : fictionet_core.addresses.Address} {net : fictionet_proto_tcp.segment.Network}
    {bytes : Slice U8} {decoded : fictionet_proto_tcp.segment.Decoded}
    {sy : Syns} {slot : Usize} {row : conn.Conn Bf Rn}
    (haddr : fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst))
    (hnet : network_of src dst = ok (some net))
    (hbytes : fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes)
    (hdec : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (hunicast : ((match dg.delivery with | .Unicast => false | _ => true) ||
      (TcpLayerTopHandshakeArriveBase.netSwap (netOf net)).localGroup) = false)
    (hsy : syns_of dg = ok sy)
    (hign : syn_ignored decoded.fields.flags sy net = ok false)
    (hfind : Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port =
      ok (some slot))
    (hslot : SlotSome mem s slot row) (hss : row.state = .SynSent)
    (notSent : row.send.max.val ≤ row.send.iss.val)
    (hwake : row.timers.wake.val ≤ (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now ∧
      row.timers.wake < seq.FAR)
    (v6ev : TcpEffect.V6Device net deviceMtu)
    (free : FreeToTick mem s (TcpLayerStepClock.effNow s now) (.Upward (.Transport proto dg)) := by assumption) :
    TcpLayerTopJoin.ArriveWithWaits mem laws config key cookieKey deviceMtu s l h now (.Upward (.Transport proto dg)) := by
  obtain ⟨hwake_le, hwake_lt⟩ := hwake
  have rel : TcpTopRel mem laws config key cookieKey deviceMtu s l h := H.toRel
  obtain ⟨actualSrc, actualDst, actualNet, actualBytes, actualSy, traffic, _, addrRead, netRead,
    dataRead, synsRead, ceRead, _, _, _, _, _, _, _, _⟩ :=
    TcpLayerTopHandshakeArriveBase.arrive_transport_setup mem proto dg h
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
  obtain ⟨sg, hsg, _, _, hsg_fl, _, _, _, _, _⟩ :=
    TcpLayerTopCloseArriveUntaken.seg_of_spec decoded bytes offset
  have hign_sg : syn_ignored sg.flags sy net = ok false := by rw [hsg_fl]; exact hign
  obtain ⟨eff, s0, hstep_s, heq0, hroute⟩ :=
    TcpLayerTopHandshakeArriveDispatch.take_eq_take_general_of_phase1 now net bytes sy traffic decoded wireSeg rel
      (fun j rj hfj hsj => by
        rw [hfind] at hfj; obtain rfl := Option.some.inj (ok_inj hfj)
        obtain rfl := slot_row_eq hsj hslot
        rw [hss]; exact conn.State.noConfusion)
      (TcpLayerTopHandshakeArriveDispatch.dueAck_of_slot hfind hslot (by simp [hss]))
      hrec_raw hseg_hdr
  have heff_eq : eff = effNow s now := by
    have hs1 := TcpLayerStepClock.step_clock_eq mem s now
    rw [hstep_s] at hs1
    exact (Prod.mk.inj (ok_inj hs1)).1
  subst heff_eq
  have heff_clk : (effNow s now).val = (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now :=
    TcpLayerTopTimersReset.effNow_eq_clock now rel.clock_inv
  have hpublic : ∀ r final, TcpEffect.takeGeneral mem s0 net bytes sy traffic (effNow s now) deviceMtu = ok (r, final) →
      Tcp.arrive_ready mem s now (.Upward (.Transport proto dg)) = ok (.Done, final) :=
    fun r final htg => TcpLayerTopCloseArriveUntaken.arrive_ready_of_take mem s final now proto dg haddr hnet hbytes hsy ceRead
        rel.clock_inv.device_mtu_eq (hroute.trans htg) hunicast
  let clockEvents : List (CallsEv Msg) := if TcpLayerStepClock.clockAt now > s.clock then [.clockTick (TcpLayerStepClock.clockAt now).val] else []
  obtain ⟨cs, reads, rowsPlus, nb, due⟩ := H.witness
  have rows := rowsPlus.1
  have records := rowsPlus.2
  have four_s : HasFourTuple row.state := by rw [hss]; trivial
  obtain ⟨maxIss, unaIss, _, unaMax⟩ := unsent_synSent_send_eqs rows hslot hss notSent
  obtain ⟨_, last_s, _, _⟩ := TcpLayerTopHandshakeArriveDispatch.slot_tcb_inc rows hslot four_s
  have fresh_s := (rowsPlus.reads hslot last_s).syn_sent hss
  obtain ⟨_, sameRowsS, _, clockTimeS, steppedRel, steppedReads, steppedRows,
    steppedNB, steppedDue, atClock, onTimeClock⟩ :=
    TcpLayerTopTimersReset.step_clock_rel_with_reads now rel reads rows nb due
  have steppedRec : RecordsInv deviceMtu laws (TcpLayerStepClock.stepped s now) cs :=
    recordsInv_of_rows_eq records sameRowsS
  have hsteppedEq : TcpLayerStepClock.stepped s now = { s with clock := effNow s now } := by
    unfold TcpLayerStepClock.stepped effNow; split <;> rfl
  have heq0_stepped : TcpLayerTopHandshakeRowSpecs.TcpRowsEquiv mem s0
      (TcpLayerStepClock.stepped s now) := by
    rw [hsteppedEq]; exact heq0
  have s0Rel := TcpLayerTopHandshakeRowSpecs.tcpTopRel_of_rowsEquiv heq0_stepped steppedRel
  have s0RowsPlus : RowsInvPlus mem laws config key cookieKey deviceMtu s0 cs (l ++ clockEvents) :=
    TcpLayerTopHandshakeSynSentDuePlus.rowsInvPlus_of_rowsEquiv heq0_stepped
      ⟨steppedRows, steppedRec⟩
  have s0Rows := s0RowsPlus.1
  have s0NB := TcpLayerTopHandshakeSynSentDue.notBeforeInv_of_rowsEquiv heq0_stepped steppedNB
  have s0Due := TcpLayerTopHandshakeSynSentDue.dueInv_of_rowsEquiv heq0_stepped steppedDue
  have hs0_clk_eq : s0.clock = effNow s now :=
    heq0_stepped.2.2.2.2.2.2.2.2.2.2.2.1.trans (TcpLayerStepClock.stepped_clock s now)
  have hs0_clk : Tcp.step_clock mem s0 (effNow s now) = ok (effNow s now, s0) :=
    TcpLayerStepClock.step_clock_at_clock mem hs0_clk_eq
  have hs0_owed : s0.owed = s.owed := heq0_stepped.1.trans (by rw [hsteppedEq])
  have hs0_owed_len : s0.owed_len = s.owed_len := heq0_stepped.2.2.1.trans (by rw [hsteppedEq])
  have hrowsSame0 : SameRows mem s0.rows s.rows :=
    ⟨heq0_stepped.2.2.2.2.2.2.2.2.2.2.2.2.1.trans (by rw [sameRowsS]),
      fun j => (heq0_stepped.2.2.2.2.2.2.2.2.2.2.2.2.2.1 j).trans (by rw [sameRowsS])⟩
  have free := free.of_same_rows hrowsSame0 heq0.cookies heq0.cookieSentAt
  have hfind_s0 : Tcp.find_for mem s0 net decoded.fields.source_port decoded.fields.destination_port =
      ok (some slot) :=
    find_for_congr_ok mem hrowsSame0 net _ _ hfind
  have hslot_s0 : SlotSome mem s0 slot row := by
    obtain ⟨n, hn, hlt, hr⟩ := hslot
    exact ⟨n, hrowsSame0.1.trans hn, hlt, (hrowsSame0.2 slot).trans hr⟩
  have s0Inv := TcpLayerTopTimersTickSlot.slotInv_of_invs s0Rel.clock_inv s0Rel.host_queue
    s0Rows s0NB s0Due hslot_s0
  have wakeS0 : row.timers.wake.val ≤ s0.clock.val ∧ row.timers.wake.val < seq.FAR.val :=
    ⟨by rw [hs0_clk_eq, heff_clk]; exact hwake_le, hwake_lt⟩
  by_cases timeout : (row.user_timeout_at.val ≤ s0.clock.val ∧ row.user_timeout_at.val < seq.FAR.val) ∨
      TcpLayerTopTimersTickRow.idleUtAtFar row s0.clock
  · -- The user timeout ends the connection.
    obtain ⟨after, current, tickEvents, _, htick, hframe, currentSlot, stateCl, afterPlus, _, _, _, _, atTick,
      onTimeTick⟩ :=
      TcpLayerTopHandshakeOpening.opening_idle_close_tick s0Rel steppedReads s0RowsPlus s0NB s0Due hslot_s0
        (.inl hss) wakeS0 timeout
    have marker : row.retrans.first_handoff = .Deferred :=
      (TcpLayerTopHandshakeOpening.opening_timeout_waits s0RowsPlus s0NB
        hslot_s0 (.inl hss) timeout).resolve_left (by rw [unaMax]; exact Nat.lt_irrefl _)
    rw [hs0_clk_eq] at htick atTick onTimeTick
    rw [← clockTimeS] at atClock onTimeClock
    refine TcpLayerTopJoin.synSent_waits_redispatch currentSlot stateCl (hframe.count.trans hrowsSame0.1)
      (fun j other => (hframe.other j other).trans (hrowsSame0.2 j)) ?_
    exact TcpLayerTopRowsInvPlusArriveSynSent.finish_synSent_due_closed_plus (v6ev := v6ev)
      (events := clockEvents ++ tickEvents) rel prepare
      haddr hnet hbytes hdec hsg hsy ceRead hign hign_sg hunicast
      (fun noRst => synSent_unsent_deferred_controlOnly (proto := proto) H hslot hss notSent
        marker haddr hnet hbytes hdec hsg hfind noRst) four_s
      hs0_clk_eq hs0_owed hs0_owed_len s0Rows
      hfind_s0 hslot_s0 htick hframe currentSlot stateCl (hframe.clock.trans hs0_clk_eq) heff_clk
      (by simpa only [List.append_assoc] using afterPlus)
      (fun e he => (List.mem_append.mp he).elim (atClock e) (atTick e))
      (fun recoverable => by simpa only [List.append_assoc] using onTimeTick (onTimeClock recoverable)) hpublic
  obtain ⟨_, _, closed, after, _, _, htick_ex, _⟩ :=
    TcpLayerTopTimersTickRelCalm.tick_row_for_take_due_exists s0 s0.clock s0Inv hslot_s0
      (Or.inl wakeS0)
  have noIdle : TcpLayerTopTimersTickCalmIdle.IdleNoClose row s0.clock :=
    ⟨fun reached => timeout (.inl reached), fun far => timeout (.inr far),
      TcpLayerTopTimersTickRow.not_keepAliveAbortDue_of_slot_not_eligible s0NB hslot_s0
        (by simp [TcpEffect.KeepAliveEligible, show row.incarnation.state = .SynSent from hss])⟩
  have noTw : ¬ TcpLayerTopTimersTickReturnRun.TwDue row s0.clock :=
    fun tw => conn.State.noConfusion (hss.symm.trans tw.1)
  have noOrphan : TcpEffect.isFinWait2Due row s0.clock ≠ true :=
    TcpEffect.not_fin_wait_2_due_of_state (fun waiting => conn.State.noConfusion (hss.symm.trans waiting))
  by_cases retry : row.timers.retransmit.val ≤ s0.clock.val ∧
      row.timers.retransmit.val < seq.FAR.val
  · -- Deferred RTO expiry (`TickDeferredDue`).
    have defDue : TcpLayerTopTimersTickRtoOk.TickDeferredDue row s0.clock :=
      { time_wait_not_due := noTw, orphan_not_due := noOrphan, wake_due := wakeS0, idle_kept := noIdle,
        retransmit_due := retry,
        no_outstanding := by rw [unaMax]; exact Nat.lt_irrefl _,
        timer_unheld := fresh_s.hold_clear }
    obtain ⟨out, recPlus, r2Inst, marker⟩ :=
      unheld s0 after cs (l ++ clockEvents) h slot row closed s0Rel steppedReads s0RowsPlus s0NB
        s0Due hslot_s0 defDue htick_ex
    obtain ⟨tickEvents, _, relAfter, atTick, _, cs', readsAfter, rowsPlusAfter, nbAfter, dueAfter,
      _, onTimeTick⟩ := recPlus
    let events : List (CallsEv Msg) := clockEvents ++ tickEvents
    have hAt : (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).At (effNow s now).val events := by
      rw [← clockTimeS] at atClock
      rw [hs0_clk_eq] at atTick
      intro e he t ht
      rcases List.mem_append.mp he with h1 | h2
      · exact atClock e h1 t ht
      · exact atTick e h2 t ht
    have hOT : OnTime (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)) l events
        (effNow s now).val (effNow s now).val := by
      rw [← clockTimeS] at onTimeClock
      rw [hs0_clk_eq] at onTimeTick
      intro hrec
      simpa only [events, List.append_assoc] using onTimeTick (onTimeClock hrec)
    have hPlus_after : TcpTopInvPlus mem laws config key cookieKey deviceMtu after (l ++ events) h := by
      simpa only [events, List.append_assoc] using
        (⟨relAfter.kept, relAfter.clock_inv, relAfter.host_queue,
          ⟨cs', readsAfter, rowsPlusAfter, nbAfter, dueAfter⟩,
          relAfter.only_logged, relAfter.opened⟩ :
          TcpTopInvPlus mem laws config key cookieKey deviceMtu after ((l ++ clockEvents) ++ tickEvents) h)
    have hRel_after : TcpTopRel mem laws config key cookieKey deviceMtu after (l ++ events) h := hPlus_after.toRel
    by_cases hit : TcpLayerTopTimersTickRtoShape.RtoR2Hit row s0.clock
    · cases r2Inst hit with
      | closed currentSlot stateCl =>
        obtain ⟨_, _, _, _, hframe, _⟩ := out
        have hafter_clk : after.clock = effNow s now := hframe.clock.trans hs0_clk_eq
        have htick_true : Tcp.tick_row_for_take mem s0 slot (effNow s now) = ok (true, after) := by
          rw [← hs0_clk_eq]; exact htick_ex
        refine TcpLayerTopJoin.synSent_waits_redispatch currentSlot stateCl (hframe.count.trans hrowsSame0.1)
          (fun j other => (hframe.other j other).trans (hrowsSame0.2 j)) ?_
        exact TcpLayerTopRowsInvPlusArriveSynSent.finish_synSent_due_closed_plus (v6ev := v6ev) rel prepare
          haddr hnet hbytes hdec hsg hsy ceRead hign hign_sg hunicast
          (fun noRst => synSent_unsent_deferred_controlOnly (proto := proto) H hslot hss notSent
            marker haddr hnet hbytes hdec hsg hfind noRst) (by rw [hss]; trivial)
          hs0_clk_eq hs0_owed hs0_owed_len s0Rows
          hfind_s0 hslot_s0 htick_true hframe currentSlot stateCl hafter_clk heff_clk hPlus_after
          hAt hOT hpublic
      | listen _ _ _ _ _ _ passive _ =>
        rw [fresh_s.active] at passive; cases passive
    · obtain ⟨hclF, hafter_clk0, current, hslot_after, hss1, hnowEq0, hsendEq, hendsEq,
          hnotWake0, htwFar1⟩ :=
        TcpLayerTopHandshakeOpening.opening_after_deferred_retry s0Rel s0Rows s0NB s0Due hslot_s0 (.inl hss)
          (.inl defDue) hit htick_ex out rowsPlusAfter nbAfter
      rw [hss] at hss1
      subst hclF
      obtain ⟨_, _, _, _, hframe, _⟩ := out
      have hafter_clk : after.clock = effNow s now := hafter_clk0.trans hs0_clk_eq
      have hnowEq : current.now = effNow s now := hnowEq0.trans hs0_clk_eq
      have htick_false : Tcp.tick_row_for_take mem s0 slot (effNow s now) = ok (false, after) := by
        rw [← hs0_clk_eq]; exact htick_ex
      refine TcpLayerTopJoin.synSent_waits_retained H haddr hnet hbytes hdec hunicast hfind hslot hss
        (TcpLayerTopJoin.tick_run_of_slots laws hslot_s0 hslot_after htick_false) hss1 ?_
      have hRows_after : RowsInv mem laws config key cookieKey deviceMtu after cs' (l ++ events) := by
        simpa only [events, List.append_assoc] using rowsPlusAfter.1
      have hfour1 : HasFourTuple current.state := by rw [hss1]; trivial
      have hfind_after := TcpLayerTopHandshakeSynSentDue.find_for_after_same_ends hRows_after
        hslot_s0 four_s hslot_after hfour1 hendsEq hfind_s0
      have hnotEst : current.state ≠ .Established := by rw [hss1]; exact conn.State.noConfusion
      have hneCl : current.state ≠ .Closed := by rw [hss1]; exact conn.State.noConfusion
      have hnotWakeVal : ¬ (current.timers.wake.val ≤ (effNow s now).val ∧
          current.timers.wake.val < seq.FAR.val) :=
        fun hw => hnotWake0 ⟨by rw [hs0_clk_eq]; exact hw.1, hw.2⟩
      have hnotFar : ¬ (effNow s now = seq.FAR ∧ current.incarnation.tw_at_far = true) :=
        fun hf => by rw [htwFar1] at hf; cases hf.2
      have hclkAfter :
          (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock (l ++ events) (effNow s now) =
          (effNow s now).val := by
        unfold Rfc.clock
        rw [← hRel_after.clock_inv.clock_eq, hafter_clk]; clock_max
      have hnotWakeAfter :
          ¬ (current.timers.wake.val ≤
              (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock (l ++ events) (effNow s now) ∧
            current.timers.wake < seq.FAR) := by
        rw [hclkAfter]
        exact fun hw => hnotWake0 ⟨by rw [hs0_clk_eq]; exact hw.1, hw.2⟩
      have hnotSent1 : current.send.max.val ≤ current.send.iss.val := by
        rw [hsendEq]; exact notSent
      have hlenEq : after.owed_len = s.owed_len := hframe.owed_len.trans hs0_owed_len
      by_cases rst : ((sg.flags &&& arrive.RST) != 0#u8) = true
      · have rstDec : ((decoded.fields.flags &&& arrive.RST) != 0#u8) = true := by
          rw [← hsg_fl]; exact rst
        let hasFin := ((decoded.fields.flags.val &&& arrive.FIN.val) != 0)
        have htarg_after : TargetsRow mem after (.Upward (.Transport proto dg)) slot current hasFin :=
          ⟨proto, dg, src, dst, net, bytes, decoded, sy, rfl, haddr, hnet, hbytes, hdec,
            hsy, hign, hfind_after, hslot_after, rfl⟩
        have invalidAck1 (ack : U64) :
            ((ack <= current.send.iss) || (ack > current.send.max)) = true := by
          apply Bool.or_eq_true_iff.mpr
          by_cases below : ack.val ≤ current.send.iss.val
          · exact Or.inl (decide_eq_true below)
          · exact Or.inr (decide_eq_true (show current.send.max.val < ack.val by omega))
        have htaken : TcpLayerTopRowsInvPlusArriveSynSent.TakenArriveOblPlus mem laws config key cookieKey deviceMtu
            after (l ++ events) h (effNow s now) (.Upward (.Transport proto dg)) := by
          refine TcpLayerTopRowsInvPlusArriveSynSent.arrive_synSent_quiet_taken_plus hPlus_after
            htarg_after hss1 (Or.inr (Or.inr rfl)) hnotWakeAfter ?_
          intro _ dg' _ _ _ _ decoded' transport addresses' network' datagram' decode'
          have sameDatagram : dg' = dg := by cases transport; rfl
          subst dg'
          rw [haddr] at addresses'; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj addresses')
          rw [hnet] at network'; obtain rfl := Option.some.inj (ok_inj network')
          rw [hbytes] at datagram'; obtain rfl := ok_inj datagram'
          rw [hdec] at decode'
          have sameDecode : decoded = decoded' := by cases ok_inj decode'; rfl
          subst decoded'
          exact ⟨.inr rstDec, fun _ ack _ => by rw [invalidAck1 ack, Bool.true_or, rstDec]⟩
        exact TcpLayerTopRowsInvPlusArriveSynSent.arriveOblPlus_of_open_tick_taken hs0_clk hafter_clk
          heff_clk haddr hnet hunicast hbytes hdec hsg hsy ceRead hign_sg hrec_raw hseg_hdr
          hfind_s0 htick_false hfind_after hslot_after hnotEst hneCl hnotWakeVal hnotFar hnowEq
          hPlus_after hAt hOT hpublic htaken
      · have noRst := Bool.eq_false_iff.mpr rst
        by_cases hpos_s : 0 < s.owed_len.val
        · have hobl := arrive_synSent_unsent_quiet_plus (proto := proto) hPlus_after
            (prepareAfter hPlus_after)
            haddr hnet hbytes hdec hunicast hsy hign hfind_after hslot_after hss1
            hnotSent1 hnotWakeAfter
          have hctrl := synSent_unsent_deferred_controlOnly (proto := proto) H hslot hss notSent
            marker haddr hnet hbytes hdec hsg hfind noRst
          exact TcpLayerTopRowsInvPlusArriveSynSent.arriveOblPlus_of_open_tick_owed_pos hpos_s prepare hctrl hs0_clk hafter_clk
            heff_clk haddr hnet hunicast hbytes hdec hsg hsy ceRead hign_sg hrec_raw hseg_hdr
            hfind_s0 htick_false hfind_after hslot_after hnotEst hneCl hnotWakeVal hnotFar hnowEq
            hPlus_after hAt hOT hpublic hobl
        · have hroom_after : after.owed_len.val < ((owedLaw laws).view after.owed).length := by
            rw [hlenEq]; have := hRel_after.clock_inv.owed_cap_pos; omega
          have htaken := arrive_synSent_unsent_quiet_taken_of_room (proto := proto) hPlus_after
            hroom_after haddr hnet hbytes hdec hsy hign hfind_after hslot_after hss1 hnotSent1
            hnotWakeAfter
          exact TcpLayerTopRowsInvPlusArriveSynSent.arriveOblPlus_of_open_tick_taken hs0_clk hafter_clk
            heff_clk haddr hnet hunicast hbytes hdec hsg hsy ceRead hign_sg hrec_raw hseg_hdr
            hfind_s0 htick_false hfind_after hslot_after hnotEst hneCl hnotWakeVal hnotFar hnowEq
            hPlus_after hAt hOT hpublic htaken
  · -- Calm tick (`¬ retry`): stays `.SynSent` with `[]` tick events.
    have hcalm : TcpLayerTopTimersTickCalm.TickCalm
        { row with now := if s0.clock > row.now then s0.clock else row.now } s0.clock :=
      { timeWait := noTw, timers := fun _ => ⟨noIdle.1, noIdle.2.1, noIdle.2.2, retry⟩, orphan := noOrphan,
        quiet := fun _ _ probe => Nat.ne_of_lt probe.2.2.1 (congrArg UScalar.val unaIss.symm) }
    obtain ⟨out, kept, rowsPlusAfter, nbAfter, dueAfter⟩ :=
      TcpLayerTopRowsInvPlusPrepare.tick_row_out_calm_plus s0Rel steppedReads s0RowsPlus s0NB
        s0Due rfl hslot_s0 (Or.inl wakeS0) hcalm htick_ex
    have calmFields : ∀ {cur : conn.Conn Bf Rn},
        output.Conn.tick mem.coreconvertAsRefSelf_BufferSliceU8Inst
          mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
          mem.coreconvertAsMutSelf_RunsSliceRunInst row s0.clock = ok cur →
        cur.now = s0.clock ∧ cur.send = row.send ∧ cur.ends = row.ends ∧
        (cur.settings = row.settings ∧ cur.send_cold = row.send_cold ∧
          cur.incarnation.agreed = row.incarnation.agreed) ∧
        TcpEffect.TimeoutReadsKept row cur s0.clock.val ∧
        ¬ (cur.timers.retransmit.val ≤ s0.clock.val ∧
          cur.timers.retransmit.val < seq.FAR.val) := by
      intro cur runCur
      obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10⟩ :=
        TcpLayerTopTimersTickCloseRow.tick_premises s0Inv four_s
      have hnowB : (if row.now.val < s0.clock.val then s0.clock else row.now) = s0.clock := by
        have := s0Inv.row_now_le
        split <;> [rfl; exact UScalar.eq_of_val_eq (by omega)]
      have hspecT := TcpLayerTopTimersTickRto.output_tick_spec
        mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
        row s0.clock p1 p2 p3 p4 p5 p6 p7 p8 p9 p10
      dsimp only at hspecT; rw [hnowB] at hspecT
      obtain ⟨row', htickT, _, _, hwakeS⟩ := hspecT
      obtain rfl := ok_inj (runCur.symm.trans htickT)
      obtain ⟨clI, rowI, hidl, _, hcf⟩ := hwakeS.2
        ⟨TcpEffect.tickWakeDue_iff.mpr (Or.inl wakeS0), noTw, noOrphan⟩
      obtain ⟨rI', hI'⟩ := TcpLayerTopTimersTickCalmIdle.idle_due_kept_of
        mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
        ({ ({ row with now := s0.clock } : conn.Conn Bf Rn) with owes := true } : conn.Conn Bf Rn)
        s0.clock p1 p10 noIdle
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj (hidl.symm.trans hI'))
      obtain ⟨hk, _⟩ := TcpLayerTopTimersTickCalmIdle.idle_due_kept
        mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
        ({ ({ row with now := s0.clock } : conn.Conn Bf Rn) with owes := true } : conn.Conn Bf Rn)
        rowI s0.clock p1 p10 hI'
      have idleFields := TcpLayerTopTimersTickCalmIdle.idleKept_fields hk
      have f3 := idleFields.ends
      have f10 := idleFields.send
      have f14 := idleFields.now
      have f15 := idleFields.timers_retransmit
      have idleKeep : rowI.settings = row.settings ∧ rowI.send_cold = row.send_cold ∧
          rowI.incarnation.agreed = row.incarnation.agreed := by
        rcases hk with rfl | ⟨r1, _, rfl, rearmed⟩
        · exact ⟨rfl, rfl, rfl⟩
        · rcases rearmed.row_change with rfl | ⟨_, _, ⟨⟩ | ⟨⟩ | ⟨⟩⟩ <;> exact ⟨rfl, rfl, rfl⟩
      obtain ⟨row2, hstep, _, _, _, _, _, _, _, htail⟩ := hcf rfl
      have hnoRtoI : ¬ (rowI.timers.retransmit.val ≤ s0.clock.val ∧
          rowI.timers.retransmit.val < seq.FAR.val) := by rw [f15]; exact retry
      have hrow2Eq : row2 = rowI := by
        rw [ite_eq_right hnoRtoI] at hstep
        exact hstep
      subst row2
      have reads := TcpLayerTopHandshakeOpening.idleKept_timeoutReads (at_ := s0.clock.val) hk
      have quiet : rowI.send.una.val ≤ rowI.send.iss.val := by rw [f10]; exact (congrArg UScalar.val unaIss).le
      rw [htail.1 fun _ => TcpEffect.probing_of_una_le_iss quiet]
      exact ⟨f14, f10, f3, idleKeep, ⟨reads.reads, reads.idle, reads.resend⟩, hnoRtoI⟩
    obtain ⟨hclF, hafter_clk0, current, hslot_after, hss1, hnowEq0, hsendEq, hendsEq,
        ⟨hsetEq, hscEq, hagreedEq⟩, hnotWake0, htwFar1⟩ :=
      TcpLayerTopHandshakeOpening.opening_after_tick
        (extra := fun cur => cur.settings = row.settings ∧ cur.send_cold = row.send_cold ∧
          cur.incarnation.agreed = row.incarnation.agreed)
        (events := []) s0Rel s0Rows s0NB s0Due hslot_s0 (.inl hss) wakeS0 noIdle.1 calmFields htick_ex out
        (by simpa only [List.append_nil] using rowsPlusAfter)
        (by simpa only [List.append_nil] using nbAfter)
    rw [hss] at hss1
    subst hclF
    obtain ⟨_, _, _, _, hframe, _⟩ := out
    have hafter_clk : after.clock = effNow s now := hafter_clk0.trans hs0_clk_eq
    have hnowEq : current.now = effNow s now := hnowEq0.trans hs0_clk_eq
    have htick_false : Tcp.tick_row_for_take mem s0 slot (effNow s now) = ok (false, after) := by
      rw [← hs0_clk_eq]; exact htick_ex
    refine TcpLayerTopJoin.synSent_waits_retained H haddr hnet hbytes hdec hunicast hfind hslot hss
      (TcpLayerTopJoin.tick_run_of_slots laws hslot_s0 hslot_after htick_false) hss1 ?_
    have hPlus_after : TcpTopInvPlus mem laws config key cookieKey deviceMtu after (l ++ clockEvents) h :=
      ⟨kept.kept, kept.clock_inv, kept.host_queue,
        ⟨cs, steppedReads, rowsPlusAfter, nbAfter, dueAfter⟩,
        kept.only_logged, kept.opened⟩
    have hRel_after : TcpTopRel mem laws config key cookieKey deviceMtu after (l ++ clockEvents) h := hPlus_after.toRel
    have hAt : (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).At (effNow s now).val clockEvents := by
      rw [← clockTimeS] at atClock; exact atClock
    have hOT : OnTime (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)) l clockEvents
        (effNow s now).val (effNow s now).val := by
      rw [← clockTimeS] at onTimeClock; exact onTimeClock
    have hfour1 : HasFourTuple current.state := by rw [hss1]; trivial
    have hfind_after := TcpLayerTopHandshakeSynSentDue.find_for_after_same_ends rowsPlusAfter.1
      hslot_s0 four_s hslot_after hfour1 hendsEq hfind_s0
    have hnotEst : current.state ≠ .Established := by rw [hss1]; exact conn.State.noConfusion
    have hneCl : current.state ≠ .Closed := by rw [hss1]; exact conn.State.noConfusion
    have hnotWakeVal : ¬ (current.timers.wake.val ≤ (effNow s now).val ∧
        current.timers.wake.val < seq.FAR.val) :=
      fun hw => hnotWake0 ⟨by rw [hs0_clk_eq]; exact hw.1, hw.2⟩
    have hnotFar : ¬ (effNow s now = seq.FAR ∧ current.incarnation.tw_at_far = true) :=
      fun hf => by rw [htwFar1] at hf; cases hf.2
    have hclkAfter :
        (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock (l ++ clockEvents) (effNow s now) =
        (effNow s now).val := by
      unfold Rfc.clock
      rw [← hRel_after.clock_inv.clock_eq, hafter_clk]; clock_max
    have hnotWakeAfter :
        ¬ (current.timers.wake.val ≤
            (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock (l ++ clockEvents) (effNow s now) ∧
          current.timers.wake < seq.FAR) := by
      rw [hclkAfter]
      exact fun hw => hnotWake0 ⟨by rw [hs0_clk_eq]; exact hw.1, hw.2⟩
    have hnotSent1 : current.send.max.val ≤ current.send.iss.val := by
      rw [hsendEq]; exact notSent
    have hlenEq : after.owed_len = s.owed_len := hframe.owed_len.trans hs0_owed_len
    by_cases hpos_s : 0 < s.owed_len.val
    · let hasFin := ((decoded.fields.flags.val &&& arrive.FIN.val) != 0)
      have htarg_after : TargetsRow mem after (.Upward (.Transport proto dg)) slot current hasFin :=
        ⟨proto, dg, src, dst, net, bytes, decoded, sy, rfl, haddr, hnet, hbytes, hdec,
          hsy, hign, hfind_after, hslot_after, rfl⟩
      have sameDecoded : ∀ {P : fictionet_proto_tcp.segment.Decoded → Prop}, P decoded →
          ∀ {proto' dg' src' dst' net' bytes' decoded'},
          (.Upward (.Transport proto dg) : Bl) = .Upward (.Transport proto' dg') →
          fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg' = ok (src', dst') →
          network_of src' dst' = ok (some net') →
          fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg' = ok bytes' →
          fictionet_proto_tcp.segment.decode_received net' bytes' = ok (.Ok decoded') →
          P decoded' := by
        intro P hp _ dg' _ _ _ _ decoded' transport addresses' network' datagram' decode'
        have sameDatagram : dg' = dg := by cases transport; rfl
        subst dg'
        rw [haddr] at addresses'; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj addresses')
        rw [hnet] at network'; obtain rfl := Option.some.inj (ok_inj network')
        rw [hbytes] at datagram'; obtain rfl := ok_inj datagram'
        rw [hdec] at decode'
        have sameDecode : decoded = decoded' := by cases ok_inj decode'; rfl
        subst decoded'
        exact hp
      have invalidAck1 (ack : U64) :
          ((ack <= current.send.iss) || (ack > current.send.max)) = true := by
        apply Bool.or_eq_true_iff.mpr
        by_cases below : ack.val ≤ current.send.iss.val
        · exact Or.inl (decide_eq_true below)
        · exact Or.inr (decide_eq_true (show current.send.max.val < ack.val by omega))
      by_cases rst : ((decoded.fields.flags &&& arrive.RST) != 0#u8) = true
      · have htaken := TcpLayerTopRowsInvPlusArriveSynSent.arrive_synSent_quiet_taken_plus
          hPlus_after htarg_after hss1 (Or.inr (Or.inr rfl)) hnotWakeAfter
          (sameDecoded (P := fun dec =>
            SynSentQuietOutcome laws after
              ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock (l ++ clockEvents) (effNow s now))
              current
              dec.fields.flags dec.fields.acknowledgment (decodedStamps dec) .dropSilent)
            ⟨.inr rst, fun _ ack _ => by rw [invalidAck1 ack, Bool.true_or, rst]⟩)
        exact TcpLayerTopRowsInvPlusArriveSynSent.arriveOblPlus_of_open_tick_taken hs0_clk hafter_clk
          heff_clk haddr hnet hunicast hbytes hdec hsg hsy ceRead hign_sg hrec_raw hseg_hdr
          hfind_s0 htick_false hfind_after hslot_after hnotEst hneCl hnotWakeVal hnotFar hnowEq
          hPlus_after hAt hOT hpublic htaken
      have noRst := Bool.eq_false_iff.mpr rst
      by_cases ack : ((decoded.fields.flags &&& arrive.ACK) != 0#u8) = true
      · have hobl := arrive_synSent_unsent_quiet_plus (proto := proto) hPlus_after
          (prepareAfter hPlus_after)
          haddr hnet hbytes hdec hunicast hsy hign hfind_after hslot_after hss1
          hnotSent1 hnotWakeAfter
        have hctrl := TcpLayerTopHandshakeSynSentCompose.synSent_unsent_ack_controlOnly
          (proto := proto) rel hslot hss notSent haddr hnet hbytes hdec hsg hfind
          (by rw [hsg_fl]; exact noRst) (by rw [hsg_fl]; exact ack)
        exact TcpLayerTopRowsInvPlusArriveSynSent.arriveOblPlus_of_open_tick_owed_pos hpos_s prepare hctrl hs0_clk hafter_clk
          heff_clk haddr hnet hunicast hbytes hdec hsg hsy ceRead hign_sg hrec_raw hseg_hdr
          hfind_s0 htick_false hfind_after hslot_after hnotEst hneCl hnotWakeVal hnotFar hnowEq
          hPlus_after hAt hOT hpublic hobl
      have noAck := Bool.eq_false_iff.mpr ack
      by_cases syn : ((decoded.fields.flags &&& arrive.SYN) != 0#u8) = true
      · obtain ⟨v, mssRow⟩ := TcpLayerTopHandshakeSynSentProcess.send_mss_for_total
          mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
          mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
          row decoded.options.mss (core.option.Option.is_some decoded.options.timestamps)
        obtain ⟨vCur, mssCur⟩ := TcpLayerTopHandshakeSynSentProcess.send_mss_for_total
          mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
          mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
          current decoded.options.mss (core.option.Option.is_some decoded.options.timestamps)
        have vEq : vCur = v := by
          have valR := TcpLayerTier1.send_mss_for_val _ _ _ _ row decoded.options.mss _ v mssRow
          have valC := TcpLayerTier1.send_mss_for_val _ _ _ _ current decoded.options.mss _ vCur mssCur
          have endsC : current.incarnation.ends = row.incarnation.ends := hendsEq
          have scC : current.incarnation.send_cold = row.incarnation.send_cold := hscEq
          have offerC : TcpLayerUser.connSynTimestampOffer current =
              TcpLayerUser.connSynTimestampOffer row := by
            unfold TcpLayerUser.connSynTimestampOffer conn.Conn.offer_timestamps
            rw [hscEq, hsetEq]
          exact UScalar.eq_of_val_eq (by rw [valC, valR, endsC, scC, offerC, hagreedEq])
        rw [vEq] at mssCur
        by_cases zero : v = 0#u64
        · subst zero
          have hobl := arrive_synSent_unsent_quiet_plus (proto := proto) hPlus_after
            (prepareAfter hPlus_after)
            haddr hnet hbytes hdec hunicast hsy hign hfind_after hslot_after hss1
            hnotSent1 hnotWakeAfter
          have hctrl := synSent_unsent_zeroMss_controlOnly (proto := proto) H hslot hss notSent
            haddr hnet hbytes hdec hsg hfind
            (by rw [hsg_fl]; exact noAck) (by rw [hsg_fl]; exact noRst) (by rw [hsg_fl]; exact syn)
            mssRow
          exact TcpLayerTopRowsInvPlusArriveSynSent.arriveOblPlus_of_open_tick_owed_pos hpos_s prepare hctrl hs0_clk hafter_clk
            heff_clk haddr hnet hunicast hbytes hdec hsg hsy ceRead hign_sg hrec_raw hseg_hdr
            hfind_s0 htick_false hfind_after hslot_after hnotEst hneCl hnotWakeVal hnotFar hnowEq
            hPlus_after hAt hOT hpublic hobl
        · have htaken := arrive_synSent_unsent_crossing_taken hPlus_after htarg_after
            hss1 hnotSent1 hnotWakeAfter (sameDecoded ⟨noAck, noRst, syn, v, mssCur, zero⟩)
          exact TcpLayerTopRowsInvPlusArriveSynSent.arriveOblPlus_of_open_tick_taken hs0_clk hafter_clk
            heff_clk haddr hnet hunicast hbytes hdec hsg hsy ceRead hign_sg hrec_raw hseg_hdr
            hfind_s0 htick_false hfind_after hslot_after hnotEst hneCl hnotWakeVal hnotFar hnowEq
            hPlus_after hAt hOT hpublic htaken
      · have htaken := TcpLayerTopRowsInvPlusArriveSynSent.arrive_synSent_quiet_taken_plus
          hPlus_after htarg_after hss1 (Or.inr (Or.inr rfl)) hnotWakeAfter
          (sameDecoded (P := fun dec =>
            SynSentQuietOutcome laws after
              ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock (l ++ clockEvents) (effNow s now))
              current
              dec.fields.flags dec.fields.acknowledgment (decodedStamps dec) .dropSilent)
            ⟨.inl (Bool.eq_false_iff.mpr syn), fun ackSet => absurd ackSet ack⟩)
        exact TcpLayerTopRowsInvPlusArriveSynSent.arriveOblPlus_of_open_tick_taken hs0_clk hafter_clk
          heff_clk haddr hnet hunicast hbytes hdec hsg hsy ceRead hign_sg hrec_raw hseg_hdr
          hfind_s0 htick_false hfind_after hslot_after hnotEst hneCl hnotWakeVal hnotFar hnowEq
          hPlus_after hAt hOT hpublic htaken
    · have hroom_after : after.owed_len.val < ((owedLaw laws).view after.owed).length := by
        rw [hlenEq]; have := hRel_after.clock_inv.owed_cap_pos; omega
      have htaken := arrive_synSent_unsent_quiet_taken_of_room (proto := proto) hPlus_after
        hroom_after haddr hnet hbytes hdec hsy hign hfind_after hslot_after hss1 hnotSent1
        hnotWakeAfter
      exact TcpLayerTopRowsInvPlusArriveSynSent.arriveOblPlus_of_open_tick_taken hs0_clk hafter_clk
        heff_clk haddr hnet hunicast hbytes hdec hsg hsy ceRead hign_sg hrec_raw hseg_hdr
        hfind_s0 htick_false hfind_after hslot_after hnotEst hneCl hnotWakeVal hnotFar hnowEq
        hPlus_after hAt hOT hpublic htaken

/-- **Full unsent `SYN-SENT` arrival dispatcher (`send.max ≤ send.iss`) over
`TcpTopInvPlus`,** covering both due-timer and quiet unsent `SYN-SENT` rows. -/
theorem arrive_synSent_unsent_plus
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : TcpHostConfig} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64}
    (H : TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h)
    (prepare : 0 < s.owed_len.val → OwesReply mem s now)
    (prepareAfter : ∀ {after : Tcp M Bf Rn Rw Ow} {l' : List (CallsEv Msg)},
      TcpTopInvPlus mem laws config key cookieKey deviceMtu after l' h →
      0 < after.owed_len.val → OwesReply mem after (effNow s now))
    (unheld : TcpLayerTopRowsInvPlusPrepare.SelectedDeferredTickReceiptPlus laws config key cookieKey deviceMtu
      TcpLayerTopTimersTickRtoOk.TickDeferredDue) :
    ∀ (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
      (src dst : fictionet_core.addresses.Address) (net : fictionet_proto_tcp.segment.Network)
      (bytes : Slice U8) (decoded : fictionet_proto_tcp.segment.Decoded)
      (sy : Syns) (slot : Usize) (row : conn.Conn Bf Rn),
      fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst) →
      network_of src dst = ok (some net) →
      fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes →
      fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded) →
      ((match dg.delivery with | .Unicast => false | _ => true) ||
        (TcpLayerTopHandshakeArriveBase.netSwap (TcpLayerTopHandshakeArriveBase.netOf net)).localGroup) = false →
      syns_of dg = ok sy →
      syn_ignored decoded.fields.flags sy net = ok false →
      Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port =
        ok (some slot) →
      SlotSome mem s slot row → row.state = .SynSent →
      row.send.max.val ≤ row.send.iss.val →
      TcpEffect.V6Device net deviceMtu →
      FreeToTick mem s (TcpLayerStepClock.effNow s now) (.Upward (.Transport proto dg)) →
      TcpLayerTopJoin.ArriveWithWaits mem laws config key cookieKey deviceMtu s l h now (.Upward (.Transport proto dg)) := by
  intro proto dg src dst net bytes decoded sy slot row addresses network datagram decode unicast
    syns admitted find selected state notSent v6ev free
  by_cases due : row.timers.wake.val ≤ (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now ∧
      row.timers.wake < seq.FAR
  · exact arrive_synSent_unsent_due_plus (v6ev := v6ev) H prepare prepareAfter unheld addresses network
      datagram decode unicast syns admitted find selected state notSent due
  · obtain ⟨_, tick, kept⟩ := TcpLayerTopJoin.synSent_quiet_tick H selected state due
    exact TcpLayerTopJoin.synSent_waits_retained H addresses network datagram decode unicast find selected state tick kept
      (arrive_synSent_unsent_quiet_plus H prepare addresses network datagram decode
        unicast syns admitted find selected state notSent due)

end TcpLayerTopHandshakeSynSentPlusJoin

#print axioms TcpLayerTopHandshakeSynSentPlusJoin.arrive_synSent_unsent_plus
