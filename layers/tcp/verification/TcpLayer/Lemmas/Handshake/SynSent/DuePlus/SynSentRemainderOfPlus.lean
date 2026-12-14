import RfcFormTcpReading
import TcpLayer.Lemmas.Handshake.Cookie.Stash.Route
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
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Assembly.Phase3Close
import TcpLayer.Lemmas.Calls.TakeSegSpec
import TcpLayer.Lemmas.Close.Arrive.Tw.Listener.ListenerDispatch
import TcpLayer.Lemmas.Close.Arrive.Untaken.Be32HdrPortsFlags
import TcpLayer.Lemmas.Close.Arrive.Untaken.TakeWithCePhase3ToGeneralReceived
import TcpLayer.Lemmas.Frame.Host
import TcpLayer.Lemmas.Frame.Reads.KeptTo
import TcpLayer.Lemmas.Handshake.Arrive.Base.ArriveTransportGroup
import TcpLayer.Lemmas.Handshake.Arrive.Base.TakesArriveOfTakeWithCe
import TcpLayer.Lemmas.Handshake.Host.Specs.CallOpenActiveRefusedListen
import TcpLayer.Lemmas.Handshake.RowSpecs.CallSetRefused
import TcpLayer.Lemmas.Handshake.RowSpecs.SettingPreservesArmAfterSettle
import TcpLayer.Lemmas.Handshake.SynSent.Due.DueClosedCase
import TcpLayer.Lemmas.Handshake.SynSent.Due.OpenTickObl
import TcpLayer.Lemmas.Handshake.SynSent.Due.QuietTaken
import TcpLayer.Lemmas.Handshake.SynSent.Due.SynSentSentControlOnly
import TcpLayer.Lemmas.Handshake.SynSent.DuePlus.RowsInvPlusOfRowsEquiv
import TcpLayer.Lemmas.Handshake.SynSent.Folded.ArriveSynSentQuietOfStampsOff
import TcpLayer.Lemmas.Handshake.SynSent.Folded.ConnectedSynSentOfRemainder
import TcpLayer.Lemmas.Host.SendOfOwedOk
import TcpLayer.Lemmas.Row.Reads.OpenedPassiveOfListen
import TcpLayer.Lemmas.Row.Recovery.Received
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.RowsInvPlus.Timers.TickRowOutReturnListenWithTimingPlus
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Reset.OweWithResetExact
import TcpLayer.Lemmas.Timers.Reset.PopOwedRelCore
import TcpLayer.Lemmas.Timers.Tick.Calm
import TcpLayer.Lemmas.Timers.Tick.Calm.Idle
import TcpLayer.Lemmas.Timers.Tick.Frame
import TcpLayer.Lemmas.Timers.Tick.Rel.Out
import TcpLayer.Lemmas.Timers.Tick.Return.Run
import TcpLayer.Lemmas.Timers.Tick.Rto.Ok.IdleBoundsBackoff
import TcpLayer.Lemmas.Timers.Tick.Rto.Shape.TickRtoShape
import TcpLayer.Lemmas.Timers.Tick.Rto.Shape.TickUnheldRetransmitShape
import TcpLayer.Lemmas.Timers.Tick.Slot
import TcpLayer.Effect.Tcp.TickRowForTake
import TcpLayer.Effect.Seq.Constants
import TcpLayer.Lemmas.Cookie.Tag
import TcpLayer.Lemmas.Handshake.SynSent.DuePlus.SynSentDueTickPlus

/-! # `SynSentRemainder` from `TcpTopInvPlus`

`SynSentDuePlusInputs` names the post-tick continuations; `arrive_synSent_due_sent_plus`
and `synSent_due_arrive_plus` meet `ArriveObl` for a due `SYN-SENT` row over
`TcpTopInvPlus`, and `synSentRemainder_of_plus` discharges
`TcpLayerTopHandshakeSynSentProcess.SynSentRemainder`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly TcpLayerTopHandshakeArriveBase
open TcpLayerTopHandshakeSynSentFolded
open TcpLayerTopHandshakeSynSentDue
open TcpLayerTopCloseArriveCommon TcpLayerTopCloseArriveUntaken
open TcpLayerTopHandshakeRowSpecs (TcpRowsEquiv tcpTopRel_of_rowsEquiv)
open TcpLayerTopTimersTickRelOut (TickFrame)
open TcpLayerStepClock (effNow stepped stepped_clock step_clock_eq)
open TcpLayerTopRowRecovery (RowRecovery)
open TcpLayerTopRowReads (RowReads SynSentFresh OurSynIss)
open TcpLayerTopRowPath (RowPathCong)
open TcpLayerTopRowSack (RowSackCong)
open TcpLayerTopRowsInvPlus
open TcpLayerTopRowsInvPlusSteps
open TcpLayerTopRowsInvPlusTimers
open TcpLayerTopFrame
open TcpLayerTopTimersTickCloseLog (closeEv)
open TcpLayerTopTimersTickRtoCond
open TcpLayerTopTimersTickRtoRmiLog
open TcpLayerTopTimersTickRtoRmiQuiet
open TcpLayerTopTimersTickRtoShape
open TcpLayerTopTimersTickRtoOk
open TcpLayerAcceptable (lift_seq_spec ok_of_spec)
open TcpLayerArrive (ok_inj)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeSynSentDuePlus

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type}

private theorem quiet_synSent_partition
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {s : Tcp M Bf Rn Rw Ow} {row : conn.Conn Bf Rn}
    {time : Nat} {flags : U8} {wireAck : U32} {stamps : Option (U32 × U32)}
    (sent : row.send.iss.val < row.send.max.val)
    (quiet : ¬ (row.timers.wake.val ≤ time ∧ row.timers.wake < seq.FAR))
    (unaBound : row.send.una.val < 2 ^ 62)
    (capacity : s.owed_len.val ≤ ((owedLaw laws).view s.owed).length) :
    QuietSynSentNonProcess laws s time row flags wireAck stamps ∨
      QuietSynSentFullReset laws s time row flags wireAck stamps ∨
      SynSentProcessGuard row time flags wireAck stamps := by
  have withoutReset (noRst : ((flags &&& arrive.RST) != 0#u8) = false)
      (acceptable : ((flags &&& arrive.ACK) != 0#u8) = true →
        ∀ ack, seq.lift_seq row.send.una wireAck = ok ack →
          (((ack <= row.send.iss) || (ack > row.send.max)) ||
            TcpEffect.echoesUnsentAt row time stamps) = false) :
      QuietSynSentNonProcess laws s time row flags wireAck stamps ∨
        QuietSynSentFullReset laws s time row flags wireAck stamps ∨
        SynSentProcessGuard row time flags wireAck stamps := by
    by_cases syn : ((flags &&& arrive.SYN) != 0#u8) = true
    · exact Or.inr (Or.inr ⟨syn, noRst, acceptable⟩)
    · refine Or.inl ⟨sent, quiet, .dropSilent, Or.inl (Bool.eq_false_iff.mpr syn), ?_⟩
      intro ackFlag ack lift
      exact (acceptable ackFlag ack lift).trans noRst.symm
  by_cases ackSet : ((flags &&& arrive.ACK) != 0#u8) = true
  · obtain ⟨ack, lifted, _⟩ := ok_of_spec (lift_seq_spec row.send.una wireAck unaBound)
    have check : ∀ picked, seq.lift_seq row.send.una wireAck = ok picked →
        (((picked <= row.send.iss) || (picked > row.send.max)) ||
          TcpEffect.echoesUnsentAt row time stamps) =
        (((ack <= row.send.iss) || (ack > row.send.max)) ||
          TcpEffect.echoesUnsentAt row time stamps) := by
      intro picked cameFrom
      obtain rfl := TcpLayerArrive.ok_inj (cameFrom.symm.trans lifted)
      rfl
    by_cases bad : (((ack <= row.send.iss) || (ack > row.send.max)) ||
        TcpEffect.echoesUnsentAt row time stamps) = true
    · by_cases rstSet : ((flags &&& arrive.RST) != 0#u8) = true
      · exact Or.inl ⟨sent, quiet, .dropSilent, Or.inr rstSet,
          fun _ picked native => (check picked native).trans (bad.trans rstSet.symm)⟩
      · have reply : SynSentReplyResetGuard row time flags wireAck stamps :=
          ⟨ackSet, Bool.eq_false_iff.mpr rstSet, fun picked native => (check picked native).trans bad⟩
        by_cases room : s.owed_len.val < ((owedLaw laws).view s.owed).length
        · exact Or.inl ⟨sent, quiet, .replyRst, reply, room⟩
        · have full : s.owed_len.val = ((owedLaw laws).view s.owed).length :=
            Nat.le_antisymm capacity (Nat.le_of_not_gt room)
          exact Or.inr (Or.inl ⟨full, sent, quiet, reply⟩)
    · have acceptable := fun picked native => (check picked native).trans (Bool.eq_false_iff.mpr bad)
      by_cases rstSet : ((flags &&& arrive.RST) != 0#u8) = true
      · exact Or.inl ⟨sent, quiet, .reset, ackSet, rstSet, acceptable⟩
      · exact withoutReset (Bool.eq_false_iff.mpr rstSet) (fun _ => acceptable)
  · by_cases rstSet : ((flags &&& arrive.RST) != 0#u8) = true
    · exact Or.inl ⟨sent, quiet, .dropSilent, Or.inr rstSet,
        fun ackFlag => False.elim (ackSet ackFlag)⟩
    · exact withoutReset (Bool.eq_false_iff.mpr rstSet) (fun ackFlag => False.elim (ackSet ackFlag))

/-- Named post-tick continuations for `arrive_synSent_due_sent_plus` over
`TcpTopInvPlus` — mirroring `TcpLayerTopHandshakeSynSentDue.SynSentDueInputs`
except `tickInputs` receives `RowsInvPlus` and `processOwedPos` /
`processTakenEmptyQueue` receive `H : TcpTopInvPlus mem laws config key after l' h`. -/
structure SynSentDuePlusInputs
    (mem : memory.Memory M Bf Rn Rw Ow) (laws : TcpStorageLaws mem)
    (config : memory.Config) (key : Std.Array U8 32#usize) (cookieKey : Option TcpCookieKey) (deviceMtu : Aeneas.Std.U32)
    (s : Tcp M Bf Rn Rw Ow) (l : List (CallsEv Msg)) (h : List LayerEv) (now : U64) : Prop where
  /-- Phase 4 `TickRecordInputsCs` for any due sent `SYN-SENT` row of `s` at `effNow s now`. -/
  tickInputs : ∀ (cs : Nat → List (Inc Msg)) (slot : Usize) (row : conn.Conn Bf Rn),
    HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey) →
    RowsInvPlus mem laws config key cookieKey deviceMtu s cs l →
    SlotSome mem s slot row → row.state = .SynSent →
    TcpLayerTopTimersTickRtoOk.TickRecordInputsCs deviceMtu laws config key cookieKey cs slot row (effNow s now)
  /-- `Layer.prepare` totality for `0 < owed_len` on the ticked host `after`. -/
  prepareAfter : ∀ {after : Tcp M Bf Rn Rw Ow} {l' : List (CallsEv Msg)},
    TcpTopInvPlus mem laws config key cookieKey deviceMtu after l' h →
    0 < after.owed_len.val → (OwesPrepare (tcpTakes mem) after (effNow s now) ∨ HeldBack (tcpTakes mem) after (effNow s now))
  /-- Open `SynSentProcessGuard` arm on a ticked quiet `SYN-SENT` row when `0 < after.owed_len.val`,
  receiving the carried `TcpTopInvPlus` invariant on `after`. -/
  processOwedPos : ∀ {after : Tcp M Bf Rn Rw Ow} {l' : List (CallsEv Msg)}
    (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    (src dst : fictionet_core.addresses.Address) (net : fictionet_proto_tcp.segment.Network)
    (bytes : Slice U8) (decoded : fictionet_proto_tcp.segment.Decoded)
    (sy : Syns) (slot : Usize) (current : conn.Conn Bf Rn),
    0 < after.owed_len.val →
    TcpTopInvPlus mem laws config key cookieKey deviceMtu after l' h →
    after.clock = effNow s now →
    fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst) →
    network_of src dst = ok (some net) →
    fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes →
    fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded) →
    ((match dg.delivery with | .Unicast => false | _ => true) ||
      (TcpLayerTopHandshakeArriveBase.netSwap (netOf net)).localGroup) = false →
    syns_of dg = ok sy →
    syn_ignored decoded.fields.flags sy net = ok false →
    Tcp.find_for mem after net decoded.fields.source_port decoded.fields.destination_port =
      ok (some slot) →
    SlotSome mem after slot current →
    current.state = .SynSent →
    current.now = effNow s now →
    current.send.iss.val < current.send.max.val →
    ¬ (current.timers.wake.val ≤ (effNow s now).val ∧ current.timers.wake < seq.FAR) →
    SynSentProcessGuard current (effNow s now).val
      decoded.fields.flags decoded.fields.acknowledgment (decodedStamps decoded) →
    ArriveObl mem laws config key cookieKey deviceMtu after l' h (effNow s now) (.Upward (.Transport proto dg))
  /-- Open `SynSentProcessGuard` arm (taken) on a ticked quiet `SYN-SENT` row when
  `after.owed_len.val = 0`, receiving the carried `TcpTopInvPlus` invariant on `after`. -/
  processTakenEmptyQueue : ∀ {after : Tcp M Bf Rn Rw Ow} {l' : List (CallsEv Msg)}
    (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    (src dst : fictionet_core.addresses.Address) (net : fictionet_proto_tcp.segment.Network)
    (bytes : Slice U8) (decoded : fictionet_proto_tcp.segment.Decoded)
    (sy : Syns) (slot : Usize) (current : conn.Conn Bf Rn),
    after.owed_len.val = 0 →
    TcpTopInvPlus mem laws config key cookieKey deviceMtu after l' h →
    after.clock = effNow s now →
    fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst) →
    network_of src dst = ok (some net) →
    fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes →
    fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded) →
    ((match dg.delivery with | .Unicast => false | _ => true) ||
      (TcpLayerTopHandshakeArriveBase.netSwap (netOf net)).localGroup) = false →
    syns_of dg = ok sy →
    syn_ignored decoded.fields.flags sy net = ok false →
    Tcp.find_for mem after net decoded.fields.source_port decoded.fields.destination_port =
      ok (some slot) →
    SlotSome mem after slot current →
    current.state = .SynSent →
    current.now = effNow s now →
    current.send.iss.val < current.send.max.val →
    ¬ (current.timers.wake.val ≤ (effNow s now).val ∧ current.timers.wake < seq.FAR) →
    SynSentProcessGuard current (effNow s now).val
      decoded.fields.flags decoded.fields.acknowledgment (decodedStamps decoded) →
    TakenArriveObl mem laws config key cookieKey deviceMtu after l' h (effNow s now) (.Upward (.Transport proto dg))

/-- **Main theorem (sent `<SYN>`, carried `TcpTopInvPlus`):** a decoded unicast
transport segment arriving for a `SYN-SENT` row whose `<SYN>` has already been
sent and whose timer is due at `(tcpHostForm config.receive_bytes key).clock l now`
satisfies `ArriveObl`, threading `TcpTopInvPlus` across the due tick into
`inputs.processOwedPos` and `inputs.processTakenEmptyQueue`. -/
theorem arrive_synSent_due_sent_plus
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64}
    (H : TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h)
    (prepare : 0 < s.owed_len.val → (OwesPrepare (tcpTakes mem) s now ∨ HeldBack (tcpTakes mem) s now))
    (inputs : SynSentDuePlusInputs mem laws config key cookieKey deviceMtu s l h now) :
    ∀ (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
      (src dst : fictionet_core.addresses.Address) (net : fictionet_proto_tcp.segment.Network)
      (bytes : Slice U8) (decoded : fictionet_proto_tcp.segment.Decoded)
      (sy : Syns) (slot : Usize) (row : conn.Conn Bf Rn),
      fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst) →
      network_of src dst = ok (some net) →
      fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes →
      fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded) →
      ((match dg.delivery with | .Unicast => false | _ => true) ||
        (TcpLayerTopHandshakeArriveBase.netSwap (netOf net)).localGroup) = false →
      syns_of dg = ok sy →
      syn_ignored decoded.fields.flags sy net = ok false →
      Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port =
        ok (some slot) →
      SlotSome mem s slot row → row.state = .SynSent →
      (row.send.iss.val < row.send.max.val ∧
        row.timers.wake.val ≤ (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now ∧
        row.timers.wake < seq.FAR) →
      TcpEffect.V6Device net deviceMtu →
      ArriveObl mem laws config key cookieKey deviceMtu s l h now (.Upward (.Transport proto dg)) := by
  intro proto dg src dst net bytes decoded sy slot row haddr hnet hbytes hdec hunicast
    hsy hign hfind hslot hss ⟨hsent, hwake_le, hwake_lt⟩ v6ev
  have rel : TcpTopRel mem laws config key cookieKey deviceMtu s l h := H.toRel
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
  obtain ⟨eff, s0, hstep_s, heq0, hroute⟩ :=
    TcpLayerCookieStash.take_with_mtu_route now net bytes sy ce decoded wireSeg rel hdec
      (fun j rj hfj hsj => by
        rw [hfind] at hfj; obtain rfl := Option.some.inj (ok_inj hfj)
        obtain rfl := TcpLayerTopHandshakeSynSentDuePlus.slot_row_eq hsj hslot
        rw [hss]; exact conn.State.noConfusion)
      (TcpLayerTopHandshakeArriveDispatch.dueAck_of_slot hfind hslot (by simp [hss]))
      hrec_raw hseg_hdr
  have heff_eq : eff = effNow s now := by
    have hs1 := step_clock_eq mem s now
    rw [hstep_s] at hs1
    exact (Prod.mk.inj (ok_inj hs1)).1
  subst heff_eq
  have heff_val : (effNow s now).val = max (callTime now) s.clock.val :=
    TcpLayerStepClock.effNow_val s now
  have heff_clk : (effNow s now).val = (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now :=
    TcpLayerTopTimersReset.effNow_eq_clock now rel.clock_inv
  have hpublic : ∀ r final, Tcp.take_general_with_mtu mem s0 net bytes sy ce (effNow s now) deviceMtu = ok (r, final) →
      (tcpTakes mem).arrive s now (.Upward (.Transport proto dg)) = ok (.Done, final) :=
    fun r final htg => TcpLayerTopCloseArriveUntaken.takes_arrive_of_take_with_mtu mem s final now proto dg
      haddr hnet hbytes hsy ceRead (hroute r final htg) hunicast
  let clockEvents : List (CallsEv Msg) := if TcpLayerStepClock.clockAt now > s.clock then [.clockTick (TcpLayerStepClock.clockAt now).val] else []
  obtain ⟨cs, reads, rowsPlus, nb, due⟩ := H.witness
  have rows := rowsPlus.1
  have records := rowsPlus.2
  obtain ⟨_, sameRowsS, sameClockS, clockTimeS, steppedRel, steppedReads, steppedRows,
    steppedNB, steppedDue, atClock, onTimeClock⟩ :=
    TcpLayerTopTimersReset.step_clock_rel_with_reads now rel reads rows nb due
  have steppedRec : RecordsInv deviceMtu laws (stepped s now) cs :=
    recordsInv_of_rows_eq records sameRowsS
  have hsteppedEq : stepped s now = { s with clock := effNow s now } := by
    unfold stepped effNow; split <;> rfl
  have heq0_stepped : TcpRowsEquiv mem s0 (stepped s now) := by
    rw [hsteppedEq]; exact heq0
  have s0Rel := tcpTopRel_of_rowsEquiv heq0_stepped steppedRel
  have s0RowsPlus : RowsInvPlus mem laws config key cookieKey deviceMtu s0 cs (l ++ clockEvents) :=
    rowsInvPlus_of_rowsEquiv heq0_stepped ⟨steppedRows, steppedRec⟩
  have s0Rows := s0RowsPlus.1
  have s0NB := notBeforeInv_of_rowsEquiv heq0_stepped steppedNB
  have s0Due := dueInv_of_rowsEquiv heq0_stepped steppedDue
  have hs0_clk_eq : s0.clock = effNow s now :=
    heq0_stepped.2.2.2.2.2.2.2.2.2.2.2.1.trans (stepped_clock s now)
  have hs0_clk : Tcp.step_clock mem s0 (effNow s now) = ok (effNow s now, s0) :=
    TcpLayerStepClock.step_clock_at_clock mem hs0_clk_eq
  have hs0_owed : s0.owed = s.owed := heq0_stepped.1.trans (by rw [hsteppedEq])
  have hs0_owed_len : s0.owed_len = s.owed_len := heq0_stepped.2.2.1.trans (by rw [hsteppedEq])
  have hrowsSame0 : SameRows mem s0.rows s.rows :=
    ⟨heq0_stepped.2.2.2.2.2.2.2.2.2.2.2.2.1.trans (by rw [sameRowsS]),
      fun j => (heq0_stepped.2.2.2.2.2.2.2.2.2.2.2.2.2.1 j).trans (by rw [sameRowsS])⟩
  have hfind_s0 : Tcp.find_for mem s0 net decoded.fields.source_port decoded.fields.destination_port =
      ok (some slot) :=
    find_for_congr_ok mem hrowsSame0 net _ _ hfind
  have hslot_s0 : SlotSome mem s0 slot row := by
    obtain ⟨n, hn, hlt, hr⟩ := hslot
    exact ⟨n, hrowsSame0.1.trans hn, hlt, (hrowsSame0.2 slot).trans hr⟩
  have htickInputs := inputs.tickInputs cs slot row reads rowsPlus hslot hss
  obtain ⟨closed, after, current, tickEvents, cs', htick, hframe, hslot_after,
    afterPlus, afterReads, afterRowsPlus, afterNB, afterDue, atTick, onTimeTick, outcome⟩ :=
    synSent_due_tick_plus s0Rel steppedReads s0RowsPlus s0NB s0Due hs0_clk_eq hslot_s0 hss hsent
      ⟨by rw [heff_clk]; exact hwake_le, hwake_lt⟩ htickInputs
  let events : List (CallsEv Msg) := clockEvents ++ tickEvents
  have hafter_clk : after.clock = effNow s now := hframe.clock.trans hs0_clk_eq
  have hPlus_after : TcpTopInvPlus mem laws config key cookieKey deviceMtu after (l ++ events) h := by
    simpa only [events, List.append_assoc] using afterPlus
  have hRel_after : TcpTopRel mem laws config key cookieKey deviceMtu after (l ++ events) h := hPlus_after.toRel
  have hAt : (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).At (effNow s now).val events := by
    rw [← clockTimeS] at atClock
    intro e he t ht
    rcases List.mem_append.mp he with h1 | h2
    · exact atClock e h1 t ht
    · exact atTick e h2 t ht
  have hOT : OnTime (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)) l events
      (effNow s now).val (effNow s now).val := by
    rw [← clockTimeS] at onTimeClock
    intro hrec
    simpa only [events, List.append_assoc] using onTimeTick (onTimeClock hrec)
  have hRows_after : RowsInv mem laws config key cookieKey deviceMtu after cs' (l ++ events) := by
    simpa only [events, List.append_assoc] using afterRowsPlus.1
  have hfour_s : HasFourTuple row.state := by rw [hss]; trivial
  have hofferRead : TcpLayerTopCloseArriveTwListener.OfferTimestampsRead deviceMtu laws :=
    fun _ _ _ _ hm => hm.settings_reads.1
  cases outcome with
  | closed _ hcl =>
    exact finish_synSent_due_closed_case (v6ev := v6ev) rel prepare hofferRead haddr hnet hbytes hdec hsg
      hsy ceRead hign hign_sg hunicast hfind hslot hss hsent
      (by rw [heff_val]; exact Nat.le_max_left _ _)
      hs0_clk_eq hs0_owed hs0_owed_len s0Rows
      hfind_s0 hslot_s0 htick hframe hslot_after hcl hafter_clk heff_clk hRel_after hAt hOT hpublic
  | synSent _ hss1 hnowEq hsent1 hends hnotWake hnotFar =>
    have hfour_ss1 : HasFourTuple current.state := by rw [hss1]; trivial
    have hfind_after := find_for_after_same_ends hRows_after hslot_s0 hfour_s hslot_after hfour_ss1
      hends hfind_s0
    have hnotEst : current.state ≠ .Established := by rw [hss1]; exact conn.State.noConfusion
    have hneCl : current.state ≠ .Closed := by rw [hss1]; exact conn.State.noConfusion
    have hnotWakeVal : ¬ (current.timers.wake.val ≤ (effNow s now).val ∧
        current.timers.wake.val < seq.FAR.val) := fun hw => hnotWake ⟨hw.1, hw.2⟩
    have hclkAfter : (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock (l ++ events) (effNow s now) =
        (effNow s now).val := by
      unfold Rfc.clock
      rw [← hRel_after.clock_inv.clock_eq, hafter_clk]; clock_max
    have hwf' := (hRows_after.slot_wf slot current hslot_after).connected hfour_ss1
    have huna' : current.send.una.val < 2 ^ 62 := by
      have hlim : seq.LIMIT.val = 2 ^ 62 := seq.LIMIT_val
      have hmax_lt := hwf'.max_lt_limit
      have : current.send.una.val ≤ current.send.max.val := Nat.le_trans hwf'.una_le_next hwf'.next_le_max
      omega
    rcases quiet_synSent_partition hsent1 hnotWake huna' hRel_after.clock_inv.owed_len_le
        (flags := decoded.fields.flags) (wireAck := decoded.fields.acknowledgment)
        (stamps := decodedStamps decoded) with
        quiet | full | process
    · -- Branch 1: `QuietSynSentNonProcess` -> `arrive_synSent_quiet_taken` + `arriveObl_of_open_tick_taken`.
      let hasFin := ((decoded.fields.flags.val &&& arrive.FIN.val) != 0)
      have htarg_after : TargetsRow mem after (.Upward (.Transport proto dg)) slot current hasFin :=
        ⟨proto, dg, src, dst, net, bytes, decoded, sy, rfl, haddr, hnet, hbytes, hdec,
          hsy, hign, hfind_after, hslot_after, rfl⟩
      obtain ⟨action, outcomeQuiet⟩ := quiet.2.2
      have htaken : TakenArriveObl mem laws config key cookieKey deviceMtu after (l ++ events) h (effNow s now)
          (.Upward (.Transport proto dg)) := by
        have hstampsOff : current.agreed.stamps = .Off := by
          obtain ⟨cs_a, _, hRowsPlus_a, _, _⟩ := hPlus_after.witness
          obtain ⟨inc_a, hlast_a, _, _⟩ :=
            TcpLayerTopHandshakeArriveDispatch.slot_tcb_inc hRowsPlus_a.rows hslot_after hfour_ss1
          exact ((hRowsPlus_a.reads hslot_after hlast_a).syn_sent hss1).stamps_off
        refine arrive_synSent_quiet_taken_of_stampsOff (outcome := action) hRel_after htarg_after hss1 hsent1
          (by rw [hclkAfter]; exact hnotWake) ?_ hstampsOff
        intro proto' dg' src' dst' net' bytes' decoded' transport addresses' network' datagram' decode'
        have sameDatagram : dg' = dg := by cases transport; rfl
        subst dg'
        rw [haddr] at addresses'; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj addresses')
        rw [hnet] at network'; obtain rfl := Option.some.inj (ok_inj network')
        rw [hbytes] at datagram'; obtain rfl := ok_inj datagram'
        rw [hdec] at decode'
        have sameDecode : decoded = decoded' := by
          have equal := ok_inj decode'; cases equal; rfl
        subst decoded'
        rw [hclkAfter]
        exact outcomeQuiet
      exact arriveObl_of_open_tick_taken hs0_clk hafter_clk heff_clk haddr hnet hunicast hbytes hdec
        hsg hsy ceRead hign_sg hrec_raw hseg_hdr hfind_s0 htick hfind_after hslot_after hnotEst hneCl
        hnotWakeVal hnotFar hnowEq hRel_after hAt hOT hpublic htaken
    · -- Branch 2: `QuietSynSentFullReset` -> `arrive_synSent_full_reset` + `arriveObl_of_open_tick_owed_pos`.
      have hpos_s : 0 < s.owed_len.val := by
        have hlenEq : after.owed_len = s.owed_len := hframe.owed_len.trans hs0_owed_len
        have howedEq : (owedLaw laws).view after.owed = (owedLaw laws).view s.owed :=
          congrArg (owedLaw laws).view (hframe.owed.trans hs0_owed)
        have hfullVal : after.owed_len.val = ((owedLaw laws).view after.owed).length := full.1
        rw [hlenEq, howedEq] at hfullVal
        rw [hfullVal]; exact rel.clock_inv.owed_cap_pos
      have hnoRst : ((sg.flags &&& arrive.RST) != 0#u8) = false := by
        rw [hsg_fl]; exact full.2.2.2.2.1
      have hfull_after : QuietSynSentFullReset laws after
          ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock (l ++ events) (effNow s now))
          current decoded.fields.flags decoded.fields.acknowledgment (decodedStamps decoded) := by
        rw [hclkAfter]; exact full
      have hobl := TcpLayerTopHandshakeSynSentFolded.arrive_synSent_full_reset (proto := proto)
        hRel_after (inputs.prepareAfter hPlus_after) haddr hnet hbytes hdec hunicast hsy hign
        hfind_after hslot_after hss1 hfull_after
      exact arriveObl_of_open_tick_owed_pos rel hfind hslot hss hsent hpos_s prepare hs0_clk
        hafter_clk heff_clk haddr hnet hunicast hbytes hdec hsg hsy ceRead hign_sg hrec_raw hseg_hdr
        hfind_s0 htick hfind_after hslot_after hnotEst hneCl hnotWakeVal hnotFar hnowEq hRel_after
        hAt hOT hpublic hnoRst hobl
    · -- Branch 3: `SynSentProcessGuard`.
      have hnoRst : ((sg.flags &&& arrive.RST) != 0#u8) = false := by
        rw [hsg_fl]; exact process.2.1
      have hlenEq : after.owed_len = s.owed_len := hframe.owed_len.trans hs0_owed_len
      by_cases hpos_s : 0 < s.owed_len.val
      · have hpos_after : 0 < after.owed_len.val := by rw [hlenEq]; exact hpos_s
        have hobl := inputs.processOwedPos proto dg src dst net bytes decoded sy slot current
          hpos_after hPlus_after hafter_clk haddr hnet hbytes hdec hunicast hsy hign
          hfind_after hslot_after hss1 hnowEq hsent1 hnotWake process
        exact arriveObl_of_open_tick_owed_pos rel hfind hslot hss hsent hpos_s prepare hs0_clk
          hafter_clk heff_clk haddr hnet hunicast hbytes hdec hsg hsy ceRead hign_sg hrec_raw hseg_hdr
          hfind_s0 htick hfind_after hslot_after hnotEst hneCl hnotWakeVal hnotFar hnowEq hRel_after
          hAt hOT hpublic hnoRst hobl
      · have hzero_after : after.owed_len.val = 0 := by rw [hlenEq]; omega
        have htaken := inputs.processTakenEmptyQueue proto dg src dst net bytes decoded sy slot current
          hzero_after hPlus_after hafter_clk haddr hnet hbytes hdec hunicast hsy hign
          hfind_after hslot_after hss1 hnowEq hsent1 hnotWake process
        exact arriveObl_of_open_tick_taken hs0_clk hafter_clk heff_clk haddr hnet hunicast hbytes hdec
          hsg hsy ceRead hign_sg hrec_raw hseg_hdr hfind_s0 htick hfind_after hslot_after hnotEst hneCl
          hnotWakeVal hnotFar hnowEq hRel_after hAt hOT hpublic htaken

/-- **Full due `SYN-SENT` arrival dispatcher over `TcpTopInvPlus`:** dispatches
unsent rows (`send.max ≤ send.iss`) to `unsent` and sent due rows to
`arrive_synSent_due_sent_plus`. -/
theorem synSent_due_arrive_plus
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64}
    (H : TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h)
    (prepare : 0 < s.owed_len.val → (OwesPrepare (tcpTakes mem) s now ∨ HeldBack (tcpTakes mem) s now))
    (unsent : ∀ (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
      (src dst : fictionet_core.addresses.Address) (net : fictionet_proto_tcp.segment.Network)
      (bytes : Slice U8) (decoded : fictionet_proto_tcp.segment.Decoded)
      (sy : Syns) (slot : Usize) (row : conn.Conn Bf Rn),
      fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst) →
      network_of src dst = ok (some net) →
      fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes →
      fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded) →
      ((match dg.delivery with | .Unicast => false | _ => true) ||
        (TcpLayerTopHandshakeArriveBase.netSwap (netOf net)).localGroup) = false →
      syns_of dg = ok sy →
      syn_ignored decoded.fields.flags sy net = ok false →
      Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port =
        ok (some slot) →
      SlotSome mem s slot row → row.state = .SynSent →
      row.send.max.val ≤ row.send.iss.val →
      TcpEffect.V6Device net deviceMtu →
      ArriveObl mem laws config key cookieKey deviceMtu s l h now (.Upward (.Transport proto dg)))
    (inputs : SynSentDuePlusInputs mem laws config key cookieKey deviceMtu s l h now) :
    ∀ (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
      (src dst : fictionet_core.addresses.Address) (net : fictionet_proto_tcp.segment.Network)
      (bytes : Slice U8) (decoded : fictionet_proto_tcp.segment.Decoded)
      (sy : Syns) (slot : Usize) (row : conn.Conn Bf Rn),
      fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst) →
      network_of src dst = ok (some net) →
      fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes →
      fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded) →
      ((match dg.delivery with | .Unicast => false | _ => true) ||
        (TcpLayerTopHandshakeArriveBase.netSwap (netOf net)).localGroup) = false →
      syns_of dg = ok sy →
      syn_ignored decoded.fields.flags sy net = ok false →
      Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port =
        ok (some slot) →
      SlotSome mem s slot row → row.state = .SynSent →
      (row.timers.wake.val ≤ (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now ∧
        row.timers.wake < seq.FAR) →
      TcpEffect.V6Device net deviceMtu →
      ArriveObl mem laws config key cookieKey deviceMtu s l h now (.Upward (.Transport proto dg)) := by
  intro proto dg src dst net bytes decoded sy slot row haddr hnet hbytes hdec hunicast
    hsy hign hfind hslot hss hwake v6ev
  by_cases hsent : row.send.iss.val < row.send.max.val
  · exact arrive_synSent_due_sent_plus H prepare inputs proto dg src dst net bytes decoded sy
      slot row haddr hnet hbytes hdec hunicast hsy hign hfind hslot hss ⟨hsent, hwake⟩ v6ev
  · exact unsent proto dg src dst net bytes decoded sy slot row haddr hnet hbytes hdec hunicast
      hsy hign hfind hslot hss (Nat.le_of_not_gt hsent) v6ev

/-- **Discharge `TcpLayerTopHandshakeSynSentProcess.SynSentRemainder` from
`TcpTopInvPlus` and `SynSentDuePlusInputs`:** splits any non-quiet-partition
`SYN-SENT` arrival into the unsent `<SYN>` arm (`send.max ≤ send.iss`), the
due-timer arm (`arrive_synSent_due_sent_plus`), and the quiet peer-`<SYN>`
process arm (`synProcess`). -/
theorem synSentRemainder_of_plus
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64}
    (H : TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h)
    (prepare : 0 < s.owed_len.val → (OwesPrepare (tcpTakes mem) s now ∨ HeldBack (tcpTakes mem) s now))
    (unsent : ∀ (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
      (src dst : fictionet_core.addresses.Address) (net : fictionet_proto_tcp.segment.Network)
      (bytes : Slice U8) (decoded : fictionet_proto_tcp.segment.Decoded)
      (sy : Syns) (slot : Usize) (row : conn.Conn Bf Rn),
      fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst) →
      network_of src dst = ok (some net) →
      fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes →
      fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded) →
      ((match dg.delivery with | .Unicast => false | _ => true) ||
        (TcpLayerTopHandshakeArriveBase.netSwap (netOf net)).localGroup) = false →
      syns_of dg = ok sy →
      syn_ignored decoded.fields.flags sy net = ok false →
      Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port =
        ok (some slot) →
      SlotSome mem s slot row → row.state = .SynSent →
      row.send.max.val ≤ row.send.iss.val →
      TcpEffect.V6Device net deviceMtu →
      ArriveObl mem laws config key cookieKey deviceMtu s l h now (.Upward (.Transport proto dg)))
    (inputs : SynSentDuePlusInputs mem laws config key cookieKey deviceMtu s l h now)
    (synProcess : ∀ (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
      (src dst : fictionet_core.addresses.Address) (net : fictionet_proto_tcp.segment.Network)
      (bytes : Slice U8) (decoded : fictionet_proto_tcp.segment.Decoded)
      (sy : Syns) (slot : Usize) (row : conn.Conn Bf Rn),
      fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst) →
      network_of src dst = ok (some net) →
      fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes →
      fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded) →
      ((match dg.delivery with | .Unicast => false | _ => true) ||
        (TcpLayerTopHandshakeArriveBase.netSwap (netOf net)).localGroup) = false →
      syns_of dg = ok sy →
      syn_ignored decoded.fields.flags sy net = ok false →
      Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port =
        ok (some slot) →
      SlotSome mem s slot row → row.state = .SynSent →
      row.send.iss.val < row.send.max.val →
      ¬ (row.timers.wake.val ≤ (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now ∧
        row.timers.wake < seq.FAR) →
      SynSentProcessGuard row ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now)
        decoded.fields.flags decoded.fields.acknowledgment (decodedStamps decoded) →
      TcpEffect.V6Device net deviceMtu →
      ArriveObl mem laws config key cookieKey deviceMtu s l h now (.Upward (.Transport proto dg))) :
    SynSentRemainder mem laws config key cookieKey deviceMtu s l h now := by
  intro proto dg src dst net bytes decoded sy slot row haddr hnet hbytes hdec hunicast
    hsy hign hfind hslot hss hcase v6ev
  rcases hcase with hunsent | hdue | hproc
  · exact unsent proto dg src dst net bytes decoded sy slot row haddr hnet hbytes hdec hunicast
      hsy hign hfind hslot hss hunsent v6ev
  · by_cases hsent : row.send.iss.val < row.send.max.val
    · exact arrive_synSent_due_sent_plus H prepare inputs proto dg src dst net bytes decoded sy
        slot row haddr hnet hbytes hdec hunicast hsy hign hfind hslot hss ⟨hsent, hdue⟩ v6ev
    · exact unsent proto dg src dst net bytes decoded sy slot row haddr hnet hbytes hdec hunicast
        hsy hign hfind hslot hss (Nat.le_of_not_gt hsent) v6ev
  · by_cases hsent : row.send.iss.val < row.send.max.val
    · by_cases hdue : row.timers.wake.val ≤ (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now ∧
          row.timers.wake < seq.FAR
      · exact arrive_synSent_due_sent_plus H prepare inputs proto dg src dst net bytes decoded sy
          slot row haddr hnet hbytes hdec hunicast hsy hign hfind hslot hss ⟨hsent, hdue⟩ v6ev
      · exact synProcess proto dg src dst net bytes decoded sy slot row haddr hnet hbytes hdec
          hunicast hsy hign hfind hslot hss hsent hdue hproc v6ev
    · exact unsent proto dg src dst net bytes decoded sy slot row haddr hnet hbytes hdec hunicast
        hsy hign hfind hslot hss (Nat.le_of_not_gt hsent) v6ev

#print axioms arrive_synSent_due_sent_plus
#print axioms synSent_due_arrive_plus
#print axioms synSentRemainder_of_plus

end TcpLayerTopHandshakeSynSentDuePlus
