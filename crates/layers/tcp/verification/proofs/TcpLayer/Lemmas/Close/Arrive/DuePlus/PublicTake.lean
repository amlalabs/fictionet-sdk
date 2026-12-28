import TcpLayer.Lemmas.Data.General.Go.TakesText.FinWait2UnaEqMax
import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.SendStream
import TcpProtoSpec.Cubic
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Endpoints
import Sockets.Spec.Core
import TcpLayer.Effect.Tcp.StepClock
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Assembly.Phase3Close
import TcpLayer.Lemmas.Challenge.Count
import TcpLayer.Lemmas.Close.Arrive.Common.CannotReopen
import TcpLayer.Lemmas.Close.Arrive.Common.OwedRepliesHeadSynAckOfIssNone
import TcpLayer.Lemmas.Close.Arrive.DuePlus.States
import TcpLayer.Lemmas.Close.Arrive.Untaken.Be32HdrPortsFlags
import TcpLayer.Lemmas.Close.Arrive.Untaken.TakeWithCePhase3ToGeneralReceived
import TcpLayer.Effect.Tcp.TakeWithMtu
import TcpLayer.Lemmas.Handshake.Cookie.TakeCookieAck
import TcpLayer.Lemmas.Handshake.Cookie.Stash.Unstash
import TcpLayer.Lemmas.Handshake.Cookie.Stash.Keep
import TcpLayer.Lemmas.Close.Arrive.Common.RunMtuFree
import TcpLayer.Lemmas.Close.Arrive.Common.FlagsOctet
import TcpLayer.Lemmas.CongFloor
import TcpLayer.Lemmas.Data.General.Defs
import TcpLayer.Lemmas.Frame.Reads.KeptTo
import TcpLayer.Lemmas.Frame.Reads.RowMatchesIncRowFrame
import TcpLayer.Lemmas.Handshake.Arrive.Base.TakesArriveOfTakeWithCe
import TcpLayer.Lemmas.Recoverable.ConnLogs
import TcpLayer.Lemmas.Row.Iw.Count
import TcpLayer.Lemmas.Row.Iw.Rto
import TcpLayer.Lemmas.Row.Path
import TcpLayer.Lemmas.Row.Reads.ClosingNoTextOfNotClosing
import TcpLayer.Lemmas.Row.Reads.FinAckOwedOfMono
import TcpLayer.Lemmas.Row.Reads.FirstSynAck
import TcpLayer.Lemmas.Row.Reads.Frame.OfStates
import TcpLayer.Lemmas.Row.Reads.Log
import TcpLayer.Lemmas.Row.Reads.OpenedPassiveOfListen
import TcpLayer.Lemmas.Row.Reads.SynUnseenOfSame
import TcpLayer.Lemmas.Row.Recovery.Base.DeferredOriginRowInv
import TcpLayer.Lemmas.Row.Recovery.Base.DupAcksSnocLtQuiet
import TcpLayer.Lemmas.Row.Recovery.Base.RtoStrict
import TcpLayer.Lemmas.Row.Recovery.FastGate
import TcpLayer.Lemmas.Row.Recovery.FastGate.Frames.OfSameOrNo
import TcpLayer.Lemmas.Row.Recovery.R1.Tick
import TcpLayer.Lemmas.Row.Recovery.Received
import TcpLayer.Lemmas.Row.Sack
import TcpLayer.Lemmas.Row.SynUnacked.MemAppendSynced
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Tier1.SynSentSynWouldOweResetSpec
import TcpLayer.Lemmas.Timers.Retransmit.RetransmitRtoWaiting
import TcpLayer.Lemmas.Timers.Retransmit.RetransmitTimeoutBackoffEstimate
import TcpLayer.Lemmas.Timers.Rto.Rfc.SynRetryHistoryAfterBackoff
import TcpLayer.Lemmas.Timers.Tick.Calm.Idle
import TcpLayer.Lemmas.Timers.Tick.RecordInputs
import TcpLayer.Lemmas.Timers.Tick.Return.Run
import TcpLayer.Lemmas.Timers.Tick.Row.RefreshColdMaskEval
import TcpLayer.Lemmas.Timers.Tick.Rto.Cond.TimeoutStepOk
import TcpLayer.Lemmas.Timers.Tick.Rto.Ok.IdleBoundsBackoff
import TcpLayer.Lemmas.Timers.Tick.Rto.Ok.RetransmitsOfPlan
import TcpLayer.Lemmas.Timers.Tick.Rto.Rmi.Log.OnTimeBackoffOfStep
import TcpLayer.Lemmas.Timers.Tick.Rto.Rmi.Log.SameR1StallAppendStallQuiet
import TcpLayer.Lemmas.Timers.Tick.Rto.Rmi.Quiet
import TcpLayer.Lemmas.Timers.Tick.Rto.Shape.TickRtoShape
import TcpLayer.Lemmas.Timers.Tick.Rto.Shape.TickUnheldRetransmitShape
import TcpLayer.Lemmas.Timers.Tick.Slot
import TcpLayer.Effect.Tcp.TakeGeneral
import TcpLayer.Lemmas.PathRetry.RtoBackoff
import TcpLayer.Lemmas.Cookie.Tag
import TcpLayer.Effect.Tcp.TransportNetwork

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerStepClock (effNow effNow_val stepped stepped_clock step_clock_eq)
open TcpLayerTickRowForTake TcpLayerTopTimersTickSlot TcpLayerTopTimersTickRelOut
open TcpLayerTopTimersTickCloseLog (closeEv)
open TcpLayerTopTimersTickRtoCond
open TcpLayerTopTimersTickRtoRmiLog
open TcpLayerTopTimersTickRtoRmiQuiet
open TcpLayerTopTimersTickRtoShape
open TcpLayerTopTimersTickRtoOk
open TcpLayerTopRowRecovery (RowRecovery)
open TcpLayerTopRowReads (RowReads)
open TcpLayerTopRowPath (RowPathCong)
open TcpLayerTopRowSack (RowSackCong)
open TcpLayerTopRowsInvPlus
open TcpLayerTopRowsInvPlusSteps
open TcpLayerTopFrame
open TcpLayerTopHandshakeRowSpecs (TcpRowsEquiv tcpTopRel_of_rowsEquiv)
open TcpLayerTopCloseArriveCommon TcpLayerTopHandshakeArriveBase
open TcpLayerTopCloseArriveUntaken hiding netSwap
open TcpLayerTopCloseArrivalRoute
open TcpLayerTopCloseArriveClosingLastAck (arrivalClock DecodedArrival sackUsed)
open TcpLayerTopCloseArriveClosingGo (CloseGoStep close_state_closing close_state_ne
  takeSeg_facts runSack runSackLen below_of_dgArrival)
open TcpLayerTopCloseArrivePeerFin (open_data_has_four_tuple open_data_state_ne
  open_data_sync_state open_data_open_with_state open_data_state6 open_data_rowPhase
  open_data_ack_always_go fin_bit_u8_of_nat flags_fin_of_u8)
open TcpLayerTopDataGeneralDefs (TcpObsEq tcpTopRel_of_obsEq)
open TcpLayerTopDataGeneralProcEvs (procEv)
open TcpLayerTopRecoverable (extendLast)
open TcpLayerScoreboard (ok_inj)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopCloseArriveDuePlus

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type}

section ClosingDuePlus

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

theorem phase3_public_take_general_plus
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {h : List LayerEv}
    {i : Usize} {row : conn.Conn Bf Rn} {hasFin : Bool}
    (now : U64) (b : Bl)
    (rel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (rowsPlus : RowsInvPlus mem laws config key cookieKey deviceMtu s cs l)
    (notBefore : NotBeforeInv deviceMtu mem laws s cs l)
    (dueBefore : DueInv deviceMtu mem laws s cs l)
    (target : TargetsRow mem s b i row hasFin)
    (phase3 : IsClosingState row.state ∨ (IsOpenDataState row.state ∧ hasFin = true))
    (hack_due : row.state = .Closing ∨ row.state = .LastAck →
      row.timers.wake.val ≤ (effNow s now).val ∧ row.timers.wake.val < seq.FAR.val)
    (unicast : DestinationUnicast b) :
    ∃ net bytes sy ce rows,
      let start : Tcp M Bf Rn Rw Ow := { s with rows := rows }
      TcpTopRel mem laws config key cookieKey deviceMtu start l h ∧
      RowsInvPlus mem laws config key cookieKey deviceMtu start cs l ∧
      NotBeforeInv deviceMtu mem laws start cs l ∧
      DueInv deviceMtu mem laws start cs l ∧
      (∃ proto dg src dst decoded,
        b = .Upward (.Transport proto dg) ∧
        fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst) ∧
        network_of src dst = ok (some net) ∧
        fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes ∧
        fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded) ∧
        syns_of dg = ok sy ∧ syn_ignored decoded.fields.flags sy net = ok false ∧
        Tcp.find_for mem start net decoded.fields.source_port decoded.fields.destination_port =
          ok (some i) ∧ SlotSome mem start i row ∧ TcpEffect.dgCe dg = ce) ∧
      TargetsRow mem start b i row hasFin ∧
      ∀ r after, Tcp.take_general_with_mtu mem start net bytes sy ce now deviceMtu = ok (r, after) →
        (tcpTakes mem).arrive s now b = ok (.Done, after) := by
  obtain ⟨proto, dg, src, dst, net, bytes, decoded, sy, input, addresses, network, datagram,
    decode, syns, keep, find, slot, fin⟩ := target
  obtain ⟨ce, readCe⟩ : ∃ ce, TcpEffect.dgCe dg = ce := ⟨_, rfl⟩
  have uni := unicast _ _ _ _ _ input addresses network
  have devEq : s.device_mtu = deviceMtu := rel.clock_inv.device_mtu_eq
  have ackZero : s.cookie_ack_mtu = 0#u32 := rel.clock_inv.cookie_ack_mtu_zero
  have due : row.state = .Closing ∨ row.state = .LastAck →
      (decoded.fields.flags &&& ((((((arrive.SYN ||| arrive.RST) ||| arrive.FIN) ||| arrive.URG) |||
        arrive.ECE) ||| arrive.CWR) ||| arrive.ACK)) = arrive.ACK →
      row.timers.wake.val ≤ (if TcpLayerStepClock.clockAt now > s.clock then
        TcpLayerStepClock.clockAt now else s.clock).val ∧ row.timers.wake.val < seq.FAR.val :=
    fun h _ => hack_due h
  -- Every route ends here: rows that read as `s`'s, and a native run from each general run.
  have pack : ∀ rows, SameRows mem rows s.rows →
      (∀ r after, Tcp.take_general_with_mtu mem { s with rows := rows } net bytes sy ce now
          deviceMtu = ok (r, after) →
        Tcp.take_with_mtu mem s net bytes sy ce now s.device_mtu = ok (r, after)) →
      ∃ net bytes sy ce rows,
        let start : Tcp M Bf Rn Rw Ow := { s with rows := rows }
        TcpTopRel mem laws config key cookieKey deviceMtu start l h ∧
        RowsInvPlus mem laws config key cookieKey deviceMtu start cs l ∧
        NotBeforeInv deviceMtu mem laws start cs l ∧
        DueInv deviceMtu mem laws start cs l ∧
        (∃ proto dg src dst decoded,
          b = .Upward (.Transport proto dg) ∧
          fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst) ∧
          network_of src dst = ok (some net) ∧
          fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes ∧
          fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded) ∧
          syns_of dg = ok sy ∧ syn_ignored decoded.fields.flags sy net = ok false ∧
          Tcp.find_for mem start net decoded.fields.source_port decoded.fields.destination_port =
            ok (some i) ∧ SlotSome mem start i row ∧ TcpEffect.dgCe dg = ce) ∧
        TargetsRow mem start b i row hasFin ∧
        ∀ r after, Tcp.take_general_with_mtu mem start net bytes sy ce now deviceMtu = ok (r, after) →
          (tcpTakes mem).arrive s now b = ok (.Done, after) := by
    intro rows same run
    let start : Tcp M Bf Rn Rw Ow := { s with rows := rows }
    have hobs : TcpObsEq mem start s := ⟨rfl, same.1, same.2⟩
    obtain ⟨startRel, startRows, startNb, startDue⟩ :=
      TcpLayerTopDataGeneralDefs.tcpTopRel_of_obsEq_with_records hobs rel reads rowsPlus.1
        notBefore dueBefore
    have startRec : RecordsInv deviceMtu laws start cs :=
      recordsInv_of_rows rowsPlus.2 same.1 same.2
    have found : Tcp.find_for mem start net decoded.fields.source_port
        decoded.fields.destination_port = ok (some i) :=
      find_for_congr_ok mem same net _ _ find
    have startSlot : SlotSome mem start i row := by
      obtain ⟨count, counted, inside, readRow⟩ := slot
      exact ⟨count, same.1.trans counted, inside, (same.2 i).trans readRow⟩
    refine ⟨net, bytes, sy, ce, rows, startRel, ⟨startRows, startRec⟩, startNb, startDue,
      ⟨proto, dg, src, dst, decoded, input, addresses, network, datagram, decode, syns,
        keep, found, startSlot, readCe⟩,
      ⟨proto, dg, src, dst, net, bytes, decoded, sy, input, addresses, network, datagram,
        decode, syns, keep, found, startSlot, fin⟩, ?_⟩
    intro r after taken
    rw [input]
    exact takes_arrive_of_take_with_mtu mem s after now proto dg addresses network datagram syns
      readCe (run r after taken) uni
  have one : ∀ sp dp, TcpLayerFlow.OneConnection mem s.rows net sp dp := by one_connection
  have octet := TcpLayerTimeWaitRoute.flags_octet decode
  obtain ⟨h20, _, _, headerSize, _⟩ := decode_received_ok_hdr_facts decode
  obtain ⟨seg, segRead, _⟩ := seg_of_spec decoded bytes headerSize
  have segFlags : seg.flags = decoded.fields.flags :=
    (TcpLayerArrive.seg_of_facts decoded (Slice.len bytes) seg segRead).2.2.1
  have segOf : ∀ decoded' sg', fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded') →
      arrive.seg_of decoded' (Slice.len bytes) = ok sg' → sg' = seg := by
    intro decoded' sg' decode' seg'
    rw [decode] at decode'
    injection (Result.ok_injective decode') with same
    subst same
    rw [segRead] at seg'
    exact (Result.ok_injective seg').symm
  have long : fictionet_proto_tcp.segment.FIXED_LEN ≤ Slice.len bytes := by
    have fixed : (fictionet_proto_tcp.segment.FIXED_LEN).val = 20 := by
      simp [fictionet_proto_tcp.segment.FIXED_LEN]
    show (fictionet_proto_tcp.segment.FIXED_LEN).val ≤ (Slice.len bytes).val
    rw [fixed, Slice.len_val]; exact h20
  -- The `take_with_ce` route: the general path at MTU 0 on the rows `take` returns.
  have viaCe (route : Tcp.take_with_mtu mem s net bytes sy ce now s.device_mtu =
        Tcp.take_with_ce mem s net bytes sy ce now)
      (toZero : ∀ (x : Tcp M Bf Rn Rw Ow) r after, x.cookie_sent_at = s.cookie_sent_at →
        TcpLayerTakeGeneral.Run mem x net bytes sy ce now deviceMtu r after →
        TcpLayerTakeGeneral.Run mem x net bytes sy ce now 0#u32 r after) :
      ∃ rows, SameRows mem rows s.rows ∧
        ∀ r after, Tcp.take_general_with_mtu mem { s with rows := rows } net bytes sy ce now
            deviceMtu = ok (r, after) →
          Tcp.take_with_mtu mem s net bytes sy ce now s.device_mtu = ok (r, after) := by
    obtain ⟨rows, same, raw⟩ :=
      take_with_ce_phase3_to_general_received mem laws s net bytes sy ce now decode find slot fin
        phase3 due one
    refine ⟨rows, same, fun r after taken => ?_⟩
    have zeroRun := toZero { s with rows := rows } r after rfl (TcpLayerTakeGeneral.to_run_with_mtu mem taken)
    have rerun : Tcp.take_general mem { s with clock := effNow s now, rows := rows } net bytes sy ce
        (effNow s now) = Tcp.take_general mem { s with rows := rows } net bytes sy ce now :=
      (TcpLayerTakeGeneral.take_general_step mem { s with rows := rows } net bytes sy ce now).symm
    rw [route]
    exact raw.trans (rerun.trans (TcpLayerTakeGeneral.of_run mem zeroRun))
  have viaCe' := fun route toZero =>
    let ⟨rows, same, run⟩ := viaCe route toZero
    pack rows same run
  by_cases zero : deviceMtu = 0#u32
  · subst zero
    exact viaCe'
      (by rw [devEq]; exact TcpEffect.Tcp.take_with_mtu_zero mem s net bytes sy ce now)
      (fun _ _ _ _ run => run)
  by_cases synClear : decoded.fields.flags &&& arrive.SYN = 0#u8
  · have noSyn : ∀ decoded' sg', fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded') →
        arrive.seg_of decoded' (Slice.len bytes) = ok sg' → sg'.flags &&& arrive.SYN = 0#u8 := by
      intro decoded' sg' decode' seg'
      rw [segOf decoded' sg' decode' seg', segFlags]; exact synClear
    have mtuFree (sent : TcpLayerTimeWaitRoute.ConfirmsNone s seg) :
        ∀ (x : Tcp M Bf Rn Rw Ow) r after, x.cookie_sent_at = s.cookie_sent_at →
          TcpLayerTakeGeneral.Run mem x net bytes sy ce now deviceMtu r after →
          TcpLayerTakeGeneral.Run mem x net bytes sy ce now 0#u32 r after := by
      intro x r after sentEq run
      refine TcpLayerTimeWaitRoute.run_mtu_free mem noSyn ?_ run
      intro decoded' sg' decode' seg'
      rw [segOf decoded' sg' decode' seg']
      unfold TcpLayerTimeWaitRoute.ConfirmsNone; rw [sentEq]; exact sent
    by_cases cookie : s.cookie_sent_at = none
    · exact viaCe'
        (TcpEffect.Tcp.take_with_mtu_no_cookie mem s net bytes sy ce now _ long octet synClear cookie)
        (mtuFree (.inl cookie))
    have sent : s.cookie_sent_at.isSome := Option.ne_none_iff_isSome.mp cookie
    by_cases ack : (decoded.fields.flags &&& (arrive.ACK ||| arrive.RST)) = arrive.ACK
    swap
    · exact viaCe'
        (TcpEffect.Tcp.take_with_mtu_cookie_not_ack mem s net bytes sy ce now _ long octet synClear ack)
        (mtuFree (.inr fun bits => ack (by
          rw [← segFlags]; exact TcpLayerTimeWaitRoute.ack_only_of_confirmBits bits)))
    cases ce with
    | true =>
      refine pack s.rows ⟨rfl, fun _ => rfl⟩ fun r after taken => ?_
      rw [devEq, TcpLayerCookieTakeAck.take_with_mtu_cookie_ack_ce s net bytes sy now deviceMtu zero
        long octet synClear ack sent]
      exact taken
    | false =>
      -- `take` with the device MTU in the stash: the general path at MTU 0 there.
      let stashed : Tcp M Bf Rn Rw Ow := { s with cookie_ack_mtu := deviceMtu }
      obtain ⟨rows, same, raw⟩ :=
        take_with_ce_phase3_to_general_received mem laws stashed net bytes sy false now decode
          ((TcpLayerCookieStash.find_for_stash mem s deviceMtu net _ _).trans find) slot fin
          phase3 due one
      refine pack rows same fun r after taken => ?_
      have run0 := TcpLayerTakeGeneral.to_run_with_mtu mem taken
      have keepZero : after.cookie_ack_mtu = 0#u32 :=
        (TcpLayerCookieStash.run_keep mem run0).trans ackZero
      have stashRun := TcpLayerCookieStash.run_unstash mem zero noSyn run0
      have rerun : Tcp.take_general mem { stashed with clock := effNow s now, rows := rows } net bytes sy
          false (effNow s now) = Tcp.take_general mem (TcpLayerCookieStash.stash deviceMtu
            { s with rows := rows }) net bytes sy false now :=
        (TcpLayerTakeGeneral.take_general_step mem
          (TcpLayerCookieStash.stash deviceMtu { s with rows := rows }) net bytes sy false now).symm
      have taken0 : Tcp.take mem stashed net bytes sy now =
          ok (r, TcpLayerCookieStash.stash deviceMtu after) := by
        have e := raw.trans (rerun.trans (TcpLayerTakeGeneral.of_run mem stashRun))
        simpa only [TcpLayerTakeWithCe.take_with_ce_eq, Bool.false_eq_true, ↓reduceIte] using e
      rw [devEq, TcpLayerCookieTakeAck.take_with_mtu_cookie_ack s net bytes sy now deviceMtu zero
        long octet synClear ack sent, taken0, bind_ok]
      simp only [uncurry_apply_pair]
      rw [← keepZero]
  · refine pack s.rows ⟨rfl, fun _ => rfl⟩ fun r after taken => ?_
    rw [devEq, TcpEffect.Tcp.take_with_mtu_general mem s net bytes sy ce now deviceMtu zero
      (Or.inr ⟨_, octet, synClear⟩)]
    exact taken

end ClosingDuePlus

end TcpLayerTopCloseArriveDuePlus
