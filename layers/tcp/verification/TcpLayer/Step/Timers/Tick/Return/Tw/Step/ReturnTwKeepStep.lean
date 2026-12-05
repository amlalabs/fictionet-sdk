import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.SendStream
import TcpProtoSpec.Cubic
import AddressOctets
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Tick.Calm.Idle
import TcpLayer.Lemmas.Timers.Tick.Return.Listen.Step.ReturnListenKeepStepOnTime
import TcpLayer.Lemmas.Timers.Tick.Return.Rows
import TcpLayer.Lemmas.Timers.Tick.Return.Run
import TcpLayer.Lemmas.Timers.Tick.Return.Tw.Slot
import TcpLayer.Lemmas.Timers.Tick.Return.Tw.Step.ReturnTwKeepStepOnTime
import TcpLayer.Lemmas.Timers.Tick.Take

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopTimersTickSlot
open TcpLayerTopTimersTickFrame
open TcpLayerTopTimersTickLogParts
open TcpLayerTopTimersTickTake
open TcpLayerTopTimersTickHost
open TcpLayerTopTimersTickCalmIdle (IdleKept IdleNoClose)
open TcpLayerTopTimersTickCloseLog (closeEv closeEvs_frame)
open TcpLayerTopTimersTickReads (extendMany)
open TcpLayerTopTimersTickReturnRun
open TcpLayerTopTimersTickReturnRows (r1Reports r1Fresh idleKept_eq)
open TcpLayerTopTimersTickReturnReads (endInc endInc_eq csEnd closedTL)
open TcpLayerTopTimersTickReturnEnded (retEntries retAll retAll_close retEntries_quiet
  retEntries_time proj_retEntries proto_endInc)
open TcpLayerTopTimersTickReturnListenStep (retEvs SynRetryMatches)
open TcpLayerTopTimersTickReturnTwSlot (twOf)
open TcpLayerTopHandshakeSynRecvResumed (resumedNext resumedNext_entryTimes incOk_resumedNext)
open TcpLayerTopHandshakeSynRecvEndNextRestoreSlot (incReopens_last_pair)
open TcpLayerTopHandshakeSynRecvEndNextResumed (SavedTw)

set_option autoImplicit false

namespace TcpLayerTopTimersTickReturnTwStep

section

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

theorem return_tw_keep_step {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
    {h : List LayerEv} {at_ : Usize} {row rowI : conn.Conn Bf Rn} {now : U64}
    {back : Option (conn.Conn Bf Rn) → Rw} {saved : conn.Incarnation} {mask : U8}
    (hRel : TcpTopRel mem laws config key s l h)
    {cs : Nat → List (Inc Msg)}
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRows : RowsInv mem laws config key s cs l)
    (hnb : NotBeforeInv mem laws s cs l)
    (hdueBefore : DueInv mem laws s cs l)
    (hnow : s.clock = now)
    (hslot : SlotSome mem s at_ row)
    (hmut : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut s.rows at_ = ok (some row, back))
    (hst : row.state = .SynReceived)
    (hftw : row.reopen.from_tw = true)
    (hmax : row.send.una.val < row.send.max.val)
    (retry : SynRetryMatches (cs := cs) at_ row)
    (hr2 : R2Hit row now)
    (hno : IdleNoClose row now)
    (hk : IdleKept ({ ({ row with now := now } : conn.Conn Bf Rn) with owes := true }) rowI now)
    (present : row.reopen.saved = some saved)
    (hnoProbe : saved.keep_alive_owed = .No)
    (hmask : (mask.val &&& conn.COLD_DEFERRED.val) ≠ 0 → (rowI.cold_mask.val &&& conn.COLD_DEFERRED.val) ≠ 0)
    (hcold : ColdMaskSound (twOf rowI saved mask))
    -- A deferred restored row is not due (the tick closes a due one, `time_wait_due`).
    (hnd : (mask.val &&& conn.COLD_DEFERRED.val) ≠ 0 → ¬ TwDue (twOf rowI saved mask) now)
    (hrt : row.timers.retransmit.val ≤ now.val ∧
      row.timers.retransmit.val < seq.FAR.val)
    (hsyn_pa : HasFourTuple row.state → row.send.una = row.send.iss →
      ¬ (row.send.window = 0#u64 ∧ row.probe_answered = conn.Answered.Yes)) :
    TcpTopRel mem laws config key
        (raiseFlags (twOf rowI saved mask)
          { s with rows := back (some (twOf rowI saved mask)) })
        (l ++ retEvs at_ row now (r1Fresh rowI)) h ∧
      (tcpHostForm config.receive_bytes key).At now.val (retEvs at_ row now (r1Fresh rowI)) ∧
      (∀ e ∈ retEvs at_ row now (r1Fresh rowI), (tcpHostForm config.receive_bytes key).Own e) ∧
      ∃ cs',
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog (l ++ retEvs at_ row now (r1Fresh rowI))) cs' ∧
      RowsInv mem laws config key (raiseFlags (twOf rowI saved mask) { s with rows := back (some (twOf rowI saved mask)) }) cs' (l ++ retEvs at_ row now (r1Fresh rowI)) ∧
      NotBeforeInv mem laws (raiseFlags (twOf rowI saved mask) { s with rows := back (some (twOf rowI saved mask)) }) cs' (l ++ retEvs at_ row now (r1Fresh rowI)) ∧ DueInv mem laws (raiseFlags (twOf rowI saved mask) { s with rows := back (some (twOf rowI saved mask)) }) cs' (l ++ retEvs at_ row now (r1Fresh rowI)) ∧
      ∀ n, n ≠ slotRecordId at_ row → cs' n = cs n := by
  exact (return_tw_keep_step_onTime hRel hR hRows hnb hdueBefore hnow hslot hmut hst hftw
    hmax retry hr2 hno hk present hnoProbe hmask hcold hnd hrt hsyn_pa).1

end

end TcpLayerTopTimersTickReturnTwStep

#print axioms TcpLayerTopTimersTickReturnTwStep.return_tw_keep_step
