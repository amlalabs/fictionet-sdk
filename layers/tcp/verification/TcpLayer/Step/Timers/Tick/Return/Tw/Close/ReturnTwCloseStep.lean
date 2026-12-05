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
import TcpLayer.Lemmas.Timers.Tick.Close.Log
import TcpLayer.Lemmas.Timers.Tick.Close.Rel.TickCloseRelWithTiming
import TcpLayer.Lemmas.Timers.Tick.Return.Listen.Step.ReturnListenKeepStepOnTime
import TcpLayer.Lemmas.Timers.Tick.Return.Rows
import TcpLayer.Lemmas.Timers.Tick.Return.Run
import TcpLayer.Lemmas.Timers.Tick.Return.Tw.Close.ReturnTwCloseStepWithTiming
import TcpLayer.Lemmas.Timers.Tick.Return.Tw.Slot
import TcpLayer.Lemmas.Timers.Tick.Take

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopTimersTickSlot
open TcpLayerTopTimersTickFrame
open TcpLayerTopTimersTickTake
open TcpLayerTopTimersTickHost
open TcpLayerTopTimersTickCalmIdle (IdleKept IdleNoClose)
open TcpLayerTopTimersTickReturnRun
open TcpLayerTopTimersTickReturnRows (r1Fresh idleKept_eq)
open TcpLayerTopTimersTickReturnListenStep (retEvs SynRetryMatches)
open TcpLayerTopTimersTickReturnTwSlot (twOf)
open TcpLayerScoreboard (ok_inj)

set_option autoImplicit false

namespace TcpLayerTopTimersTickReturnTwClose

section

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

theorem return_tw_close_step {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
    {h : List LayerEv} {at_ : Usize} {row rowI row1 : conn.Conn Bf Rn} {now : U64}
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
    (hcold : ColdMaskSound (twOf rowI saved mask))
    (hdue1 : TwDue (twOf rowI saved mask) now)
    (hcl : arrive.Conn.close_row mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst
      { twOf rowI saved mask with
        reports := { (twOf rowI saved mask).reports with
          close := conn.CloseReport.Normal, pending := true } } = ok row1)
    (hrt : row.timers.retransmit.val ≤ now.val ∧
      row.timers.retransmit.val < seq.FAR.val)
    (hsyn_pa : HasFourTuple row.state → row.send.una = row.send.iss →
      ¬ (row.send.window = 0#u64 ∧ row.probe_answered = conn.Answered.Yes)) :
    ∃ es, TcpTopRel mem laws config key (raiseFlags row1 { s with rows := back (some row1) })
        (l ++ es) h ∧
      (tcpHostForm config.receive_bytes key).At now.val es ∧
      (∀ e ∈ es, (tcpHostForm config.receive_bytes key).Own e) ∧
      es = retEvs at_ row now (r1Fresh rowI) ++
        (TcpLayerTopTimersTickCloseRel.closeEntries now.val false false false .timeWaitDone .closedNormally).map
          (TcpLayerTopTimersTickCloseLog.closeEv (slotRecordId at_ row) (endsToPair row.ends)) ∧
      ∃ cs',
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog (l ++ es)) cs' ∧
      RowsInv mem laws config key (raiseFlags row1 { s with rows := back (some row1) }) cs' (l ++ es) ∧
      NotBeforeInv mem laws (raiseFlags row1 { s with rows := back (some row1) }) cs' (l ++ es) ∧ DueInv mem laws (raiseFlags row1 { s with rows := back (some row1) }) cs' (l ++ es) ∧
      ∀ n, n ≠ slotRecordId at_ row → cs' n = cs n := by
  obtain ⟨es, relation, atNow, own, suffix, postCs, postReads, postRows, postNb, postDue,
    sameOther, _⟩ := return_tw_close_step_with_timing hRel hR hRows hnb hdueBefore hnow
      hslot hmut hst hftw hmax retry hr2 hno hk present hnoProbe hcold hdue1 hcl hrt hsyn_pa
  exact ⟨es, relation, atNow, own, suffix, postCs, postReads, postRows, postNb, postDue, sameOther⟩

end

end TcpLayerTopTimersTickReturnTwClose

#print axioms TcpLayerTopTimersTickReturnTwClose.return_tw_close_step
