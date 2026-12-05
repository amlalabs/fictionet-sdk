import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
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
import TcpLayer.Lemmas.Handshake.SynRecv.Settle
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Tick.Calm.Idle
import TcpLayer.Lemmas.Timers.Tick.Return.Listen.Close.ReturnListenCloseStepWithTiming
import TcpLayer.Lemmas.Timers.Tick.Return.Listen.Step.ReturnListenKeepStepOnTime
import TcpLayer.Lemmas.Timers.Tick.Return.Rows
import TcpLayer.Lemmas.Timers.Tick.Return.Run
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
open TcpLayerTopTimersTickCloseLog (closeEv closeEvs_frame closeEntry_time closeEntry_quiet)
open TcpLayerTopTimersTickReads (extendMany csAppend tickTag)
open TcpLayerTopTimersTickReturnRun
open TcpLayerTopTimersTickReturnRows (r1Reports r1Fresh idleKept_eq)
open TcpLayerTopTimersTickReturnReads (endInc endInc_eq closedTL)
open TcpLayerTopTimersTickReturnEnded (retEntries retAll retAll_close)
open TcpLayerTopTimersTickReturnListenStep (listenOf retEvs listen_record SynRetryMatches)
open TcpLayerTopHandshakeSynRecvEndNextListen (listenRow)

set_option autoImplicit false

namespace TcpLayerTopTimersTickReturnListenClose

section

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

theorem return_listen_close_step {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
    {h : List LayerEv} {at_ : Usize} {row rowI : conn.Conn Bf Rn} {now : U64}
    {back back2 : Option (conn.Conn Bf Rn) → Rw} {rs rs2 : conn.ReopenState} {cm : U8}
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
    (hop : row.opened = conn.Opened.Passive)
    (hnotw : ¬ (row.reopen.from_tw = true ∧ row.reopen.saved.isSome = true))
    (hmax : row.send.una.val < row.send.max.val)
    (retry : SynRetryMatches (cs := cs) at_ row)
    (hr2 : R2Hit row now)
    (hno : IdleNoClose row now)
    (hk : IdleKept ({ ({ row with now := now } : conn.Conn Bf Rn) with owes := true }) rowI now)
    (hrs2 : rs2.from_tw = false ∧ rs2.saved = none)
    (hcold : ColdMaskSound (listenOf rowI rs cm))
    (hconf : TcpLayerTopHandshakeSynRecvSettle.ListenConflict mem s at_ row.ends.local_port
      row.bound)
    (hmut2 : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut (back (some (listenOf rowI rs cm)))
      at_ = ok (some (listenOf rowI rs cm), back2))
    (hrt : row.timers.retransmit.val ≤ now.val ∧
      row.timers.retransmit.val < seq.FAR.val)
    (hsyn_pa : HasFourTuple row.state → row.send.una = row.send.iss →
      ¬ (row.send.window = 0#u64 ∧ row.probe_answered = conn.Answered.Yes)) :
    TcpTopRel mem laws config key
        (raiseFlags (listenOf rowI rs cm)
          { s with rows := back2 (some (closedOf (listenOf rowI rs cm) rs2)) })
        (l ++ retEvs at_ row now (r1Fresh rowI)) h ∧
      (tcpHostForm config.receive_bytes key).At now.val (retEvs at_ row now (r1Fresh rowI)) ∧
      (∀ e ∈ retEvs at_ row now (r1Fresh rowI), (tcpHostForm config.receive_bytes key).Own e) ∧
      ∃ cs',
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog (l ++ retEvs at_ row now (r1Fresh rowI))) cs' ∧
      RowsInv mem laws config key (raiseFlags (listenOf rowI rs cm) { s with rows := back2 (some (closedOf (listenOf rowI rs cm) rs2)) }) cs' (l ++ retEvs at_ row now (r1Fresh rowI)) ∧
      NotBeforeInv mem laws (raiseFlags (listenOf rowI rs cm) { s with rows := back2 (some (closedOf (listenOf rowI rs cm) rs2)) }) cs' (l ++ retEvs at_ row now (r1Fresh rowI)) ∧
      DueInv mem laws (raiseFlags (listenOf rowI rs cm) { s with rows := back2 (some (closedOf (listenOf rowI rs cm) rs2)) }) cs' (l ++ retEvs at_ row now (r1Fresh rowI)) ∧
      ∀ n, n ≠ slotRecordId at_ row → cs' n = cs n := by
  obtain ⟨postRel, atNow, owned, postCs, postReads, postRows, postNb, postDue, sameOther, _⟩ :=
    return_listen_close_step_with_timing hRel hR hRows hnb hdueBefore hnow hslot hmut hst hop
      hnotw hmax retry hr2 hno hk hrs2 hcold hconf hmut2 hrt hsyn_pa
  exact ⟨postRel, atNow, owned, postCs, postReads, postRows, postNb, postDue, sameOther⟩

#print axioms return_listen_close_step

end
end TcpLayerTopTimersTickReturnListenClose
