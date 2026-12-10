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
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Tick.Calm.Idle
import TcpLayer.Lemmas.Timers.Tick.Return.Listen.Step.ReturnListenKeepStepOnTime
import TcpLayer.Lemmas.Timers.Tick.Return.Rows
import TcpLayer.Lemmas.Timers.Tick.Return.Run
import TcpLayer.Effect.Tcp.TickRowForTake
import TcpLayer.Lemmas.Cookie.Tag

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopTimersTickSlot
open TcpLayerTopTimersTickFrame
open TcpLayerTopTimersTickLogParts
open TcpLayerTickRowForTake
open TcpLayerTopTimersTickHost
open TcpLayerTopTimersTickCalmIdle (IdleKept IdleNoClose)
open TcpLayerTopTimersTickCloseLog (closeEv closeEvs_frame)
open TcpLayerTopTimersTickReads (tickTag)
open TcpLayerTopTimersTickReturnRun
open TcpLayerTopTimersTickRto (clearLimitedTransmit rtoExpiryCount)
open TcpLayerTopTimersTickReturnRows (r1Reports r1Fresh idleKept_eq)
open TcpLayerTopTimersTickReturnReads (endInc csEnd closedTL)
open TcpLayerTopTimersTickReturnEnded (retEntries retAll retAll_close retEntries_quiet
  retEntries_time proj_retEntries)
open TcpLayerTopTimersTickReturnListenLog (listenAfter)
open TcpLayerTopHandshakeSynRecvEndNextListen (listenRow)

set_option autoImplicit false

namespace TcpLayerTopTimersTickReturnListenStep

variable {cookieKey : Option TcpCookieKey}

section

variable {cookieKey : Option TcpCookieKey}

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

theorem return_listen_keep_step {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
    {h : List LayerEv} {at_ : Usize} {row rowI : conn.Conn Bf Rn} {now : U64}
    {back : Option (conn.Conn Bf Rn) → Rw} {rs : conn.ReopenState} {cm : U8}
    (hRel : TcpTopRel mem laws config key cookieKey s l h)
    {cs : Nat → List (Inc Msg)}
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (hRows : RowsInv mem laws config key cookieKey s cs l)
    (hnb : NotBeforeInv mem laws s cs l)
    (hdueBefore : DueInv mem laws s cs l)
    (hnow : s.clock = now)
    (hslot : SlotSome mem s at_ row)
    (hmut : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut s.rows at_ = ok (some row, back))
    (hst : row.state = .SynReceived)
    (hback : TcpLayerReturnsToListen.returnsToListen row = true)
    (hmax : row.send.una.val < row.send.max.val)
    (retry : SynRetryMatches (cs := cs) at_ row)
    (hr2 : R2Hit row now)
    (hno : IdleNoClose row now)
    (hk : IdleKept ({ ({ row with now := now } : conn.Conn Bf Rn) with owes := true }) rowI now)
    (hrs : rs.from_tw = false)
    (hcold : ColdMaskSound (listenOf rowI rs cm))
    (hrt : row.timers.retransmit.val ≤ now.val ∧
      row.timers.retransmit.val < seq.FAR.val)
    (hsyn_pa : HasFourTuple row.state → row.send.una = row.send.iss →
      ¬ (row.send.window = 0#u64 ∧ row.probe_answered = conn.Answered.Yes))
    [noCookie : NoCookieKey cookieKey] :
    TcpTopRel mem laws config key cookieKey
        (raiseFlags (listenOf rowI rs cm) { s with rows := back (some (listenOf rowI rs cm)) })
        (l ++ retListenEvs at_ row now (r1Fresh rowI)) h ∧
      (tcpHostForm config.receive_bytes key (tcpCookieTags cookieKey)).At now.val (retListenEvs at_ row now (r1Fresh rowI)) ∧
      (∀ e ∈ retListenEvs at_ row now (r1Fresh rowI), (tcpHostForm config.receive_bytes key (tcpCookieTags cookieKey)).Own e) ∧
      ∃ cs',
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog (l ++ retListenEvs at_ row now (r1Fresh rowI))) cs' (tcpCookieTags cookieKey) ∧
      RowsInv mem laws config key cookieKey (raiseFlags (listenOf rowI rs cm) { s with rows := back (some (listenOf rowI rs cm)) }) cs' (l ++ retListenEvs at_ row now (r1Fresh rowI)) ∧
      NotBeforeInv mem laws (raiseFlags (listenOf rowI rs cm) { s with rows := back (some (listenOf rowI rs cm)) }) cs' (l ++ retListenEvs at_ row now (r1Fresh rowI)) ∧
      DueInv mem laws (raiseFlags (listenOf rowI rs cm) { s with rows := back (some (listenOf rowI rs cm)) }) cs' (l ++ retListenEvs at_ row now (r1Fresh rowI)) ∧
      ∀ n, n ≠ slotRecordId at_ row → cs' n = cs n  := by
  have noCookieEq := noCookie.eq
  subst noCookieEq
  exact (return_listen_keep_step_onTime hRel hR hRows hnb hdueBefore hnow hslot hmut hst hback
    hmax retry hr2 hno hk hrs hcold hrt hsyn_pa).1

#print axioms return_listen_keep_step

end
end TcpLayerTopTimersTickReturnListenStep
