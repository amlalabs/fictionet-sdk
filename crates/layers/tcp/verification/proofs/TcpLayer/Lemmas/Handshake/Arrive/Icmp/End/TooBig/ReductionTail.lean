import TcpLayer.Lemmas.Frame.DeviceMssSync
import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.SendStream
import TcpProtoSpec.Cubic
import Endpoints
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Effect.Tcp.StepClock
import TcpLayer.Inv.TopInv.DeferredRtoOriginSnocReceivedNp
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowCongestionHistory
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.ClockFrame
import TcpLayer.Lemmas.Close.Arrive.Open.FinRfc.StalledSinceSnocReceived
import TcpLayer.Lemmas.Data.General.Go.Reads.Append
import TcpLayer.Lemmas.Data.General.Go.Syns
import TcpLayer.Lemmas.Data.General.Proc.Evs
import TcpLayer.Lemmas.Data.HostBurst.InternalConnEvFlatMapEmpty
import TcpLayer.Lemmas.Data.Kept.OnTimeSnocHostRefused
import TcpLayer.Lemmas.Data.OnTime.ExtendOwn
import TcpLayer.Lemmas.Data.Proc.RetransObs.RetransObsSnocReceived
import TcpLayer.Lemmas.Data.Rfc.RecReadsSnocLastDataUser
import TcpLayer.Lemmas.Frame.Fields
import TcpLayer.Lemmas.Frame.Host
import TcpLayer.Lemmas.Frame.Host.Due
import TcpLayer.Lemmas.Frame.Reads.KeptTo
import TcpLayer.Lemmas.Frame.Reads.RowMatchesIncRowFrame
import TcpLayer.Lemmas.Frame.RowBoundsOfRowsInv
import TcpLayer.Lemmas.Frame.Trans
import TcpLayer.Lemmas.Handshake.Arrive.Icmp.End.Lists
import TcpLayer.Lemmas.Handshake.Arrive.Icmp.End.Path.Checks
import TcpLayer.Lemmas.Handshake.Arrive.Icmp.End.Path.Cong
import TcpLayer.Lemmas.Handshake.Arrive.Icmp.End.Path.Ecn
import TcpLayer.Lemmas.Handshake.Arrive.Icmp.End.Path.Effect
import TcpLayer.Lemmas.Handshake.Arrive.Icmp.End.Path.Records
import TcpLayer.Lemmas.Handshake.Arrive.Icmp.Helpers
import TcpLayer.Lemmas.Handshake.Arrive.Icmp.Note
import TcpLayer.Lemmas.Handshake.Conn.Specs.UserTimeoutDeadlineSpec
import TcpLayer.Lemmas.Handshake.Host.Log.WireCloseOrigin
import TcpLayer.Lemmas.Handshake.Host.Specs.CallOpenActiveRefusedListen
import TcpLayer.Lemmas.Handshake.Icmp.Specs.FlightAbort.IcmpOpeningHardActiveResult
import TcpLayer.Lemmas.Handshake.Icmp.Specs.PathMtu.CongestionLeSmssCap
import TcpLayer.Lemmas.Handshake.Icmp.Specs.PathMtu.PathMtuSpec
import TcpLayer.Lemmas.Handshake.Icmp.Specs.Quoted
import TcpLayer.Lemmas.Handshake.Reclaim.AgreedOkSnocClosed
import TcpLayer.Lemmas.Handshake.Tick.Trace.CongestionNowNoneOfNotEstablished
import TcpLayer.Lemmas.Handshake.UserTrace.RtoAtReactionSnocUser
import TcpLayer.Lemmas.Recoverable.ConnLogs
import TcpLayer.Lemmas.Recoverable.Entry
import TcpLayer.Lemmas.Recoverable.Host.Lists
import TcpLayer.Lemmas.Recoverable.Recoverable
import TcpLayer.Lemmas.RouteFree
import TcpLayer.Lemmas.Row.Path
import TcpLayer.Lemmas.Row.Path.Native.CapAfterWrite
import TcpLayer.Lemmas.Row.Reads.ClosingNoTextOfNotClosing
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.RowsInvPlus.Steps
import TcpLayer.Lemmas.Sack.Newest
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Stream.Closed.IdleExpiry
import TcpLayer.Lemmas.Timers.Tick.Close.Row
import TcpLayer.Lemmas.Timers.Tick.RecordInputs
import TcpLayer.Lemmas.Timers.Tick.Rto.Rmi.Log.SameR1StallAppendStallQuiet
import TcpLayer.Lemmas.Timers.Tick.Shared.EvTimeLeOfRecReads
import TcpLayer.Lemmas.Timers.Tick.Shared.IncReopensExtendLast
import TcpLayer.Lemmas.Timers.UserTimeout.ReportSoundUserTimeoutAfterClose
import TcpLayer.Lemmas.User.SetTimestampsPreservesUnsettledSynOffer
import TcpLayer.Effect.Icmp.Constants
import TcpLayer.Effect.Seq.Constants
import TcpLayer.Lemmas.Cookie.NoRebuilt
import TcpLayer.Lemmas.Log.ReleasedIn
import TcpLayer.Inv.PathRetry.Kept
import TcpLayer.Lemmas.Handshake.Arrive.Icmp.End.Path.Armed
import TcpLayer.Lemmas.Handshake.Arrive.Icmp.End.Path.Retry
import TcpLayer.Lemmas.Cookie.Tag
import TcpLayer.Lemmas.Handshake.Icmp.Specs.PathMtu.SmssLeSendMss

/-! # TcpLayerTopHandshakeArriveIcmpEnd: arrive_icmp_too_big_records -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerAcceptable (ok_of_spec lift_seq_spec)
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTopHandshakeSpecs
open TcpLayerTopHandshakeRowSpecs
open TcpLayerTopHandshakeConnSpecs
open TcpLayerTopHandshakeHostSpecs
open TcpLayerTopHandshakeHostLog
open TcpLayerTopHandshakeArriveDispatch
open TcpLayerTopHandshakeUserTrace
open TcpLayerTopHandshakeReclaim
open TcpLayerTopHandshakeIcmpTrace
open TcpLayerTopHandshakeIcmpSpecs
open TcpLayerTopHandshakeArriveIcmp
open TcpLayerTopRecoverable
set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeArriveIcmpEnd

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}
open TcpLayerScoreboard (ok_inj)

variable {M Bf Rn Rw Ow : Type}


abbrev tooBigReductionLog (incPath : Inc Msg) (t : Nat)
    (e : fictionet_interface_datagrams.Errored (Slice U8)) (ipHdr : Nat) (reported : U32) :
    List (Entry Msg) :=
  entries incPath.log ++ [.icmp t (tcpErroredOf e),
    .wire (.pathMtuReduced t (flooredLimit (reported.val - ipHdr)))]

abbrev tooBigIncAfterReduction (incPath : Inc Msg) (t : Nat)
    (e : fictionet_interface_datagrams.Errored (Slice U8)) (ipHdr : Nat) (reported : U32) :
    Inc Msg :=
  { incPath with own := incPath.own ++ [.entry (.icmp t (tcpErroredOf e)),
    .entry (.wire (.pathMtuReduced t (flooredLimit (reported.val - ipHdr))))] }

abbrev tooBigCongestionTail (t : Nat) (current : Option CongestionVars) : List (Entry Msg) :=
  current.toList.map (Entry.congestion t)

abbrev tooBigIncAfterReductionTail (incPath : Inc Msg) (t : Nat)
    (e : fictionet_interface_datagrams.Errored (Slice U8)) (ipHdr : Nat) (reported : U32)
    (current : Option CongestionVars) : Inc Msg :=
  { tooBigIncAfterReduction incPath t e ipHdr reported with
    own := (tooBigIncAfterReduction incPath t e ipHdr reported).own ++
      (tooBigCongestionTail t current).map Ev.entry }

abbrev tooBigReductionTailTags (incPath : Inc Msg) (t : Nat)
    (e : fictionet_interface_datagrams.Errored (Slice U8)) (ipHdr : Nat) (reported : U32)
    (current : Option CongestionVars) : List (Tagged Msg) :=
  [⟨some incPath.pair, none, .entry (.icmp t (tcpErroredOf e))⟩,
    ⟨none, none, .entry (.wire (.pathMtuReduced t (flooredLimit (reported.val - ipHdr))))⟩] ++
    (tooBigCongestionTail t current).map (fun entry => ⟨none, none, .entry entry⟩)

abbrev tooBigReductionTailBatch (nm : Nat) (incPath : Inc Msg) (t : Nat)
    (e : fictionet_interface_datagrams.Errored (Slice U8)) (ipHdr : Nat) (reported : U32)
    (current : Option CongestionVars) : List (CallsEv Msg) :=
  (tooBigReductionTailTags incPath t e ipHdr reported current).map
    (fun tag => .host (.conn nm tag))

abbrev tooBigReductionTailCalls (nm : Nat) (incPath : Inc Msg) (t : Nat)
    (e : fictionet_interface_datagrams.Errored (Slice U8)) (ipHdr : Nat) (reported : U32)
    (current : Option CongestionVars) : List (CallsEv Msg) :=
  .clockTick t :: tooBigReductionTailBatch nm incPath t e ipHdr reported current

theorem tooBig_incAfterReduction_entries (incPath : Inc Msg) (t : Nat)
    (e : fictionet_interface_datagrams.Errored (Slice U8)) (ipHdr : Nat) (reported : U32) :
    entries (tooBigIncAfterReduction incPath t e ipHdr reported).log =
      tooBigReductionLog incPath t e ipHdr reported := by
  change entries (incPath.carried ++ (incPath.own ++ _)) = _
  rw [← List.append_assoc, TcpLayerTopRecoverable.entries_append]
  rfl

theorem tooBig_neutralCongestionTail (t : Nat) (current : Option CongestionVars) :
    proj (tooBigCongestionTail t current) = [] := by
  cases current <;> rfl

theorem tooBig_reductionTail_entries (incPath : Inc Msg) (t : Nat)
    (e : fictionet_interface_datagrams.Errored (Slice U8)) (ipHdr : Nat) (reported : U32)
    (current : Option CongestionVars) :
    entries (tooBigIncAfterReductionTail incPath t e ipHdr reported current).log =
      tooBigReductionLog incPath t e ipHdr reported ++ tooBigCongestionTail t current := by
  change entries ((tooBigIncAfterReduction incPath t e ipHdr reported).carried ++
    ((tooBigIncAfterReduction incPath t e ipHdr reported).own ++
      (tooBigCongestionTail t current).map Ev.entry)) = _
  rw [← List.append_assoc, TcpLayerTopRecoverable.entries_append,
    show entries ((tooBigIncAfterReduction incPath t e ipHdr reported).carried ++
      (tooBigIncAfterReduction incPath t e ipHdr reported).own) =
      tooBigReductionLog incPath t e ipHdr reported from
        tooBig_incAfterReduction_entries incPath t e ipHdr reported]
  cases current <;> rfl

theorem tooBig_reductionTail_proto (incPath : Inc Msg) (t : Nat)
    (e : fictionet_interface_datagrams.Errored (Slice U8)) (ipHdr : Nat) (reported : U32)
    (current : Option CongestionVars) :
    (tooBigIncAfterReductionTail incPath t e ipHdr reported current).proto =
      incPath.proto ++ [.pathMtuReduced t (flooredLimit (reported.val - ipHdr))] := by
  let room := flooredLimit (reported.val - ipHdr)
  change proj (entries (tooBigIncAfterReductionTail incPath t e ipHdr reported current).log) = _
  rw [tooBig_reductionTail_entries]
  change proj ((entries incPath.log ++ [.icmp t (tcpErroredOf e),
    .wire (.pathMtuReduced t room)]) ++ tooBigCongestionTail t current) = _
  rw [TcpLayerTopDataRfc.proj_append, TcpLayerTopDataRfc.proj_append,
    show proj ([.icmp t (tcpErroredOf e), .wire (.pathMtuReduced t room)] :
      List (Entry Msg)) = [.pathMtuReduced t room] from rfl,
    tooBig_neutralCongestionTail t current, List.append_nil]
  rfl

theorem tooBig_reductionTail_calls_log (l : List (CallsEv Msg)) (nm : Nat) (incPath : Inc Msg)
    (t : Nat) (e : fictionet_interface_datagrams.Errored (Slice U8)) (ipHdr : Nat)
    (reported : U32) (current : Option CongestionVars) :
    toHostLog (l ++ tooBigReductionTailCalls nm incPath t e ipHdr reported current) =
      toHostLog (l ++ [.clockTick t]) ++
        (tooBigReductionTailTags incPath t e ipHdr reported current).map (HostEv.conn nm) := by
  unfold tooBigReductionTailCalls tooBigReductionTailBatch
  rw [← List.singleton_append, ← List.append_assoc, toHostLog_append]
  cases current <;> rfl

theorem tooBig_pathRowAfterReduction {mem : memory.Memory M Bf Rn Rw Ow}
    (row reduced row1 : conn.Conn Bf Rn) (incPath : Inc Msg) (t : Nat)
    (e : fictionet_interface_datagrams.Errored (Slice U8))
    (mtu : U32) (qtl qihl : U16) (hft : HasFourTuple row.state)
    (path : icmp.Conn.path_mtu
      mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst
      row mtu qtl qihl = ok reduced)
    (pathCong : TcpLayerTopRowPath.RowPathCong deviceMtu row incPath)
    (cappedPath : ∀ inc : Inc Msg, TcpLayerTopRowPath.RowPathCong deviceMtu reduced inc →
      TcpLayerTopRowPath.RowPathCong deviceMtu row1 inc)
    (reported : U32)
    (written : PathMtuWrite row reduced reported.val
      (TcpLayerTopRowPathNative.rowIpHeader row) (TcpLayerTopRowPath.rowOptions row))
    (inc' : Inc Msg) (tail : List (Entry Msg))
    (logged : entries inc'.log =
      tooBigReductionLog incPath t e (TcpLayerTopRowPathNative.rowIpHeader row) reported ++ tail)
    (neutral : ∀ entry ∈ tail, ∀ time limit,
      entry ≠ .wire (.pathMtuReduced time limit) ∧
      entry ≠ .wire (.pathMtuConfirmed time limit)) :
    TcpLayerTopRowPath.RowPathCong deviceMtu row1 inc' := by
  let reductionLog (reported : U32) :=
    entries incPath.log ++ [.icmp t (tcpErroredOf e),
      .wire (.pathMtuReduced t
        (flooredLimit (reported.val - TcpLayerTopRowPathNative.rowIpHeader row)))]
  have floor := path_mtu_preserves_floor
    mem.coreconvertAsRefSelf_BufferSliceU8Inst
    mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst
    mem.coreconvertAsMutSelf_RunsSliceRunInst
    mtu qtl qihl path (pathCong.path_floor hft)
  apply cappedPath inc'
  refine TcpLayerTopRowPathNative.RowPathCong.of_write pathCong written
    (by scalar_tac) (fun _ => floor) ?_
  intro rb key
  unfold TcpLayerTopRowPath.cfgPath
  change pathLimit _ (proj (entries inc'.log)) =
    min (pathLimit _ (proj (entries incPath.log)))
      (flooredLimit (reported.val - TcpLayerTopRowPathNative.rowIpHeader row))
  rw [logged]
  simpa only [reductionLog, List.cons_append, List.nil_append, List.append_assoc] using
    TcpLayerTopRowPath.pathLimit_proj_append_reduced
      ((tcpLocalConfigOf rb deviceMtu key).pathVersion (TcpLayerTopRowPath.rowIpVersion row))
      (entries incPath.log) [.icmp t (tcpErroredOf e)] tail t
      (flooredLimit (reported.val - TcpLayerTopRowPathNative.rowIpHeader row))
      (by
        intro entry member time limit
        rw [List.mem_singleton] at member
        subst entry
        constructor <;> intro incompatible <;> cases incompatible)
      neutral

theorem tooBig_reduced_record_tail {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : TcpHostConfig} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (e : fictionet_interface_datagrams.Errored (Slice U8))
    (cs : Nat → List (Inc Msg))
    (hproto6 : (tcpErroredOf e).protocol = 6)
    (at_ : Usize) (row reduced row1 : conn.Conn Bf Rn)
    (hft : HasFourTuple row.state)
    (hqpair_row : icmpQuotedPair (tcpErroredOf e) = some (endsToPair row.ends))
    (mtu : U32) (qtl qihl : U16)
    (path : icmp.Conn.path_mtu
      mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst
      row mtu qtl qihl = ok reduced)
    (frame : IcmpPathRowFrame row reduced row1)
    (selectedFamily : quotedNetworkIpv6 row.ends.network = (tcpErroredOf e).ipv6)
    (below : ¬ (if (tcpErroredOf e).ipv6 then mtu < icmp.MTU_MIN_V6
      else mtu ≠ 0#u32 ∧ mtu < icmp.MTU_MIN_V4))
    (incPath : Inc Msg)
    (clockedRel : TcpTopRel mem laws config key cookieKey deviceMtu
      (TcpLayerStepClock.stepped s now)
      (l ++ [.clockTick ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now)]) h)
    (pathReads : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog (l ++ [.clockTick ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now)]))
      cs (tcpCookieTags cookieKey))
    (pathRows : RowsInv mem laws config key cookieKey deviceMtu (TcpLayerStepClock.stepped s now) cs
      (l ++ [.clockTick ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now)]) ∧
      TcpLayerTopRowsInvPlus.RecordsInv deviceMtu laws (TcpLayerStepClock.stepped s now) cs)
    (selectedPath : SlotSome mem (TcpLayerStepClock.stepped s now) at_ row)
    (lastPath : (cs (slotRecordId at_ row)).getLast? = some incPath)
    (matchedPath : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws)
      (l ++ [.clockTick ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now)])
      (slotRecordId at_ row) row incPath)
    (pathCong : TcpLayerTopRowPath.RowPathCong deviceMtu row incPath)
    (livePath : row.state ≠ .TimeWait)
    (net : Network)
    (networkRead : network incPath.pair = some net)
    (eventOk : ∀ entry ∈ incPath.own, entry.Ok net)
    (trace : EndpointTraceUntimed (tcpLocalConfigOf (config.receive_bytes (slotRecordId at_ row)) deviceMtu) key net 0
      tcpEndpointConfig incPath.agreed (entries incPath.log) incPath.start.isReopened
      (hostStaleOffer (toHostLog (l ++ [.clockTick ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now)])) cs (slotRecordId at_ row) incPath)
      (hostHandedOff (toHostLog (l ++ [.clockTick ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now)])) cs (slotRecordId at_ row) incPath)
      (incPath.own.any Ev.isRebuilt))
    (started : phase incPath.agreed incPath.proto ≠ .start)
    (logTime : ∀ event ∈ toHostLog (l ++ [.clockTick ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now)]),
      ∀ time, event.time = some time →
        time ≤ (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now)
    (traceTime : ∀ entry ∈ entries incPath.log,
      entry.time ≤ (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now)
    (notSynRecv : established incPath.agreed incPath.proto = true → row.state ≠ .SynReceived)
    (explicitTrace :
      mtu ≠ 0#u32 →
      min reduced.send_cold.path_mss.val
        (TcpLayerTopRowPath.cfgPath deviceMtu (config.receive_bytes (slotRecordId at_ row)) key
          (TcpLayerTopRowPath.rowIpVersion row) [] - fixedHeaderLen) <
      min row.send_cold.path_mss.val
        (TcpLayerTopRowPath.cfgPath deviceMtu (config.receive_bytes (slotRecordId at_ row)) key
          (TcpLayerTopRowPath.rowIpVersion row) [] - fixedHeaderLen) →
      PathMtuWrite row reduced mtu.val
        (TcpLayerTopRowPathNative.rowIpHeader row) (TcpLayerTopRowPath.rowOptions row) ∧
      EndpointTraceUntimed (tcpLocalConfigOf (config.receive_bytes (slotRecordId at_ row)) deviceMtu) key net 0
        tcpEndpointConfig incPath.agreed
        (entries incPath.log ++ [.icmp ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now) (tcpErroredOf e),
          .wire (.pathMtuReduced ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now)
            (flooredLimit (mtu.val - if (tcpErroredOf e).ipv6 then 40 else 20)))])
        incPath.start.isReopened
        (hostStaleOffer (toHostLog (l ++ [.clockTick ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now)])) cs (slotRecordId at_ row) incPath)
        (hostHandedOff (toHostLog (l ++ [.clockTick ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now)])) cs (slotRecordId at_ row) incPath)
        (incPath.own.any Ev.isRebuilt) ∧
      NoPendingEndpointObligations tcpEndpointConfig incPath.agreed
        (entries incPath.log ++ [.icmp ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now) (tcpErroredOf e),
          .wire (.pathMtuReduced ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now)
            (flooredLimit (mtu.val - if (tcpErroredOf e).ipv6 then 40 else 20)))])
        incPath.start.isReopened (incPath.own.any Ev.isRebuilt))
    (legacyTrace :
      (tcpErroredOf e).ipv6 = false → mtu = 0#u32 →
      min reduced.send_cold.path_mss.val
        (TcpLayerTopRowPath.cfgPath deviceMtu (config.receive_bytes (slotRecordId at_ row)) key
          (TcpLayerTopRowPath.rowIpVersion row) [] - fixedHeaderLen) <
      min row.send_cold.path_mss.val
        (TcpLayerTopRowPath.cfgPath deviceMtu (config.receive_bytes (slotRecordId at_ row)) key
          (TcpLayerTopRowPath.rowIpVersion row) [] - fixedHeaderLen) →
      ∃ reported : U32,
        icmp.plateau_below (legacyPathMtuInput row qtl qihl) = ok reported ∧
        PathMtuWrite row reduced reported.val 20 (TcpLayerTopRowPath.rowOptions row) ∧
        EndpointTraceUntimed (tcpLocalConfigOf (config.receive_bytes (slotRecordId at_ row)) deviceMtu) key net 0
          tcpEndpointConfig incPath.agreed
          (entries incPath.log ++ [.icmp ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now) (tcpErroredOf e),
            .wire (.pathMtuReduced ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now)
              (flooredLimit (reported.val - 20)))])
          incPath.start.isReopened
          (hostStaleOffer (toHostLog (l ++ [.clockTick ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now)])) cs (slotRecordId at_ row) incPath)
          (hostHandedOff (toHostLog (l ++ [.clockTick ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now)])) cs (slotRecordId at_ row) incPath)
          (incPath.own.any Ev.isRebuilt) ∧
        NoPendingEndpointObligations tcpEndpointConfig incPath.agreed
          (entries incPath.log ++ [.icmp ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now) (tcpErroredOf e),
            .wire (.pathMtuReduced ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now)
              (flooredLimit (reported.val - 20)))])
          incPath.start.isReopened (incPath.own.any Ev.isRebuilt))
    (cut : min reduced.send_cold.path_mss.val
        (TcpLayerTopRowPath.cfgPath deviceMtu (config.receive_bytes (slotRecordId at_ row)) key
          (TcpLayerTopRowPath.rowIpVersion row) [] - fixedHeaderLen) <
      min row.send_cold.path_mss.val
        (TcpLayerTopRowPath.cfgPath deviceMtu (config.receive_bytes (slotRecordId at_ row)) key
          (TcpLayerTopRowPath.rowIpVersion row) [] - fixedHeaderLen)) :
    let t := (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now
    let pathOffer := hostStaleOffer (toHostLog (l ++ [.clockTick t])) cs (slotRecordId at_ row) incPath
    let pathHanded := hostHandedOff (toHostLog (l ++ [.clockTick t])) cs (slotRecordId at_ row) incPath
    ∃ (reported : U32) (current : Option CongestionVars) (init : List (Inc Msg)),
      cs (slotRecordId at_ row) = init ++ [incPath] ∧
      PathMtuWrite row reduced reported.val
        (TcpLayerTopRowPathNative.rowIpHeader row) (TcpLayerTopRowPath.rowOptions row) ∧
      let next := tooBigIncAfterReductionTail incPath t e (TcpLayerTopRowPathNative.rowIpHeader row) reported current
      let calls := tooBigReductionTailCalls (slotRecordId at_ row) incPath t e (TcpLayerTopRowPathNative.rowIpHeader row) reported current
      HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
        (toHostLog (l ++ calls))
        (Function.update cs (slotRecordId at_ row) (init ++ [next])) (tcpCookieTags cookieKey) ∧
      (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).At t calls ∧
      next.Ok (tcpLocalConfigOf (config.receive_bytes (slotRecordId at_ row)) deviceMtu) key 0 tcpEndpointConfig pathOffer pathHanded ∧
      TcpLayerTopRowPath.RowPathCong deviceMtu row1 next ∧
      (∀ event ∈ next.proto, ∀ time limit,
        (event = .pathMtuReduced time limit ∨ event = .pathMtuConfirmed time limit) →
          fixedHeaderLen + 12 ≤ limit) ∧
      NoPendingEndpointObligations tcpEndpointConfig next.agreed
        (entries next.log) next.start.isReopened (next.own.any Ev.isRebuilt) ∧
      congestionNow (entries next.log) = current ∧
      (established incPath.agreed incPath.proto = true ↔ current.isSome = true) ∧
      (∀ record, current = some record →
        record.cwnd = row1.congestion.cwnd.val ∧
        record.ssthresh = row1.congestion.ssthresh.val ∧
        record.smss = row1.congestion.mss.val) := by
  let v6 : Bool := (tcpErroredOf e).ipv6
  have below : ¬ (if v6 then mtu < icmp.MTU_MIN_V6 else mtu ≠ 0#u32 ∧ mtu < icmp.MTU_MIN_V4) := below
  let t := (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now
  let pathOffer := hostStaleOffer (toHostLog (l ++ [.clockTick t])) cs (slotRecordId at_ row) incPath
  let pathHanded := hostHandedOff (toHostLog (l ++ [.clockTick t])) cs (slotRecordId at_ row) incPath
  let pathCap := TcpLayerTopRowPath.cfgPath deviceMtu (config.receive_bytes (slotRecordId at_ row)) key
    (TcpLayerTopRowPath.rowIpVersion row) [] - fixedHeaderLen
  have recorded := List.mem_of_getLast? lastPath
  have record := pathReads.1 (slotRecordId at_ row) matchedPath.in_names
  have nativeEffect := selected_too_big_native_effect _ _ _ _ path frame.afterShape frame.keepsOwed
  have cappedPath (inc : Inc Msg) (matched : TcpLayerTopRowPath.RowPathCong deviceMtu reduced inc) :
      TcpLayerTopRowPath.RowPathCong deviceMtu row1 inc := by
    rw [frame.afterShape]
    exact matched.of_same (fun f t => ⟨f, t⟩) rfl rfl rfl rfl (fun _ => rfl)
  let reductionLog (reported : U32) :=
    entries incPath.log ++ [.icmp t (tcpErroredOf e),
      .wire (.pathMtuReduced t
        (flooredLimit (reported.val - TcpLayerTopRowPathNative.rowIpHeader row)))]
  let incAfterReduction (reported : U32) : Inc Msg :=
    { incPath with own := incPath.own ++ [.entry (.icmp t (tcpErroredOf e)),
      .entry (.wire (.pathMtuReduced t
        (flooredLimit (reported.val - TcpLayerTopRowPathNative.rowIpHeader row))))] }
  have incAfterReductionEntries := tooBig_incAfterReduction_entries incPath t e (TcpLayerTopRowPathNative.rowIpHeader row)
  let congestionTail (current : Option CongestionVars) : List (Entry Msg) :=
    current.toList.map (Entry.congestion t)
  have neutralCongestionTail := tooBig_neutralCongestionTail t
  let incAfterReductionTail (reported : U32) (current : Option CongestionVars) : Inc Msg :=
    { incAfterReduction reported with
      own := (incAfterReduction reported).own ++ (congestionTail current).map Ev.entry }
  have reductionTailEntries := tooBig_reductionTail_entries incPath t e (TcpLayerTopRowPathNative.rowIpHeader row)
  let reductionTailTags (reported : U32) (current : Option CongestionVars) : List (Tagged Msg) :=
    [⟨some incPath.pair, none, .entry (.icmp t (tcpErroredOf e))⟩,
      ⟨none, none, .entry (.wire (.pathMtuReduced t
        (flooredLimit (reported.val - TcpLayerTopRowPathNative.rowIpHeader row))))⟩] ++
      (congestionTail current).map (fun entry => ⟨none, none, .entry entry⟩)
  have reductionTailProto := tooBig_reductionTail_proto incPath t e (TcpLayerTopRowPathNative.rowIpHeader row)
  let reductionTailBatch (reported : U32) (current : Option CongestionVars) :
      List (CallsEv Msg) :=
    (reductionTailTags reported current).map
      (fun tag => .host (.conn (slotRecordId at_ row) tag))
  let reductionTailCalls (reported : U32) (current : Option CongestionVars) :
      List (CallsEv Msg) :=
    .clockTick t :: reductionTailBatch reported current
  have reductionTailCallsLog := tooBig_reductionTail_calls_log l (slotRecordId at_ row) incPath t e (TcpLayerTopRowPathNative.rowIpHeader row)
  have pathRowAfterReduction := tooBig_pathRowAfterReduction row reduced row1 incPath t e mtu qtl qihl hft path pathCong cappedPath
  have congestionAfterReduction (reported : U32)
      (written : PathMtuWrite row reduced reported.val
        (TcpLayerTopRowPathNative.rowIpHeader row) (TcpLayerTopRowPath.rowOptions row))
      (establishedRow : established incPath.agreed incPath.proto = true) :
      ∃ current, CongestionRecordOk (tcpLocalConfigOf (config.receive_bytes (slotRecordId at_ row)) deviceMtu key)
        net incPath.agreed
        (entries incPath.log ++ [.icmp t (tcpErroredOf e),
          .wire (.pathMtuReduced t
            (flooredLimit (reported.val - TcpLayerTopRowPathNative.rowIpHeader row)))]) current ∧
        current.cwnd = row1.congestion.cwnd.val ∧
        current.ssthresh = row1.congestion.ssthresh.val ∧
        current.smss = row1.congestion.mss.val := by
    obtain ⟨⟨previous, seen, oldWindow, oldThreshold, oldMss⟩, _⟩ :=
      matchedPath.cong_sync hft establishedRow
    obtain ⟨_, _, _, _, _, _, _, _, sameMss, _, window, threshold, mss⟩ := nativeEffect
    have routes := TcpLayerTopRouteFree.routeFree_of_kept
      clockedRel.kept.below clockedRel.kept.above pathReads
      matchedPath.in_names incPath recorded
    have notSynSent := TcpLayerTopTimersTickRecordInputs.not_synSent_of_established
      matchedPath establishedRow
    have cap := TcpLayerTopRowPathNative.RowPathCong.cap_after_write
      matchedPath pathCong routes hft livePath notSynSent establishedRow
      (config.receive_bytes (slotRecordId at_ row)) key net networkRead written t (tcpErroredOf e)
    let current : CongestionVars :=
      { previous with
        cwnd := row1.congestion.cwnd.val,
        ssthresh := row1.congestion.ssthresh.val,
        smss := row1.congestion.mss.val }
    refine ⟨current, ?_, rfl, rfl, rfl⟩
    exact congestion_record_after_path_reduction
      (tcpLocalConfigOf (config.receive_bytes (slotRecordId at_ row)) deviceMtu key) net incPath.agreed
      (entries incPath.log) t
      (flooredLimit (reported.val - TcpLayerTopRowPathNative.rowIpHeader row)) (tcpErroredOf e)
      previous current seen
      (by simpa only [current, oldWindow] using window (notSynRecv establishedRow))
      (by simpa only [current, oldThreshold, threshold] using
        Nat.le_refl row.congestion.ssthresh.val)
      (by simpa only [current, sameMss] using cap)
      (by simpa only [current, oldMss] using mss)
  have incAfterReductionOk (reported : U32)
      (traced : EndpointTraceUntimed (tcpLocalConfigOf (config.receive_bytes (slotRecordId at_ row)) deviceMtu) key net 0
        tcpEndpointConfig incPath.agreed (reductionLog reported) incPath.start.isReopened pathOffer pathHanded (incPath.own.any Ev.isRebuilt)) :
      (incAfterReduction reported).Ok (tcpLocalConfigOf (config.receive_bytes (slotRecordId at_ row)) deviceMtu) key 0
        tcpEndpointConfig pathOffer pathHanded := by
    refine ⟨net, networkRead, ?_, ?_⟩
    · intro entry member
      change entry ∈ incPath.own ++ [_, _] at member
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with old | rfl | rfl
      · exact eventOk entry old
      · trivial
      · trivial
    · change EndpointTraceUntimed (tcpLocalConfigOf (config.receive_bytes (slotRecordId at_ row)) deviceMtu) key net 0
        tcpEndpointConfig incPath.agreed (entries (incAfterReduction reported).log)
        incPath.start.isReopened pathOffer pathHanded _
      rw [incAfterReductionEntries]
      exact_flag traced
  have reducingTrace
      (cut : min reduced.send_cold.path_mss.val pathCap <
        min row.send_cold.path_mss.val pathCap) :
      ∃ reported : U32,
        PathMtuWrite row reduced reported.val
          (TcpLayerTopRowPathNative.rowIpHeader row) (TcpLayerTopRowPath.rowOptions row) ∧
        EndpointTraceUntimed (tcpLocalConfigOf (config.receive_bytes (slotRecordId at_ row)) deviceMtu) key net 0
          tcpEndpointConfig incPath.agreed (reductionLog reported) incPath.start.isReopened pathOffer pathHanded (incPath.own.any Ev.isRebuilt) ∧
        NoPendingEndpointObligations tcpEndpointConfig incPath.agreed
          (reductionLog reported) incPath.start.isReopened (incPath.own.any Ev.isRebuilt) := by
    have ipHeader : TcpLayerTopRowPathNative.rowIpHeader row = if v6 then 40 else 20 := by
      cases network : row.ends.network with
      | V4 _ _ =>
        have family : v6 = false := by
          simpa only [network, quotedNetworkIpv6] using selectedFamily.symm
        simp [TcpLayerTopRowPathNative.rowIpHeader, TcpLayerTopRowPath.rowIpVersion,
          network, family]
      | V6 _ _ =>
        have family : v6 = true := by
          simpa only [network, quotedNetworkIpv6] using selectedFamily.symm
        simp [TcpLayerTopRowPathNative.rowIpHeader, TcpLayerTopRowPath.rowIpVersion,
          network, family]
    by_cases zero : mtu = 0#u32
    · have ipv4 : v6 = false := by
        cases family : v6
        · rfl
        · exfalso
          apply below
          simp only [family, ↓reduceIte, zero]
          rewrite [icmp.MTU_MIN_V6_eq]
          decide
      have header : TcpLayerTopRowPathNative.rowIpHeader row = 20 := by
        simpa only [ipv4, Bool.false_eq_true, ↓reduceIte] using ipHeader
      obtain ⟨reported, _, written, nextTrace, nextPending⟩ :=
        legacyTrace ipv4 zero cut
      exact ⟨reported, by simpa only [header] using written,
        by simpa only [reductionLog, header] using nextTrace,
        by simpa only [reductionLog, header] using nextPending⟩
    · obtain ⟨written, nextTrace, nextPending⟩ := explicitTrace zero cut
      exact ⟨mtu, written, by simpa only [reductionLog, ipHeader] using nextTrace,
        by simpa only [reductionLog, ipHeader] using nextPending⟩
  have traceAfterReduction (reported : U32)
      (written : PathMtuWrite row reduced reported.val
        (TcpLayerTopRowPathNative.rowIpHeader row) (TcpLayerTopRowPath.rowOptions row))
      (establishedRow : established incPath.agreed incPath.proto = true)
      (pathTrace : EndpointTraceUntimed (tcpLocalConfigOf (config.receive_bytes (slotRecordId at_ row)) deviceMtu) key net 0
        tcpEndpointConfig incPath.agreed (reductionLog reported) incPath.start.isReopened pathOffer pathHanded (incPath.own.any Ev.isRebuilt))
      (pathPending : NoPendingEndpointObligations tcpEndpointConfig incPath.agreed
        (reductionLog reported) incPath.start.isReopened (incPath.own.any Ev.isRebuilt)) :
      ∃ current : CongestionVars,
        current.cwnd = row1.congestion.cwnd.val ∧
        current.ssthresh = row1.congestion.ssthresh.val ∧
        current.smss = row1.congestion.mss.val ∧
        EndpointTraceUntimed (tcpLocalConfigOf (config.receive_bytes (slotRecordId at_ row)) deviceMtu) key net 0
          tcpEndpointConfig incPath.agreed
          (reductionLog reported ++ [.congestion t current]) incPath.start.isReopened pathOffer pathHanded (incPath.own.any Ev.isRebuilt) ∧
        NoPendingEndpointObligations tcpEndpointConfig incPath.agreed
          (reductionLog reported ++ [.congestion t current]) incPath.start.isReopened (incPath.own.any Ev.isRebuilt) := by
    obtain ⟨current, conformance, cwnd, ssthresh, smss⟩ :=
      congestionAfterReduction reported written establishedRow
    obtain ⟨⟨previous, seen, oldWindow, _, _⟩, _⟩ :=
      matchedPath.cong_sync hft establishedRow
    obtain ⟨_, _, _, _, _, _, _, _, _, _, window, _, _⟩ := nativeEffect
    exact ⟨current, cwnd, ssthresh, smss,
      path_reduction_congestion_trace (tcpLocalConfigOf (config.receive_bytes (slotRecordId at_ row)) deviceMtu) key net
        0 tcpEndpointConfig incPath.agreed (entries incPath.log)
        incPath.start.isReopened t (flooredLimit (reported.val - TcpLayerTopRowPathNative.rowIpHeader row))
        (tcpErroredOf e) previous current seen
        (by simpa only [cwnd, oldWindow] using window (notSynRecv establishedRow))
        traceTime conformance pathTrace pathPending⟩
  have reductionKeepsReopens (reported : U32) (current : Option CongestionVars)
      (init : List (Inc Msg))
      (selected : cs (slotRecordId at_ row) = init ++ [incPath])
      (pathTrace : EndpointTraceUntimed (tcpLocalConfigOf (config.receive_bytes (slotRecordId at_ row)) deviceMtu) key net 0
        tcpEndpointConfig incPath.agreed (reductionLog reported) incPath.start.isReopened pathOffer pathHanded (incPath.own.any Ev.isRebuilt)) :
      IncReopens (tcpLocalConfigOf (config.receive_bytes (slotRecordId at_ row)) deviceMtu) key 0
        (init ++ [incAfterReductionTail reported current]) := by
    let notice : Entry Msg := .icmp t (tcpErroredOf e)
    let reduction : Entry Msg := .wire (.pathMtuReduced t
      (flooredLimit (reported.val - TcpLayerTopRowPathNative.rowIpHeader row)))
    let noted := extendLast incPath (.entry notice)
    have pathInc : extendLast noted (.entry reduction) = incAfterReduction reported := by
      simp [noted, notice, reduction, extendLast, incAfterReduction, List.append_assoc]
    have reopens := record.2.2.2.1
    have linked := record.2.1
    have pairs := record.2.2.1
    rw [selected] at reopens linked pairs
    have linkedNoted : Linked none ((init ++ [noted]).map Inc.toConn) := by
      simp only [List.map_append, List.map_singleton] at linked ⊢
      exact TcpLayerTopHandshakeHostLog.linked_snoc_own_extend none
        (init.map Inc.toConn) incPath.toConn (.entry notice) linked
    have pairsNoted : PairsLinked (init ++ [noted]) :=
      TcpLayerTopHandshakeHostLog.pairsLinked_snoc_own_extend init incPath (.entry notice) pairs
    have next : IncReopens (tcpLocalConfigOf (config.receive_bytes (slotRecordId at_ row)) deviceMtu) key 0
        (init ++ [extendLast noted (.entry reduction)]) := by
      apply TcpLayerTopTimersTickShared.incReopens_extendLast
        (e := reduction)
        (incReopens_append_quiet init incPath notice rfl reopens)
        linkedNoted pairsNoted
      · intro ev read
        change some (.pathMtuReduced t _) = some ev at read
        cases read
        constructor <;> intro segment incompatible <;> cases incompatible
      · intro time incompatible
        cases incompatible
      · intro nextNet read
        have same := Option.some.inj (read.symm.trans networkRead)
        subst nextNet
        rw [pathInc]
        change ValidTraceUntimed (tcpLocalConfigOf (config.receive_bytes (slotRecordId at_ row)) deviceMtu) key net 0 incPath.agreed
          (proj (entries (incAfterReduction reported).log))
        rw [incAfterReductionEntries]
        exact pathTrace.2.2.2.2.1
    rw [pathInc] at next
    cases current with
    | none => simpa only [incAfterReductionTail, congestionTail, Option.toList_none,
        List.map_nil, List.append_nil] using next
    | some current =>
      exact incReopens_append_quiet init (incAfterReduction reported)
        (.congestion t current) rfl next
  have reductionKeepsHostRecord (reported : U32) (current : Option CongestionVars)
      (init : List (Inc Msg)) (aw : Option (Lookup.Awaits Address)) :
      let next := incAfterReductionTail reported current
      stateOf (init ++ [next]) (totalOwn init + next.own.length) aw =
        ⟨[incPath.pair], []⟩ := by
    let next := incAfterReductionTail reported current
    obtain ⟨_, _, _, _, _, _, _, _, endedEq, _, _, phaseEq⟩ :=
      path_reduction_protocol_fields incPath.agreed (entries incPath.log)
        (congestionTail current) t
        (flooredLimit (reported.val - TcpLayerTopRowPathNative.rowIpHeader row)) (tcpErroredOf e)
        (neutralCongestionTail current)
    have live : ended next.proto = false := by
      change ended (proj (entries (incAfterReductionTail reported current).log)) = false
      rw [reductionTailEntries]
      exact endedEq.trans matchedPath.not_ended
    have nonStart : phase next.agreed next.proto ≠ .start := by
      change phase incPath.agreed
        (proj (entries (incAfterReductionTail reported current).log)) ≠ .start
      rw [reductionTailEntries]
      exact fun atStart => started (phaseEq.symm.trans atStart)
    exact state_at_end_of_live_record init next aw live nonStart
  have reductionHostReads (reported : U32) (current : Option CongestionVars)
      (init : List (Inc Msg))
      (selected : cs (slotRecordId at_ row) = init ++ [incPath])
      (pathTrace : EndpointTraceUntimed (tcpLocalConfigOf (config.receive_bytes (slotRecordId at_ row)) deviceMtu) key net 0
        tcpEndpointConfig incPath.agreed (reductionLog reported) incPath.start.isReopened pathOffer pathHanded (incPath.own.any Ev.isRebuilt))
      (nextOk : (incAfterReductionTail reported current).Ok
        (tcpLocalConfigOf (config.receive_bytes (slotRecordId at_ row)) deviceMtu) key 0 tcpEndpointConfig pathOffer pathHanded) :
      HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
        (toHostLog (l ++ [.clockTick t]) ++ (reductionTailTags reported current).map
          (HostEv.conn (slotRecordId at_ row)))
        (Function.update cs (slotRecordId at_ row)
          (init ++ [incAfterReductionTail reported current])) (tcpCookieTags cookieKey) := by
    let tags := reductionTailTags reported current
    let notice : Entry Msg := .icmp t (tcpErroredOf e)
    let reduction : Entry Msg := .wire (.pathMtuReduced t
      (flooredLimit (reported.val - TcpLayerTopRowPathNative.rowIpHeader row)))
    have shape : TcpLayerTopDataOnTime.extendOwn incPath (tags.map Tagged.ev) =
        incAfterReductionTail reported current := by
      cases current <;> simp [TcpLayerTopDataOnTime.extendOwn, tags,
        reductionTailTags, incAfterReductionTail, incAfterReduction,
        congestionTail, List.append_assoc]
    have prefixLive (tail : List (Entry Msg)) (neutral : proj tail = []) :
        let protocol := proj (entries incPath.log ++ [notice, reduction] ++ tail)
        ended protocol = false ∧ phase incPath.agreed protocol ≠ .start := by
      obtain ⟨_, _, _, _, _, _, _, _, endEq, _, _, phaseEq⟩ :=
        path_reduction_protocol_fields incPath.agreed (entries incPath.log) tail t
          (flooredLimit (reported.val - TcpLayerTopRowPathNative.rowIpHeader row)) (tcpErroredOf e) neutral
      exact ⟨endEq.trans matchedPath.not_ended,
        fun atStart => started (phaseEq.symm.trans atStart)⟩
    have tagged (event : Tagged Msg) (member : event ∈ tags) :
        event = ⟨some incPath.pair, none, .entry notice⟩ ∨
        event = ⟨none, none, .entry reduction⟩ ∨
        ∃ c, event = ⟨none, none, .entry (.congestion t c)⟩ := by
      cases current with
      | none =>
        simp only [tags, reductionTailTags, congestionTail, Option.toList_none,
          List.map_nil, List.append_nil, List.mem_cons, List.not_mem_nil,
          or_false] at member
        exact member.elim Or.inl (fun next => Or.inr (Or.inl next))
      | some c =>
        simp only [tags, reductionTailTags, congestionTail, Option.toList_some,
          List.map_cons, List.map_nil, List.cons_append, List.nil_append,
          List.mem_cons, List.not_mem_nil, or_false] at member
        rcases member with first | second | third
        · exact Or.inl first
        · exact Or.inr (Or.inl second)
        · exact Or.inr (Or.inr ⟨c, third⟩)
    let readsOf (next : Inc Msg) :=
      HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
        (toHostLog (l ++ [.clockTick t]) ++ tags.map
          (HostEv.conn (slotRecordId at_ row)))
        (Function.update cs (slotRecordId at_ row) (init ++ [next])) (tcpCookieTags cookieKey)
    change readsOf (incAfterReductionTail reported current)
    suffices reads : readsOf (TcpLayerTopDataOnTime.extendOwn incPath (tags.map Tagged.ev)) from
      (congrArg readsOf shape).mp reads
    unfold readsOf
    refine TcpLayerTopDataGeneralGoReadsAppend.hostReads_append_live pathReads
      (notRebuilt := fun x hx en h => by
        rcases tagged x hx with rfl | rfl | ⟨_, rfl⟩ <;> cases h)
      matchedPath.in_names selected (t := t) (xs := tags) (by simp [tags, reductionTailTags])
      logTime ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · intro event member
      rcases tagged event member with rfl | rfl | ⟨_, rfl⟩ <;> rfl
    · intro event member
      rcases tagged event member with rfl | rfl | ⟨_, rfl⟩
      · exact ⟨fun _ eq => Option.some.inj eq.symm, fun _ => rfl,
          ⟨fun _ _ _ eq => (emptyOptionNotSome eq).elim, trivial⟩⟩
      · exact ⟨fun _ eq => (emptyOptionNotSome eq).elim, fun eq => Bool.noConfusion eq,
          ⟨fun _ _ _ eq => (emptyOptionNotSome eq).elim, trivial⟩⟩
      · exact ⟨fun _ eq => (emptyOptionNotSome eq).elim, fun eq => Bool.noConfusion eq,
          ⟨fun _ _ _ eq => (emptyOptionNotSome eq).elim, trivial⟩⟩
    · intro event member
      rcases tagged event member with rfl | rfl | ⟨_, rfl⟩ <;> rfl
    · intro event member
      rcases tagged event member with rfl | rfl | ⟨_, rfl⟩ <;> rfl
    · intro first hfirst
      simp only [tags, reductionTailTags, List.cons_append, List.head?_cons,
        Option.some.injEq] at hfirst
      subst first
      refine ⟨incPath.pair, hproto6, ?_, ?_, fun _ eq => Option.some.inj eq.symm⟩
      · rw [← matchedPath.pair_eq hft]
        exact hqpair_row
      · unfold Holds
        rw [← matchedPath.pair_eq hft]
        rw [recordAt_tcb pathReads pathRows.1 selectedPath hft]
    · intro event member _ _
      cases current <;>
        simp only [tags, reductionTailTags, congestionTail, Option.toList_none,
          Option.toList_some, List.map_nil, List.map_cons, List.cons_append,
          List.nil_append, List.tail_cons, List.mem_cons, List.not_mem_nil,
          or_false] at member <;>
        first | subst event; trivial | rcases member with rfl | rfl <;> trivial
    · intro length bounded
      have small : length ≤ 3 := by
        cases current <;> simp [tags, reductionTailTags, congestionTail] at bounded <;> omega
      have cases : length = 0 ∨ length = 1 ∨ length = 2 ∨ length = 3 := by omega
      rcases cases with rfl | rfl | rfl | rfl
      · simp only [List.take_zero, List.append_nil]
        exact ⟨matchedPath.not_ended, started⟩
      · change ended (proj (entries (incPath.log ++ [.entry notice]))) = false ∧
          phase incPath.agreed (proj (entries (incPath.log ++ [.entry notice]))) ≠ .start
        rw [TcpLayerTopRecoverable.entries_append, TcpLayerTopDataRfc.proj_append]
        rw [show proj (entries ([.entry notice] : List (Ev Msg))) = [] from rfl,
          List.append_nil]
        exact ⟨matchedPath.not_ended, started⟩
      · change ended (proj (entries (incPath.log ++ [.entry notice, .entry reduction]))) = false ∧
          phase incPath.agreed
            (proj (entries (incPath.log ++ [.entry notice, .entry reduction]))) ≠ .start
        rw [TcpLayerTopRecoverable.entries_append,
          show entries ([.entry notice, .entry reduction] : List (Ev Msg)) =
            [notice, reduction] from rfl]
        simpa only [List.append_nil] using prefixLive [] rfl
      · cases current with
        | none => simp [tags, reductionTailTags, congestionTail] at bounded
        | some current =>
          change ended (proj (entries
                (incPath.log ++ [.entry notice, .entry reduction, .entry (.congestion t current)]))) =
              false ∧ phase incPath.agreed (proj (entries
                (incPath.log ++ [.entry notice, .entry reduction, .entry (.congestion t current)]))) ≠
                .start
          rw [TcpLayerTopRecoverable.entries_append,
            show entries ([.entry notice, .entry reduction, .entry (.congestion t current)] :
              List (Ev Msg)) = [notice, reduction, .congestion t current] from rfl]
          simpa only [List.append_assoc, List.cons_append, List.nil_append] using
            prefixLive [.congestion t current] rfl
    · exact pathRows.1.handOffs_complete
    · apply TcpLayerTopRecoverable.HandoffIssChange.of_eq
      rw [shape]
      change (sndState incPath.agreed (proj (entries (incAfterReductionTail reported current).log))).iss = _
      rw [reductionTailEntries]
      exact congrArg SndState.iss
        (path_reduction_protocol_fields incPath.agreed (entries incPath.log) (congestionTail current)
          t (flooredLimit (reported.val - TcpLayerTopRowPathNative.rowIpHeader row)) (tcpErroredOf e)
          (neutralCongestionTail current)).1
    · rw [shape]
      let nm := slotRecordId at_ row
      let next := incAfterReductionTail reported current
      let csNext := Function.update cs nm (init ++ [next])
      have record := pathReads.1 nm matchedPath.in_names
      have updated : csNext nm = init ++ [next] := Function.update_self _ _ _
      have length : (subLog nm (toHostLog (l ++ [.clockTick t]))).length =
          TcpLayerTopRecoverable.total init + incPath.own.length := by
        have flat := congrArg List.length record.ownEvents
        rw [selected] at flat
        simpa [TcpLayerTopRecoverable.total] using flat
      have extension : TcpLayerTopTimersTickReads.extendMany incPath (tags.map Tagged.ev) = next := shape
      have frame (i n : Nat) :
          (TcpProtoSpec.HostForm.current (csNext n) (subLog n ((toHostLog (l ++ [.clockTick t])).take i)).length).map TcpLayerTopRecoverable.key =
          (TcpProtoSpec.HostForm.current (cs n) (subLog n ((toHostLog (l ++ [.clockTick t])).take i)).length).map TcpLayerTopRecoverable.key := by
        by_cases named : n = nm
        · subst n
          rw [updated, selected, ← extension]
          apply TcpLayerTopTimersTickReads.current_key_extendMany
          rw [← length]
          exact TcpLayerTopRecoverable.subLog_take_length_le nm (toHostLog (l ++ [.clockTick t])) i
        · simp [csNext, Function.update_apply, named]
      refine TcpLayerTopRecoverable.incOk_extendOwn_no_receive (evs := tags.map Tagged.ev)
        selected updated record rfl rfl rfl rfl
        (by change next.own = _; rw [← extension]; rfl) ?_ pathRows.1.handOffs_complete ?_ frame nextOk
      · intro rx more member
        rcases TcpLayerTopTimersTickReads.mem_entries member with before | fromRebuilt | ⟨_, _, _, impossible⟩
        · obtain ⟨tag, present, same⟩ := List.mem_map.mp before
          rcases tagged tag present with rfl | rfl | ⟨_, rfl⟩ <;> dsimp only [notice, reduction] at same <;> cases same
        · obtain ⟨tag, present, same⟩ := List.mem_map.mp fromRebuilt
          rcases tagged tag present with rfl | rfl | ⟨_, rfl⟩ <;> dsimp only [notice, reduction] at same <;> cases same
        · cases impossible
      · intro i donor x stamp y outside found closes paired
        rw [List.getElem?_append_right outside] at found
        obtain ⟨tag, present, same⟩ := List.mem_map.mp (List.mem_of_getElem? found)
        obtain ⟨_, rfl⟩ := HostEv.conn.inj same
        rcases tagged tag present with rfl | rfl | ⟨_, rfl⟩ <;> dsimp only [notice, reduction] at closes <;> cases closes
    · rw [shape]
      exact reductionKeepsReopens reported current init selected pathTrace
  have reductionTailPathRoom (reported : U32) (current : Option CongestionVars)
      (written : PathMtuWrite row reduced reported.val
        (TcpLayerTopRowPathNative.rowIpHeader row) (TcpLayerTopRowPath.rowOptions row)) :
      ∀ event ∈ (incAfterReductionTail reported current).proto, ∀ time limit,
        (event = .pathMtuReduced time limit ∨ event = .pathMtuConfirmed time limit) →
          fixedHeaderLen + 12 ≤ limit := by
    have floor := path_mtu_preserves_floor
      mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst
      mtu qtl qihl path (pathCong.path_floor hft)
    obtain ⟨pathMss, _, _, _, writtenMss, _, _, _, _, _, _, _, _, shape⟩ := written
    have readMss : reduced.send_cold.path_mss = pathMss := by rw [shape]
    rw [readMss, writtenMss] at floor
    let room := flooredLimit (reported.val - TcpLayerTopRowPathNative.rowIpHeader row)
    have enough : fixedHeaderLen + 12 ≤ room :=
      (show fixedHeaderLen + 12 ≤ minPathMtu4 - 20 by decide).trans (Nat.le_max_right _ _)
    intro event member time limit kind
    rw [reductionTailProto reported current, List.mem_append, List.mem_singleton] at member
    rcases member with old | rfl
    · exact matchedPath.path_room event old time limit kind
    · rcases kind with equal | impossible
      · cases equal
        exact enough
      · cases impossible
  have reductionTailCallsTime (reported : U32) (current : Option CongestionVars) :
      (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).At t (reductionTailCalls reported current) := by
    intro event member time read
    cases current <;>
      simp only [reductionTailCalls, reductionTailBatch, reductionTailTags, congestionTail,
        Option.toList_none, Option.toList_some, List.map_cons, List.map_nil,
        List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
        or_false] at member
    · rcases member with rfl | rfl | rfl
      all_goals
        simp only [Rfc.time, tcpHostForm, HostCalls.form, CallsEv.time, HostEv.time,
          Ev.time, Entry.time, Option.some.injEq] at read
        exact read.symm
    · rcases member with rfl | rfl | rfl | rfl
      all_goals
        simp only [Rfc.time, tcpHostForm, HostCalls.form, CallsEv.time, HostEv.time,
          Ev.time, Entry.time, Option.some.injEq] at read
        exact read.symm
  obtain ⟨reported, written, pathTrace, pathPending⟩ := reducingTrace cut
  obtain ⟨current, nextTrace, nextPending, observed, establishedTail, nativeRecord⟩ :
      ∃ current : Option CongestionVars,
        EndpointTraceUntimed (tcpLocalConfigOf (config.receive_bytes (slotRecordId at_ row)) deviceMtu) key net 0
          tcpEndpointConfig incPath.agreed
          (reductionLog reported ++ congestionTail current) incPath.start.isReopened pathOffer pathHanded (incPath.own.any Ev.isRebuilt) ∧
        NoPendingEndpointObligations tcpEndpointConfig incPath.agreed
          (reductionLog reported ++ congestionTail current) incPath.start.isReopened (incPath.own.any Ev.isRebuilt) ∧
        congestionNow (reductionLog reported ++ congestionTail current) = current ∧
        (established incPath.agreed incPath.proto = true ↔ current.isSome = true) ∧
        (∀ record, current = some record →
          record.cwnd = row1.congestion.cwnd.val ∧
          record.ssthresh = row1.congestion.ssthresh.val ∧
          record.smss = row1.congestion.mss.val) := by
    by_cases connected : established incPath.agreed incPath.proto = true
    · obtain ⟨current, cwnd, ssthresh, smss, nextTrace, nextPending⟩ :=
        traceAfterReduction reported written connected pathTrace pathPending
      refine ⟨some current, nextTrace, nextPending, ?_, by simp [connected],
        ?_⟩
      · exact TcpLayerTopCloseArriveOpenFinRfc.congestionNow_snoc_congestion _ _ _
      · intro other eq
        obtain rfl := Option.some.inj eq
        exact ⟨cwnd, ssthresh, smss⟩
    · have noCongestion := path_reduction_no_congestion_before_established
        (t := t) (limit := flooredLimit (reported.val - TcpLayerTopRowPathNative.rowIpHeader row))
        (ie := tcpErroredOf e) trace connected
      refine ⟨none, ?_, ?_, ?_, by simp [connected], ?_⟩
      · simpa only [congestionTail, Option.toList_none, List.map_nil, List.append_nil] using pathTrace
      · simpa only [congestionTail, Option.toList_none, List.map_nil, List.append_nil] using pathPending
      · simpa only [congestionTail, Option.toList_none, List.map_nil, List.append_nil,
          reductionLog] using noCongestion
      · intro record impossible
        cases impossible
  obtain ⟨init, selected⟩ := List.getLast?_eq_some_iff.mp lastPath
  have nextOk : (incAfterReductionTail reported current).Ok
      (tcpLocalConfigOf (config.receive_bytes (slotRecordId at_ row)) deviceMtu) key 0 tcpEndpointConfig pathOffer pathHanded := by
    cases current with
    | none =>
      simpa only [incAfterReductionTail, congestionTail, Option.toList_none,
        List.map_nil, List.append_nil] using incAfterReductionOk reported pathTrace
    | some current =>
      apply TcpLayerTopDataHostBurst.inc_ok_snoc_entry
        (incAfterReductionOk reported pathTrace)
      · intro _ _
        trivial
      · intro nextNet read
        have same := Option.some.inj (read.symm.trans networkRead)
        subst nextNet
        change EndpointTraceUntimed (tcpLocalConfigOf (config.receive_bytes (slotRecordId at_ row)) deviceMtu) key net 0
          tcpEndpointConfig incPath.agreed
          (entries (incAfterReduction reported).log ++ [.congestion t current])
          incPath.start.isReopened pathOffer pathHanded _
        rw [incAfterReductionEntries]
        exact_flag nextTrace
  refine ⟨reported, current, init, selected, written, ?_,
    reductionTailCallsTime reported current, nextOk, ?_,
    reductionTailPathRoom reported current written, ?_, ?_, establishedTail,
    nativeRecord⟩
  · rw [reductionTailCallsLog]
    exact reductionHostReads reported current init selected pathTrace nextOk
  · apply pathRowAfterReduction reported written _ (congestionTail current)
      (reductionTailEntries reported current)
    intro entry member time limit
    cases current with
    | none => simp [congestionTail] at member
    | some vars =>
      have eq : entry = .congestion t vars := by
        simpa only [congestionTail, Option.toList_some, List.map_cons,
          List.map_nil, List.mem_singleton] using member
      subst entry
      constructor <;> intro incompatible <;> cases incompatible
  · change NoPendingEndpointObligations tcpEndpointConfig incPath.agreed
      (entries (incAfterReductionTail reported current).log) incPath.start.isReopened
        ((incAfterReductionTail reported current).own.any Ev.isRebuilt)
    rw [reductionTailEntries]
    exact_flag (nextPending)
  · rw [reductionTailEntries]
    exact observed

end TcpLayerTopHandshakeArriveIcmpEnd
