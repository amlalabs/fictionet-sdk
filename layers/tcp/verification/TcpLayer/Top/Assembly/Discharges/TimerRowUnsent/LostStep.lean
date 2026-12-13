import TcpLayer.Top.Assembly.Discharges.TimerRowUnsent.PlainCore
import TcpLayer.Lemmas.Row.Path.SizeRefusal.Step.Record
import TcpLayer.Lemmas.Row.Path.SizeRefusal.Step.Match
import TcpLayer.Lemmas.Row.Path.SizeRefusal.Step.RowRecords
import TcpLayer.Lemmas.Row.Path.SizeRefusal.Step.NotBefore
import TcpLayer.Lemmas.Row.Path.SizeRefusal.Lost.Calls
import TcpLayer.Lemmas.Row.Path.SizeRefusal.Lost.MatchLog
import TcpLayer.Lemmas.Row.Path.SizeRefusal.Lost.Write
import TcpLayer.Lemmas.Row.Path.SizeRefusal.Lost.Retry
import TcpLayer.Lemmas.Row.Path.SizeRefusal.CutFacts
import TcpLayer.Lemmas.Row.Path.SizeRefusal.PathCong
import TcpLayer.Lemmas.Handshake.Arrive.Icmp.End.Path.Checks
import TcpLayer.Lemmas.RouteFree
import TcpLayer.Lemmas.Timers.Row.TwLive.PrepareRowTwLive
import TcpLayer.Lemmas.Timers.Tick.RecordInputs

/-! # A size refusal taken as a lost segment that lowers the path limit

IP refused the chosen segment as too large, naming a limit that keeps the
send MSS but lowers the path limit of the connection's log (RFC 1191 section
6.4, RFC 8201 section 5.4). Native `too_large_chosen` writes the path MSS
alone (`limit_segment_kept`) and takes the refusal as `unsent_chosen` takes
any refusal: the segment counts as lost. The call is
`pathLimited nm pair t limit tx more true`, logged as the segment sent, then
the reduction, then the congestion record when a congestion state is in
force.

The step is the plain step (`plain_unsent_core`, the segment logged as
sent) followed by the reduction on the row it leaves, with the path MSS
written (`size_record_step_of`, `size_row_matches` and the path reduction
checks), read as one slot step from the prepare's host. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv
open TcpLayerTopFrame (Inc.appendOwn appendOwn_entries appendOwn_proto)
open TcpLayerTopFrameHost (SlotStep ChangedPairs active_after active_before slot_after slot_before
  recordId_eq other_id_ne names_after)
open TcpLayerTopFrameHostRows (ChangedRows)
open TcpLayerTopFrameHostDue (ChangedNotBefore ChangedDue notBefore_after due_after)
open TcpLayerTopRowsInvPlus (RowRecords RecordsInv RowsInvPlus TcpTopInvPlus)
open TcpLayerTopTimersRowEmit (SentCorePreserved prepare_row_origin_spec changedPairs_of_fourTuple)
open TcpLayerTopRowPath (RowPathCong cfgPath rowIpVersion rowOptions)
open TcpLayerTopHandshakeIcmpSpecs (PathMtuWindow)
open TcpLayerScoreboard (ok_inj)

set_option autoImplicit false

namespace TcpLayerTopAssemblyDischarges

variable {cookieKey : Option TcpCookieKey}

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-- A size refusal taken as a lost segment whose limit lowers the path limit
keeps `TcpTopInvPlus`, with events at the call. -/
theorem lost_unsent_step
    {s s' : Tcp M Bf Rn Rw Ow} {l es : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 Unit))
    (at_ : Usize)
    (H : TcpTopInvPlus mem laws config key cookieKey s l h)
    (prep : (tcpTakes mem).LayerInst.prepare s now = ok (some hd, s'))
    (selected : s'.prepared = .Row at_)
    (H' : TcpTopInvPlus mem laws config key cookieKey s' (l ++ es) h)
    (limit : U32) (row : conn.Conn Bf Rn) (hslot : SlotSome mem s' at_ row)
    (back : Option (conn.Conn Bf Rn) → Rw)
    (backCount : ∀ x, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count (back (some x)) =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s'.rows)
    (backRow : ∀ x j, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row (back (some x)) j =
      if j = at_ then ok (some x) else mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s'.rows j)
    (turn' : Usize)
    (turnBound : ∀ n, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s'.rows = ok n →
      0 < n.val → turn'.val < n.val)
    (cs : Nat → List (Inc Msg))
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
      (toHostLog (l ++ es)) cs (tcpCookieTags cookieKey))
    (hRowsP : RowsInvPlus mem laws config key cookieKey s' cs (l ++ es))
    (hNB : NotBeforeInv mem laws s' cs (l ++ es)) (hDue : DueInv mem laws s' cs (l ++ es))
    (init : List (Inc Msg)) (inc : Inc Msg)
    (hcs_nm : cs (slotRecordId at_ row) = init ++ [inc])
    (pm : U64)
    (pmVal : pm.val = min row.send_cold.path_mss.val (limit.val - 20))
    (atLeast : 48 ≤ limit.val - 20)
    (sendFits : row.agreed.send_mss.val + rowOptions row ≤ limit.val - 20)
    (lowers : ∀ (rb : Usize) (key : Std.Array U8 32#usize),
      fixedHeaderLen + minSendMss ≤ limit.val ∧
        limit.val < cfgPath rb key (rowIpVersion row) inc.proto)
    (loweredAll : ∀ (cs₀ : Nat → List (Inc Msg)),
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
        (toHostLog (l ++ es)) cs₀ (tcpCookieTags cookieKey) →
      lowersPath (tcpLocalConfigOf config.receive_bytes key) cs₀ (toHostLog (l ++ es))
        (slotRecordId at_ row) inc.pair limit.val = true) :
    let r := tcpHostForm config.receive_bytes key (tcpCookieTags cookieKey)
    ∃ after : conn.Conn Bf Rn,
      output.Conn.sent mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst row s'.built s'.clock = ok after ∧
      ∃ es', TcpTopInvPlus mem laws config key cookieKey
          { s' with
            rows := back (some (TcpLayerSentFrame.setPath pm
              (TcpLayerTopTimersBurst.unsentAfterSent
                (TcpLayerTopTimersBurst.planOccupies s'.built.plan) after))),
            turn := turn', prepared := .Nothing }
          (l ++ es ++ es') (h ++ [.down (.request hd.requested), .unsent (.TooLarge limit)]) ∧
        r.At (r.clock (l ++ es) now) es' ∧
        OnTime r (l ++ es) es' (r.clock (l ++ es) now) (r.clock (l ++ es) now) := by
  -- Not proved under the new order (IP's refusal, the reduction, then `.sent`):
  -- `plain_unsent_core` proves the `.sent` step only on a state `prepare` returned
  -- (its row-emit residual takes the prepare origin), and the state after the
  -- reduction is not one. See the branch report.
  sorry

end TcpLayerTopAssemblyDischarges
