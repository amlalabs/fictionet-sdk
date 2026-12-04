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
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Handshake.Reclaim.AgreedOkSnocClosed
import TcpLayer.Lemmas.Handshake.SynRecv.EndNext.Listen.Slot.HostReadsPassiveResetListen
import TcpLayer.Lemmas.Handshake.SynRecv.EndNext.RestoreSlot
import TcpLayer.Lemmas.Handshake.SynRecv.Resumed
import TcpLayer.Lemmas.Recoverable.Entry
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Rto.Specs
import TcpLayer.Lemmas.Timers.Tick.Calm.Mask
import TcpLayer.Lemmas.Timers.Tick.Reads.Lists
import TcpLayer.Lemmas.Timers.Tick.Return.Ended
import TcpLayer.Lemmas.Timers.Tick.Return.Reads.HostReadsAppendReincarnateEntriesOfMidTcbs
import TcpLayer.Lemmas.Timers.Tick.Shared.HostReadsSnocReincarnate

/-! # Phase 4 (`TcpLayerTopTimersTickReturnTwLog`): the TIME-WAIT log after an R2 return

RFC 9293 section 3.6.1 (MAY-2) and RFC 6191: a SYN-RECEIVED connection reopened from TIME-WAIT
whose SYN,ACK went unacknowledged until R2 goes back to the TIME-WAIT it was reopened from.
The record's log ends (`endInc inc (retEntries t fresh) t`, the deletion `toListenTimeout`
last) and its next log resumes the TIME-WAIT log `prev` without the SYN that reopened it
(`TcpLayerTopHandshakeSynRecvResumed.resumedNext`).

* `follows_resumedNext_tick`: the resumed log follows the ended one.
* `reopenOkUntimed_snoc_closed`: the reopen rules still hold once the reopened log ends with
  the timeout.
* `tw_reopens`: `IncReopens` of the record's logs after the return.
* `restore_time_wait_cold`: the row `restore_time_wait` makes has a sound cold mask (it
  refreshes the mask last).
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopTimersTickReads (extendMany)
open TcpLayerTopTimersTickReturnReads (endInc endInc_eq closedTL)
open TcpLayerTopTimersTickReturnEnded (retEntries proj_retEntries proto_endInc)
open TcpLayerTopHandshakeSynRecvResumed (resumedNext resumeCarried_append_nonSettings)
open TcpLayerScoreboard (ok_inj)

set_option autoImplicit false

namespace TcpLayerTopTimersTickReturnTwLog

/-- The resumed TIME-WAIT log follows the log the R2 return ends. -/
theorem follows_resumedNext_tick (prev inc : Inc Msg) (t : Nat) (fresh : Bool)
    (hreop : inc.start = .reopened) :
    Follows (some prev.toConn) (endInc inc (retEntries t fresh) t).toConn
      (resumedNext prev inc).toConn := by
  have hproto := proto_endInc inc t (proj_retEntries t fresh)
  refine ⟨?_, Or.inl ?_, ⟨prev.toConn, rfl, ?_, rfl, rfl⟩⟩
  · show ended (endInc inc (retEntries t fresh) t).proto = true
    rw [hproto]; exact TcpLayerTopHandshakeReclaim.ended_snoc_closed _ _ _
  · show Start.resumed prev.start.isReopened = _
    rw [endInc_eq, TcpLayerTopTimersTickShared.nextStart_toListenTimeout_reopened
      (c := extendMany inc ((retEntries t fresh).map Ev.entry)) hreop]
  · change resumeCarried prev.log inc.own =
      resumeCarried prev.log (inc.own ++ ((retEntries t fresh ++ [closedTL t]).map Ev.entry))
    exact (resumeCarried_append_nonSettings prev.log inc.own _
      (by cases fresh <;> simp [retEntries, closedTL, Ev.setting, Entry.setting])).symm

/-- The reopen rules of a reopened log with no resumed events yet still hold once the log
ends with the timeout `toListenTimeout`. -/
theorem reopenOkUntimed_snoc_closed {Secret : Type} (cfgOf : Secret → LocalConfig)
    (secret : Secret) (net : Network) (tolPpm : Nat) (aOld : Agreed) (old : List Event)
    (aNew : Agreed) (opened : List Event) (t : Nat)
    (hro : ReopenOkUntimed cfgOf secret net tolPpm aOld old aNew opened [])
    (hv' : ValidTraceUntimed cfgOf secret net tolPpm aNew (opened ++ [.closed t .toListenTimeout]))
    (hvold : ValidTraceUntimed cfgOf secret net tolPpm aOld old.dropLast) :
    ReopenOkUntimed cfgOf secret net tolPpm aOld old aNew
      (opened ++ [.closed t .toListenTimeout]) [] := by
  obtain ⟨h1, -, ⟨x0, y, tail, hx, hxreop, hop, ht1, hbs, har⟩, hisn, -, hts⟩ := hro
  refine ⟨h1, hv', ⟨x0, y, tail ++ [.closed t .toListenTimeout], hx, hxreop, by rw [hop]; rfl,
    ht1, hbs, har⟩, ?_, ?_, hts⟩
  · intro iss hss
    rw [TcpLayerTopHandshakeReclaim.sndState_snoc_closed] at hss
    exact hisn iss hss
  · intro _
    exact ⟨by rw [List.append_nil]; exact hvold, fun _ _ e he => by cases he⟩

/-- `IncReopens` of the record's logs after the return to TIME-WAIT. -/
theorem tw_reopens {config : memory.Config} {key : Std.Array U8 32#usize}
    {pre : List (Inc Msg)} {prev inc : Inc Msg} {t : Nat} {fresh : Bool} (net : Network)
    (hro : IncReopens (tcpLocalConfigOf config.receive_bytes) key 0 (pre ++ [prev, inc]))
    (hreop : inc.start = .reopened) (hnres : inc.start.isResumed = false)
    (hnet : network prev.pair = some net)
    (hv' : ValidTraceUntimed (tcpLocalConfigOf config.receive_bytes) key net 0 inc.agreed
      (inc.proto ++ [.closed t .toListenTimeout]))
    (hvold : ValidTraceUntimed (tcpLocalConfigOf config.receive_bytes) key net 0 prev.agreed
      prev.proto.dropLast) :
    IncReopens (tcpLocalConfigOf config.receive_bytes) key 0
      ((pre ++ [prev]) ++ [endInc inc (retEntries t fresh) t, resumedNext prev inc]) := by
  refine TcpLayerTopHandshakeSynRecvEndNextListenSlot.incReopens_end_next inc
    (endInc inc (retEntries t fresh) t) (resumedNext prev inc) (pre ++ [prev])
    (by rw [List.append_assoc]; exact hro) hnres rfl (fun h => by cases h) ?_
  intro b hb _ net' hnet'
  have hgl : (pre ++ [prev]).getLast? = some prev := List.getLast?_concat
  rw [hgl] at hb
  obtain rfl := Option.some.inj hb
  rw [hnet] at hnet'
  obtain rfl := Option.some.inj hnet'
  have hold := TcpLayerTopHandshakeSynRecvEndNextRestoreSlot.incReopens_last_pair pre prev inc hro
    hreop net hnet
  have hro' : proj (entries (resumedOwn [(resumedNext prev inc).toConn])) = [] := rfl
  rw [hro', proto_endInc inc t (proj_retEntries t fresh)]
  exact reopenOkUntimed_snoc_closed _ _ net 0 prev.agreed prev.proto inc.agreed inc.proto t hold hv'
    hvold

/-- Restoring a saved TIME-WAIT row ends by refreshing its cold mask. -/
theorem restore_time_wait_cold {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row row' : conn.Conn B E) (saved : row.reopen.saved.isSome = true)
    (run : arrive.Conn.restore_time_wait bR bM eR eM row = ok row') :
    ColdMaskSound row' := by
  obtain ⟨inc, present⟩ := Option.isSome_iff_exists.mp saved
  obtain ⟨mask, restored, _, refreshed⟩ :=
    TcpLayerTopTimersTickRto.restore_time_wait_refresh_spec bR bM eR eM row inc present
  rw [run] at restored
  obtain rfl := ok_inj restored
  exact (TcpLayerTopTimersTickCalmMask.refresh_cold_mask_sound bR bM eR eM _ _ refreshed).2

end TcpLayerTopTimersTickReturnTwLog
