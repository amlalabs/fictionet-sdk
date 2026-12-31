import TcpLayer.Lemmas.Close.Arrive.Reopen.TakeGeneralAcceptedHandoff
import TcpLayer.Lemmas.Close.Spec.SlotEnds
import TcpLayer.Lemmas.Recoverable.Tags
import TcpLayer.Lemmas.Timers.Tick.Close.Inc
import TcpLayer.Lemmas.Timers.Tick.Reads.Entries

/-! # `RowEnd` of the TIME-WAIT row whose connection a new SYN ends

The listener takes the SYN and the old row closes (`conn.Conn.end_time_wait`). It keeps its
unread octets and records no end: the connection was over. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerTopCloseArriveReopen

theorem rowEnd_of_donor {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : TcpHostConfig} {key : Std.Array U8 32#usize}
    {cookieKey : Option TcpCookieKey} {deviceMtu : U32} {s : Tcp M Bf Rn Rw Ow}
    {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)} {slot : Usize}
    {row closed : conn.Conn Bf Rn} {init : List (Inc Msg)} {inc : Inc Msg} {t : Nat}
    (reads : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog l) cs (tcpCookieTags cookieKey))
    (rows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (present : SlotSome mem s slot row) (open_ : row.state ≠ .Closed)
    (record : cs (slotRecordId slot row) = init ++ [inc])
    (hm : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId slot row) row inc)
    (run : conn.Conn.end_time_wait mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row = ok closed) :
    RowEnd (bufLaw laws) closed (init ++ [TcpLayerTopTimersTickReads.extendMany inc
      [(TcpLayerTopRecoverable.closeTag t CloseCause.handOff).ev,
        (TcpLayerTopRecoverable.reportTag t Report.closedNormally).ev]]) := by
  rw [TcpEffect.end_time_wait_eq, TcpLayerTopCloseSpec.close_row_spec] at run
  have shape := (TcpLayerScoreboard.ok_inj run).symm
  let es : List (Entry Msg) := [.wire (.closed t .handOff), .report t .closedNormally]
  have events : [(TcpLayerTopRecoverable.closeTag t CloseCause.handOff).ev,
      (TcpLayerTopRecoverable.reportTag t Report.closedNormally).ev] = es.map Ev.entry := rfl
  rw [events]
  refine TcpLayerTopCloseRowEnd.rowEnd_of_slot_deleted (es := es) (t := t) (cause := .handOff)
    reads rows present open_ record hm rfl ?_ hm.not_ended ?_
    ⟨[], _, [.report t .closedNormally], rfl, rfl, rfl⟩ (by simp [es, proj, Entry.event?])
    rfl (by simp [es]) rfl (by rw [shape]) (by rw [shape]) (by rw [shape])
    (by rw [shape]) (by decide) (by decide) ?_
  · rw [TcpLayerTopTimersTickReads.extendMany_log, TcpLayerTopRecoverable.entries_append,
      TcpLayerTopTimersTickCloseInc.entries_map_entry]
  · rw [TcpLayerTopTimersTickReads.proto_extendMany,
      TcpLayerTopTimersTickCloseInc.entries_map_entry]
    rfl
  · rw [show closed.incarnation.ended = row.incarnation.ended by rw [shape],
      hm.release_orphaned.2]
    exact ⟨nofun, nofun, nofun⟩

#print axioms rowEnd_of_donor

end TcpLayerTopCloseArriveReopen
