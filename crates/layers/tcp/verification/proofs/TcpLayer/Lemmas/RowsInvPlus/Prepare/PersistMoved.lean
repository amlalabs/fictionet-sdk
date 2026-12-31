import TcpLayer.Lemmas.RowsInvPlus.Prepare.PersistRecords
import TcpLayer.Lemmas.RowsInvPlus.Steps
import TcpLayer.Lemmas.Timers.Progress.PlanNothingExcludesQueuedFin
import TcpLayer.Lemmas.Timers.Tick.Frame

/-! # A row whose persist timer moved (`persist_moved`)

The row goes to a later time, and its persist and wake times move; the log stays. The slot's own clauses are the
caller's (`kept`); everything else is a frame. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopRowsInvPlus

set_option autoImplicit false

namespace TcpLayerTopRowsInvPlusPrepare

variable {cookieKey : Option TcpCookieKey} {deviceMtu : U32}
  {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : TcpHostConfig} {key : Std.Array U8 32#usize}

/-- Before the SYN is acknowledged the persist timer may not move (`synced`). -/
theorem persist_moved {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {h : List LayerEv} {i : Usize} {row : conn.Conn Bf Rn} {rows' : Rw} {now persist wake : U64}
    (rel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (reads : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs
      (tcpCookieTags cookieKey))
    (rows : RowsInvPlus mem laws config key cookieKey deviceMtu s cs l)
    (notBefore : NotBeforeInv deviceMtu mem laws s cs l) (due : DueInv deviceMtu mem laws s cs l)
    (slot : SlotSome mem s i row)
    (up : TcpLayerTopTimersTickFrame.SlotUpdate mem s { s with rows := rows' } i
      { row with now, incarnation.timers := { row.timers with persist, wake } })
    (later : row.now.val ≤ now.val)
    (synced : persist = row.timers.persist ∨ row.send.una > row.send.iss)
    (past : ∀ at_, ProbePast at_ row →
      ProbePast at_ { row with now, incarnation.timers := { row.timers with persist, wake } })
    (kept : TcpLayerTopTimersTickSlot.SlotInv laws (config.places (slotRecordId i row)) key cookieKey deviceMtu cs l s.clock s.reports_owed
      s.advice_owed i { row with now, incarnation.timers := { row.timers with persist, wake } }) :
    TcpTopInvPlus mem laws config key cookieKey deviceMtu { s with rows := rows' } l h := by
  have acked := rows.1.syn_una_iss_sync i row slot
  have step := TcpLayerTopTimersTickFrame.rel_of_slot_update_with_records rel reads rows.1 notBefore due
    slot up id id rfl rfl rfl rfl rfl rfl rfl rfl
    (fun _ matched => TcpLayerTopTimersProgress.row_matches_planner_writeback mem matched row.owes now
      persist wake later)
    (fun _ => kept) (hdtw := fun at_ old _ _ _ => old.frame rfl rfl rfl rfl id (past at_))
  obtain ⟨rel', rows', notBefore', due'⟩ := TcpLayerTopRowsInvPlusSteps.lift_update_same step rows.2 slot up rfl
    (fun _ old => rowRecords_persist_moved old (fun syn =>
      (acked (by rcases syn with st | st <;> rw [st] <;> trivial)).1 syn) later synced)
  exact ⟨rel'.kept, rel'.clock_inv, rel'.host_queue, ⟨cs, reads, rows', notBefore', due'⟩, rel'.only_logged,
    rel'.opened⟩

end TcpLayerTopRowsInvPlusPrepare
