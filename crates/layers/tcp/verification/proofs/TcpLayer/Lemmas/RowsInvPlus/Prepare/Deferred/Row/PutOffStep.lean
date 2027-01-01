import TcpLayer.Lemmas.NothingLeft.FinSent
import TcpLayer.Lemmas.RowsInvPlus.Prepare.Deferred.Row.DeferredRowRun
import TcpLayer.Lemmas.RowsInvPlus.Prepare.Deferred.Row.PutOffLog
import TcpLayer.Lemmas.Timers.DeferRowWindow

/-! # What a row put off changes on the host

The row alone changes (`PutOffLog.step`), and what waits behind its closed window keeps its times
(`PutOffLog.windowWaits`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopTimersChosen (deferRow)
open TcpLayerStepClock (effNow effNow_val)

set_option autoImplicit false

namespace TcpLayerTopRowsInvPlusPrepare

variable {cookieKey : Option TcpCookieKey} {deviceMtu : U32}
variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem} {config : TcpHostConfig}
  {key : Std.Array U8 32#usize} {s s' : Tcp M Bf Rn Rw Ow} {l steps : List (CallsEv Msg)} {h : List LayerEv}
  {cs cs' : Nat → List (Inc Msg)} {at_ : Usize} {row armed : conn.Conn Bf Rn} {pre : List (Inc Msg)}
  {inc inc' : Inc Msg} {es : List (Entry Msg)} {now : U64}

theorem RowPutOff.clock_le (put : RowPutOff mem s s' at_ row armed now) : s.clock.val ≤ s'.clock.val := by
  rw [put.clock, effNow_val]
  exact Nat.le_max_right _ _

namespace PutOffLog

variable (said : PutOffLog laws config key cookieKey deviceMtu cs cs' l steps h (slotRecordId at_ row) (effNow s now) row
  (deferRow armed) pre inc inc' es)
include said

theorem entry {e : Entry Msg} (member : e ∈ es) : e = TcpLayerTopRowRecovery.putOffEntry row (effNow s now) := by
  rcases said.added with rfl | ⟨-, rfl⟩
  · exact nomatch member
  · exact List.mem_singleton.mp member

/-- Only the slot of the row changes. -/
theorem step (put : RowPutOff mem s s' at_ row armed now) (slot : SlotSome mem s at_ row)
    (matched : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId at_ row) row inc)
    (last : cs (slotRecordId at_ row) = pre ++ [inc]) :
    TcpLayerTopFrameHost.SlotStep deviceMtu mem laws s s' cs cs' l steps (effNow s now).val at_ row (deferRow armed)
      pre inc inc' :=
  have ⟨start, pair, carried, agreed, _⟩ := said.same
  { slot := slot
    at_row := put.at_row
    count := put.count
    other := put.other
    generation_eq := by rcases TcpEffect.arm_deferred_first_shape _ _ _ _ put.arm with rfl | ⟨-, rfl⟩ <;> rfl
    places := by rcases TcpEffect.arm_deferred_first_shape _ _ _ _ put.arm with rfl | ⟨-, rfl⟩ <;> rfl
    host_generation := put.generation
    cs_nm := last
    cs'_nm := said.last
    cs'_other := said.other
    start_eq := start
    pair_eq := pair
    carried_eq := carried
    match0 := matched
    quiet := fun e member => by
      rw [said.events] at member
      obtain ⟨x, inside, rfl⟩ := List.mem_map.mp member
      rw [said.entry inside]
      exact ⟨_, rfl, rfl, rfl⟩
    clk_le := put.clock_le
    reports_owed := put.reports_owed.trans }

/-- What waits behind the closed window still has its times. -/
theorem windowWaits (put : RowPutOff mem s s' at_ row armed now)
    (clock : ClockInv mem laws config key cookieKey deviceMtu s l)
    (reads : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs
      (tcpCookieTags cookieKey))
    (rows : RowsInv mem laws config key cookieKey deviceMtu s cs l) (due : DueInv deviceMtu mem laws s cs l)
    (slot : SlotSome mem s at_ row) (prepared : (effNow s now).val ≤ row.now.val)
    (active : ActiveRowInc deviceMtu mem laws s cs l at_ row inc) :
    WindowWaits (deferRow armed) inc'.agreed (entries inc'.log) := by
  have now_ : row.now.val ≤ (effNow s now).val :=
    (clock.row_now_le at_ row slot).trans ((effNow_val s now).symm ▸ Nat.le_max_right _ _)
  have old := TcpLayerTopTimersChosen.deferRow_windowWaits put.arm now_ prepared active.2.2.2
    (rows.slot_wf at_ row slot).connected
    (fun half => (rows.syn_una_iss_sync at_ row slot (by rw [half]; trivial)).1 (.inl half))
    (TcpLayerNothingLeft.fin_sent_lt_max reads rows slot)
    (fun e logged => (TcpLayerTopRecoverable.entries_time_le_of_hostReads reads clock.host_time_le
      active.2.2.2.in_names inc (List.mem_of_getLast? active.2.2.1) e logged).trans
        (((effNow_val s now).symm ▸ Nat.le_max_right _ _ : s.clock.val ≤ (effNow s now).val).trans prepared))
    (due.window_waits at_ row inc active)
  have ⟨_, _, _, agreed, _⟩ := said.same
  rw [agreed, said.log]
  rcases said.added with none_ | ⟨four, _⟩
  · rwa [none_, List.append_nil]
  refine old.quiet (fun e member => by rw [said.entry member]; trivial) fun e member => ?_
  have since : (deferRow armed).retrans.una_since = row.retrans.una_since := by
    rcases TcpEffect.arm_deferred_first_shape _ _ _ _ put.arm with rfl | ⟨-, rfl⟩ <;> rfl
  rw [said.entry member, since]
  exact ((rows.slot_wf at_ row slot).connected four).una_since.trans now_

end PutOffLog

end TcpLayerTopRowsInvPlusPrepare
