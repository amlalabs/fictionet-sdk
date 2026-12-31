import TcpLayer.Lemmas.Close.Spec.SlotEnds
import TcpLayer.Lemmas.Timers.Tick.Close.Inc
import TcpLayer.Lemmas.Timers.Tick.Close.Log
import TcpLayer.Lemmas.Timers.Tick.Reads.Entries

/-! # The records of a tick that closes its row

`ClosedRecords` is what the tick says of the records: only the ticked name's changes, and the
row it leaves has its `RowEnd`. `rowEnd_of_closeEntries` gives the second part from the entries
a closing tick logs and from what the row keeps (`ClosedKeeps`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopTimersTickReads (extendMany csAppend)
open TcpLayerTopTimersTickCloseLog (CloseEntry)

set_option autoImplicit false

namespace TcpLayerTopTimersTickCloseRecords

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}

/-- The records `cs'` after a tick of slot `at_` (row `row`) that leaves the state `s'`. -/
structure ClosedRecords (laws : TcpStorageLaws mem) (s' : Tcp M Bf Rn Rw Ow) (at_ : Usize)
    (row : conn.Conn Bf Rn) (cs cs' : Nat → List (Inc Msg)) : Prop where
  off : ∀ n, n ≠ slotRecordId at_ row → cs' n = cs n
  ends : ∀ r, SlotSome mem s' at_ r → RowEnd (bufLaw laws) r (cs' (slotRecordId at_ r))

/-- What the row `row'` a tick closed keeps of `row`, and the end it records. -/
structure ClosedKeeps (row row' : conn.Conn Bf Rn) (cause : CloseCause) : Prop where
  buffer : row'.recv_buffer = row.recv_buffer
  fin : row'.incarnation.recv.fin = row.incarnation.recv.fin
  orphaned : row'.orphaned = row.orphaned
  why : (row'.incarnation.ended = some .ConnectionTimedOut ∧ cause = .timeout) ∨
    (row'.incarnation.ended = row.incarnation.ended ∧ cause ≠ .timeout ∧ cause ≠ .abort) ∨
    (row'.incarnation.ended = some (TcpLayerReset.endReason row) ∧ cause = .abort)

/-- A closing tick logs its report last, right after the close. -/
theorem closeEntries_last (t : Nat) (adv fresh expired : Bool) (cause : CloseCause) (r : Report) :
    LastEvent (TcpLayerTopTimersTickCloseRel.closeEntries t adv fresh expired cause r) :=
  ⟨_, _, [.report t r], rfl, rfl, rfl⟩

theorem rowEnd_of_closeEntries {laws : TcpStorageLaws mem} {config : TcpHostConfig}
    {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey} {deviceMtu : U32}
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)} {slot : Usize}
    {row row' : conn.Conn Bf Rn} {init : List (Inc Msg)} {inc : Inc Msg}
    {events : List (Entry Msg)} {t : Nat} {cause : CloseCause}
    (reads : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog l) cs (tcpCookieTags cookieKey))
    (rows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (present : SlotSome mem s slot row) (connected : HasFourTuple row.state)
    (record : cs (slotRecordId slot row) = init ++ [inc])
    (hm : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId slot row) row inc)
    (closes : ∀ e ∈ events, CloseEntry t e) (proto : proj events = [.closed t cause])
    (last : LastEvent events)
    (notListen : cause ≠ .toListenTimeout) (notHard : ∀ passive, cause ≠ .hardIcmp passive)
    (kept : ClosedKeeps row row' cause) (generation : row'.generation = row.generation) :
    RowEnd (bufLaw laws) row'
      (csAppend cs (slotRecordId slot row) init inc (events.map Ev.entry) (slotRecordId slot row')) := by
  have open_ : row.state ≠ .Closed := fun closed => by rw [closed] at connected; exact connected
  rw [TcpLayerTopCloseRowEnd.recordId_same generation]
  simp only [csAppend, ↓reduceIte]
  have ungiven : receivedStream events = [] := by
    unfold receivedStream
    rw [List.filterMap_eq_nil_iff.mpr]
    · rfl
    · intro e member
      rcases closes e member with rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ | rfl | rfl | rfl <;> rfl
  refine TcpLayerTopCloseRowEnd.rowEnd_of_slot_deleted (es := events) (t := t) (cause := cause) reads rows
    present open_ record hm rfl ?_ hm.not_ended ?_ last ?_ ungiven ?_ ?_ kept.buffer kept.fin
    kept.orphaned generation notListen (notHard true) ?_
  · rw [TcpLayerTopTimersTickReads.extendMany_log, TcpLayerTopRecoverable.entries_append,
      TcpLayerTopTimersTickCloseInc.entries_map_entry]
  · rw [TcpLayerTopTimersTickReads.proto_extendMany,
      TcpLayerTopTimersTickCloseInc.entries_map_entry, proto]
  · rw [proto]
    simp
  · intro _ _ _ member
    rcases closes _ member with same | ⟨_, same⟩ | ⟨_, same⟩ | same | same | same <;> cases same
  · rw [List.any_eq_false]
    intro e member
    rcases closes e member with rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ | rfl | rfl | rfl <;> simp [Entry.discards]
  · rcases kept.why with ⟨told, rfl⟩ | ⟨told, notTimeout, notAbort⟩ | ⟨told, rfl⟩
    · rw [told]
      exact ⟨_, rfl, Or.inl rfl⟩
    · rw [told, hm.release_orphaned.2]
      exact ⟨notTimeout, notAbort, notHard⟩
    · rw [told]
      unfold TcpLayerReset.endReason
      rw [TcpLayerTopCloseRowEnd.acked_of_slot rows present connected hm]
      by_cases synced : row.incarnation.send.una > row.incarnation.send.iss
      · rw [ite_eq_left synced, decide_eq_true (p := row.send.iss.val < row.send.una.val) synced]
        exact ⟨_, rfl, Or.inr ⟨rfl, rfl⟩⟩
      · rw [ite_eq_right synced, decide_eq_false (p := row.send.iss.val < row.send.una.val) synced]
        exact ⟨_, rfl, Or.inr ⟨rfl, rfl⟩⟩

#print axioms rowEnd_of_closeEntries

end TcpLayerTopTimersTickCloseRecords
