import TcpLayer.Effect.Tcp.SettleRefused
import TcpLayer.Top.Calls.NameOver

/-! # A row with nothing left

`RowOver row`: the row is CLOSED and owes no reset. A row is so when it holds a connection that is over on record and
the record owes no reset (`row_over`). `Tcp::settle` lets such a row go once its reports are pulled (`settle_left`). -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopJoin
open fictionet_interface_streams.tcp (TcpName)

set_option autoImplicit false

namespace TcpTop

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : TcpHostConfig} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey}
  {deviceMtu : U32} {s after : Tcp M Bf Rn Rw Ow} {l : List TcpSettleEv} {h : List LayerEvSettle}
  {nm : TcpName} {at_ : Usize} {row : conn.Conn Bf Rn}
  {memoryOf : RowPlaces → Option (memory.RowMemory Bf Rn)} {sizes : Option RowPlaces}

def RowOver (row : conn.Conn Bf Rn) : Prop := row.incarnation.state = .Closed ∧ row.reset = .None

/-- A record that owes nothing: no row owes a reset. -/
theorem reset_none (rel : TcpRel mem laws config key cookieKey deviceMtu s l h)
    (nothing : ¬ ∃ owed, owedState (project l) = some owed ∧ owed ≠ .empty) (slot : SlotSome mem s at_ row) :
    row.reset = .None := by
  obtain ⟨-, _, base, -⟩ := rel
  obtain ⟨owed, state, -, -, -, -, back⟩ := base.toRel.host_queue.owed_match
  have empty : owed = .empty := by_contra fun some_ => nothing ⟨owed, state, some_⟩
  cases reset : row.reset with
  | None => rfl
  | Owed =>
    obtain ⟨_, member, -⟩ := back at_ row _ _ _ _ _ _ _ slot reset
    rw [empty] at member
    cases member

/-- With the mark for owed reports off no row has a report to pull. -/
theorem reports_none (rel : TcpRel mem laws config key cookieKey deviceMtu s l h) (off : s.reports_owed = false)
    (slot : SlotSome mem s at_ row) : row.reports.pending = false := by
  obtain ⟨-, _, base, -⟩ := rel
  exact base.toRel.host_queue.reports_owed_sound off at_ row slot

/-- The row of a connection that is over in a reading of the log, where the record owes no reset. -/
theorem row_over (rel : TcpRel mem laws config key cookieKey deviceMtu s l h)
    (nothing : ¬ ∃ owed, owedState (project l) = some owed ∧ owed ≠ .empty) {cs : Nat → List (Inc Msg)}
    (reads : HostReads (tcpNamedConfigOf (config.after l).receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog (project l)) cs (tcpCookieTags cookieKey)) {c : Inc Msg} {log : List (Ev Msg)}
    (now : current (cs (tcpNameId nm)) (subLog (tcpNameId nm) (toHostLog (project l))).length = some (c, log))
    (over : ended (proj (entries log)) = true) (slot : SlotSome mem s nm.row row)
    (same : row.generation = nm.generation) : RowOver row :=
  ⟨NameClosed.of_reading rel reads now over row slot same, reset_none rel nothing slot⟩

/-- A settlement that keeps the row: the row has something left, or a report to pull. -/
theorem settle_left (laws : TcpStorageLaws mem) (run : settleWith mem memoryOf s at_ sizes = ok (false, after))
    (sized : SettleSized mem memoryOf sizes) (fits : LengthsFit sizes) (slot : SlotSome mem s at_ row) :
    after = s ∧ (row.reports.pending = false → ¬ RowOver row) := by
  rcases settle_rows laws (slot.imp fun _ => And.left) run with ⟨-, rfl, left⟩ | ⟨done, -⟩ | ⟨done, -⟩
  · exact ⟨rfl, fun told over => left sized fits ⟨row, slot.choose_spec.2.2, over.1, told, .inl over.2⟩⟩
  all_goals cases done

/-- A settlement leaves such a row, with no report to pull, one. -/
theorem settle_over (laws : TcpStorageLaws mem) {did : Bool} (run : settleWith mem memoryOf s at_ sizes = ok (did, after))
    (slot : SlotSome mem s at_ row) (over : RowOver row) (told : row.reports.pending = false) :
    ∃ row, SlotSome mem after at_ row ∧ RowOver row ∧ row.reports.pending = false := by
  rcases settle_rows laws (slot.imp fun _ => And.left) run with
    ⟨-, rfl, -⟩ | ⟨-, cleared, -⟩ | ⟨-, -, ⟨_, read, rests⟩, -⟩
  · exact ⟨row, slot, over, told⟩
  · obtain ⟨row, slot⟩ := cleared.seat row slot
    exact ⟨row, slot, ⟨cleared.closed row slot, cleared.unowed row slot⟩, cleared.told row slot⟩
  · cases Library.ok_inj (slot.choose_spec.2.2.symm.trans read)
    simp [TcpEffect.Rests, over.1] at rests

/-- A settlement without memory that is refused leaves the host as it was. -/
theorem settle_same (run : Tcp.settle mem s at_ = ok (false, after)) : after = s := TcpEffect.Tcp.settle_refused run

#print axioms row_over
#print axioms settle_left

end TcpTop
