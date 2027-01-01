import TcpLayer.Lemmas.Start.ResetClosedInPlaceSpec
import TcpLayer.Lemmas.Timers.Quiet.ProgressClause4Quiet
import TcpLayer.Top.Join.NamesSettle

/-! # What a settlement leaves in the table

A place that was settled holds a row that is `RowClear`, or the row it held on other memory, and every other place holds
the row it held. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostCalls TcpLayerTopInv TcpLayerTopJoin
open TcpLayerTopTimersQuiet (FullRing)
open TcpLayerTopStart (reset_closed_in_place_spec)

set_option autoImplicit false

namespace TcpTop

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {s next : Tcp M Bf Rn Rw Ow} {at_ : Usize} {did : Bool}
  {memoryOf : RowPlaces → Option (memory.RowMemory Bf Rn)} {sizes : Option RowPlaces}

/-- A CLOSED row that owes nothing, has no timer and is not put off. -/
structure RowClear (row : conn.Conn Bf Rn) : Prop where
  closed : row.incarnation.state = .Closed
  owes : row.owes = false
  reset : row.reset = .None
  timers : row.incarnation.timers = conn.Timers.NONE
  timeout : row.incarnation.user_timeout_at = seq.FAR
  unmarked : row.incarnation.cold_mask = 0#u8

/-- `next` is the host `s` after the place `at_` was settled, or was not. -/
structure SettleClears (mem : memory.Memory M Bf Rn Rw Ow) (at_ : Usize) (s next : Tcp M Bf Rn Rw Ow) :
    Prop where
  host : ∃ rows prepared, next = { s with rows, prepared }
  count : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count next.rows =
    mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows
  rows : ∀ i row, SlotSome mem next i row → RowClear row ∨ ∃ old, SlotSome mem s i old ∧
    (row = old ∨ i = at_ ∧ TcpEffect.Rests old ∧ ∃ memory receive send, row = TcpEffect.withMemory old memory receive send)

private theorem settle_alone_clears (laws : TcpStorageLaws mem)
    (counted : ∃ n, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok n)
    (idle : ∀ row, SlotSome mem s at_ row → row.incarnation.state = .Closed → row.reset = .None ∨ FullRing mem s)
    (run : settleWith mem memoryOf s at_ none = ok (did, next)) : (∃ rows prepared, next = { s with rows, prepared }) ∧
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count next.rows =
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows ∧
      ∀ i row, SlotSome mem next i row → RowClear row ∨ (did = true → i ≠ at_) ∧ SlotSome mem s i row := by
  rcases settle_rows laws counted run with ⟨rfl, rfl, -⟩ | ⟨rfl, -, row, read, shut, told, over⟩ | ⟨-, none_, -⟩
  · exact ⟨⟨_, _, rfl⟩, rfl, fun _ row slot => .inr ⟨nofun, slot⟩⟩
  rotate_left
  · cases none_
  have slot : SlotSome mem s at_ row := slotSome_of_read laws counted read
  have none_ : row.reset = .None := by
    by_contra some_
    obtain ⟨ring, taken, room⟩ := over.resolve_left some_
    rcases idle row slot shut with none_ | ⟨ring', taken', full⟩
    · exact some_ none_
    · obtain rfl := Library.ok_inj (taken.symm.trans taken')
      exact absurd room (Nat.not_lt.mpr full)
  have shut : row.incarnation.state = .Closed := shut
  rw [settleWith, TcpEffect.Tcp.settle_eq, read] at run
  simp only [bind_ok, shut, told, none_, not_true_eq_false, Bool.false_eq_true, decide_false, Bool.or_self,
    ↓reduceIte] at run
  obtain ⟨⟨_, _⟩, -, run⟩ := Library.bind_ok_inv run
  obtain ⟨prepared, -, run⟩ := Library.bind_ok_inv run
  obtain ⟨⟨o, back⟩, select, run⟩ := Library.bind_ok_inv run
  cases o with
  | none =>
    obtain ⟨entry, _, seen, again⟩ := laws.rows.1 s.rows at_
    obtain rfl : entry = none := congrArg Prod.fst (Library.ok_inj (again.symm.trans select))
    cases Library.ok_inj (read.symm.trans seen)
  | some old =>
    obtain ⟨fresh, reset, run⟩ := Library.bind_ok_inv run
    obtain ⟨-, rfl⟩ := Library.ok_pair_inj run
    obtain ⟨closed, owes, unmarked, -, -, timers, empty, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
      timeout, -⟩ := reset_closed_in_place_spec _ _ _ _ _ _ reset
    refine ⟨⟨_, _, rfl⟩, (laws.rows.2.1 s.rows at_ old back select fresh).1, fun i found put => ?_⟩
    obtain ⟨others, here, -⟩ := slot_write laws select (after := { s with rows := back (some fresh), prepared }) rfl
    by_cases chosen : i = at_
    · subst chosen
      obtain ⟨rfl, -⟩ := here found put
      exact .inl ⟨closed, owes, empty, timers, timeout, unmarked⟩
    · exact .inr ⟨fun _ => chosen, (others i found chosen).mp put⟩

/-- Clearing a place where no reset could go to the ring: it is owed none, or the ring has no room. -/
theorem settle_clears (laws : TcpStorageLaws mem)
    (counted : ∃ n, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok n)
    (idle : ∀ row, SlotSome mem s at_ row → row.incarnation.state = .Closed → row.reset = .None ∨ FullRing mem s)
    (run : settleWith mem memoryOf s at_ sizes = ok (did, next)) : SettleClears mem at_ s next := by
  rcases settleWith_cases laws run with ⟨rfl, rfl, -⟩ | ⟨_, settle, rfl | ⟨rfl, ⟨_, rfl⟩, step⟩⟩ | ⟨-, -, ⟨_, read, rests⟩, ⟨_, rfl⟩, step⟩
  · exact ⟨⟨_, _, rfl⟩, rfl, fun _ row slot => .inr ⟨row, slot, .inl rfl⟩⟩
  · obtain ⟨host, count, cleared⟩ := settle_alone_clears (memoryOf := memoryOf) laws counted idle settle
    exact ⟨host, count, fun i row slot => (cleared i row slot).imp_right fun ⟨_, prior⟩ => ⟨row, prior, .inl rfl⟩⟩
  · obtain ⟨⟨_, _, rfl⟩, count, cleared⟩ := settle_alone_clears (memoryOf := memoryOf) laws counted idle settle
    refine ⟨⟨_, _, rfl⟩, step.count.trans count, fun i row slot => ?_⟩
    obtain ⟨old, prior, rfl | ⟨rfl, _, _, _, rfl⟩⟩ := step.back i row slot
    · exact (cleared i _ prior).imp_right fun ⟨_, prior⟩ => ⟨_, prior, .inl rfl⟩
    · obtain ⟨closed, owes, reset, timers, timeout, unmarked⟩ := (cleared i old prior).resolve_right (·.1 rfl rfl)
      exact .inl ⟨closed, owes, reset, timers, timeout, unmarked⟩
  · refine ⟨⟨_, _, rfl⟩, step.count, fun i row slot => .inr ?_⟩
    obtain ⟨old, prior, same | ⟨rfl, memory⟩⟩ := step.back i row slot
    · exact ⟨old, prior, .inl same⟩
    · obtain rfl := Option.some.inj (Library.ok_inj (read.symm.trans prior.choose_spec.2.2))
      exact ⟨_, prior, .inr ⟨rfl, rests, memory⟩⟩

end TcpTop
