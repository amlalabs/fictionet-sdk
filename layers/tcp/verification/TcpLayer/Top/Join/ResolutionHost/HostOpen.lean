import TcpLayer.Top.Join.ResolutionHost.Frame
import TcpLayer.Top.Join.ResolutionHost.OpenWaiter
import TcpLayer.Effect.Tcp.FlushRowReset
import TcpLayer.Effect.Tcp.OweWithTs
import TcpLayer.Effect.Tcp.HostOpenActive
import TcpLayer.Effect.Tcp.HostOpenPassive

/-! # The OPENs: a refused OPEN keeps the waiters; a taken one renames its row

A refused OPEN writes back at most the row it read, as it was, after
flushing the row's owed reset (`flush_row_reset`, which keeps the row's
incarnation). A taken OPEN names the row in a new generation and keeps the
row's resolution marker (`OpenWaiter`): `OpenedAt` states the named row. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerTopJoin

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}

/-- What an OPEN that answered `Named nm` did to the row it names: every row
there before is there after, in the generation `nm` names, with the
resolution marker it had. -/
def OpenedAt (mem : memory.Memory M Bf Rn Rw Ow) (before after : Tcp M Bf Rn Rw Ow)
    (nm : fictionet_interface_streams.tcp.TcpName) : Prop :=
  ∀ old, SlotSome mem before nm.row old → ∃ new, SlotSome mem after nm.row new ∧
    new.incarnation.wait_v6 = old.incarnation.wait_v6 ∧ new.generation = nm.generation

/-- The row `flush_row_reset` leaves at the place it flushed: the row read
there, its incarnation and generation kept. -/
theorem flush_row_reset_slot (laws : TcpStorageLaws mem) {s s1 : Tcp M Bf Rn Rw Ow} {at_ : Usize}
    (flush : Tcp.flush_row_reset mem s at_ = ok s1) :
    WaiterKept mem s s1 ∧ ∀ old, SlotSome mem s at_ old → ∃ row, SlotSome mem s1 at_ row ∧
      TcpEffect.waiter row = TcpEffect.waiter old := by
  have written : ∀ {old row : conn.Conn Bf Rn} {back : Option (conn.Conn Bf Rn) → Rw},
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut s.rows at_ = ok (some old, back) →
      s1.rows = back (some row) → TcpEffect.waiter row = TcpEffect.waiter old →
      WaiterKept mem s s1 ∧ ∀ seen, SlotSome mem s at_ seen → ∃ r, SlotSome mem s1 at_ r ∧
        TcpEffect.waiter r = TcpEffect.waiter seen := by
    intro old row back select rows same
    refine ⟨.of_write laws select rows (Or.inl same), ?_⟩
    intro seen ⟨n, counted, inside, read⟩
    obtain ⟨sameCount, readBack⟩ := laws.rows.2.1 s.rows at_ old back select row
    obtain ⟨entry, _, seenRow, readMut⟩ := laws.rows.1 s.rows at_
    have entryEq := congrArg Prod.fst (Library.ok_inj (readMut.symm.trans select))
    change entry = some old at entryEq
    rw [entryEq] at seenRow
    obtain rfl := Option.some.inj (Library.ok_inj (read.symm.trans seenRow))
    refine ⟨row, ⟨n, ?_, inside, ?_⟩, same⟩
    · rw [rows]; exact sameCount.trans counted
    · rw [rows, readBack, ite_eq_left rfl]
  cases (TcpLayerFlushRowReset.flush_row_reset_effect mem s at_ s1).mp flush with
  | vacant slot =>
    refine ⟨.of_vacant laws slot rfl, ?_⟩
    intro old ⟨_, _, _, read⟩
    obtain ⟨entry, _, seen, readMut⟩ := laws.rows.1 s.rows at_
    have entryEq := congrArg Prod.fst (Library.ok_inj (readMut.symm.trans slot))
    change entry = none at entryEq
    rw [entryEq] at seen
    cases Library.ok_inj (read.symm.trans seen)
  | quiet slot _ => exact written slot rfl rfl
  | owed slot _ owe =>
    obtain ⟨_, _, _, rfl⟩ := TcpEffect.owe_with_ts_frame mem owe
    exact written slot rfl rfl

/-- The row an OPEN writes back where it read one, in the generation `g`
with the marker of the row read, names the row there before the flush. -/
theorem opened_at_of_write (laws : TcpStorageLaws mem) {s s1 : Tcp M Bf Rn Rw Ow} {at_ : Usize}
    {c c1 : conn.Conn Bf Rn} {back : Option (conn.Conn Bf Rn) → Rw} {g : U64}
    (flush : Tcp.flush_row_reset mem s at_ = ok s1)
    (select : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut s1.rows at_ =
      ok (some c, back))
    (opened : TcpEffect.waiter c1 = (g.val, c.incarnation.wait_v6)) :
    OpenedAt mem s { s1 with rows := back (some c1), generation := g }
      { row := at_, generation := g } := by
  intro old present
  obtain ⟨row, ⟨n, counted, inside, read⟩, same⟩ := (flush_row_reset_slot laws flush).2 old present
  obtain ⟨sameCount, readBack⟩ := laws.rows.2.1 s1.rows at_ c back select c1
  obtain ⟨entry, _, seenRow, readMut⟩ := laws.rows.1 s1.rows at_
  have entryEq := congrArg Prod.fst (Library.ok_inj (readMut.symm.trans select))
  change entry = some c at entryEq
  rw [entryEq] at seenRow
  obtain rfl := Option.some.inj (Library.ok_inj (read.symm.trans seenRow))
  refine ⟨c1, ⟨n, sameCount.trans counted, inside, ?_⟩, ?_, ?_⟩
  · change mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row (back (some c1)) at_ = _
    rw [readBack, ite_eq_left rfl]
  · exact (congrArg Prod.snd opened).trans (congrArg Prod.snd same)
  · exact UScalar.eq_of_val_eq (congrArg Prod.fst opened)

/-- A passive OPEN: refused, the waiters kept; taken, `OpenedAt` the row it names. -/
theorem waiter_host_open_passive (laws : TcpStorageLaws mem) {s s' : Tcp M Bf Rn Rw Ow}
    {at_ : Usize} {port : U16} {bound : fictionet_interface_streams.tcp.TcpBound}
    {x : fictionet_interface_streams.tcp.TcpHostAnswer}
    (run : Tcp.host_open_passive mem s at_ port bound = ok (x, s')) :
    ((∀ nm, x ≠ .Named nm) → WaiterKept mem s s') ∧ (∀ nm, x = .Named nm → OpenedAt mem s s' nm) := by
  cases (TcpLayerHostOpenPassive.host_open_passive_effect mem s at_ port bound x s').mp run with
  | vacant | refused | busy =>
    exact ⟨fun _ => .refl s, fun _ named => by cases named⟩
  | gone _ _ _ flush _ slot1 =>
    exact ⟨fun _ => (flush_row_reset_slot laws flush).1.trans (.of_vacant laws slot1 rfl),
      fun _ named => by cases named⟩
  | opened _ _ _ flush _ slot1 _ opened =>
    refine ⟨fun other => (other _ rfl).elim, fun nm named => ?_⟩
    cases named
    exact opened_at_of_write laws flush slot1 ((TcpEffect.open_passive_waiter opened).2 rfl)
  | failed _ _ _ flush _ slot1 _ failed _ =>
    refine ⟨fun _ => ?_, fun _ named => by cases named⟩
    have same := (TcpEffect.open_passive_waiter failed).1 _ rfl
    exact (flush_row_reset_slot laws flush).1.trans
      (.of_write laws slot1 rfl (Or.inl (congrArg TcpEffect.waiter same)))

end TcpLayerTopJoin
