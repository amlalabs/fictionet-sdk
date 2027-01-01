import TcpLayer.Effect.Conn.IncarnationEmpty
import TcpLayer.Effect.Conn.ResetClosedInPlace
import TcpLayer.Effect.Tcp.Settle
import TcpLayer.Top.Join.NamesSteps
import TcpLayer.Top.Join.ResolutionHost.HostOpen
import TcpLayer.Top.Join.SettleWith

/-! # Settling a row

The caller of `Tcp::settle` gives up the names of the row, with what the row still held, and
the log of the calls does not say so: the names count as settled from there (`SettledFrom`). -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerTopJoin

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {memoryOf : RowPlaces → Option (memory.RowMemory Bf Rn)} {before after : Tcp M Bf Rn Rw Ow} {at_ : Usize}

/-- The place `at_` was cleared: every other place keeps its row, a row at `at_` has no generation, is not
released, is CLOSED, owes no reset, has no report to pull and a clear receive ring, and there is one if there was. -/
structure Cleared (mem : memory.Memory M Bf Rn Rw Ow) (at_ : Usize) (before after : Tcp M Bf Rn Rw Ow) :
    Prop where
  elsewhere : ∀ i row, i ≠ at_ → (SlotSome mem after i row ↔ SlotSome mem before i row)
  fresh : ∀ row, SlotSome mem after at_ row → row.generation = 0#u64 ∧ row.orphaned = false
  closed : ∀ row, SlotSome mem after at_ row → row.incarnation.state = .Closed
  unowed : ∀ row, SlotSome mem after at_ row → row.reset = .None
  told : ∀ row, SlotSome mem after at_ row → row.reports.pending = false
  front : ∀ row, SlotSome mem after at_ row → row.recv_buffer.start = 0#usize
  seat : ∀ old, SlotSome mem before at_ old → ∃ row, SlotSome mem after at_ row
  /-- The table has as many places as before. -/
  count : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count after.rows =
    mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count before.rows

theorem Cleared.others (step : Cleared mem at_ before after) : RowsKeptBut mem at_ before after :=
  ⟨fun i row other slot => ⟨row, (step.elsewhere i row other).mp slot, .refl row⟩,
    fun i row other slot => ⟨row, (step.elsewhere i row other).mpr slot, .refl row⟩, step.count⟩

private theorem Cleared.after_flush (laws : TcpStorageLaws mem) {mid : Tcp M Bf Rn Rw Ow}
    (flush : Tcp.flush_row_reset mem before at_ = ok mid) (step : Cleared mem at_ mid after) :
    Cleared mem at_ before after :=
  ⟨fun i row other => (step.elsewhere i row other).trans (flush_row_reset_elsewhere laws flush i row other),
    step.fresh, step.closed, step.unowed, step.told, step.front,
    fun old slot => ((rowsKept_flush_row_reset laws flush).1.forth at_ old slot).elim fun mid found => step.seat mid found.1,
    step.count.trans (rowsKept_flush_row_reset laws flush).1.count⟩

private theorem reset_closed {row fresh : conn.Conn Bf Rn}
    (run : conn.Conn.reset_closed_in_place mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row = ok fresh) :
    (fresh.generation = 0#u64 ∧ fresh.orphaned = false) ∧ fresh.incarnation.state = .Closed ∧ fresh.reset = .None ∧
      fresh.reports.pending = false ∧ fresh.recv_buffer.start = 0#usize := by
  rw [conn.Conn.reset_closed_in_place_eq] at run
  obtain ⟨_, empty, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, reset, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, -, rfl⟩ := TcpEffect.ring_reset_run reset
  iterate 3 (obtain ⟨_, _, run⟩ := Library.bind_ok_inv run)
  obtain rfl := Library.ok_inj run
  rw [conn.Incarnation.EMPTY_eq] at empty
  iterate 2 (obtain ⟨_, _, empty⟩ := Library.bind_ok_inv empty)
  obtain rfl := Library.ok_inj empty
  exact ⟨⟨rfl, rfl⟩, rfl, rfl, by rw [conn.Reports.EMPTY], rfl⟩

private theorem Cleared.of_write (laws : TcpStorageLaws mem) {old row : conn.Conn Bf Rn}
    {back : Option (conn.Conn Bf Rn) → Rw}
    (select : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut before.rows at_ =
      ok (some old, back))
    (written : after.rows = back (some row))
    (fresh : (row.generation = 0#u64 ∧ row.orphaned = false) ∧ row.incarnation.state = .Closed ∧ row.reset = .None ∧
      row.reports.pending = false ∧ row.recv_buffer.start = 0#usize) :
    Cleared mem at_ before after :=
  have same {found} (slot : SlotSome mem after at_ found) : found = row :=
    ((slot_write laws select written).2.1 found slot).1
  ⟨(slot_write laws select written).1, fun _ slot => same slot ▸ fresh.1, fun _ slot => same slot ▸ fresh.2.1,
    fun _ slot => same slot ▸ fresh.2.2.1, fun _ slot => same slot ▸ fresh.2.2.2.1,
    fun _ slot => same slot ▸ fresh.2.2.2.2, fun found slot => ⟨row, ((slot_write laws select written).2.2 found slot).2⟩,
    written ▸ (laws.rows.2.1 _ _ _ _ select row).1⟩

/-- The place `at_` is over: its row is CLOSED, has no report to pull, and owes no reset or has room
in the host's ring for it. -/
def PlaceOver (mem : memory.Memory M Bf Rn Rw Ow) (s : Tcp M Bf Rn Rw Ow) (at_ : Usize) : Prop :=
  ∃ row, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows at_ = ok (some row) ∧
    row.state = .Closed ∧ row.reports.pending = false ∧
    (row.reset = .None ∨ ∃ ring, mem.coreconvertAsRefSelf_OwedSliceOwedInst.as_ref s.owed = ok ring ∧
      s.owed_len.val < ring.val.length)

private theorem closed_of_read {row : conn.Conn Bf Rn} {b : Bool}
    (read : (match row.incarnation.state with
      | .Closed => ok true
      | .Listen | .SynSent | .SynReceived | .Established | .FinWait1 | .FinWait2 | .CloseWait
      | .Closing | .LastAck | .TimeWait => ok false : Result Bool) = ok b) :
    b = true ↔ row.state = .Closed := by
  cases state : row.incarnation.state <;> rw [state] at read <;> obtain rfl := Library.ok_inj read <;>
    simp [conn.Conn.state, state]

private theorem settle_alone_rows (laws : TcpStorageLaws mem) {did : Bool}
    (counted : ∃ n, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count before.rows = ok n)
    (run : Tcp.settle mem before at_ = ok (did, after)) :
    (did = false ∧ after = before ∧ ¬ PlaceOver mem before at_) ∨
      (did = true ∧ Cleared mem at_ before after ∧ PlaceOver mem before at_) := by
  rw [TcpEffect.Tcp.settle_eq] at run
  obtain ⟨o, read, run⟩ := Library.bind_ok_inv run
  cases o with
  | none =>
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
    exact .inl ⟨rfl, rfl, fun ⟨_, found, _⟩ => by cases Library.ok_inj (read.symm.trans found)⟩
  | some row =>
    -- A place that reads a row gives it to the write.
    have filled : ∀ {s : Tcp M Bf Rn Rw Ow} {back : Option (conn.Conn Bf Rn) → Rw},
        (∃ held, SlotSome mem s at_ held) →
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut s.rows at_ ≠ ok (none, back) := by
      rintro s back ⟨held, _, _, _, seen⟩ empty
      obtain ⟨entry, _, seen', again⟩ := laws.rows.1 s.rows at_
      obtain rfl : entry = none := congrArg Prod.fst (Library.ok_inj (again.symm.trans empty))
      cases Library.ok_inj (seen.symm.trans seen')
    have slot := slotSome_of_read laws counted read
    have same : ∀ {found}, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row before.rows at_ =
        ok (some found) → found = row := fun again =>
      (Option.some.inj (Library.ok_inj (read.symm.trans again))).symm
    obtain ⟨b, closed, run⟩ := Library.bind_ok_inv run
    have closed := closed_of_read closed
    split at run
    · rename_i busy
      obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
      refine .inl ⟨rfl, rfl, fun ⟨_, found, shut, told, _⟩ => ?_⟩
      obtain rfl := same found
      simp [closed.mpr shut, told] at busy
    · rename_i quiet
      obtain ⟨shut, told⟩ : row.state = .Closed ∧ row.reports.pending = false := by
        rw [← closed]; simpa using quiet
      obtain ⟨b1, unowed, run⟩ := Library.bind_ok_inv run
      split at run
      · obtain ⟨⟨_, _⟩, -, run⟩ := Library.bind_ok_inv run
        obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
        obtain ⟨⟨o1, back⟩, select, run⟩ := Library.bind_ok_inv run
        cases o1 with
        | none => exact (filled ⟨row, slot⟩ select).elim
        | some old =>
          obtain ⟨fresh, reset, run⟩ := Library.bind_ok_inv run
          obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
          refine .inr ⟨rfl, Cleared.of_write laws select rfl (reset_closed reset),
            row, read, shut, told, .inl ?_⟩
          rename_i none_ _ _ _ _ _
          cases owes : row.reset <;> simp_all
      · obtain ⟨ring, taken, run⟩ := Library.bind_ok_inv run
        dsimp only at run
        split at run
        · rename_i full
          obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
          refine .inl ⟨rfl, rfl, fun ⟨_, found, _, _, room⟩ => ?_⟩
          obtain rfl := same found
          rcases room with none_ | ⟨ring', taken', room⟩
          · rw [none_] at unowed; cases Library.ok_inj unowed; contradiction
          · obtain rfl := Library.ok_inj (taken.symm.trans taken')
            have full := (UScalar.le_equiv _ _).mp full
            rw [Slice.len_val] at full
            exact absurd room (Nat.not_lt.mpr full)
        · rename_i room
          obtain ⟨s1, flush, run⟩ := Library.bind_ok_inv run
          obtain ⟨⟨_, _⟩, -, run⟩ := Library.bind_ok_inv run
          obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
          obtain ⟨⟨o1, back⟩, select, run⟩ := Library.bind_ok_inv run
          have first := (rowsKept_flush_row_reset laws flush).1
          cases o1 with
          | none =>
            exact (filled ((first.forth at_ row slot).imp fun _ found => found.1) select).elim
          | some old =>
            obtain ⟨fresh, reset, run⟩ := Library.bind_ok_inv run
            obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
            refine .inr ⟨rfl, .after_flush laws flush (Cleared.of_write laws select rfl (reset_closed reset)),
              row, read, shut, told, .inr ⟨ring, taken, ?_⟩⟩
            refine Nat.not_le.mp fun full => room ((UScalar.le_equiv _ _).mpr ?_)
            rw [Slice.len_val]; exact full

/-- Other memory in a cleared row leaves it cleared. -/
private theorem Cleared.refitted {mid : Tcp M Bf Rn Rw Ow} (cleared : Cleared mem at_ before mid)
    (step : Refitted mem at_ mid after) : Cleared mem at_ before after := by
  have kept {i row} (slot : SlotSome mem after i row) : ∃ old, SlotSome mem mid i old ∧
      (row = old ∨ i = at_ ∧ ∃ memory receive send, row = TcpEffect.withMemory old memory receive send) := step.rows.back i row slot
  refine ⟨fun i row other => .trans ⟨fun slot => ?_, fun slot => ?_⟩ (cleared.elsewhere i row other),
    fun row slot => ?_, fun row slot => ?_, fun row slot => ?_, fun row slot => ?_, fun row slot => ?_, fun old slot => ?_,
    step.rows.count.trans cleared.count⟩
  · obtain ⟨_, prior, rfl | ⟨here, _⟩⟩ := kept slot
    · exact prior
    · exact absurd here other
  · obtain ⟨_, next, rfl | ⟨here, _⟩⟩ := step.rows.forth i row slot
    · exact next
    · exact absurd here other
  · obtain ⟨_, prior, rfl | ⟨-, _, _, _, rfl⟩⟩ := kept slot
    · exact cleared.fresh _ prior
    · exact (cleared.fresh _ prior :)
  · obtain ⟨_, prior, rfl | ⟨-, _, _, _, rfl⟩⟩ := kept slot
    · exact cleared.closed _ prior
    · exact (cleared.closed _ prior :)
  · obtain ⟨_, prior, rfl | ⟨-, _, _, _, rfl⟩⟩ := kept slot
    · exact cleared.unowed _ prior
    · exact (cleared.unowed _ prior :)
  · obtain ⟨_, prior, rfl | ⟨-, _, _, _, rfl⟩⟩ := kept slot
    · exact cleared.told _ prior
    · exact (cleared.told _ prior :)
  · obtain ⟨_, prior, rfl | ⟨-, _, _, _, rfl⟩⟩ := kept slot
    · exact cleared.front _ prior
    · simp only [TcpEffect.withMemory, TcpEffect.onStorage]
      split
      · exact cleared.front _ prior
      · rfl
  · exact (cleared.seat old slot).elim fun _ found => (step.rows.forth at_ _ found).imp fun _ next => next.1

/-- `true` is the answer exactly when the buffers asked for are not too long and the place is over, or rests and memory
comes for it; `false` changes nothing, and `true` clears the row of a place that is over. -/
theorem settle_rows (laws : TcpStorageLaws mem) {did : Bool} {sizes : Option RowPlaces}
    (counted : ∃ n, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count before.rows = ok n)
    (run : settleWith mem memoryOf before at_ sizes = ok (did, after)) :
    (did = false ∧ after = before ∧ (SettleSized mem memoryOf sizes → LengthsFit sizes → ¬ PlaceOver mem before at_)) ∨
      (did = true ∧ Cleared mem at_ before after ∧ PlaceOver mem before at_) ∨
      did = true ∧ sizes.isSome ∧ PlaceRests mem before at_ ∧ Refitted mem at_ before after := by
  rcases settleWith_cases laws run with ⟨no, same, long⟩ | ⟨mid, settle, next⟩ | rested
  · exact .inl ⟨no, same, fun sized fits => absurd fits (long sized)⟩
  · rcases settle_alone_rows laws counted settle with ⟨no, rfl, left⟩ | ⟨yes, cleared, over⟩
    · obtain rfl : after = mid := next.elim id fun fitted => nomatch no.symm.trans fitted.1
      exact .inl ⟨no, rfl, fun _ _ => left⟩
    · refine .inr (.inl ⟨yes, ?_, over⟩)
      rcases next with rfl | ⟨-, step⟩
      · exact cleared
      · exact cleared.refitted step
  · exact .inr (.inr rested)

variable {settled : Nat → Nat → Prop} {l es : List (CallsEv Msg)} {h : List LayerEv}
  {receiveBytes : Nat → Usize} {deviceMtu : U32} {key : Std.Array U8 32#usize} {cookies : Option Cookie.Tag}

/-- The names of a cleared place count as settled from there on. -/
theorem NamesOk.of_cleared (ok : NamesOk mem settled before l) (lasting : Lasting settled)
    (k : Kept (tcpHostForm receiveBytes deviceMtu key cookies) tcpReading l h)
    (k' : Kept (tcpHostForm receiveBytes deviceMtu key cookies) tcpReading (l ++ es) h)
    (logged : OnlyLogged (toHostLog (l ++ es)))
    (numbered : ∀ i, tcpNameId { row := i, generation := 0#u64 } ∉ HostForm.names (toHostLog (l ++ es)))
    (cleared : Cleared mem at_ before after) (opened : Opened (l ++ es)) :
    NamesOk mem (SettledFrom settled l at_) after (l ++ es) := by
  have k' : Kept (tcpHostForm receiveBytes deviceMtu key cookies) tcpReading (l ++ es) (h ++ []) := by
    rw [List.append_nil]; exact k'
  have above : es.flatMap CallsEv.above = [] := (k.step k').2.1
  have quiet : ∀ e ∈ es, e.receiveQuiet = true := receiveQuiet_of_above fun nm asked => by
    rw [above] at asked; cases asked
  have unnamed : ∀ nm, ¬ NameGiven es nm := unnamed_of_above (xs := []) (h := h) above
    (fun a member => by cases member)
  have none_ : ∀ nm, NoneGiveUp es nm := fun nm => noneGiveUp_of_above logged fun _ _ _ =>
    ⟨fun asked => (by rw [above] at asked; cases asked), fun _ asked => (by rw [above] at asked; cases asked)⟩
  have wider : NamesOk mem (SettledFrom settled l at_) before l := ok.mono fun _ _ => .inl
  refine ⟨hostReceiveRefusedOk_append wider.refused quiet, fun nm => ?_, fun i row slot given => ?_,
    opened, ok.counted.step opened (fun nm _ _ => none_ nm) fun nm given => (unnamed nm given).elim,
    fun i row slot gone => ?_, fun i row slot => ?_⟩
  · rcases ok.names nm with gone | gone | ⟨i, old, prior, named, owned⟩
    · exact .inl (nameGone_append gone (unnamed nm))
    · exact .inr (.inl (.inl (lasting _ _ _ (by simp) gone)))
    · by_cases here : i = at_
      · by_cases member : nm ∈ HostForm.names (toHostLog l)
        · refine .inr (.inl (.inr ⟨by simp, ?_, member⟩))
          rw [← named, slotRecordId_row, here]
        · refine .inl (nameGone_append (fun given => ?_) (unnamed nm))
          exact (member (mem_names_of_nameGiven given)).elim
      · obtain ⟨row, late, same⟩ := cleared.others.forth i old here prior
        exact .inr (.inr ⟨i, row, late, (same.id_eq i).trans named, same.orphaned.trans owned⟩)
  · by_cases here : i = at_
    · subst here
      exact (given (cleared.fresh row slot).1).elim
    · obtain ⟨old, prior, same⟩ := cleared.others.back i row here slot
      rw [same.id_eq i]
      exact nameGiven_append.mpr (.inl (ok.numbered i old prior (same.generation ▸ given)))
  · by_cases here : i = at_
    · subst here
      exact nomatch gone.symm.trans (cleared.fresh row slot).2
    · obtain ⟨old, prior, same⟩ := cleared.others.back i row here slot
      exact same.shut (ok.released i old prior (same.orphaned.symm.trans gone))
  · by_cases here : i = at_
    · subst here
      refine .of_fresh (cleared.fresh row slot).1 (cleared.fresh row slot).2 fun ⟨x, member, _⟩ => numbered i ?_
      have := mem_names_of_conn_mem (Uniq.mem_subLog member)
      unfold slotRecordId at this
      rwa [(cleared.fresh row slot).1] at this
    · obtain ⟨old, prior, same⟩ := cleared.others.back i row here slot
      exact (ok.rows i old prior).of_same same.generation same.orphaned same.closed same.drained
        (fun later _ => unnamed later) (none_ _).unreleased fun _ _ => none_ _

#print axioms NamesOk.of_cleared

end TcpLayerTopJoin
