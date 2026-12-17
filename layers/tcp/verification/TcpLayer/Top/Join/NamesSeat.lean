import TcpLayer.Effect.Conn.ResetClosedInPlace
import TcpLayer.Effect.Tcp.Seat
import TcpLayer.Effect.Tcp.Settle
import TcpLayer.Effect.Tcp.Unseat
import TcpLayer.Top.Join.NamesSteps
import TcpLayer.Top.Join.ResolutionHost.HostOpen

/-! # Settling, seating and unseating a row

The caller of `Tcp::settle` and `Tcp::unseat` gives up the names of the row, with what the
row still held, and the log of the calls does not say so: the names count as settled from
there (`SettledFrom`). `Tcp::seat` fills an empty place and gives up no name. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerTopJoin

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {before after : Tcp M Bf Rn Rw Ow} {at_ : Usize}

/-- The place `at_` was cleared: every other place keeps its row, and a row at `at_` has no
generation and is not released. -/
structure Cleared (mem : memory.Memory M Bf Rn Rw Ow) (at_ : Usize) (before after : Tcp M Bf Rn Rw Ow) :
    Prop where
  others : RowsKeptBut mem at_ before after
  fresh : ∀ row, SlotSome mem after at_ row → row.generation = 0#u64 ∧ row.orphaned = false

theorem Cleared.after_rowsKept {mid : Tcp M Bf Rn Rw Ow} (first : RowsKept mem before mid)
    (step : Cleared mem at_ mid after) : Cleared mem at_ before after :=
  ⟨(first.but at_).trans step.others, step.fresh⟩

private theorem reset_generation {row fresh : conn.Conn Bf Rn}
    (run : conn.Conn.reset_closed_in_place mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row = ok fresh) :
    fresh.generation = 0#u64 ∧ fresh.orphaned = false := by
  rw [conn.Conn.reset_closed_in_place_eq] at run
  iterate 6 (obtain ⟨_, _, run⟩ := Library.bind_ok_inv run)
  obtain rfl := Library.ok_inj run
  exact ⟨rfl, rfl⟩

private theorem Cleared.of_write (laws : TcpStorageLaws mem) {old row : conn.Conn Bf Rn}
    {back : Option (conn.Conn Bf Rn) → Rw}
    (select : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut before.rows at_ =
      ok (some old, back))
    (written : after.rows = back (some row)) (fresh : row.generation = 0#u64 ∧ row.orphaned = false) :
    Cleared mem at_ before after :=
  ⟨.of_write laws select written, fun found slot => by
    rw [((slot_write laws select written).2.1 found slot).1]; exact fresh⟩

theorem cleared_of_settle (laws : TcpStorageLaws mem) {did : Bool}
    (run : Tcp.settle mem before at_ = ok (did, after)) :
    RowsKept mem before after ∨ Cleared mem at_ before after := by
  rw [TcpEffect.Tcp.settle_eq] at run
  obtain ⟨o, -, run⟩ := Library.bind_ok_inv run
  cases o with
  | none =>
    obtain ⟨-, rfl⟩ := Library.ok_pair_inj run
    exact .inl (.refl _)
  | some row =>
    obtain ⟨b, -, run⟩ := Library.bind_ok_inv run
    split at run
    · obtain ⟨-, rfl⟩ := Library.ok_pair_inj run
      exact .inl (.refl _)
    · obtain ⟨b1, -, run⟩ := Library.bind_ok_inv run
      split at run
      · obtain ⟨⟨_, _⟩, -, run⟩ := Library.bind_ok_inv run
        obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
        obtain ⟨⟨o1, back⟩, select, run⟩ := Library.bind_ok_inv run
        cases o1 with
        | none =>
          obtain ⟨-, rfl⟩ := Library.ok_pair_inj run
          exact .inl (.of_vacant laws select rfl)
        | some old =>
          obtain ⟨fresh, reset, run⟩ := Library.bind_ok_inv run
          obtain ⟨-, rfl⟩ := Library.ok_pair_inj run
          exact .inr (.of_write laws select rfl (reset_generation reset))
      · obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
        dsimp only at run
        split at run
        · obtain ⟨-, rfl⟩ := Library.ok_pair_inj run
          exact .inl (.refl _)
        · obtain ⟨s1, flush, run⟩ := Library.bind_ok_inv run
          obtain ⟨⟨_, _⟩, -, run⟩ := Library.bind_ok_inv run
          obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
          obtain ⟨⟨o1, back⟩, select, run⟩ := Library.bind_ok_inv run
          have first := (rowsKept_flush_row_reset laws flush).1
          cases o1 with
          | none =>
            obtain ⟨-, rfl⟩ := Library.ok_pair_inj run
            exact .inl (first.trans (.of_vacant laws select rfl))
          | some old =>
            obtain ⟨fresh, reset, run⟩ := Library.bind_ok_inv run
            obtain ⟨-, rfl⟩ := Library.ok_pair_inj run
            exact .inr (.after_rowsKept first (.of_write laws select rfl (reset_generation reset)))

private theorem cleared_of_take (places : Machines.Storage.PlacesLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst)
    {o : Option (conn.Conn Bf Rn)} {t : Rw}
    (run : mem.fictionet_corelayerPlacesSelf_RowsConnInst.take before.rows at_ = ok (o, t))
    (rows : after.rows = t) : RowsKept mem before after ∨ Cleared mem at_ before after := by
  cases o with
  | none => exact .inl (.of_rows (rows.trans (places.2.2.2 _ _ _ run)))
  | some old =>
    obtain ⟨_, count, reads⟩ := places.2.2.1 _ _ _ _ run
    subst rows
    have others : ∀ i found, i ≠ at_ → (SlotSome mem after i found ↔ SlotSome mem before i found) := by
      intro i found other
      simp only [SlotSome, count, reads, other, ↓reduceIte]
    refine .inr ⟨⟨fun i found other slot => ⟨found, (others i found other).mp slot, .refl found⟩,
      fun i found other slot => ⟨found, (others i found other).mpr slot, .refl found⟩⟩, fun row slot => ?_⟩
    obtain ⟨_, _, _, read⟩ := slot
    rw [reads, ite_eq_left rfl] at read
    cases Library.ok_inj read

theorem cleared_of_unseat (laws : TcpStorageLaws mem)
    (places : Machines.Storage.PlacesLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst)
    {o : Option (conn.Conn Bf Rn)} (run : Tcp.unseat mem before at_ = ok (o, after)) :
    RowsKept mem before after ∨ Cleared mem at_ before after := by
  rw [TcpEffect.Tcp.unseat_eq] at run
  obtain ⟨o0, -, run⟩ := Library.bind_ok_inv run
  cases o0 with
  | none =>
    obtain ⟨-, rfl⟩ := Library.ok_pair_inj run
    exact .inl (.refl _)
  | some row =>
    obtain ⟨b, -, run⟩ := Library.bind_ok_inv run
    split at run
    · obtain ⟨-, rfl⟩ := Library.ok_pair_inj run
      exact .inl (.refl _)
    · obtain ⟨b1, -, run⟩ := Library.bind_ok_inv run
      split at run
      · obtain ⟨⟨_, _⟩, -, run⟩ := Library.bind_ok_inv run
        obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
        obtain ⟨⟨o1, t⟩, take, run⟩ := Library.bind_ok_inv run
        obtain ⟨-, rfl⟩ := Library.ok_pair_inj run
        exact cleared_of_take places take rfl
      · obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
        dsimp only at run
        split at run
        · obtain ⟨-, rfl⟩ := Library.ok_pair_inj run
          exact .inl (.refl _)
        · obtain ⟨s1, flush, run⟩ := Library.bind_ok_inv run
          obtain ⟨⟨_, _⟩, -, run⟩ := Library.bind_ok_inv run
          obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
          obtain ⟨⟨o1, t⟩, take, run⟩ := Library.bind_ok_inv run
          obtain ⟨-, rfl⟩ := Library.ok_pair_inj run
          have first := (rowsKept_flush_row_reset laws flush).1
          exact (cleared_of_take places take rfl).imp first.trans (.after_rowsKept first)

variable {settled : Nat → Nat → Prop} {l es : List (CallsEv Msg)} {h : List LayerEv}
  {receiveBytes : Usize} {deviceMtu : U32} {key : Std.Array U8 32#usize} {cookies : Option Cookie.Tag}

/-- The names of a cleared place count as settled from there on. -/
theorem NamesOk.of_cleared (ok : NamesOk mem settled before l) (lasting : Lasting settled)
    (k : Kept (tcpHostForm receiveBytes deviceMtu key cookies) tcpReading l h)
    (k' : Kept (tcpHostForm receiveBytes deviceMtu key cookies) tcpReading (l ++ es) h)
    (step : RowsKept mem before after ∨ Cleared mem at_ before after) (opened : Opened (l ++ es)) :
    NamesOk mem (SettledFrom settled l at_) after (l ++ es) := by
  have k' : Kept (tcpHostForm receiveBytes deviceMtu key cookies) tcpReading (l ++ es) (h ++ []) := by
    rw [List.append_nil]; exact k'
  have above : es.flatMap CallsEv.above = [] := (k.step k').2.1
  have quiet : ∀ e ∈ es, e.receiveQuiet = true := receiveQuiet_of_above fun nm asked => by
    rw [above] at asked; cases asked
  have unnamed : ∀ nm, ¬ NameGiven es nm := unnamed_of_above (xs := []) (h := h) above
    (fun a member => by cases member)
  have wider : NamesOk mem (SettledFrom settled l at_) before l := ok.mono fun _ _ => .inl
  rcases step with rows | ⟨others, fresh⟩
  · exact wider.of_holders (lasting.settledFrom l at_) quiet unnamed rows.holders opened
  refine ⟨hostReceiveRefusedOk_append wider.refused quiet, fun nm => ?_, fun i row slot given => ?_,
    opened, fun i row slot gone => ?_⟩
  · rcases ok.names nm with gone | gone | ⟨i, old, prior, named, owned⟩
    · exact .inl (nameGone_append gone (unnamed nm))
    · exact .inr (.inl (.inl (lasting _ _ _ (by simp) gone)))
    · by_cases here : i = at_
      · by_cases member : nm ∈ HostForm.names (toHostLog l)
        · refine .inr (.inl (.inr ⟨by simp, ?_, member⟩))
          rw [← named, slotRecordId_row, here]
        · refine .inl (nameGone_append (fun given => ?_) (unnamed nm))
          exact (member (mem_names_of_nameGiven given)).elim
      · obtain ⟨row, late, same⟩ := others.forth i old here prior
        exact .inr (.inr ⟨i, row, late, (same.id_eq i).trans named, same.orphaned.trans owned⟩)
  · by_cases here : i = at_
    · subst here
      exact (given (fresh row slot).1).elim
    · obtain ⟨old, prior, same⟩ := others.back i row here slot
      rw [same.id_eq i]
      exact nameGiven_append.mpr (.inl (ok.numbered i old prior (same.generation ▸ given)))
  · by_cases here : i = at_
    · subst here
      exact nomatch gone.symm.trans (fresh row slot).2
    · obtain ⟨old, prior, same⟩ := others.back i row here slot
      exact same.shut (ok.released i old prior (same.orphaned.symm.trans gone))

/-- A row seated in an empty place gives up no name. -/
theorem NamesOk.of_seat (ok : NamesOk mem settled before l)
    (places : Machines.Storage.PlacesLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst)
    {row : conn.Conn Bf Rn} {r} (run : Tcp.seat mem before at_ row = .ok (r, after)) :
    NamesOk mem settled after l := by
  rw [TcpEffect.Tcp.seat_eq] at run
  iterate 3 (obtain ⟨_, _, run⟩ := Library.bind_ok_inv run)
  split at run
  · obtain ⟨-, rfl⟩ := Library.ok_pair_inj run
    exact ok
  · obtain ⟨row1, reset, run⟩ := Library.bind_ok_inv run
    obtain ⟨⟨r1, t⟩, place, run⟩ := Library.bind_ok_inv run
    obtain ⟨-, rfl⟩ := Library.ok_pair_inj run
    cases r1 with
    | Err x =>
      obtain rfl := places.2.1 _ _ _ _ _ place
      exact ok
    | Ok u =>
      obtain ⟨empty, count, reads⟩ := places.1 before.rows at_ row1 t (by cases u; exact place)
      refine ⟨ok.refused, fun nm => ?_, fun i found slot given => ?_, ok.opened, fun i found slot gone => ?_⟩
      · refine (ok.names nm).imp_right (.imp_right ?_)
        rintro ⟨i, old, ⟨n, counted, inside, read⟩, named, owned⟩
        have other : i ≠ at_ := by
          rintro rfl
          rw [empty] at read
          cases Library.ok_inj read
        exact ⟨i, old, ⟨n, count.trans counted, inside, (reads i).trans ((ite_eq_right other).trans read)⟩,
          named, owned⟩
      · obtain ⟨n, counted, inside, read⟩ := slot
        have late := (reads i).symm.trans read
        by_cases here : i = at_
        · rw [ite_eq_left here] at late
          obtain rfl := Option.some.inj (Library.ok_inj late)
          exact (given (reset_generation reset).1).elim
        · rw [ite_eq_right here] at late
          exact ok.numbered i found ⟨n, count.symm.trans counted, inside, late⟩ given
      · obtain ⟨n, counted, inside, read⟩ := slot
        have late := (reads i).symm.trans read
        by_cases here : i = at_
        · rw [ite_eq_left here] at late
          obtain rfl := Option.some.inj (Library.ok_inj late)
          exact nomatch gone.symm.trans (reset_generation reset).2
        · rw [ite_eq_right here] at late
          exact ok.released i found ⟨n, count.symm.trans counted, inside, late⟩ gone

#print axioms NamesOk.of_cleared
#print axioms NamesOk.of_seat

end TcpLayerTopJoin
