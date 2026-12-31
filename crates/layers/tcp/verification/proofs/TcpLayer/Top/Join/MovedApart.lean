import TcpLayer.Lemmas.Handshake.Specs.RowMatchesIncOfToHostLogEq
import TcpLayer.Lemmas.NoHangs.Fixed.ChooseKeeps
import TcpLayer.Lemmas.Timers.ColdWalk.Run
import TcpLayer.Lemmas.Timers.Deferred.Settled
import TcpLayer.Top.Join.ResetsLead
import TcpLayer.Top.Join.ResolutionPrepare

/-! # No connection has the pair of a reset that `prepare` moves to the queue

`prepare` moves the reset that a row owes to the queue, behind those that waited there. No connection has the pair of that
row (`PairsFree`), and `prepare` opens none, so it is so when `prepare` ends (`MovedApart`). When it offers a row's
segment, each reset that was in the queue before waits (`choose_len_waits`). So a reset of the pair of a connection is
one that waits (`waits_of_pair`). -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open TcpLayerTopInv TcpLayerTopRowsInvPlus TcpLayerTopHandshakeSpecs

set_option autoImplicit false

namespace TcpLayerTopJoin

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem} {n : Nat}
  {s next : Tcp M Bf Rn Rw Ow}

/-- No connection has the pair of a row that owes a reset, nor of a reset from the place `n` of the queue on. -/
structure MovedApart (laws : TcpStorageLaws mem) (n : Nat) (s : Tcp M Bf Rn Rw Ow) : Prop where
  counted : ∃ count, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok count
  ring : OwedRing (owedLaw laws) s
  capacity : ((owedLaw laws).view s.owed).length ≤ Usize.max / 2
  free : PairsFree mem s
  once : PairsOnce mem s
  apart : ∀ ⦃k item i row⦄, n ≤ k → k < s.owed_len.val → owedAt (owedLaw laws) s k = some item →
    SlotSome mem s i row → HasFourTuple row.state → row.ends ≠ item.ends

/-- A step that keeps the rows, and the queue. -/
theorem MovedApart.of_rows (before : MovedApart laws n s) (rows : RowsKept mem s next) (queue : SameQueue s next) :
    MovedApart laws n next := by
  obtain ⟨owed, start, len⟩ := queue
  refine ⟨before.counted.imp fun _ => rows.count.trans, ?_, owed ▸ before.capacity,
    before.free.of_rows before.once rows.pairs, before.once.of_rows rows.pairs, fun k item i row late inside at_ slot four => ?_⟩
  · exact ⟨by rw [owed, start]; exact before.ring.start_lt, by rw [owed, len]; exact before.ring.len_le⟩
  · obtain ⟨old, prior, kept⟩ := rows.pairs.back i row slot
    obtain ⟨live, ends⟩ := (kept.live ((paired_iff _).mpr four)).resolve_right id
    unfold owedAt at at_
    rw [owed, start] at at_
    exact fun same => before.apart late (len ▸ inside) at_ prior ((paired_iff _).mp live) (ends.symm.trans same)

/-- An offer moves to the queue only a reset that a row owes. -/
theorem MovedApart.offerSteps (laws : TcpStorageLaws mem) (n : Nat) :
    OfferSteps mem (SameHolder · ·) (MovedApart laws n) where
  rows held same := held.of_rows (.of_rows same)
  write held read written one := held.of_rows (.of_write laws read written one)
  moved {before after places at_ row back ends sq tos hop tsP tsV tsE} owes held viewed room read owed kept owe := by
    have room : before.owed_len.val < ((owedLaw laws).view before.owed).length := by
      cases Library.ok_inj (((owedLaw laws).as_ref _).symm.trans viewed)
      exact Slice.len_val _ ▸ (show before.owed_len.val < (Slice.len _).val from room)
    have rowsKept : RowsKept mem before { before with rows := back (some { row with owes, reset := .None }) } :=
      .of_write laws read rfl ((PrepareSteps.holders (mem := mem) (t := 0#u64)).reset row owes kept)
    have queue : SameQueue before { before with rows := back (some { row with owes, reset := .None }) } := {}
    generalize { before with rows := back (some { row with owes, reset := .None }) } = host at *
    have flushed := held.of_rows rowsKept queue
    rw [← queue.owed, ← queue.len] at room
    obtain ⟨_, owe', rows, -, -, -, -, -, -, -, -, start, places, -, grown⟩ := owe_with_ts_spec laws host
      (Nat.zero_lt_of_lt flushed.ring.start_lt) flushed.capacity flushed.ring.start_lt room ends (.Reset sq) tos hop tsP tsV tsE
    cases Library.ok_inj (owe.symm.trans owe')
    obtain ⟨count, same, item, last, is, -⟩ := grown nofun
    have slots {i found} : SlotSome mem after i found → SlotSome mem host i found := by
      unfold SlotSome; rw [rows]; exact id
    refine ⟨rows ▸ flushed.counted, ⟨by rw [start, places]; exact flushed.ring.start_lt, by rw [count, places]; exact room⟩,
      places ▸ flushed.capacity, fun _ _ _ _ _ a b c => flushed.free (slots a) b (slots c),
      fun _ _ _ _ other a b => flushed.once _ _ _ _ other (slots a) (slots b),
      fun k found i live late inside there slot four => ?_⟩
    unfold owedAt ringAt at there
    rw [places, start] at there
    rcases Nat.lt_succ_iff_lt_or_eq.mp (count ▸ inside) with early | rfl
    · exact flushed.apart late early ((same k early).symm.trans there) (slots slot) four
    · cases last.symm.trans there
      obtain ⟨old, prior, pair⟩ := rowsKept.pairs.back i live (slots slot)
      obtain ⟨alive, ends⟩ := (pair.live ((paired_iff _).mpr four)).resolve_right id
      obtain ⟨_, _, one, two⟩ := laws.rows.1 before.rows at_
      cases Library.ok_pair_inj (read.symm.trans two) |>.1
      exact ends.trans_ne (is ▸ held.free prior ((paired_iff _).mp alive) (slotSome_of_read laws held.counted one)
        (by rw [owed]; rfl))

/-- **When `prepare` offers a row's segment**, each reset that was in the queue before waits. -/
theorem choose_len_waits (laws : TcpStorageLaws mem) {now : U64} {o : Option Usize} {at_ : Usize}
    (counted : ∃ count, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok count)
    (run : Tcp.choose_len mem s now = ok (o, next)) (offers : next.prepared = .Row at_) :
    s.owed_len.val ≤ (TcpEffect.chosenOwed next).val := by
  obtain ⟨_, counted⟩ := counted
  rw [TcpEffect.Tcp.choose_len_eq, TcpLayerStepClock.clock_at_eq, bind_ok] at run
  split at run
  · rw [TcpLayerStepClock.step_clock_clockAt, bind_ok] at run
    simp only [uncurry_apply_pair] at run
    obtain ⟨mid, settled, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, settled', -, shape⟩ := TcpLayerTopTimersDeferred.deferrals_settled laws.rows now counted
    obtain rfl := Library.ok_inj (settled.symm.trans settled')
    have len : mid.owed_len = s.owed_len := by rcases shape with ⟨rfl, -⟩ | ⟨-, _, rfl⟩ <;> rfl
    split at run
    · cases TcpEffect.Tcp.chooseOwing_run run with
      | reply asked => cases asked; cases offers
      | after _ _ again => cases again <;> cases offers
      | @row _ walked _ _ asked walk =>
        cases asked with
        | wait _ all =>
          change _ ≤ (TcpEffect.chosenOwed walked).val
          rw [← len, (TcpLayerColdWalk.frame_of_run walk).chosen]
          exact not_lt.mp all
    · next empty => exact (Nat.le_of_eq (by rw [← len]; scalar_tac)).trans (Nat.zero_le _)
  · next idle => exact (Nat.le_of_eq (by simp at idle; scalar_tac)).trans (Nat.zero_le _)

/-- **A reset in the queue for the pair of a connection waits**, when `prepare` offers a row's segment. -/
theorem waits_of_pair (start : MovedApart laws s.owed_len.val s) {now : U64} {header} {at_ : Usize}
    (run : (tcpTakes mem).LayerInst.prepare s now = ok (header, next)) (offers : next.prepared = .Row at_)
    {k : Nat} {item : Owed} {i : Usize} {row : conn.Conn Bf Rn} (inside : k < next.owed_len.val)
    (at' : owedAt (owedLaw laws) next k = some item) (slot : SlotSome mem next i row) (four : HasFourTuple row.state)
    (same : row.ends = item.ends) : k < (TcpEffect.chosenOwed next).val := by
  obtain ⟨_, chosen⟩ := ((TcpEffect.Tcp.prepare_effect mem s now _ _).mp run).chosen_len
  refine lt_of_lt_of_le ?_ (choose_len_waits laws start.counted chosen offers)
  by_contra late
  refine (TcpLayerNoHangs.choose_len_keeps (P := MovedApart laws s.owed_len.val)
    (fun _ _ offer kept => (MovedApart.offerSteps laws _).offer (laws := laws) .holders kept offer)
    (fun _ kept => kept.of_rows (.of_rows rfl) {}) (fun clear => ?_) (fun _ => start) chosen).1.apart
      (not_lt.mp late) inside at' slot four same
  obtain ⟨_, counted⟩ := start.counted
  obtain ⟨_, settled, -, shape⟩ := TcpLayerTopTimersDeferred.deferrals_settled laws.rows now counted
  obtain rfl := Library.ok_inj (clear.symm.trans settled)
  refine start.of_rows (((PrepareSteps.holders (t := now)).clear_if_needed (laws := laws)
      (RowsKept.of_rows (by rw [TcpLayerStepClock.stepped_eq])) clear).1) ?_
  rcases shape with ⟨rfl, -⟩ | ⟨-, _, rfl⟩ <;> exact {}

end TcpLayerTopJoin
