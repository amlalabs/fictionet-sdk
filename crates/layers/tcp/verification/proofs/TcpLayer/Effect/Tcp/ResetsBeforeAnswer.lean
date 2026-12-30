import FictionetLayerTcp.Groups.Tcp_resets_before_answer
import Library
import TcpLayer.Effect.Tcp.FlushRowReset
import TcpLayer.Effect.Tcp.OweWithTs
import TcpLayer.Effect.Tcp.ResetsFirst
import TcpLayer.Effect.Tcp.StepClock
import TcpLayer.Effect.Tcp.TickRowForTake
import TcpLayer.Effect.Tcp.TransportNetwork

/-! # `Tcp::resets_before_answer`, the one place proofs read it

The clock steps, the row that the segment is for runs its due timers, and the resets owed for the pair go to the queue
if it has room for them all. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {s t : Tcp M Bf Rn Rw Ow} {now : U64}
  {endpoints : fictionet_interface_datagrams.DatagramEndpoints} {bytes : Slice U8} {ready : Bool}

/-- The source and the destination port of a segment. -/
def portsOf (bytes : Slice U8) : Result (U16 × U16) := do
  let a ← Slice.index_usize bytes 0#usize
  let b ← Slice.index_usize bytes 1#usize
  let c ← Slice.index_usize bytes 2#usize
  let d ← Slice.index_usize bytes 3#usize
  ok (core.num.U16.from_be_bytes (Array.make 2#usize [a, b]), core.num.U16.from_be_bytes (Array.make 2#usize [c, d]))

/-- The row that the segment is for runs its due timers. -/
def tickFound (mem : memory.Memory M Bf Rn Rw Ow) (s : Tcp M Bf Rn Rw Ow) (now : U64) :
    Option Usize → Result (Tcp M Bf Rn Rw Ow)
  | none => ok s
  | some row => do
    let (_, ticked) ← Tcp.tick_row_for_take mem s row now
    ok ticked

theorem Tcp.resets_before_answer_eq (mem : memory.Memory M Bf Rn Rw Ow) (s : Tcp M Bf Rn Rw Ow) (now : U64)
    (endpoints : fictionet_interface_datagrams.DatagramEndpoints) (bytes : Slice U8) :
    Tcp.resets_before_answer mem s now endpoints bytes = (do
      let (source, destination) ← portsOf bytes
      let network ← transport_network endpoints
      let ends ← ends_of network source destination
      let (clock, stepped) ← Tcp.step_clock mem s now
      let found ← Tcp.find_for mem stepped network source destination
      let ticked ← tickFound mem stepped clock found
      let noRow ← mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count ticked.rows
      let resets ← Tcp.resets_first mem ticked noRow ends
      let queue ← mem.coreconvertAsRefSelf_OwedSliceOwedInst.as_ref ticked.owed
      let room ← Slice.len queue - ticked.owed_len
      if resets > room then ok (false, ticked)
      else do
        let flushed ← Tcp.flush_resets_first mem ticked noRow ends
        ok (true, flushed)) := by
  unfold Tcp.resets_before_answer portsOf
  simp only [lift, bind_ok, Std.bind_assoc, uncurry_apply_pair]
  rfl

/-- Where no row owes a reset, the answer waits for none. -/
theorem resets_before_answer_quiet {source destination : U16} {clock : U64} {stepped : Tcp M Bf Rn Rw Ow}
    {found : Option Usize} {count : Usize} {queue : Slice Owed} (ports : portsOf bytes = ok (source, destination))
    (step : Tcp.step_clock mem s now = ok (clock, stepped))
    (find : Tcp.find_for mem stepped (endpointsNetwork endpoints) source destination = ok found)
    (tick : tickFound mem stepped clock found = ok t)
    (counted : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count t.rows = ok count)
    (quiet : ∀ i : Usize, ∃ o, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row t.rows i = ok o ∧
      ∀ row, o = some row → row.reset = .None)
    (read : mem.coreconvertAsRefSelf_OwedSliceOwedInst.as_ref t.owed = ok queue)
    (fits : t.owed_len.val ≤ queue.length) :
    Tcp.resets_before_answer mem s now endpoints bytes = ok (true, t) := by
  obtain ⟨ends, named⟩ : ∃ ends, ends_of (endpointsNetwork endpoints) source destination = ok ends := by
    cases endpointsNetwork endpoints <;> exact ⟨_, rfl⟩
  have none_ : Tcp.resets_first mem t count ends = ok 0#usize := resets_first_quiet counted quiet
  obtain ⟨room, left, -⟩ := Library.sub_ok (Slice.len queue) t.owed_len (by rwa [Slice.len_val])
  have none_waits : ¬ 0#usize > room := Nat.not_lt_zero _
  rw [Tcp.resets_before_answer_eq]
  simp only [ports, transport_network_eq, named, step, bind_ok, uncurry_apply_pair, find, tick, counted, none_, read,
    left, none_waits, ↓reduceIte, flush_resets_first_none none_]

/-- The parts of a run. -/
theorem resets_before_answer_inv (run : Tcp.resets_before_answer mem s now endpoints bytes = ok (ready, t)) :
    ∃ clock stepped found ticked, Tcp.step_clock mem s now = ok (clock, stepped) ∧
      tickFound mem stepped clock found = ok ticked ∧
      (t = ticked ∨ ∃ noRow ends, Tcp.flush_resets_first mem ticked noRow ends = ok t) := by
  rw [Tcp.resets_before_answer_eq] at run
  obtain ⟨⟨_, _⟩, -, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
  obtain ⟨⟨clock, stepped⟩, step, run⟩ := Library.bind_ok_inv run
  obtain ⟨found, -, run⟩ := Library.bind_ok_inv run
  obtain ⟨ticked, tick, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
  refine ⟨clock, stepped, found, ticked, step, tick, ?_⟩
  split at run
  · exact .inl (Library.ok_pair_inj run).2.symm
  · obtain ⟨_, flush, run⟩ := Library.bind_ok_inv run
    exact .inr ⟨_, _, (Library.ok_pair_inj run).2 ▸ flush⟩

/-- What each part keeps, the whole keeps. -/
theorem resets_before_answer_keeps {P : Tcp M Bf Rn Rw Ow → Prop} (start : P s)
    (clock : ∀ {a b now read}, P a → Tcp.step_clock mem a now = ok (read, b) → P b)
    (tick : ∀ {a b row now closed}, P a → Tcp.tick_row_for_take mem a row now = ok (closed, b) → P b)
    (flush : ∀ {a b row ends}, P a → Tcp.flush_resets_first mem a row ends = ok b → P b)
    (run : Tcp.resets_before_answer mem s now endpoints bytes = ok (ready, t)) : P t := by
  obtain ⟨_, stepped, found, ticked, step, ticks, last⟩ := resets_before_answer_inv run
  have mid : P ticked := by
    cases found with
    | none => exact Library.ok_inj ticks ▸ clock start step
    | some row =>
      obtain ⟨⟨_, _⟩, ran, done⟩ := Library.bind_ok_inv ticks
      exact Library.ok_inj done ▸ tick (clock start step) ran
  rcases last with rfl | ⟨_, _, ran⟩
  · exact mid
  · exact flush mid ran

/-- The host shows itself as before, and its clock is the one of the call. -/
theorem resets_before_answer_shows (run : Tcp.resets_before_answer mem s now endpoints bytes = ok (ready, t)) :
    (t.cookies, t.key, t.micros, t.clock) = (s.cookies, s.key, s.micros, TcpLayerStepClock.effNow s now) := by
  obtain ⟨_, stepped, found, ticked, step, ticks, last⟩ := resets_before_answer_inv run
  obtain ⟨rfl, rfl⟩ := TcpLayerStepClock.step_clock_ok mem step
  have mid : (ticked.cookies, ticked.key, ticked.micros, ticked.clock) =
      (s.cookies, s.key, s.micros, TcpLayerStepClock.effNow s now) := by
    cases found with
    | none => exact Library.ok_inj ticks ▸ rfl
    | some row =>
      obtain ⟨⟨_, _⟩, ran, done⟩ := Library.bind_ok_inv ticks
      obtain rfl := Library.ok_inj done
      cases (TcpLayerTickRowForTake.tick_row_for_take_effect mem _ _ _ _ _).mp ran <;> rfl
  rcases last with rfl | ⟨_, _, ran⟩
  · exact mid
  · refine flush_resets_first_induct (P := fun t => (t.cookies, t.key, t.micros, t.clock) = _) ran (fun one was => ?_) mid
    cases (TcpLayerFlushRowReset.flush_row_reset_effect mem _ _ _).mp one with
    | vacant | quiet => exact was
    | owed _ _ owe =>
      obtain ⟨_, _, _, rfl⟩ := owe_with_ts_frame mem owe
      exact was

/-- The answer runs at the time of the call. -/
theorem resets_before_answer_clock (run : Tcp.resets_before_answer mem s now endpoints bytes = ok (ready, t)) :
    TcpLayerStepClock.effNow t now = TcpLayerStepClock.effNow s now := by
  obtain ⟨-, -, -, clock⟩ := by simpa only [Prod.mk.injEq] using resets_before_answer_shows run
  apply UScalar.eq_of_val_eq
  rw [TcpLayerStepClock.effNow_val, clock, TcpLayerStepClock.effNow_val]
  omega

end TcpEffect
