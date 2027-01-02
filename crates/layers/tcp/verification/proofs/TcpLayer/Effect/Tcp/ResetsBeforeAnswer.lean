import FictionetLayerTcp.Groups.Tcp_resets_before_answer
import Library
import TcpLayer.Effect.Tcp.FlushRowReset
import TcpLayer.Effect.Tcp.MayOpenFrom
import TcpLayer.Effect.Tcp.OweWithTs
import TcpLayer.Effect.Tcp.ResetsFirst
import TcpLayer.Effect.Tcp.StepClock
import TcpLayer.Effect.Tcp.TickRowForTake
import TcpLayer.Effect.Tcp.TransportNetwork

/-! # `Tcp::resets_before_answer`, the one place proofs read it

The clock steps, and the row that the segment is for runs its due timers. If the segment opens a connection, because it asks
to or because it confirms a cookie, the resets owed for the pair go to the queue if it has room for them all. If the
connection may open there, what is owed for the pair goes before its segments. -/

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

variable (mem) in
/-- The row that the segment is for: the one filed for its pair, or else the one that a scan finds. -/
def rowFor (s : Tcp M Bf Rn Rw Ow) (network : fictionet_proto_tcp.segment.Network) (source destination : U16) :
    Result (Option Usize) := do
  let filed ← Tcp.find_filed mem s network source destination
  match filed with
  | none => Tcp.find_for mem s network source destination
  | some _ => ok filed

variable (mem) in
/-- The row that the segment is for runs its due timers. They say whether they ended its connection. -/
def tickFound (s : Tcp M Bf Rn Rw Ow) (now : U64) : Option Usize → Result (Bool × Tcp M Bf Rn Rw Ow)
  | none => ok (false, s)
  | some row => Tcp.tick_row_for_take mem s row now

variable (mem) in
/-- The segment opens a connection at the row `found`: it asks to, or it confirms a cookie. -/
def opensAt (s : Tcp M Bf Rn Rw Ow) (found : Option Usize) (ends : conn.Ends) (bytes : Slice U8) (now : U64) :
    Result Bool := do
  let asks ← asks_to_open bytes
  if asks then ok true else cookie.Tcp.confirms_cookie mem s found ends bytes now

variable (mem) in
/-- The resets owed for the pair of `ends` go to the queue, if it has room for them all. If a connection may open at the row
`found`, what is owed for the pair goes before its segments. -/
def clearPair (s : Tcp M Bf Rn Rw Ow) (found : Option Usize) (ends : conn.Ends) : Result (Bool × Tcp M Bf Rn Rw Ow) := do
  let noRow ← mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows
  let resets ← Tcp.resets_first mem s noRow ends
  let queue ← mem.coreconvertAsRefSelf_OwedSliceOwedInst.as_ref s.owed
  let room ← Slice.len queue - s.owed_len
  if resets > room then ok (false, s)
  else do
    let opens ← Tcp.may_open_from mem s found
    let flushed ← Tcp.flush_resets_first mem s noRow ends opens
    ok (true, flushed)

theorem Tcp.resets_before_answer_eq (mem : memory.Memory M Bf Rn Rw Ow) (s : Tcp M Bf Rn Rw Ow) (now : U64)
    (endpoints : fictionet_interface_datagrams.DatagramEndpoints) (bytes : Slice U8) :
    Tcp.resets_before_answer mem s now endpoints bytes = (do
      let (source, destination) ← portsOf bytes
      let network ← transport_network endpoints
      let ends ← ends_of network source destination
      let (clock, stepped) ← Tcp.step_clock mem s now
      let found ← rowFor mem stepped network source destination
      let (ended, ticked) ← tickFound mem stepped clock found
      let after ← if ended then Tcp.find_for mem ticked network source destination else ok found
      let opens ← opensAt mem ticked after ends bytes clock
      if opens then clearPair mem ticked after ends else ok (true, ticked)) := by
  unfold Tcp.resets_before_answer portsOf rowFor opensAt clearPair
  simp only [lift, bind_ok, Std.bind_assoc, uncurry_apply_pair]
  iterate 9 refine Library.bind_congr_of_ok fun _ _ => ?_
  rename_i found _
  cases found <;> simp only [tickFound, bind_ok, Std.bind_assoc, uncurry_apply_pair]
  on_goal 2 => refine Library.bind_congr_of_ok fun ⟨_, _⟩ _ => ?_; simp only [bind_ok, uncurry_apply_pair]
  all_goals
    refine Library.bind_congr_of_ok fun _ _ => Library.bind_congr_of_ok fun asks _ => ?_
    cases asks <;> simp only [Bool.false_eq_true, ↓reduceIte, bind_ok]

/-- Where no row owes a reset, and no reply gets its mark, the answer waits for none. -/
theorem resets_before_answer_quiet {source destination : U16} {clock : U64} {stepped : Tcp M Bf Rn Rw Ow}
    {found after : Option Usize} {ended opens may : Bool} {count : Usize} {queue : Slice Owed}
    (ports : portsOf bytes = ok (source, destination)) (step : Tcp.step_clock mem s now = ok (clock, stepped))
    (find : rowFor mem stepped (endpointsNetwork endpoints) source destination = ok found)
    (tick : tickFound mem stepped clock found = ok (ended, t))
    (again : (if ended then Tcp.find_for mem t (endpointsNetwork endpoints) source destination else ok found) = ok after)
    (opened : ∀ ends, opensAt mem t after ends bytes clock = ok opens) (from_ : Tcp.may_open_from mem t after = ok may)
    (unmarked : may = true → ∀ ends, Tcp.owed_go_first mem t ends = ok t)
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
  have clear : clearPair mem t after ends = ok (true, t) := by
    simp only [clearPair, counted, none_, read, left, none_waits, bind_ok, ↓reduceIte, from_, flush_resets_first_none none_]
    cases may with
    | false => rw [ite_eq_right Bool.false_ne_true, bind_ok]
    | true => rw [ite_eq_left rfl, unmarked rfl ends, bind_ok]
  rw [Tcp.resets_before_answer_eq]
  simp only [ports, transport_network_eq, named, step, bind_ok, uncurry_apply_pair, find, tick, again, opened, clear, ite_self]

/-- The resets of a pair go to the queue, or nothing happens for want of room. -/
theorem clearPair_inv {found : Option Usize} {ends : conn.Ends} (run : clearPair mem s found ends = ok (ready, t)) :
    ready = false ∧ t = s ∨ ready = true ∧ ∃ noRow opens, Tcp.flush_resets_first mem s noRow ends opens = ok t := by
  unfold clearPair at run
  obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
  split at run
  · obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
    exact .inl ⟨rfl, rfl⟩
  · obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, flush, run⟩ := Library.bind_ok_inv run
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
    exact .inr ⟨rfl, _, _, flush⟩

/-- The parts of a run. -/
theorem resets_before_answer_inv (run : Tcp.resets_before_answer mem s now endpoints bytes = ok (ready, t)) :
    ∃ source destination ends clock stepped found ended ticked after opens, portsOf bytes = ok (source, destination) ∧
      Tcp.step_clock mem s now = ok (clock, stepped) ∧
      rowFor mem stepped (endpointsNetwork endpoints) source destination = ok found ∧
      tickFound mem stepped clock found = ok (ended, ticked) ∧
      (if ended then Tcp.find_for mem ticked (endpointsNetwork endpoints) source destination else ok found) = ok after ∧
      opensAt mem ticked after ends bytes clock = ok opens ∧
      (if opens then clearPair mem ticked after ends else ok (true, ticked)) = ok (ready, t) := by
  simp only [Tcp.resets_before_answer_eq, transport_network_eq, bind_ok] at run
  obtain ⟨⟨source, destination⟩, ports, run⟩ := Library.bind_ok_inv run
  obtain ⟨ends, -, run⟩ := Library.bind_ok_inv run
  obtain ⟨⟨clock, stepped⟩, step, run⟩ := Library.bind_ok_inv run
  obtain ⟨found, find, run⟩ := Library.bind_ok_inv run
  obtain ⟨⟨ended, ticked⟩, tick, run⟩ := Library.bind_ok_inv run
  obtain ⟨after, again, run⟩ := Library.bind_ok_inv run
  obtain ⟨opens, opened, run⟩ := Library.bind_ok_inv run
  exact ⟨_, _, ends, _, _, found, ended, ticked, after, opens, ports, step, find, tick, again, opened, run⟩

/-- What each part keeps, the whole keeps. -/
theorem resets_before_answer_keeps {P : Tcp M Bf Rn Rw Ow → Prop} (start : P s)
    (clock : ∀ {a b now read}, P a → Tcp.step_clock mem a now = ok (read, b) → P b)
    (tick : ∀ {a b row closed}, P a → Tcp.tick_row_for_take mem a row (TcpLayerStepClock.effNow s now) = ok (closed, b) → P b)
    (flush : ∀ {a b row ends opens}, P a → Tcp.flush_resets_first mem a row ends opens = ok b → P b)
    (run : Tcp.resets_before_answer mem s now endpoints bytes = ok (ready, t)) : P t := by
  have ends_ {ticked : Tcp M Bf Rn Rw Ow} {opens : Bool} {after ends} (held : P ticked)
      (last : (if opens then clearPair mem ticked after ends else ok (true, ticked)) = ok (ready, t)) : P t := by
    cases opens with
    | false => exact (Library.ok_pair_inj last).2 ▸ held
    | true =>
      obtain ⟨-, rfl⟩ | ⟨-, _, _, ran⟩ := clearPair_inv last
      · exact held
      · exact flush held ran
  obtain ⟨_, _, _, _, _, found, _, _, _, opens, -, step, -, ticks, -, -, last⟩ := resets_before_answer_inv run
  have mid := clock start step
  obtain ⟨rfl, -⟩ := TcpLayerStepClock.step_clock_ok mem step
  cases found with
  | none => obtain ⟨-, rfl⟩ := Library.ok_pair_inj ticks; exact ends_ mid last
  | some row => exact ends_ (tick mid ticks) last

/-- The host shows itself as before, and its clock is the one of the call. -/
theorem resets_before_answer_shows (run : Tcp.resets_before_answer mem s now endpoints bytes = ok (ready, t)) :
    (t.cookies, t.key, t.micros, t.clock) = (s.cookies, s.key, s.micros, TcpLayerStepClock.effNow s now) := by
  obtain ⟨_, _, _, _, _, found, _, ticked, _, opens, -, step, -, ticks, -, -, last⟩ := resets_before_answer_inv run
  obtain ⟨rfl, rfl⟩ := TcpLayerStepClock.step_clock_ok mem step
  have mid : (ticked.cookies, ticked.key, ticked.micros, ticked.clock) =
      (s.cookies, s.key, s.micros, TcpLayerStepClock.effNow s now) := by
    cases found with
    | none => exact (Library.ok_pair_inj ticks).2 ▸ rfl
    | some row => cases (TcpLayerTickRowForTake.tick_row_for_take_effect mem _ _ _ _ _).mp ticks <;> rfl
  cases opens with
  | false => exact (Library.ok_pair_inj last).2 ▸ mid
  | true =>
    obtain ⟨-, rfl⟩ | ⟨-, _, _, ran⟩ := clearPair_inv last
    · exact mid
    refine flush_resets_first_induct (P := fun t => (t.cookies, t.key, t.micros, t.clock) = _) ran (fun one was => ?_)
      (fun marked was => by obtain ⟨_, rfl⟩ := owed_go_first_frame marked; exact was) mid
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
