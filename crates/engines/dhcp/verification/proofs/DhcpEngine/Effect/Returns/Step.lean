import DhcpEngine.Effect.Returns.Pump
import DhcpEngine.Effect.Client.Within
import DhcpEngine.Effect.Client.Step
import DhcpEngine.Effect.Client.Drain
import DhcpEngine.Effect.Client.Limit

/-! # Clock reads, stepping and taking a queued output -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp
open DhcpEffect

set_option autoImplicit false

namespace DhcpReturns

variable {A B M O Q V W S E : Type} {read : core.convert.AsRef B (Slice U8)}
    {cl : core.clone.Clone B} {inst : Memory M B O Q V W S} {source : Entropy E}

local notation "State" => Client B M O Q V W S

variable {c : Client B M O Q V W S} {n : Nat}

open DhcpEngineClient

def Port {T : Type} (run : Result (T × State)) : Prop :=
  ∃ r, run = ok r ∧ Clock r.2

theorem Port.returns {T : Type} {run : Result (T × State)} (ok : Port run) :
    Returns run := by
  obtain ⟨r, h, -⟩ := ok
  exact ⟨r, h⟩

theorem Port.clock {T : Type} {run : Result (T × State)} (answer : Port run)
    {x : T} (eq : run = ok (x, c)) : Clock c := by
  obtain ⟨r, h, keep⟩ := answer
  obtain rfl := ok_inj (eq.symm.trans h)
  exact keep

theorem now_returns (read : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B)
    (inst : Memory M B O Q V W S) (h : Clock c) :
    Returns (Client.impl.now read cl inst c) := by
  obtain ⟨v, add, -⟩ := Library.ok_of_spec
    (U64.add_spec (x := c.config.opened_ms) (y := c.now) h.absolute)
  simp only [Client.impl.now, add, bind_ok]
  exact (Machines.from_millis_spec v).imp fun _ run => run.1

theorem counters (h : Clock c)
    (inside : ((decide (c.now ≤ 4611686018427387904#u64) &&
      decide (c.entropy_index ≤ 4611686018427387904#u64)) &&
      decide (c.tries ≤ 4611686018427387904#u64)) = true) :
    Bounds c 0 := by
  simp only [Bool.and_eq_true, decide_eq_true_eq] at inside
  exact { toTimesFit := h, draws := inside.1.2, tries := inside.2 }

theorem elapsed_returns (read : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B)
    (inst : Memory M B O Q V W S) (s : State) (t : fictionet_core.Time) :
    Returns (Client.elapsed_to read cl inst s t) := by
  have run : Client.elapsed_to read cl inst s t ⦃ fun _ => True ⦄ := by
    obtain ⟨now, read, -⟩ := Machines.as_millis_spec t
    simp only [Client.elapsed_to, read, bind_ok]
    step*
  obtain ⟨o, run, -⟩ := Library.ok_of_spec run
  exact ⟨o, run⟩

theorem after_pump {T : Type} (ops : Supplied read cl inst) (draws : Draws source)
    (h : Bounds c n) (small : n ≤ 80) (e : E) (value : T) :
    Port (do let s ← Client.pump read cl inst source c e; ok (value, s)) := by
  obtain ⟨s, call, b⟩ := pump_returns ops draws h small e
  rw [call, bind_ok]
  exact ⟨_, rfl, b.toTimesFit⟩

theorem advance_returns (ops : Supplied read cl inst) (draws : Draws source)
    (h : Clock c) (t : fictionet_core.Time) (ms : U64) (e : E)
    (elapsed : Client.elapsed_to read cl inst c t = ok (some ms)) :
    Port (Client.advance read cl inst source c e ms) := by
  have abs := elapsed_to_eq read cl inst c t ms elapsed
  simp only [Client.advance, within_eq, limit_eq, bind_ok]
  split
  next valid =>
    have b := counters h valid
    obtain ⟨left, sub, lv, -⟩ := Library.ok_of_spec
      (U64.sub_spec (x := 4611686018427387904#u64) (y := c.now) h.time)
    rw [sub, bind_ok]
    split
    · exact ⟨_, rfl, h⟩
    have time := h.time
    obtain ⟨x, add, xv⟩ := Library.ok_of_spec
      (U64.add_spec (x := c.now) (y := ms) (by scalar_tac))
    rw [add, bind_ok]
    refine after_pump ops draws (n := 0) ?_ (by decide) e _
    exact { b with time := by dsimp only; scalar_tac
                   absolute := by dsimp only; scalar_tac }
  · exact ⟨_, rfl, h⟩

theorem step_returns (ops : Supplied read cl inst) (draws : Draws source)
    (h : Clock c) (t : fictionet_core.Time) (e : E) :
    Port (Client.step read cl inst source c t e) := by
  obtain ⟨o, elapsed⟩ := elapsed_returns read cl inst c t
  rw [Client.step, elapsed, bind_ok]
  cases o with
  | none => exact ⟨_, rfl, h⟩
  | some ms => exact advance_returns ops draws h t ms e elapsed

theorem give_returns (ops : Supplied read cl inst) (draws : Draws source)
    (h : Clock c) (e : E) :
    Port (Client.give read cl inst source c e) := by
  obtain ⟨⟨o, q⟩, pop⟩ := pop_returns (r := inst.coreconvertAsRefSelf_OutputsSliceOptionOutputInst)
    ops.writeOutputs c.outputs
  simp only [Client.give, within_eq, bind_ok, pop, uncurry_apply_pair]
  split
  next valid =>
    have b := counters h valid
    cases o with
    | none => exact ⟨_, rfl, h⟩
    | some item =>
      have reduction : ∃ n, (if c.release_ahead > 0#usize then c.release_ahead - 1#usize
          else ok c.release_ahead) = ok n := by
        split
        · obtain ⟨x, sub, -⟩ := Library.ok_of_spec
            (Usize.sub_spec (x := c.release_ahead) (y := 1#usize) (by scalar_tac))
          exact ⟨_, sub⟩
        · exact ⟨_, rfl⟩
      obtain ⟨i, red⟩ := reduction
      simp only [red, bind_ok]
      refine after_pump ops draws (n := 0) ?_ (by decide) e _
      exact b
  · exact ⟨_, rfl, h⟩

end DhcpReturns
