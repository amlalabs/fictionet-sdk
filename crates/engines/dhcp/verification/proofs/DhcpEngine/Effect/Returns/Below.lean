import FictionetEngineDhcp.Groups.Client_take_below
import DhcpEngine.Effect.Returns.Input
import DhcpEngine.Effect.Client.Wake

/-! # Time admission and packet delivery return including all refusals -/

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

private theorem timer_room_returns (ops : Supplied read cl inst) (s : State) (t : fictionet_core.Time) :
    Returns (Client.timer_room read cl inst s t) := by
  obtain ⟨rows, view⟩ := ops.outputs s.outputs.slots
  obtain ⟨k, sub, -⟩ := ok_of_spec
    (U64.sub_spec (x := 4611686018427387904#u64) (y := 12#u64) (by scalar_tac))
  have check (needed : Usize) : Returns (do
      if rows.len >= needed then
        let left ← rows.len - needed
        if s.outputs.len <= left then
          if s.entropy_index <= k then ok (decide (s.tries <= k)) else ok false
        else ok false
      else ok false) := by
    split
    · obtain ⟨left, ran, -⟩ := ok_of_spec
        (Usize.sub_spec (x := rows.len) (y := needed) (by scalar_tac))
      rw [ran, bind_ok]
      split
      · split <;> exact ⟨_, rfl⟩
      · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩
  obtain ⟨wake, ran⟩ : Returns (Client.wake read cl inst s) :=
    (DhcpClientTimers.wake_spec read cl inst s).imp fun _ wake => wake.1
  rw [Client.timer_room, ran, bind_ok, fictionet_core.Time.due.eq_def]
  cases wake with
  | none => simp [Returns]
  | some time =>
    simp only [bind_ok, fictionet_core.queue.Ring.capacity, view, fictionet_core.queue.Ring.impl.len,
      limit_eq, sub]
    split
    · cases s.phase <;> simp only [bind_ok] <;> exact check _
    · exact ⟨_, rfl⟩

theorem accept_returns (ops : Supplied read cl inst) (draws : Draws source)
    (h : Clock c) (e : E) (m : Received B) :
    Port (Client.accept read cl inst source c e m) := by
  rcases checked_counters (read := read) (cl := cl) (inst := inst) h with refused | ⟨valid, b⟩
  · rw [Client.accept, refused, bind_ok]; exact ⟨_, rfl, h⟩
  obtain ⟨room, out⟩ := room_returns ops c
  obtain ⟨s, run, hs⟩ := input_returns ops draws b e m
  simp only [Client.accept, valid, out, run, bind_ok, ↓reduceIte]
  split
  · exact after_pump ops draws hs (by decide) e _
  · exact ⟨_, rfl, h⟩

theorem below_returns (ops : Supplied read cl inst) (draws : Draws source)
    (h : Clock c) (t : fictionet_core.Time) (e : E) (m : Received B) :
    Port (Client.take_below read cl inst source c t e m) := by
  obtain ⟨o, elapsed⟩ := elapsed_returns read cl inst c t
  rw [Client.take_below, elapsed, bind_ok]
  cases o with
  | none => exact ⟨_, rfl, h⟩
  | some ms =>
    obtain ⟨room, out⟩ := room_returns ops c
    obtain ⟨timer, test⟩ := timer_room_returns ops c t
    obtain ⟨⟨b, s⟩, run, hs⟩ := advance_returns ops draws h t ms e elapsed
    simp only [out, test, run, bind_ok, uncurry_apply_pair]
    split
    · split
      · split
        · split
          · exact accept_returns ops draws hs e m
          · exact ⟨_, rfl, hs⟩
        · exact ⟨_, rfl, h⟩
      · exact ⟨_, rfl, h⟩
    · exact accept_returns ops draws h e m

end DhcpReturns
