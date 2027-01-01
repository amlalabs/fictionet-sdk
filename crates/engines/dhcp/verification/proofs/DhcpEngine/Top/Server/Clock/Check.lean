import DhcpEngine.Top.Server.Check
import DhcpEngine.Top.Server.Clock

/-! # Servers that do not keep the time

Each is built as the server that runs, at one second, and does as it does but for one call.

* `step` answers `true`, and the clock stands still (`still_refuted`).
* `step` answers `true`, and sets the clock back to zero (`back_refuted`).
* `step` answers `false` always (`never_refuted`).
* `step` takes every time, also one before the clock (`earlier_refuted`).
* `receive` sets the clock back to zero (`receive_refuted`).
* A copy starts at zero (`copy_refuted`).

`Dhcp.ServerRunOk`, which the other statements ask of a run, allows a `step` that changes no table, whatever the clock says then
(`step_allowed`). A `step` that answers `false` is no step of a run, and no run has a copy in it. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp
open DhcpServerCheck

set_option autoImplicit false

namespace DhcpServerClockCheck

open DhcpServerClock

/-- `marked` is true of a database that keeps the time of a decline only for an address that is not available. -/
theorem step_allowed (self : Dhcp.IPv4 → Prop) (cfg : Dhcp.ServerConfig) (now : Nat) (db : Dhcp.ServerDb)
    (marked : ∀ a, ¬ db.unavailable a → db.declinedAt a = none) : Dhcp.ServerRunOk self cfg [⟨now, db, .tick, db⟩] := by
  simp only [Dhcp.ServerRunOk, Dhcp.ServerRunStepOk, Dhcp.ServerTickStep]
  grind [Dhcp.ServerDb.active]

/-- The server with its clock at zero. -/
def zeroed (s : Server) : Server := { s with state := { s.state with now_ms := 0#u64 } }

/-- A copy is the server itself, but where a check says something else. -/
abbrev Keeps (step : Server → fictionet_core.Time → Result (Bool × Server)) : Prop := KeepsTime mem step (server.Server.receive mem) ok

/-- After a `step` one millisecond later that is taken, the clock is at 1,001. -/
theorem after {step : Server → fictionet_core.Time → Result (Bool × Server)} (keeps : Keeps step) {s : Server}
    (run : step s0 ⟨1001000#u64⟩ = ok (true, s)) :
    s.state.now_ms.val = 1001 :=
  keeps.clock (.stepped (.built build_ok) run)

theorem still_refuted : ¬ Keeps fun s _ => ok (true, s) := fun keeps =>
  absurd (after keeps rfl) (by simp [holds.now])

theorem back_refuted : ¬ Keeps fun s _ => ok (true, zeroed s) := fun keeps =>
  absurd (after keeps rfl) (by simp [zeroed])

theorem never_refuted : ¬ Keeps fun s _ => ok (false, s) := fun keeps =>
  absurd (keeps.answers (.built build_ok) (now := ⟨1001000#u64⟩) rfl) (by simp)

/-- A `step` that sets the clock to every time that it is given. -/
def anyTime (s : Server) (now : fictionet_core.Time) : Result (Bool × Server) := do
  let ms ← fictionet_core.Time.as_millis now
  ok (true, { s with state := { s.state with now_ms := ms } })

theorem earlier_refuted : ¬ Keeps anyTime := fun keeps => by
  obtain ⟨_, read, -⟩ := Machines.as_millis_spec ⟨0#u64⟩
  exact absurd (keeps.answers (.built build_ok) (now := ⟨0#u64⟩) (by rw [anyTime, read, bind_ok])) (by simp)

theorem receive_refuted : ¬ KeepsTime mem (server.Server.step mem) (fun s _ _ out => ok (.Silent, zeroed s, out)) ok := fun keeps =>
  absurd (keeps.clock (.received (payload := Slice.new U8) (interface := DhcpAddress.addr 0#u32) (out := Slice.new U8) (.built build_ok) rfl))
    (by simp [zeroed])

theorem copy_refuted : ¬ KeepsTime mem (server.Server.step mem) (server.Server.receive mem) fun s => ok (zeroed s) := fun keeps =>
  absurd (keeps.clock (.copied (.built build_ok) rfl)) (by simp [zeroed])

end DhcpServerClockCheck
