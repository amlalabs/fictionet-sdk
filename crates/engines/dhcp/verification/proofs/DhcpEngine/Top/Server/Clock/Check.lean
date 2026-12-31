import DhcpEngine.Top.Server.Check
import DhcpEngine.Top.Server.Clock

/-! # Servers that do not keep the time

Each is built as the server that runs, at one second, and does as it does but for one call.

* `tick` answers `true`, and the clock stands still (`still_refuted`).
* `tick` answers `true`, and sets the clock back to zero (`back_refuted`).
* `tick` answers `false` always (`never_refuted`).
* `receive` sets the clock back to zero (`receive_refuted`).
* A copy starts at zero (`copy_refuted`).

`Dhcp.ServerRunOk`, which the other statements ask of a run, allows a `tick` that changes no table, whatever the clock says then
(`tick_allowed`). A `tick` that answers `false` is no step of a run, and no run has a copy in it. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp
open DhcpServerCheck

set_option autoImplicit false

namespace DhcpServerClockCheck

open DhcpServerClock

/-- `marked` is true of a database that keeps the time of a decline only for an address that is not available. -/
theorem tick_allowed (self : Dhcp.IPv4 → Prop) (cfg : Dhcp.ServerConfig) (now : Nat) (db : Dhcp.ServerDb)
    (marked : ∀ a, ¬ db.unavailable a → db.declinedAt a = none) : Dhcp.ServerRunOk self cfg [⟨now, db, .tick, db⟩] := by
  simp only [Dhcp.ServerRunOk, Dhcp.ServerRunStepOk, Dhcp.ServerTickStep]
  grind [Dhcp.ServerDb.active]

/-- The server with its clock at zero. -/
def zeroed (s : Server) : Server := { s with state := { s.state with now_ms := 0#u64 } }

/-- A copy is the server itself, but where a check says something else. -/
abbrev Keeps (tick : Server → U64 → Result (Bool × Server)) : Prop := KeepsTime mem tick (server.Server.receive mem) ok

/-- After a `tick` of one millisecond that is taken, the clock is at 1,001. -/
theorem after {tick : Server → U64 → Result (Bool × Server)} (keeps : Keeps tick) {s : Server} (run : tick s0 1#u64 = ok (true, s)) :
    s.state.now_ms.val = 1001 :=
  keeps.clock (.ticked (.built build_ok) run)

theorem still_refuted : ¬ Keeps fun s _ => ok (true, s) := fun keeps =>
  absurd (after keeps rfl) (by simp [holds.now])

theorem back_refuted : ¬ Keeps fun s _ => ok (true, zeroed s) := fun keeps =>
  absurd (after keeps rfl) (by simp [zeroed])

theorem never_refuted : ¬ Keeps fun s _ => ok (false, s) := fun keeps =>
  absurd (keeps.answers (.built build_ok) (ms := 1#u64) rfl) (by simp)

theorem receive_refuted : ¬ KeepsTime mem (server.Server.tick mem) (fun s _ _ out => ok (.Silent, zeroed s, out)) ok := fun keeps =>
  absurd (keeps.clock (.received (payload := Slice.new U8) (interface := DhcpAddress.addr 0#u32) (out := Slice.new U8) (.built build_ok) rfl))
    (by simp [zeroed])

theorem copy_refuted : ¬ KeepsTime mem (server.Server.tick mem) (server.Server.receive mem) fun s => ok (zeroed s) := fun keeps =>
  absurd (keeps.clock (.copied (.built build_ok) rfl)) (by simp [zeroed])

end DhcpServerClockCheck
