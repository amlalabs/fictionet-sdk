import TcpModel.Host
import Machine

/-! # The model as a core machine spec

The host of `TcpModel.Host` as a two-way machine (`Machines.Spec`): it takes
`IpUp` from below and `FromApp` from above, gives `Event` up and
`IpRequest` down, the same records the Rust host's `SM`, `Source`, `Room`,
`Holds` and `Wake` instances take and give. A step first runs the timers
due at its time, then takes its inputs one by one. What it makes is queued
and handed over one item per pull. It never refuses an item: a transport
never refuses a datagram from IP (core's demux rule, `Demux.lean`), and
every call from above is answered, by an error if need be. -/

open Aeneas Aeneas.Std Machines

namespace TcpModel

/-- The machine's state: the host, and what it has taken and given on each
side (`Trace`). -/
structure MState where
  host : Host
  trace : Trace IpUp Event FromApp IpRequest

/-- A step from below at `now`: the timers due, then each datagram. -/
def stepBelow (s : Host) (now : Nat) (xs : List IpUp) : Host :=
  xs.foldl (fun s x => s.fromIp now x) (s.tick now)

/-- A step from above at `now`: the timers due, then each call. -/
def stepAbove (s : Host) (now : Nat) (ws : List FromApp) : Host :=
  ws.foldl (fun s w => s.fromApp now w) (s.tick now)

/-- A deadline has come at `now`. -/
def due (s : Host) (now : Nat) : Bool :=
  match s.wake with
  | some w => decide (w ≤ now)
  | none => false

/-- The outlet up: the head of the host's events. -/
def upOutlet : Outlet MState Event where
  K := Nat
  rank := ⟨(· < ·), Nat.lt_wfRel.wf, Nat.lt_trans⟩
  measure a := a.host.up.length
  give a o a' := match o with
    | some x => a.host.up = x :: a'.host.up ∧ a'.host = { a.host with up := a'.host.up } ∧
        a'.trace = { a.trace with up := a.trace.up ++ [x] }
    | none => a.host.up = [] ∧ a' = a
  holds a := a.host.up ≠ []
  some_lt := by
    rintro a a' x ⟨q, -, -⟩
    show a'.host.up.length < a.host.up.length
    rw [q]
    simp
  some_holds := by
    rintro a a' x ⟨q, -, -⟩
    rw [q]
    simp
  none_same := by
    rintro a a' ⟨q, rfl⟩
    exact ⟨fun h => h q, rfl⟩

/-- The outlet down: the head of the host's requests. -/
def downOutlet : Outlet MState IpRequest where
  K := Nat
  rank := ⟨(· < ·), Nat.lt_wfRel.wf, Nat.lt_trans⟩
  measure a := a.host.down.length
  give a o a' := match o with
    | some x => a.host.down = x :: a'.host.down ∧ a'.host = { a.host with down := a'.host.down } ∧
        a'.trace = { a.trace with down := a.trace.down ++ [x] }
    | none => a.host.down = [] ∧ a' = a
  holds a := a.host.down ≠ []
  some_lt := by
    rintro a a' x ⟨q, -, -⟩
    show a'.host.down.length < a.host.down.length
    rw [q]
    simp
  some_holds := by
    rintro a a' x ⟨q, -, -⟩
    rw [q]
    simp
  none_same := by
    rintro a a' ⟨q, rfl⟩
    exact ⟨fun h => h q, rfl⟩

/-- The model host, configured by `cfg`, as a machine spec. -/
def spec (cfg : HostConfig) : Spec MState IpUp Event FromApp IpRequest where
  init a := a.host = Host.init cfg ∧ a.trace = ⟨[], [], [], []⟩
  Inv _ := True
  takeBelow a now xs did a' :=
    a' = ⟨stepBelow a.host now.val xs, { a.trace with below := a.trace.below ++ xs }⟩ ∧
      did = (!xs.isEmpty || due a.host now.val)
  takeAbove a now ws did a' :=
    a' = ⟨stepAbove a.host now.val ws, { a.trace with above := a.trace.above ++ ws }⟩ ∧
      did = (!ws.isEmpty || due a.host now.val)
  roomBelow _ _ := True
  roomAbove _ _ := True
  wake a := a.host.wake.map u64
  spent _ := False
  up := upOutlet
  down := downOutlet
  trace a := a.trace
  AssumesBelow _ := True
  AssumesAbove _ := True
  GuaranteesUp _ := True
  GuaranteesDown _ := True

/-! ## The laws -/

theorem spec_laws (cfg : HostConfig) : (spec cfg).Laws where
  init_trace h := h.2
  takeBelow h := by obtain ⟨rfl, -⟩ := h; rfl
  takeAbove h := by obtain ⟨rfl, -⟩ := h; rfl
  giveUp {a o a'} h := by
    cases o with
    | none => obtain ⟨-, rfl⟩ := h; simp [spec]
    | some x => exact h.2.2
  giveDown {a o a'} h := by
    cases o with
    | none => obtain ⟨-, rfl⟩ := h; simp [spec]
    | some x => exact h.2.2
  inv_init _ := trivial
  inv_takeBelow _ _ := trivial
  inv_takeAbove _ _ := trivial
  inv_giveUp _ _ := trivial
  inv_giveDown _ _ := trivial
  guarantees _ := ⟨trivial, trivial⟩

#print axioms spec_laws

end TcpModel
