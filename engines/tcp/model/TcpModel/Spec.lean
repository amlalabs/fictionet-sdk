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
every call from above is answered, by an error if need be.

## How the proofs compose (not yet proved)

The model's theorem is to be `(spec cfg).RefinesRfc r rd log view handed`
(core's `RfcRefines.lean`), with `r` a reading of `rfc/tcp` as core's
`Rfc`, `rd` a `Reading` of the shared records as `r`'s items, `view` the
octets in each connection's user buffers (`Host.readable` and the octets
written in place, `Host.write`), and `handed` what the model handed up, in
order. Step 3 then proves the translated Rust host
`Refines m ((spec cfg).over b u w d) R` with `b u w d` the identity on the
shared records (the model takes and gives the Rust's own items, packets and
buffers read as their octets), and `rfc_refines` gives
`m.RefinesRfc new r (rd.after b u w d) view₂ Valid`: the Rust against
`rfc/tcp` alone, with the model only inside the proof.

The whole-host reading `r` is `TcpProtoSpec.HostForm.form`
(`RfcFormTcpHost.lean`): every record's connection logs by the endpoint
rules, and `rfc/tcp`'s host rules (`Lookup.Dispatch`, `ClosedOk`,
`ListenOk`, `HostOpenOk`) between them. `TcpModel.Closed` proves the
model's CLOSED and LISTEN replies against `ClosedOk`, `ListenOk` and
`RstFormOk` directly. Core's `Reading` reads an in-place call with the
view: `Call.Send count` as `UserCall.send` of the first `count` octets
written in the send buffer (`InPlace::writable_front_mut`, here
`Host.write`), and `Call.Receive count` as `ToUser.data` of the `count`
octets read from the receive buffer (`InPlace::readable`, here
`Host.readable`), handed up at the call. One thing core's form and its
reading of `rfc/tcp` still lack, so the statement cannot yet be written:

* Upward items with no RFC output. `Reading.up` relates each pulled item to
  one RFC output, and `rfc/tcp`'s form has none for `Event.Named`,
  `Opened`, `Writable`, `Status`, `Closed` or `Notice.Readable`.

Each record carries its RFC log (`Tcb.log`), and the host keeps the logs
of records that went away (`Host.finished`); the per-connection rules of
`EndpointTrace` are proved of every such log in every reachable state in
the modules that import this one. -/

open Aeneas Aeneas.Std Machines

namespace TcpModel

/-- The machine's state: the host, and what it has taken and given on each
side (`Trace`). -/
structure MState where
  host : Host
  trace : Trace IpUp Event FromApp IpRequest

/-- A step from below at `now`: the timers due, then each datagram. -/
def stepBelow (s : Host) (now : Nat) (xs : List IpUp) : Host :=
  let t := max now s.clock
  xs.foldl (fun s x => s.fromIp t x) ({ s with clock := t }.tick t)

/-- A step from above at `now`: the timers due, then each call. Both run at
the later of `now` and the host's clock. -/
def stepAbove (s : Host) (now : Nat) (ws : List FromApp) : Host :=
  let t := max now s.clock
  ws.foldl (fun s w => s.fromApp t w) ({ s with clock := t }.tick t)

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
