import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowDefs.FlightWf

/-! # The flight table of one row (`PlanningFlightWf`)

`RowFlightWf` is `FlightWf` of a row's table against its send positions and
queued text. `PlanningFlightWf` adds that the table is empty before the SYN
is sent. Every seated row has it in every state: it is the `flight` clause of
`RowSlotWfWith`.

The frames: `PlanningFlightWf.kept` (the table, the send positions and the
send buffer are kept) and `PlanningFlightWf.buffer_grows`. The tactic
`flight_kept` closes `PlanningFlightWf law row'` from a hypothesis about a
row whose table, send positions and send buffer `row'` keeps by `rfl`; it
is the default of the `flight` clause.

`crates/layers/tcp/src/lib.rs`, `Tcp::assert_flights` (test only), checks the same
clauses on every seated row before each host call. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerTopInv

variable {Bf Rn : Type}

/-- A row's flight groups and retry cursor respect its send bounds. -/
abbrev RowFlightWf
    {eR : core.convert.AsRef Rn (Slice assemble.Run)}
    {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    (law : PoolProofs.Lawful eR eM) (row : conn.Conn Bf Rn) : Prop :=
  FlightWf law row.flight row.send.iss.val row.send.una.val row.send.max.val
    (textStart row + row.send_buffer.len.val)

/-- The packet store has no sequence history at an unsent SYN. -/
def EmptyFlightBeforeSyn (row : conn.Conn Bf Rn) : Prop :=
  row.send.max = row.send.iss → row.flight.len.val = 0 ∧ row.flight.retry_end.val = 0

/-- Flight facts the planner needs when it can change the initial sequence number. -/
structure PlanningFlightWf
    {eR : core.convert.AsRef Rn (Slice assemble.Run)}
    {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    (law : PoolProofs.Lawful eR eM) (row : conn.Conn Bf Rn) : Prop where
  bounds : RowFlightWf law row
  beforeSyn : EmptyFlightBeforeSyn row

/-- `PlanningFlightWf` stated over the row fields it reads, so that a row
that keeps them keeps the clause by `rfl`. This is the form of the `flight`
clause of `RowSlotWfWith`. -/
structure FlightSlotWf
    {eR : core.convert.AsRef Rn (Slice assemble.Run)}
    {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    (law : PoolProofs.Lawful eR eM) (stored : flight.Flight Rn) (iss una top : U64)
    (queued : Usize) : Prop where
  bounds : FlightWf law stored iss.val una.val top.val (max una.val (iss.val + 1) + queued.val)
  beforeSyn : top = iss → stored.len.val = 0 ∧ stored.retry_end.val = 0

/-- The clause form of `PlanningFlightWf`. -/
theorem PlanningFlightWf.slot
    {eR : core.convert.AsRef Rn (Slice assemble.Run)}
    {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {law : PoolProofs.Lawful eR eM} {row : conn.Conn Bf Rn} (wf : PlanningFlightWf law row) :
    FlightSlotWf law row.flight row.send.iss row.send.una row.send.max row.send_buffer.len :=
  ⟨wf.bounds, wf.beforeSyn⟩

/-- `PlanningFlightWf` from its clause form. -/
theorem FlightSlotWf.planning
    {eR : core.convert.AsRef Rn (Slice assemble.Run)}
    {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {law : PoolProofs.Lawful eR eM} {row : conn.Conn Bf Rn}
    (wf : FlightSlotWf law row.flight row.send.iss row.send.una row.send.max row.send_buffer.len) :
    PlanningFlightWf law row :=
  ⟨wf.bounds, wf.beforeSyn⟩

/-- A cleared table (`Flight::clear`: CLOSED, LISTEN and reopened rows). -/
theorem FlightSlotWf.of_cleared
    {eR : core.convert.AsRef Rn (Slice assemble.Run)}
    {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    (law : PoolProofs.Lawful eR eM) (stored : flight.Flight Rn) (iss una top : U64)
    (queued : Usize) :
    FlightSlotWf law (TcpEffect.flightCleared stored) iss una top queued :=
  ⟨FlightWf.of_clear law stored _ _ _ _, fun _ => ⟨rfl, rfl⟩⟩

/-- A new table (`Flight::new`). -/
theorem FlightSlotWf.of_new
    {eR : core.convert.AsRef Rn (Slice assemble.Run)}
    {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    (law : PoolProofs.Lawful eR eM) (arena : Option Rn) (iss una top : U64) (queued : Usize) :
    FlightSlotWf law (TcpEffect.flightNew arena) iss una top queued :=
  ⟨FlightWf.of_new law arena _ _ _ _, fun _ => by cases arena <;> exact ⟨rfl, rfl⟩⟩

/-- A table with its retry cancelled (`Flight::cancel_retry`). -/
theorem FlightSlotWf.cancelled
    {eR : core.convert.AsRef Rn (Slice assemble.Run)}
    {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {law : PoolProofs.Lawful eR eM} {stored : flight.Flight Rn} {iss una top : U64}
    {queued : Usize} (wf : FlightSlotWf law stored iss una top queued) :
    FlightSlotWf law (TcpEffect.flightCancelled stored) iss una top queued :=
  ⟨wf.bounds.of_cancel_retry, fun unsent => ⟨(wf.beforeSyn unsent).1, rfl⟩⟩

/-- The table of a row whose SYN is not sent (SND.MAX at ISS) is empty, so
it meets the clause at any send positions: the row a SYN is seated on. -/
theorem FlightSlotWf.of_unsent
    {eR : core.convert.AsRef Rn (Slice assemble.Run)}
    {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {law : PoolProofs.Lawful eR eM} {stored : flight.Flight Rn} {iss una top : U64}
    {queued : Usize} (wf : FlightSlotWf law stored iss una top queued) (unsent : top = iss)
    (iss' una' top' : U64) (queued' : Usize) :
    FlightSlotWf law stored iss' una' top' queued' := by
  obtain ⟨empty, idle⟩ := wf.beforeSyn unsent
  exact ⟨FlightWf.of_empty wf.bounds.cap empty (wf.bounds.empty_tail empty) idle
    wf.bounds.fin_storage _ _ _ _, fun _ => ⟨empty, idle⟩⟩

/-- The clause for a row whose table is a given one. -/
theorem FlightSlotWf.of_eq
    {eR : core.convert.AsRef Rn (Slice assemble.Run)}
    {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {law : PoolProofs.Lawful eR eM} {stored stored' : flight.Flight Rn} {iss una top : U64}
    {queued : Usize} (wf : FlightSlotWf law stored iss una top queued) (same : stored' = stored) :
    FlightSlotWf law stored' iss una top queued :=
  same ▸ wf

theorem EmptyFlightBeforeSyn.of_frame {before after : conn.Conn Bf Rn}
    (initial : EmptyFlightBeforeSyn before)
    (max : after.send.max = before.send.max) (iss : after.send.iss = before.send.iss)
    (groups : after.flight.len = before.flight.len)
    (retry : after.flight.retry_end.val ≤ before.flight.retry_end.val) :
    EmptyFlightBeforeSyn after := by
  intro unsent
  rw [max, iss] at unsent
  obtain ⟨empty, noRetry⟩ := initial unsent
  exact ⟨by rw [groups]; exact empty, by omega⟩

theorem RowFlightWf.of_frame
    {eR : core.convert.AsRef Rn (Slice assemble.Run)}
    {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {law : PoolProofs.Lawful eR eM} {before after : conn.Conn Bf Rn} {flight : flight.Flight Rn}
    (wf : FlightWf law flight before.send.iss.val before.send.una.val before.send.max.val
      (textStart before + before.send_buffer.len.val))
    (tracked : after.flight = flight)
    (iss : after.send.iss = before.send.iss) (una : after.send.una = before.send.una)
    (max : after.send.max = before.send.max) (len : after.send_buffer.len = before.send_buffer.len) :
    RowFlightWf law after := by
  change FlightWf law after.flight after.send.iss.val after.send.una.val after.send.max.val _
  unfold textStart at wf ⊢
  rw [tracked, iss, una, max, len]
  exact wf

/-- The frame of `PlanningFlightWf` over the fields it reads: the table, ISS,
SND.UNA, SND.MAX and the length of the send buffer. -/
theorem PlanningFlightWf.frame
    {eR : core.convert.AsRef Rn (Slice assemble.Run)}
    {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {law : PoolProofs.Lawful eR eM} {before after : conn.Conn Bf Rn}
    (wf : PlanningFlightWf law before)
    (tracked : after.flight = before.flight) (iss : after.send.iss = before.send.iss)
    (una : after.send.una = before.send.una) (max : after.send.max = before.send.max)
    (len : after.send_buffer.len = before.send_buffer.len) :
    PlanningFlightWf law after :=
  ⟨RowFlightWf.of_frame wf.bounds tracked iss una max len,
    EmptyFlightBeforeSyn.of_frame wf.beforeSyn max iss
      (congrArg flight.Flight.len tracked) (by rw [tracked])⟩

theorem PlanningFlightWf.buffer_grows
    {eR : core.convert.AsRef Rn (Slice assemble.Run)}
    {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {law : PoolProofs.Lawful eR eM} {before after : conn.Conn Bf Rn}
    (wf : PlanningFlightWf law before)
    (tracked : after.flight = before.flight) (send : after.send = before.send)
    (length : before.send_buffer.len.val ≤ after.send_buffer.len.val) :
    PlanningFlightWf law after := by
  have iss := congrArg conn.Sending.iss send
  have max := congrArg conn.Sending.max send
  have una := congrArg conn.Sending.una send
  refine ⟨?_, EmptyFlightBeforeSyn.of_frame wf.beforeSyn max iss
    (congrArg flight.Flight.len tracked) (by rw [tracked])⟩
  obtain ⟨textStartLe, _⟩ := textStart_bounds_of_ack iss (congrArg UScalar.val una.symm).le
  change FlightWf law after.flight after.send.iss.val after.send.una.val after.send.max.val _
  rw [tracked, iss, una, max]
  exact wf.bounds.mono (Nat.le_refl _) (Nat.add_le_add textStartLe length) id

theorem PlanningFlightWf.kept
    {eR : core.convert.AsRef Rn (Slice assemble.Run)}
    {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {law : PoolProofs.Lawful eR eM} {before after : conn.Conn Bf Rn}
    (wf : PlanningFlightWf law before)
    (tracked : after.flight = before.flight) (send : after.send = before.send)
    (buffer : after.send_buffer = before.send_buffer) :
    PlanningFlightWf law after :=
  wf.buffer_grows tracked send (congrArg (fun buf => buf.len.val) buffer.symm).le

end TcpLayerTopInv

namespace TcpLayerTopInv.FlightKept

open Lean Elab Tactic Meta

/-- Tries each template on each hypothesis until one closes the goal. -/
def fromHypotheses (templates : Array (Term → TacticM (TSyntax `tactic))) : TacticM Unit :=
  withMainContext do
    let ctx ← getLCtx
    for decl in ctx do
      if decl.isImplementationDetail then continue
      let hyp ← Term.exprToSyntax decl.toExpr
      for template in templates do
        let attempt ← template hyp
        let closed ← (do evalTactic attempt; return (← getUnsolvedGoals).isEmpty) <|> pure false
        if closed then return
    throwError "no hypothesis gives the goal by its frame"

end TcpLayerTopInv.FlightKept

/-- The `flight` clause of a slot (`FlightSlotWf` of the row's fields) from a
hypothesis: the clause itself or a structure that has it, for a row whose
flight table, send positions and send buffer length the new row keeps by
`rfl`; or `PlanningFlightWf` of the new row. -/
elab "flight_kept_base" : tactic =>
  TcpLayerTopInv.FlightKept.fromHypotheses #[
    fun h => `(tactic| exact $h),
    fun h => `(tactic| exact ($h).flight),
    fun h => `(tactic| exact ($h).slot_wf.flight),
    fun h => `(tactic| exact TcpLayerTopInv.PlanningFlightWf.slot $h),
    fun h => `(tactic| exact (TcpLayerTopInv.FlightSlotWf.of_cleared _ _ _ _ _ _).of_eq $h),
    fun h => `(tactic| exact (TcpLayerTopInv.FlightSlotWf.of_new _ _ _ _ _ _).of_eq $h)]

/-- `flight_kept_base`, first as the goal stands and then with every
variable equation of the context substituted (a new row given as
`row' = { row with … }`). -/
macro "flight_kept" : tactic =>
  `(tactic| first | flight_kept_base | (subst_vars; flight_kept_base))
