import StackProofs.Top.Glue.PollEgressState
import FictionetStack.Groups.Upper_unblocked_default
import StackProofs.Effect.Stack.SyncLinkDue
import StackProofs.Top.Glue.PollLinkPullBranch
import StackProofs.Top.Glue.PollClockClamp
import StackProofs.Effect.Stack.ClampedNow
import StackProofs.Effect.Stack.LastNow
import StackProofs.Effect.Time.FromMicros
import StackProofs.Effect.Time.TotalMicros
import StackProofs.Top.Glue.ClockedSockets
import StackProofs.Top.Glue.PollPublicPollEquations

/-! # What one public `poll_maintenance` call does, in order

The call is given the socket set only to move the TCP table's clock to the
stack's, so the stack pulls with `NoTransports`. Each record
the link owes goes to IP. When the record ends an IPv6 lookup, IP hands out the
lookup's token, and `NoTransports` drops it: the token is in no later state. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open fictionet_interface_packets
open StackEffect

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}

/-- A record the link owed and IP took, with the failed IPv6 lookup IP then
gave out. No socket is told of `discarded`. -/
structure MaintenanceRecord where
  notice : ToIp (Slice U8)
  discarded : Option U64

/-- The records taken by the link drain, oldest first, each with its native
pull, arrival at IP and read of the failed lookup. -/
inductive MaintenanceDrain (now : U64) :
    DrainLink → DrainIp R MB → List MaintenanceRecord → DrainLink → DrainIp R MB → Prop
  | stop {link link' : DrainLink} {ip : DrainIp R MB}
      (pull : linkPull link now = ok (.Nothing, link')) : MaintenanceDrain now link ip [] link' ip
  | record {link link' last : DrainLink} {ip taken read final : DrainIp R MB} {item : MaintenanceRecord}
      {rest : List MaintenanceRecord}
      (pull : linkPull link now = ok (.Up item.notice, link'))
      (arrive : deliver_link_up_notice ip now item.notice = ok (true, taken))
      (failed : takeResolutionFailure taken = ok (item.discarded, read))
      (next : MaintenanceDrain now link' read rest last final) :
      MaintenanceDrain now link ip (item :: rest) last final

/-- The clock part: nothing for the timestamp the interface already has, else
the native clamp, whose milliseconds become the stack's clock. -/
inductive MaintenanceClock (before : iface.InterfaceOf R MB) (timestamp : time.Instant) :
    iface.InterfaceOf R MB → Prop
  | same (eq : timestamp.micros = before.now.micros) : MaintenanceClock before timestamp before
  | clamped {clamped : facade.ClampedTime} (moved : timestamp.micros ≠ before.now.micros)
      (clamp : facade.clamp_micros before.now.micros before.stack.last_now timestamp.micros = ok clamped) :
      MaintenanceClock before timestamp
        { before with now := ⟨clamped.micros⟩, stack := { before.stack with last_now := clamped.ms } }

/-- The pending address change: none, or the literal `Stack.configure` call.
The mark is cleared when `configure` refuses too. -/
inductive MaintenanceRoutes (timed : iface.InterfaceOf R MB) : iface.InterfaceOf R MB → Prop
  | none (unchanged : timed.changed = false) : MaintenanceRoutes timed timed
  | configured {applied : Bool} {out : Stack R MB} (pending : timed.changed = true)
      (configure : Stack.configure timed.stack timed.cx.addressing.v4 timed.cx.addressing.n4
        timed.cx.addressing.v6 timed.cx.addressing.n6 timed.cx.addressing.routing = ok (applied, out)) :
      MaintenanceRoutes timed { timed with changed := false, stack := out }

/-- The lower pull: nothing when the link owes no record and no timer is due,
else the whole drain and the new cached deadline. -/
inductive MaintenancePull (before : Stack R MB) : List MaintenanceRecord → Stack R MB → Prop
  | idle (owed : before.link.owed_up_len = 0#usize) (early : before.last_now < before.link_due) :
      MaintenancePull before [] before
  | drained {records : List MaintenanceRecord} {link : DrainLink} {ip : DrainIp R MB}
      (due : before.link.owed_up_len ≠ 0#usize ∨ before.link_due ≤ before.last_now)
      (drain : MaintenanceDrain before.last_now before.link before.ip records link ip) :
      MaintenancePull before records
        { before with link, ip, link_due := if link.due < link.arp_due then link.due else link.arp_due }

/-- The whole call: each stage starts at the state the stage before it
returned. `sync` is the literal native call at the stack the pull returned. -/
structure PublicMaintenanceRun (before : iface.InterfaceOf R MB) (timestamp : time.Instant)
    (timed configured : iface.InterfaceOf R MB) (records : List MaintenanceRecord)
    (lower : Stack R MB) (changed : Bool) (after : iface.InterfaceOf R MB) : Prop where
  clock : MaintenanceClock before timestamp timed
  routes : MaintenanceRoutes timed configured
  pull : MaintenancePull configured.stack records lower
  sync : Stack.sync6 lower = ok (changed, after.stack)
  returned : after = { configured with stack := after.stack }

/-- The clamped milliseconds are the stack's clock also when they did not advance. -/
private theorem clamped_stack {stack : Stack R MB} {prev raw : I64} {clamped : facade.ClampedTime}
    (clamp : facade.clamp_micros prev stack.last_now raw = ok clamped) :
    (if clamped.ms_advanced then do
        let (_, next) ← Stack.advance_clock stack clamped.ms
        ok next
      else ok stack) = ok { stack with last_now := clamped.ms } := by
  obtain ⟨found, ran, value, advanced, _⟩ := clamp_micros_spec prev stack.last_now raw
  obtain rfl := Library.ok_inj (ran.symm.trans clamp)
  cases moved : found.ms_advanced with
  | false =>
    have late := of_decide_eq_false (advanced.symm.trans moved)
    have kept : found.ms = stack.last_now := UScalar.eq_of_val_eq (by omega)
    simp only [Bool.false_eq_true, ↓reduceIte, kept]
  | true =>
    have later : ¬ found.ms < stack.last_now := by
      change ¬ found.ms.val < stack.last_now.val
      omega
    simp only [↓reduceIte, StackEffect.advance_clock_eq, StackEffect.clampedNow, later, Std.bind_ok, Std.uncurry_apply_pair]

theorem maintenanceClock_iff {before timed : iface.InterfaceOf R MB} {timestamp : time.Instant} :
    (∃ eff, iface.InterfaceOf.advance_time before timestamp = ok (eff, timed)) ↔
      MaintenanceClock before timestamp timed := by
  constructor
  · rintro ⟨eff, run⟩
    unfold iface.InterfaceOf.advance_time at run
    simp only [StackTime.total_micros_eq, StackEffect.last_now_eq, StackTime.from_micros_eq] at run
    simp only [Std.bind_ok] at run
    by_cases eq : timestamp.micros = before.now.micros
    · rw [ite_eq_left eq] at run
      cases (Library.ok_pair_inj run).2
      exact .same eq
    · rw [ite_eq_right eq] at run
      obtain ⟨clamped, clamp, run⟩ := Library.bind_ok_inv run
      rw [clamped_stack clamp, Std.bind_ok] at run
      cases (Library.ok_pair_inj run).2
      exact .clamped eq clamp
  · intro run
    unfold iface.InterfaceOf.advance_time
    simp only [StackTime.total_micros_eq, StackEffect.last_now_eq, StackTime.from_micros_eq]
    simp only [Std.bind_ok]
    cases run with
    | same eq => exact ⟨timestamp, by rw [ite_eq_left eq]⟩
    | @clamped clamped moved clamp =>
      exact ⟨⟨clamped.micros⟩, by rw [ite_eq_right moved, clamp, Std.bind_ok, clamped_stack clamp, Std.bind_ok]⟩

theorem maintenanceRoutes_iff {timed configured : iface.InterfaceOf R MB} :
    (if timed.changed then iface.InterfaceOf.routes_due timed else ok timed) = ok configured ↔
      MaintenanceRoutes timed configured := by
  constructor
  · intro run
    split at run
    · rename_i pending
      unfold iface.InterfaceOf.routes_due at run
      obtain ⟨⟨_, _⟩, configure, run⟩ := Library.bind_ok_inv run
      cases Library.ok_inj run
      exact .configured pending configure
    · rename_i unchanged
      cases Library.ok_inj run
      exact .none (by simpa using unchanged)
  · intro run
    cases run with
    | none unchanged => simp only [unchanged, Bool.false_eq_true, ↓reduceIte]
    | configured pending configure =>
      simp only [pending, ↓reduceIte, iface.InterfaceOf.routes_due, configure, Std.bind_ok, Std.uncurry_apply_pair]

theorem maintenanceDrain_iff {now : U64} {link last : DrainLink} {ip final : DrainIp R MB} :
    Stack.drain_link_up_loop NoTransports.Insts.Fictionet_stackUpper link ip () now false = ok (last, final, ()) ↔
      ∃ records, MaintenanceDrain now link ip records last final := by
  rw [drain_link_up_loop_iff]
  constructor
  · intro run
    have fold : ∀ {link : DrainLink} {ip : DrainIp R MB} {u : NoTransports}
        {out : DrainLink × DrainIp R MB × NoTransports},
        DrainRun NoTransports.Insts.Fictionet_stackUpper now link ip u out →
        ∃ records, MaintenanceDrain now link ip records out.1 out.2.1 := by
      intro _ _ _ _ run
      induction run with
      | stop pull => exact ⟨[], .stop pull⟩
      | taken pull => exact absurd rfl (link_pull_ne_taken pull)
      | up pull done read _ _ _ ih =>
        obtain ⟨records, rest⟩ := ih
        exact ⟨⟨_, _⟩ :: records, .record pull done read rest⟩
    exact fold run
  · rintro ⟨records, run⟩
    induction run with
    | stop pull => exact .stop pull
    | @record _ _ _ _ _ _ _ item _ pull arrive failed _ ih =>
      refine .up (u₁ := ()) (u₂ := ()) pull arrive failed ?_ rfl ih
      cases item.discarded <;> rfl

theorem maintenancePull_iff {before lower : Stack R MB} :
    (∃ linked, Stack.pull NoTransports.Insts.Fictionet_stackUpper before () = ok (linked, lower, ())) ↔
      ∃ records, MaintenancePull before records lower := by
  unfold Stack.pull
  by_cases due : before.link.owed_up_len ≠ 0#usize ∨ before.link_due ≤ before.last_now
  · have entered : ((before.link.owed_up_len > 0#usize) || (before.last_now ≥ before.link_due)) = true := by
      rcases due with owed | late
      · have : before.link.owed_up_len > 0#usize := by scalar_tac
        simp [this]
      · simp [late]
    rw [entered]
    simp only [↓reduceIte]
    constructor
    · rintro ⟨_, run⟩
      obtain ⟨⟨drained, _⟩, drain, run⟩ := Library.bind_ok_inv run
      obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      have same : drained = lower := congrArg (fun x => x.2.1) (Library.ok_inj run)
      subst same
      unfold Stack.drain_link_up at drain
      obtain ⟨⟨link, ip, _⟩, loop, drain⟩ := Library.bind_ok_inv drain
      obtain ⟨records, steps⟩ := maintenanceDrain_iff.mp loop
      obtain ⟨_, settled, drain⟩ := Library.bind_ok_inv drain
      cases (Library.ok_pair_inj drain).1
      refine ⟨records, ?_⟩
      have result := MaintenancePull.drained due steps
      rw [sync_link_due_eq] at settled
      split at settled <;> rename_i first <;> cases Library.ok_inj settled <;>
        simpa only [first, ↓reduceIte] using result
    · rintro ⟨records, run⟩
      cases run with
      | idle owed early =>
        exact absurd due (by rintro (h | h); exacts [h owed, absurd early (not_lt_of_ge h)])
      | @drained _ link ip _ drain =>
        refine ⟨true, ?_⟩
        have settled : Stack.sync_link_due { before with link := link, ip := ip } =
            ok { before with link := link, ip := ip, link_due := if link.due < link.arp_due then link.due else link.arp_due } := by
          rw [sync_link_due_eq]
          split <;> rfl
        unfold Stack.drain_link_up
        simp only [maintenanceDrain_iff.mpr ⟨records, drain⟩, settled, Upper.pull.default, Std.bind_ok, Std.uncurry_apply_pair]
  · have owed : before.link.owed_up_len = 0#usize := by
      by_contra h
      exact due (.inl h)
    have early : before.last_now < before.link_due := lt_of_not_ge fun h => due (.inr h)
    have skipped : ((before.link.owed_up_len > 0#usize) || (before.last_now ≥ before.link_due)) = false := by
      simp [owed, not_le_of_gt early]
    rw [skipped]
    simp only [Bool.false_eq_true, ↓reduceIte, Std.bind_ok, Std.uncurry_apply_pair]
    constructor
    · rintro ⟨_, run⟩
      obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      have same : before = lower := congrArg (fun x => x.2.1) (Library.ok_inj run)
      exact ⟨[], same ▸ .idle owed early⟩
    · rintro ⟨_, run⟩
      cases run with
      | idle => exact ⟨false, by simp only [Upper.pull.default, Std.bind_ok]⟩
      | drained h => exact absurd h due

/-- The public call returns `after` and `ss'` exactly when these stages lead to
`after`, and `ss'` is the socket set given with its TCP clock at the stack's
after the clock stage. -/
theorem public_maintenance_iff {TM UM TE UE B G C O U P Rows Addr : Type}
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {before after : iface.InterfaceOf R MB} {timestamp : time.Instant}
    {ss ss' : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr} :
    iface.InterfaceOf.poll_maintenance tcp udp before timestamp ss = ok (after, ss') ↔
      ∃ timed configured records lower changed,
        PublicMaintenanceRun before timestamp timed configured records lower changed after ∧
        ss' = clockedSockets ss timed.stack.last_now := by
  rw [poll_maintenance_eq]
  constructor
  · intro run
    obtain ⟨⟨eff, timed⟩, timeRun, run⟩ := Library.bind_ok_inv run
    obtain ⟨configured, routes, run⟩ := Library.bind_ok_inv run
    obtain ⟨⟨_, stack, _⟩, pulled, run⟩ := Library.bind_ok_inv run
    cases Library.ok_inj run
    unfold Stack.poll_maintenance_now at pulled
    obtain ⟨⟨linked, lower, _⟩, pull, pulled⟩ := Library.bind_ok_inv pulled
    obtain ⟨⟨changed, _⟩, sync, pulled⟩ := Library.bind_ok_inv pulled
    have same : _ = stack := congrArg (fun x => x.2.1) (Library.ok_inj pulled)
    subst same
    obtain ⟨records, pull⟩ := maintenancePull_iff.mp ⟨linked, pull⟩
    exact ⟨timed, configured, records, lower, changed, ⟨maintenanceClock_iff.mp ⟨eff, timeRun⟩,
      maintenanceRoutes_iff.mp routes, pull, sync, rfl⟩, rfl⟩
  · rintro ⟨timed, configured, records, lower, changed, run, rfl⟩
    obtain ⟨eff, clock⟩ := maintenanceClock_iff.mpr run.clock
    obtain ⟨linked, pull⟩ := maintenancePull_iff.mpr ⟨records, run.pull⟩
    have routes := maintenanceRoutes_iff.mpr run.routes
    simp only [clock, Std.bind_ok, Std.uncurry_apply_pair, routes,
      Stack.poll_maintenance_now, pull, run.sync]
    exact congrArg (fun a => ok (a, clockedSockets ss timed.stack.last_now)) run.returned.symm

section RecordedCall

variable {D TM UM TE UE B G C O U P Rows Addr : Type}
local notation "State" => EgressState R MB D TM UM TE UE B G C O U P Rows Addr

/-- The caller's state after the call: the returned interface and socket set,
with the device it had. -/
def EgressState.maintained (start : State) (final : iface.InterfaceOf R MB)
    (clocked : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr) : State :=
  { start with ifaceState := final, sockets := clocked }

/-- A recorded maintenance call carries its native return and the caller state
that the interface method did not borrow. -/
inductive NativePublicMaintenance (tcp : sockets.TcpMemory TM TE B G C O)
    (udp : sockets.UdpMemory UM UE U P Rows Addr) : State → State → Type where
  | poll {before : State} {final : iface.InterfaceOf R MB}
      {clocked : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr} (timestamp : time.Instant)
      (run : iface.InterfaceOf.poll_maintenance tcp udp before.ifaceState timestamp before.sockets =
        ok (final, clocked)) :
      NativePublicMaintenance tcp udp before (before.maintained final clocked)

/-- The timestamp the call was given. -/
def NativePublicMaintenance.timestamp {tcp : sockets.TcpMemory TM TE B G C O}
    {udp : sockets.UdpMemory UM UE U P Rows Addr} {before after : State} :
    NativePublicMaintenance tcp udp before after → time.Instant
  | .poll timestamp _ => timestamp

/-- The stages of the very call recorded, including the ordered discarded
notices and the actual returned interface. -/
inductive NativePublicMaintenance.Observation {tcp : sockets.TcpMemory TM TE B G C O}
    {udp : sockets.UdpMemory UM UE U P Rows Addr} :
    {before after : State} → NativePublicMaintenance tcp udp before after → Prop where
  | poll {before : State} {final timed configured : iface.InterfaceOf R MB}
      {clocked : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr}
      {timestamp : time.Instant} {records : List MaintenanceRecord} {lower : Stack R MB} {changed : Bool}
      {ran : iface.InterfaceOf.poll_maintenance tcp udp before.ifaceState timestamp before.sockets =
        ok (final, clocked)}
      (stages : PublicMaintenanceRun before.ifaceState timestamp timed configured records lower changed final) :
      Observation (.poll timestamp ran)

theorem NativePublicMaintenance.observe {tcp : sockets.TcpMemory TM TE B G C O}
    {udp : sockets.UdpMemory UM UE U P Rows Addr} {before after : State}
    (call : NativePublicMaintenance tcp udp before after) :
    call.Observation ∧ after.dev = before.dev ∧
      ∃ timed, MaintenanceClock before.ifaceState call.timestamp timed ∧
        after.sockets = clockedSockets before.sockets timed.stack.last_now := by
  cases call with
  | poll _ run =>
    obtain ⟨timed, _, _, _, _, stages, clocked⟩ := public_maintenance_iff.mp run
    exact ⟨.poll stages, rfl, timed, stages.clock, clocked⟩

end RecordedCall

#print axioms NativePublicMaintenance.observe

#print axioms public_maintenance_iff

end StackGlue.Poll
