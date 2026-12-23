import StackProofs.Top.Glue.PollPublicIngressSingleShape

/-! # A reached state carried through one `poll_ingress_single`

`H` is any history and `Live` says what it means at a native state. `Did` is the
receipt of one native call, from the history and state before it to the ones
after. The caller gives both, with a law for each call. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr H : Type}
local notation "State" => EgressState R MB D TM UM TE UE B G C O U P Rows Addr

/-- The law of every call but `routes_due`, which the caller answers for at the
one state where it was entered. -/
def IngressSingleLaws (driver : device.Device D) (tcp : sockets.TcpMemory TM TE B G C O)
    (udp : sockets.UdpMemory UM UE U P Rows Addr) (Live : H → State → Prop)
    (Did : IngressSingleCall → H → State → H → State → Prop) : Prop :=
  ∀ {call : IngressSingleCall} {h : H} {a b : State}, call ≠ .configure → call.Ran driver tcp udp a b → Live h a →
    ∃ h', Did call h a h' b ∧ Live h' b

/-- The receipts of native calls in order. The history and the state after one are
the ones before the next. -/
inductive IngressSingleReceipt (driver : device.Device D) (tcp : sockets.TcpMemory TM TE B G C O)
    (udp : sockets.UdpMemory UM UE U P Rows Addr) (Live : H → State → Prop)
    (Did : IngressSingleCall → H → State → H → State → Prop) :
    H → State → List IngressSingleCall → H → State → Prop
  | done {h : H} {s : State} (live : Live h s) : IngressSingleReceipt driver tcp udp Live Did h s [] h s
  | call {h h' last : H} {a b c : State} {call : IngressSingleCall} {calls : List IngressSingleCall}
      (live : Live h a) (ran : call.Ran driver tcp udp a b) (did : Did call h a h' b)
      (rest : IngressSingleReceipt driver tcp udp Live Did h' b calls last c) :
      IngressSingleReceipt driver tcp udp Live Did h a (call :: calls) last c

variable {driver : device.Device D}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
variable {Live : H → EgressState R MB D TM UM TE UE B G C O U P Rows Addr → Prop}
variable {Did : IngressSingleCall → H → EgressState R MB D TM UM TE UE B G C O U P Rows Addr →
  H → EgressState R MB D TM UM TE UE B G C O U P Rows Addr → Prop}

theorem IngressSingleReceipt.ends {h h' : H} {a b : State} {calls : List IngressSingleCall}
    (receipt : IngressSingleReceipt driver tcp udp Live Did h a calls h' b) :
    Live h a ∧ Live h' b ∧ IngressSingleCalls driver tcp udp a calls b := by
  induction receipt with
  | done live => exact ⟨live, live, .done _⟩
  | call live ran _ _ next => exact ⟨live, next.2.1, .call ran next.2.2⟩

theorem IngressSingleReceipt.append {h h' last : H} {a b c : State} {first second : List IngressSingleCall}
    (left : IngressSingleReceipt driver tcp udp Live Did h a first h' b)
    (right : IngressSingleReceipt driver tcp udp Live Did h' b second last c) :
    IngressSingleReceipt driver tcp udp Live Did h a (first ++ second) last c := by
  induction left with
  | done => exact right
  | call live ran did _ next => exact .call live ran did (next right)

/-- The history and the state between two parts of a run. -/
theorem IngressSingleReceipt.split {h last : H} {a c : State} {first second : List IngressSingleCall}
    (receipt : IngressSingleReceipt driver tcp udp Live Did h a (first ++ second) last c) :
    ∃ h' b, IngressSingleReceipt driver tcp udp Live Did h a first h' b ∧
      IngressSingleReceipt driver tcp udp Live Did h' b second last c := by
  induction first generalizing h a with
  | nil => exact ⟨h, a, .done receipt.ends.1, receipt⟩
  | cons _ _ next =>
    cases receipt with
    | call live ran did rest =>
      obtain ⟨h', b, left, right⟩ := next rest
      exact ⟨h', b, .call live ran did left, right⟩

theorem IngressSingleCalls.reached (laws : IngressSingleLaws driver tcp udp Live Did) {h : H} {a b : State}
    {calls : List IngressSingleCall} (plain : .configure ∉ calls)
    (run : IngressSingleCalls driver tcp udp a calls b) (live : Live h a) :
    ∃ h', IngressSingleReceipt driver tcp udp Live Did h a calls h' b := by
  induction run generalizing h with
  | done => exact ⟨h, .done live⟩
  | call ran _ next =>
    obtain ⟨_, did, reached⟩ := laws (fun same_ => plain (same_ ▸ List.mem_cons_self)) ran live
    obtain ⟨last, rest⟩ := next (fun found => plain (List.mem_cons_of_mem _ found)) reached
    exact ⟨last, .call live ran did rest⟩

private theorem IngressPullShape.plain {calls : List IngressSingleCall} (shape : IngressPullShape calls) :
    .configure ∉ calls := by
  obtain ⟨due, _, again, _⟩ := shape
  cases due <;> cases again <;> simp

private theorem IngressEntryShape.plain {acquiring active : Bool} {calls : List IngressSingleCall}
    (shape : IngressEntryShape acquiring active calls) : .configure ∉ calls := by
  cases shape with
  | matched pulled => exact pulled.plain
  | regular pulled => simpa using pulled.plain
  | acquiring first second _ _ pulled => cases first <;> cases second <;> simpa using pulled.plain

private theorem IngressReceiveShape.plain {acquiring active : Bool} {eff : time.Instant} {frame : Option (Slice U8)}
    {calls : List IngressSingleCall} (shape : IngressReceiveShape eff acquiring active frame calls) :
    .configure ∉ calls := by
  cases shape with
  | empty => simp
  | frame _ _ pulled => cases acquiring <;> simpa using pulled.plain

/-- One native `poll_ingress_single` from a reached state. `first` and the state
`ready` are reached before the device is asked, also when it has no frame. From the
clock call on, the sockets carry the TCP table's clock at the stack's. -/
theorem ingress_single_reached (laws : IngressSingleLaws driver tcp udp Live Did)
    {start out : State} {timestamp : time.Instant} {answer : iface.PollIngressSingleResult} {h : H}
    (live : Live h start)
    (configured : ∀ {eff : time.Instant} {timed cfg : iface.InterfaceOf R MB} {h : H},
      iface.InterfaceOf.advance_time start.ifaceState timestamp = ok (eff, timed) → timed.changed = true →
      iface.InterfaceOf.routes_due timed = ok cfg →
      Live h { start with ifaceState := timed, sockets := clockedSockets start.sockets timed.stack.last_now } →
      ∃ h', Did .configure h
          { start with ifaceState := timed, sockets := clockedSockets start.sockets timed.stack.last_now } h'
          { start with ifaceState := cfg, sockets := clockedSockets start.sockets timed.stack.last_now } ∧
        Live h' { start with ifaceState := cfg, sockets := clockedSockets start.sockets timed.stack.last_now })
    (run : iface.ingress.InterfaceOf.poll_ingress_single driver tcp udp start.ifaceState timestamp start.dev
      start.sockets = ok (answer, out.toTuple)) :
    ∃ eff timed cfg acquiring active ready frame entry rest first last,
      IngressSingleRun driver tcp udp timestamp start eff timed cfg acquiring active ready frame answer out ∧
      IngressEntryShape acquiring active entry ∧ IngressReceiveShape eff acquiring active frame rest ∧
      IngressSingleReceipt driver tcp udp Live Did h start
        (.clock timestamp eff :: (if timed.changed then [.configure] else []) ++ entry) first ready ∧
      IngressSingleReceipt driver tcp udp Live Did first ready rest last out := by
  obtain ⟨eff, timed, cfg, acquiring, active, ready, frame, run⟩ := ingress_single_run_iff.mp run
  obtain ⟨entry, rest, shape, tail, clock, routes, entered, received⟩ := run.calls
  obtain ⟨h₁, did, live₁⟩ := laws (by simp) clock live
  obtain ⟨h₂, configure, live₂⟩ : ∃ h₂, IngressSingleReceipt driver tcp udp Live Did h₁
      { start with ifaceState := timed, sockets := clockedSockets start.sockets timed.stack.last_now }
      (if timed.changed then [.configure] else []) h₂
      { start with ifaceState := cfg, sockets := clockedSockets start.sockets timed.stack.last_now } ∧
      Live h₂ { start with ifaceState := cfg, sockets := clockedSockets start.sockets timed.stack.last_now } := by
    have routes := run.routes
    cases marked : timed.changed with
    | true =>
      rw [marked] at routes
      obtain ⟨h₂, did, live₂⟩ := configured run.advance marked routes live₁
      exact ⟨h₂, .call live₁ (.configure marked routes) did (.done live₂), live₂⟩
    | false => rw [marked] at routes; obtain rfl := Library.ok_inj routes; exact ⟨h₁, .done live₁, live₁⟩
  obtain ⟨first, before⟩ := entered.reached laws shape.plain live₂
  obtain ⟨last, after⟩ := received.reached laws tail.plain before.ends.2.1
  exact ⟨eff, timed, cfg, acquiring, active, ready, frame, entry, rest, first, last, run, shape, tail,
    .call live clock did (configure.append before), after⟩

#print axioms IngressSingleReceipt.append
#print axioms ingress_single_reached

end StackGlue.Poll
