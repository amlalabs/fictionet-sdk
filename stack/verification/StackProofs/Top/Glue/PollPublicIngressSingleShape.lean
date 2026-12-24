import StackProofs.Top.Glue.PollPublicIngressSingleCalls
import StackProofs.Top.Glue.PollPublicIngressSingleRun
import StackProofs.Top.Glue.PollUdpColdWildcardPublicPullPhase

/-! # The native calls of `poll_ingress_single`, listed in the order they ran -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

/-- The calls inside one `pull_phase`. The sockets are synced again only when the
addresses changed. -/
inductive IngressPullShape : List IngressSingleCall → Prop
  | mk (due changed again : Bool) (cause : again = true → changed = true) :
      IngressPullShape ((if due then [.notices] else []) ++ [.transports, .addresses changed] ++
        (if again then [.sync] else []))

/-- The calls between the configure and the device, on the three paths. -/
inductive IngressEntryShape : Bool → Bool → List IngressSingleCall → Prop
  | matched {pull : List IngressSingleCall} (pulled : IngressPullShape pull) : IngressEntryShape false false pull
  | regular {pull : List IngressSingleCall} (pulled : IngressPullShape pull) :
      IngressEntryShape false false (.sync :: pull)
  | acquiring {pull : List IngressSingleCall} (first second firstActive active : Bool)
      (pulled : IngressPullShape pull) :
      IngressEntryShape true active ((if first then [.sync] else []) ++ [.mark firstActive] ++ pull ++
        (if second then [.sync] else []) ++ [.mark active])

/-- The calls from the device on. The poll ends with or without a frame. -/
inductive IngressReceiveShape (eff : time.Instant) (acquiring active : Bool) :
    Option (Slice U8) → List IngressSingleCall → Prop
  | empty (swept changed : Bool) :
      IngressReceiveShape eff acquiring active none [.receive eff none, .finish swept, .keep changed]
  | frame {pull : List IngressSingleCall} (frame : Slice U8) (swept : Bool) (pulled : IngressPullShape pull) :
      IngressReceiveShape eff acquiring active (some frame)
        ([.receive eff (some frame)] ++ (if acquiring then [.acquiring active] else []) ++ [.deliver frame] ++
          (if acquiring then [.acquiring false] else []) ++ [.release] ++ pull ++ [.finish swept])

/-- The last call that can leave a SEND error owed is followed by a transport pull. -/
def IngressSettled (calls : List IngressSingleCall) : Prop :=
  ∃ before after, calls = before ++ .transports :: after ∧
    ∀ call ∈ after, call ≠ .notices ∧ ∀ frame, call ≠ .deliver frame

theorem IngressSettled.after {calls : List IngressSingleCall} (settled : IngressSettled calls)
    (first : List IngressSingleCall) : IngressSettled (first ++ calls) := by
  obtain ⟨before, after, rfl, quiet⟩ := settled
  exact ⟨first ++ before, after, (List.append_assoc ..).symm, quiet⟩

private theorem IngressSettled.then {calls last : List IngressSingleCall} (settled : IngressSettled calls)
    (quiet : ∀ call ∈ last, call ≠ .notices ∧ ∀ frame, call ≠ .deliver frame) : IngressSettled (calls ++ last) := by
  obtain ⟨before, after, rfl, kept⟩ := settled
  exact ⟨before, after ++ last, by simp, fun call found => (List.mem_append.mp found).elim (kept call) (quiet call)⟩

theorem IngressPullShape.settled {calls : List IngressSingleCall} (shape : IngressPullShape calls) :
    IngressSettled calls := by
  obtain ⟨due, changed, again, _⟩ := shape
  refine ⟨if due then [.notices] else [], .addresses changed :: if again then [.sync] else [], by simp, ?_⟩
  cases again <;> simp

theorem IngressEntryShape.settled {acquiring active : Bool} {calls : List IngressSingleCall}
    (shape : IngressEntryShape acquiring active calls) : IngressSettled calls := by
  cases shape with
  | matched pulled => exact pulled.settled
  | regular pulled => exact pulled.settled.after [.sync]
  | acquiring first second _ _ pulled =>
    rw [List.append_assoc]
    exact (pulled.settled.after _).then (by cases second <;> simp)

theorem IngressReceiveShape.settled {acquiring active : Bool} {eff : time.Instant} {frame : Slice U8}
    {calls : List IngressSingleCall} (shape : IngressReceiveShape eff acquiring active (some frame) calls) :
    IngressSettled calls := by
  cases shape with
  | frame _ swept pulled => exact (pulled.settled.after _).then (by simp)

private theorem IngressPullShape.delivered {calls : List IngressSingleCall} (shape : IngressPullShape calls) :
    calls.flatMap IngressSingleCall.delivered = [] := by
  obtain ⟨due, _, again, _⟩ := shape
  cases due <;> cases again <;> rfl

/-- The frame the device gave is handed to Link once, and nothing else is. -/
theorem IngressEntryShape.delivered {acquiring active : Bool} {calls : List IngressSingleCall}
    (shape : IngressEntryShape acquiring active calls) : calls.flatMap IngressSingleCall.delivered = [] := by
  cases shape with
  | matched pulled => exact pulled.delivered
  | regular pulled => simpa [IngressSingleCall.delivered] using pulled.delivered
  | acquiring first second _ _ pulled =>
    cases first <;> cases second <;> simpa [IngressSingleCall.delivered] using pulled.delivered

theorem IngressReceiveShape.delivered {acquiring active : Bool} {eff : time.Instant} {frame : Option (Slice U8)}
    {calls : List IngressSingleCall} (shape : IngressReceiveShape eff acquiring active frame calls) :
    calls.flatMap IngressSingleCall.delivered = frame.toList := by
  cases shape with
  | empty => rfl
  | frame _ _ pulled => cases acquiring <;> simpa [IngressSingleCall.delivered] using pulled.delivered

variable {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr : Type}
local notation "State" => EgressState R MB D TM UM TE UE B G C O U P Rows Addr
local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
variable {driver : device.Device D}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}

private theorem pull_calls {s final : iface.InterfaceOf R MB} {dev : D} {before after : Socks} {quiet : Bool}
    (run : iface.InterfaceOf.pull_phase tcp udp s before = ok (quiet, final, after)) :
    ∃ calls, IngressPullShape calls ∧ IngressSingleCalls driver tcp udp ⟨s, dev, before⟩ calls ⟨final, dev, after⟩ := by
  obtain ⟨lower, notified, changed, pulled, link, transport, refreshed, fields, _, sync⟩ :=
    pull_phase_transport_steps tcp udp run
  have middle : IngressSingleCalls driver tcp udp ⟨{ s with stack := lower }, dev, notified⟩
      [.transports, .addresses changed] ⟨final, dev, pulled⟩ := by
    have last := IngressSingleCall.Ran.addresses (driver := driver) (tcp := tcp) (udp := udp)
      (s := ⟨{ s with stack := lower }, dev, pulled⟩) refreshed
    rw [show ({ s with stack := final.stack } : iface.InterfaceOf R MB) = final from fields.symm] at last
    exact .call (.transports (s := ⟨{ s with stack := lower }, dev, notified⟩) transport) last.calls
  obtain ⟨again, cause, synced⟩ : ∃ again : Bool, (again = true → changed = true) ∧
      IngressSingleCalls driver tcp udp ⟨final, dev, pulled⟩ (if again then [.sync] else []) ⟨final, dev, after⟩ := by
    cases sync with
    | unchanged | current _ => exact ⟨false, nofun, .done _⟩
    | changed _ ran => exact ⟨true, fun _ => rfl, (IngressSingleCall.Ran.sync (s := ⟨final, dev, pulled⟩) ran).calls⟩
  by_cases due : (s.stack.link.owed_up_len > 0#usize || s.stack.last_now ≥ s.stack.link_due) = true
  · rw [ite_eq_left due] at link
    exact ⟨_, .mk true changed again cause,
      ((IngressSingleCall.Ran.notices (s := ⟨s, dev, before⟩) due link).calls.append middle).append synced⟩
  · rw [ite_eq_right due] at link
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj link
    exact ⟨_, .mk false changed again cause, ((IngressSingleCalls.done _).append middle).append synced⟩

private theorem prepare_calls {s : iface.InterfaceOf R MB} {dev : D} {before after : Socks} {active : Bool}
    (run : iface.InterfaceOf.prepare_sockets_bootstrap tcp udp s before = ok (active, after)) :
    ∃ needs : Bool, IngressSingleCalls driver tcp udp ⟨s, dev, before⟩
      ((if needs then [.sync] else []) ++ [.mark active]) ⟨s, dev, after⟩ := by
  unfold iface.InterfaceOf.prepare_sockets_bootstrap at run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨needs, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨synced, sync, refresh⟩ := Library.bind_ok_inv run
  have last := (IngressSingleCall.Ran.mark (driver := driver) (s := ⟨s, dev, synced⟩) refresh).calls
  cases needs with
  | true => exact ⟨true, (IngressSingleCall.Ran.sync (s := ⟨s, dev, before⟩) sync).calls.append last⟩
  | false => obtain rfl := Library.ok_inj sync; exact ⟨false, (IngressSingleCalls.done _).append last⟩

private theorem entry_calls {cfg ready : iface.InterfaceOf R MB} {dev : D} {before waiting : Socks}
    {acquiring active : Bool} (entry : IngressSingleEntry tcp udp cfg before acquiring active ready waiting) :
    ∃ calls, IngressEntryShape acquiring active calls ∧
      IngressSingleCalls driver tcp udp ⟨cfg, dev, before⟩ calls ⟨ready, dev, waiting⟩ := by
  cases entry with
  | matched _ pull => obtain ⟨_, shape, ran⟩ := pull_calls pull; exact ⟨_, .matched shape, ran⟩
  | regular _ _ sync pull =>
    obtain ⟨_, shape, ran⟩ := pull_calls pull
    exact ⟨_, .regular shape, .call (.sync (s := ⟨cfg, dev, before⟩) sync) ran⟩
  | @acquiring _ firstActive _ _ _ _ _ _ _ prepare pull again =>
    obtain ⟨first, one⟩ := prepare_calls (driver := driver) (dev := dev) prepare
    obtain ⟨_, shape, ran⟩ := pull_calls (driver := driver) (dev := dev) pull
    obtain ⟨second, two⟩ := prepare_calls (driver := driver) (dev := dev) again
    refine ⟨_, .acquiring first second firstActive active shape, ?_⟩
    simpa only [List.append_assoc] using (one.append ran).append two

private theorem receive_calls {ready out : State} {acquiring active : Bool} {eff : time.Instant}
    {frame : Option (Slice U8)} {answer : iface.PollIngressSingleResult}
    (run : IngressSingleReceive driver tcp udp acquiring active eff ready frame answer out) :
    ∃ calls, IngressReceiveShape eff acquiring active frame calls ∧
      IngressSingleCalls driver tcp udp ready calls out := by
  obtain ⟨s, dev, waiting⟩ := ready
  cases run with
  | empty receive _ finish _ =>
    exact ⟨_, .empty _ _, .call (.receive receive) (.call (.finish finish) (IngressSingleCall.Ran.keep ..).calls)⟩
  | @frame _ dev₁ dev₂ entered delivered cleared _ arrived _ _ _ swept _ _ receive _ enter deliver leave release pull
      finish _ =>
    obtain ⟨_, shape, pulled⟩ := pull_calls (driver := driver) (dev := dev₂) pull
    have taken := (IngressSingleCall.Ran.receive (tcp := tcp) (udp := udp) receive).calls
    have handed := (IngressSingleCall.Ran.deliver (driver := driver)
      (s := ⟨{ s with stack := entered }, dev₁, waiting⟩) deliver).calls
    have freed := (IngressSingleCall.Ran.release (tcp := tcp) (udp := udp)
      (s := ⟨{ s with stack := cleared }, dev₁, arrived⟩) release).calls
    have settled := (IngressSingleCall.Ran.finish (driver := driver) (s := ⟨_, dev₂, _⟩) finish).calls
    refine ⟨_, .frame _ swept shape, ?_⟩
    cases acquiring with
    | true =>
      have on := (IngressSingleCall.Ran.acquiring (driver := driver) (tcp := tcp) (udp := udp)
        (s := ⟨s, dev₁, waiting⟩) enter).calls
      have off := (IngressSingleCall.Ran.acquiring (driver := driver) (tcp := tcp) (udp := udp)
        (s := ⟨{ s with stack := delivered }, dev₁, arrived⟩) leave).calls
      exact (((((taken.append on).append handed).append off).append freed).append pulled).append settled
    | false =>
      obtain rfl := Library.ok_inj enter
      obtain rfl := Library.ok_inj leave
      exact (((((taken.append (.done _)).append handed).append (.done _)).append freed).append pulled).append settled

/-- The calls of one run. `entry` ends at the state with which the device is asked,
whether or not it has a frame. -/
theorem IngressSingleRun.calls {start ready out : State} {timestamp eff : time.Instant}
    {timed cfg : iface.InterfaceOf R MB} {acquiring active : Bool} {frame : Option (Slice U8)}
    {answer : iface.PollIngressSingleResult}
    (run : IngressSingleRun driver tcp udp timestamp start eff timed cfg acquiring active ready frame answer out) :
    ∃ entry rest, IngressEntryShape acquiring active entry ∧ IngressReceiveShape eff acquiring active frame rest ∧
      (IngressSingleCall.clock timestamp eff).Ran driver tcp udp start
        { start with ifaceState := timed, sockets := clockedSockets start.sockets timed.stack.last_now } ∧
      IngressSingleCalls driver tcp udp
        { start with ifaceState := timed, sockets := clockedSockets start.sockets timed.stack.last_now }
        (if timed.changed then [.configure] else [])
        { start with ifaceState := cfg, sockets := clockedSockets start.sockets timed.stack.last_now } ∧
      IngressSingleCalls driver tcp udp
        { start with ifaceState := cfg, sockets := clockedSockets start.sockets timed.stack.last_now } entry ready ∧
      IngressSingleCalls driver tcp udp ready rest out := by
  obtain ⟨advance, routes, entered, device, receive⟩ := run
  obtain ⟨ready, dev, waiting⟩ := ready
  dsimp only at entered device
  subst device
  obtain ⟨entry, shape, ran⟩ := entry_calls (driver := driver) (dev := start.dev) entered
  obtain ⟨rest, tail, last⟩ := receive_calls receive
  refine ⟨entry, rest, shape, tail, .clock advance, ?_, ran, last⟩
  cases marked : timed.changed with
  | true =>
    rw [marked] at routes
    exact (IngressSingleCall.Ran.configure
      (s := { start with ifaceState := timed, sockets := clockedSockets start.sockets timed.stack.last_now })
      marked routes).calls
  | false => rw [marked] at routes; obtain rfl := Library.ok_inj routes; exact .done _

#print axioms IngressSingleRun.calls

end StackGlue.Poll
