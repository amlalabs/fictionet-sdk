import IpLayer.Top.Join.Retries
import StackProofs.Effect.Iface.Full
import StackProofs.Effect.Iface.Quiet
import StackProofs.Effect.Sockets.Unblocked
import StackProofs.Top.Glue.PollEgressState

/-! # How a phase of the egress loop ends

`settle` runs the call that the loop returns with. What it does to the state is `EgressEnd.settle_ran`. -/

open Aeneas Aeneas.Std Result
open _root_.Ip.Calls (IpMemory)
open fictionet_stack

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

/-- The device took no frame, the poll had taken in as many packets of the host itself as it may, the layers below had
nothing to send after a transport asked for them, or the transports had nothing more to send, with UDP asked or not. -/
inductive EgressEnd where
  | full
  | spent
  | again
  | quiet (asked : Bool)

variable {im : IpMemory} {D TM UM TE UE B G C O U P Rows Addr : Type}

local notation "State" => EgressState lm im D TM UM TE UE B G C O U P Rows Addr

/-- The last call of the phase. It answers whether anything changed and whether there is another phase. -/
def EgressEnd.settle (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (s : State) (marked : Bool) : EgressEnd → Result ((Bool × Bool) × State)
  | .full => do
    let ended ← iface.egress.InterfaceOf.full lm.mem im.mem tcp udp s.ifaceState s.sockets marked
    ok (ended.1, { s with ifaceState := ended.2.1, sockets := ended.2.2 })
  | .spent => do
    let quiet ← iface.egress.InterfaceOf.quiet lm.mem im.mem tcp udp s.ifaceState s.sockets false marked
    if quiet.1.2 then ok ((true, true), { s with ifaceState := quiet.2.1, sockets := quiet.2.2 }) else
      let ended ← iface.egress.InterfaceOf.full lm.mem im.mem tcp udp quiet.2.1 quiet.2.2 marked
      ok (ended.1, { s with ifaceState := ended.2.1, sockets := ended.2.2 })
  | .again => ok ((true, true), s)
  | .quiet asked => do
    let ended ← iface.egress.InterfaceOf.quiet lm.mem im.mem tcp udp s.ifaceState s.sockets asked marked
    ok (ended.1, { s with ifaceState := ended.2.1, sockets := ended.2.2 })

variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}

/-- The lookups are as they were, or they come last again where none was put off. Or they have their turn, and IP and the
sockets are told that they may send. -/
inductive LookupsTurn (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (s : State) : State → Prop
  | turn (lookups : Lookups)
      (stays : lookups = s.ifaceState.stack.lookups ∨ ¬ StackEffect.Tx.putOff s.ifaceState.stack.lookups ∧ lookups = .Last) :
      LookupsTurn tcp udp s { s with ifaceState := { s.ifaceState with stack := { s.ifaceState.stack with lookups } } }
  | told (lookups : Lookups) {ip set} (off : s.ifaceState.stack.lookups ≠ .Last)
      (heard : fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32LeadingFrameU32SendRefusal.unblocked
        (StackEffect.stackMem im) s.ifaceState.stack.ip = ok ip)
      (above : sockets.SocketSet.Insts.Fictionet_stackUpper.unblocked tcp udp s.sockets = ok set) :
      LookupsTurn tcp udp s
        { s with ifaceState := { s.ifaceState with stack := { s.ifaceState.stack with ip, lookups } }, sockets := set }

variable {s out : EgressState lm im D TM UM TE UE B G C O U P Rows Addr}
variable {marked : Bool} {answer : Bool × Bool} {ended : EgressEnd}

private theorem LookupsTurn.of_took {lookups : Lookups} {stack : stackOn! lm im} {set}
    (off : s.ifaceState.stack.lookups ≠ .Last)
    (took : Stack.link_took lm.mem im.mem (sockets.SocketSet.Insts.Fictionet_stackUpper tcp udp)
      { s.ifaceState.stack with lookups } s.sockets = ok (stack, set)) :
    LookupsTurn tcp udp s { s with ifaceState := { s.ifaceState with stack }, sockets := set } := by
  obtain ⟨_, heard, above, rfl⟩ := StackEffect.link_took_ran took
  exact .told lookups off heard above

/-- Where nothing was due and no phase follows, nothing goes on, and the next poll asks for lookups last. -/
theorem EgressEnd.quiet_stops {asked changed : Bool}
    (run : (EgressEnd.quiet asked).settle tcp udp s marked = ok ((changed, false), out)) :
    StackEffect.goesOn udp s.ifaceState.stack s.sockets.udp.udp asked = ok false ∧ ¬ StackEffect.Tx.putOff s.ifaceState.stack.lookups ∧
      out = { s with ifaceState := { s.ifaceState with stack := { s.ifaceState.stack with lookups := .Last } } } := by
  obtain ⟨⟨_, _, _⟩, ran, run⟩ := Library.bind_ok_inv run
  obtain ⟨-, same, -⟩ | ⟨-, -, _, -, same, -⟩ | ⟨off, on, -, rfl, rfl⟩ := StackEffect.quiet_ran ran
  · subst same; cases Library.ok_inj run
  · subst same; cases Library.ok_inj run
  · cases Library.ok_inj run; exact ⟨off, on, rfl⟩

/-- Where the turns inside the host are spent, the phase ends as a quiet one that goes on, or as a quiet one that
stops and then as at a full device. -/
theorem EgressEnd.spent_ran (run : EgressEnd.spent.settle tcp udp s marked = ok (answer, out)) :
    answer = (true, true) ∧ (EgressEnd.quiet false).settle tcp udp s marked = ok ((true, true), out) ∨
      ∃ left changed, (EgressEnd.quiet false).settle tcp udp s marked = ok ((changed, false), left) ∧
        EgressEnd.full.settle tcp udp left marked = ok (answer, out) := by
  obtain ⟨⟨⟨changed, goes⟩, _, _⟩, ran, run⟩ := Library.bind_ok_inv run
  cases goes with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at run
    exact .inr ⟨{ s with ifaceState := _, sockets := _ }, changed, by simp only [settle, ran, Std.bind_ok], run⟩
  | true =>
    cases Library.ok_inj run
    obtain ⟨-, same, -⟩ | ⟨-, -, _, -, same, -⟩ | ⟨-, -, same, -⟩ := StackEffect.quiet_ran ran <;> cases same <;>
      exact .inl ⟨rfl, by simp only [settle, ran, Std.bind_ok]⟩

/-- Where the turns inside the host are spent and no phase follows, nothing goes on, and only the turn of the lookups
changed around the sockets. -/
theorem EgressEnd.spent_stops {changed : Bool} (run : EgressEnd.spent.settle tcp udp s marked = ok ((changed, false), out)) :
    StackEffect.goesOn udp s.ifaceState.stack s.sockets.udp.udp false = ok false ∧
      out.ifaceState = { s.ifaceState with stack := { s.ifaceState.stack with lookups := .Last } } := by
  obtain ⟨no, -⟩ | ⟨_, _, stops, run⟩ := spent_ran run
  · cases no
  obtain ⟨off, -, rfl⟩ := quiet_stops stops
  obtain ⟨⟨_, _, _⟩, ran, run⟩ := Library.bind_ok_inv run
  cases Library.ok_inj run
  rw [StackEffect.full_eq, StackEffect.lookupsEnd_last rfl, Std.bind_ok] at ran
  obtain ⟨_, -, ran⟩ := Library.bind_ok_inv ran
  cases Library.ok_inj ran
  exact ⟨off, rfl⟩

/-- The phase ends, and a transport still has something to send. -/
def EgressEnd.Holds (ended : EgressEnd) (resume : Bool) : Prop := resume = false ∧ (ended = .full ∨ ended = .spent)

/-- Where the lookups left `mid`, TCP's deadline is to come, or its two calls ran. -/
inductive TextWaits (tcp : sockets.TcpMemory TM TE B G C O) (mid : State) : State → Prop
  | early (early : mid.ifaceState.stack.last_now < mid.sockets.tcp.due_at) : TextWaits tcp mid mid
  | ran {held host} (over : mid.sockets.tcp.due_at ≤ mid.ifaceState.stack.last_now)
      (waits : fictionet_layer_tcp.Tcp.held_text_waits tcp.fictionet_layer_tcpmemoryMemoryInst
        mid.sockets.tcp.host mid.ifaceState.stack.last_now = ok held)
      (timers : fictionet_layer_tcp.Tcp.run_timers tcp.fictionet_layer_tcpmemoryMemoryInst
        held mid.ifaceState.stack.last_now = ok host) :
      TextWaits tcp mid { mid with sockets := { mid.sockets with tcp := { mid.sockets.tcp with host, touched := true } } }

/-- TCP's calls change nothing below the sockets. -/
theorem TextWaits.beside (waits : TextWaits tcp s out) : out.ifaceState = s.ifaceState := by cases waits <;> rfl

/-- At a full device a lookup put off may take its place, the turn of the lookups ends, and TCP's calls that are due run. -/
private theorem EgressEnd.full_ran (run : EgressEnd.full.settle tcp udp s marked = ok (answer, out)) :
    answer = (marked, false) ∧ ∃ stack mid, StackEffect.Tx.PlaceTaken s.ifaceState.stack stack ∧
      LookupsTurn tcp udp { s with ifaceState := { s.ifaceState with stack } } mid ∧
      (s.ifaceState.stack.lookups = .Last → mid = s) ∧ TextWaits tcp mid out := by
  obtain ⟨⟨_, _, last⟩, ran, run⟩ := Library.bind_ok_inv run
  cases Library.ok_inj run
  rw [StackEffect.full_eq] at ran
  obtain ⟨⟨stack, set⟩, ends, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨_, text, ran⟩ := Library.bind_ok_inv ran
  cases Library.ok_inj ran
  have waits : TextWaits tcp { s with ifaceState := { s.ifaceState with stack }, sockets := set }
      { s with ifaceState := { s.ifaceState with stack }, sockets := last } := by
    obtain ⟨early, rfl⟩ | ⟨over, _, _, held, timers, rfl⟩ := StackEffect.heldTextWaits_cases text
    · exact .early early
    · exact .ran over held timers
  unfold StackEffect.lookupsEnd at ends
  split at ends
  · cases Library.ok_inj ends
    exact ⟨rfl, _, _, .none, .turn _ (.inl rfl), fun _ => rfl, waits⟩
  · rename_i off
    obtain ⟨_, took, told⟩ := Library.bind_ok_inv ends
    have taken := StackEffect.Tx.takePlace_ran took
    exact ⟨rfl, _, _, taken, .of_took (by rw [taken.frame]; exact off) told, fun none_ => absurd none_ off, waits⟩

/-- At a full device a lookup put off may take its place. Then the lookups have their turn. Where a transport still has
something to send, TCP's two calls follow, unless TCP's deadline is to come. -/
theorem EgressEnd.settle_ran (run : ended.settle tcp udp s marked = ok (answer, out)) :
    ∃ stack mid, StackEffect.Tx.PlaceTaken s.ifaceState.stack stack ∧ (ended ≠ .full → stack = s.ifaceState.stack) ∧
      LookupsTurn tcp udp { s with ifaceState := { s.ifaceState with stack } } mid ∧
      (ended.Holds answer.2 ∧ TextWaits tcp mid out ∨ ¬ ended.Holds answer.2 ∧ out = mid) := by
  have quieted {asked : Bool} {answer : Bool × Bool} {out : State}
      (run : (EgressEnd.quiet asked).settle tcp udp s marked = ok (answer, out)) : LookupsTurn tcp udp s out := by
    obtain ⟨⟨_, _, _⟩, ran, run⟩ := Library.bind_ok_inv run
    cases Library.ok_inj run
    obtain ⟨-, -, rfl, rfl⟩ | ⟨-, off, _, took, -, rfl⟩ | ⟨-, on, -, rfl, rfl⟩ := StackEffect.quiet_ran ran
    exacts [.turn _ (.inl rfl), .of_took (fun last => by rw [last] at off; cases off) took, .turn _ (.inr ⟨on, rfl⟩)]
  cases ended with
  | again => cases Library.ok_inj run; exact ⟨_, _, .none, fun _ => rfl, .turn _ (.inl rfl), .inr ⟨nofun, rfl⟩⟩
  | quiet asked => exact ⟨_, _, .none, fun _ => rfl, quieted run, .inr ⟨fun ⟨_, no⟩ => no.elim nofun nofun, rfl⟩⟩
  | full =>
    obtain ⟨rfl, _, _, taken, turn, -, waits⟩ := full_ran run
    exact ⟨_, _, taken, fun no => absurd rfl no, turn, .inl ⟨⟨rfl, .inl rfl⟩, waits⟩⟩
  | spent =>
    obtain ⟨rfl, goes⟩ | ⟨_, _, stops, run⟩ := spent_ran run
    · exact ⟨_, _, .none, fun _ => rfl, quieted goes, .inr ⟨nofun, rfl⟩⟩
    obtain ⟨rfl, _, _, -, -, same, waits⟩ := full_ran run
    have turn := quieted stops
    obtain ⟨-, -, rfl⟩ := quiet_stops stops
    obtain rfl := same rfl
    exact ⟨_, _, .none, fun _ => rfl, turn, .inl ⟨⟨rfl, .inr rfl⟩, waits⟩⟩

/-- Another phase follows, and then the device was not full, or the phase answers what the rounds marked. -/
theorem EgressEnd.settle_answer (run : ended.settle tcp udp s marked = ok (answer, out)) :
    ended ≠ .full ∧ answer = (true, true) ∨ answer = (marked, false) := by
  cases ended with
  | again => cases Library.ok_inj run; exact .inl ⟨nofun, rfl⟩
  | quiet asked =>
    obtain ⟨⟨_, _, _⟩, ran, run⟩ := Library.bind_ok_inv run
    cases Library.ok_inj run
    obtain ⟨-, same, -⟩ | ⟨-, -, _, -, same, -⟩ | ⟨-, -, same, -⟩ := StackEffect.quiet_ran ran
    · exact .inl ⟨nofun, same⟩
    · exact .inl ⟨nofun, same⟩
    · exact .inr same
  | full => exact .inr (full_ran run).1
  | spent =>
    obtain ⟨same, -⟩ | ⟨_, _, -, run⟩ := spent_ran run
    · exact .inl ⟨nofun, same⟩
    · exact .inr (full_ran run).1

/-- No phase follows one that ended on a full device. -/
theorem EgressEnd.full_stops {changed resume : Bool}
    (run : EgressEnd.full.settle tcp udp s marked = ok ((changed, resume), out)) : resume = false := by
  obtain ⟨no, -⟩ | same := settle_answer run
  · exact absurd rfl no
  · exact (Prod.mk.inj same).2

/-- After rounds with nothing more to send, the phase goes on at once and leaves the state as it is, or nothing goes on. -/
theorem EgressEnd.quiet_goes {asked : Bool} (run : (EgressEnd.quiet asked).settle tcp udp s marked = ok (answer, out)) :
    (answer = (true, true) ∧ out = s) ∨ StackEffect.goesOn udp s.ifaceState.stack s.sockets.udp.udp asked = ok false := by
  obtain ⟨⟨_, _, _⟩, ran, run⟩ := Library.bind_ok_inv run
  cases Library.ok_inj run
  obtain ⟨-, same, rfl, rfl⟩ | ⟨off, -⟩ | ⟨off, -⟩ := StackEffect.quiet_ran ran
  · exact .inl ⟨same, rfl⟩
  · exact .inr off
  · exact .inr off

/-- The interface after the turn of the lookups: IP may have been told that it may send. -/
def LookupsTold (s s' : ifaceOn! lm im) : Prop :=
  ∃ lookups ip, s' = { s with stack := { s.stack with ip, lookups } } ∧
    (ip = s.stack.ip ∨ fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32LeadingFrameU32SendRefusal.unblocked
      (StackEffect.stackMem im) s.stack.ip = ok ip)

theorem LookupsTurn.iface (turn : LookupsTurn tcp udp s out) : LookupsTold s.ifaceState out.ifaceState := by
  cases turn with
  | turn => exact ⟨_, _, rfl, .inl rfl⟩
  | told _ _ heard => exact ⟨_, _, rfl, .inr heard⟩

theorem LookupsTurn.dev (turn : LookupsTurn tcp udp s out) : out.dev = s.dev := by cases turn <;> rfl

theorem LookupsTold.host {s s' : ifaceOn! lm im} (told : LookupsTold s s') :
    s'.stack.ip.host = s.stack.ip.host := by
  obtain ⟨_, _, rfl, rfl | heard⟩ := told
  · rfl
  · rw [IpLayerTop.unblocked_shape heard]

/-- Nothing else happens to the interface. Only at a full device may a lookup put off take its place. -/
theorem EgressEnd.settle_iface (run : ended.settle tcp udp s marked = ok (answer, out)) :
    ∃ stack, StackEffect.Tx.PlaceTaken s.ifaceState.stack stack ∧ (ended ≠ .full → stack = s.ifaceState.stack) ∧
      LookupsTold { s.ifaceState with stack } out.ifaceState := by
  obtain ⟨stack, _, taken, same, turn, ⟨-, waits⟩ | ⟨-, rfl⟩⟩ := settle_ran run
  · exact ⟨stack, taken, same, waits.beside ▸ turn.iface⟩
  · exact ⟨stack, taken, same, turn.iface⟩

/-- Each thing that an end may do to the state keeps `Holds`. -/
structure SettleKeeps (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (Holds : State → Prop) : Prop where
  place : ∀ {s : State} {stack}, StackEffect.Tx.PlaceTaken s.ifaceState.stack stack → Holds s →
    Holds { s with ifaceState := { s.ifaceState with stack } }
  lookups : ∀ {s next : State}, LookupsTurn tcp udp s next → Holds s → Holds next
  textWaits : ∀ {s : State} {host}, fictionet_layer_tcp.Tcp.held_text_waits tcp.fictionet_layer_tcpmemoryMemoryInst
      s.sockets.tcp.host s.ifaceState.stack.last_now = ok host →
    Holds s → Holds { s with sockets := { s.sockets with tcp := { s.sockets.tcp with host } } }
  runTimers : ∀ {s : State} {host}, fictionet_layer_tcp.Tcp.run_timers tcp.fictionet_layer_tcpmemoryMemoryInst
      s.sockets.tcp.host s.ifaceState.stack.last_now = ok host →
    Holds s → Holds { s with sockets := { s.sockets with tcp := { s.sockets.tcp with host, touched := true } } }

/-- Then the end keeps it. -/
theorem EgressEnd.settle_keeps {Holds : State → Prop} (keeps : SettleKeeps tcp udp Holds)
    (run : ended.settle tcp udp s marked = ok (answer, out)) (holds : Holds s) : Holds out := by
  obtain ⟨_, mid, taken, -, turn, last⟩ := settle_ran run
  replace holds := keeps.lookups turn (keeps.place taken holds)
  obtain ⟨-, waits⟩ | ⟨-, rfl⟩ := last
  · cases waits with
    | early => exact holds
    | ran _ held timers => exact (keeps.runTimers · (keeps.textWaits held holds)) timers
  · exact holds

/-- The device is the one the rounds left, and no packet more was taken in inside the host. -/
theorem EgressEnd.settle_beside (run : ended.settle tcp udp s marked = ok (answer, out)) :
    out.dev = s.dev ∧ out.ifaceState.local_turns = s.ifaceState.local_turns :=
  settle_keeps (Holds := fun out => out.dev = s.dev ∧ out.ifaceState.local_turns = s.ifaceState.local_turns) {
    place := fun _ => id
    lookups := fun turn same => by cases turn <;> exact same
    textWaits := fun _ => id
    runTimers := fun _ => id } run ⟨rfl, rfl⟩

end StackGlue.Poll
