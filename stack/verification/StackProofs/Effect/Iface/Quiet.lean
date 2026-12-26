import FictionetStack.Groups.iface_egress_InterfaceOf_quiet
import IpLayer.Top.Ready
import Library
import StackProofs.Effect.Stack.LastNow
import StackProofs.Effect.Stack.LinkTook
import StackProofs.Effect.Tx.Lookups
import StackProofs.Effect.Tx.Memory

/-! # `InterfaceOf::quiet`, the one place proofs read it

The egress first checks for work ready now. Otherwise lookups put off have their turn,
and IP and the sockets are told that they may ask again. -/

open Aeneas Aeneas.Std Result fictionet_stack

set_option autoImplicit false

namespace StackEffect

variable {R MB : Usize}

/-- The layers below the sockets have something to do now: IP owes a message that it can offer at the clock of the
stack, or Link owes IP a notice. -/
def owesNow (s : Stack R MB) : Bool := IpEffect.ipReady s.ip s.last_now || decide (s.link.owed_up_len > 0#usize)

theorem owesNow_empty {s : Stack R MB} (empty : s.ip.host.icmp.len = 0#usize) (up : s.link.owed_up_len = 0#usize) :
    owesNow s = false := by
  simp [owesNow, IpEffect.ipReady_empty (by rw [empty]; rfl), up]

variable {UM UE U P Rows Addr : Type}

/-- The egress goes on at the end of its output: a layer below has something to do now, or UDP was asked for
a datagram, gave none and still wants a poll now. -/
def goesOn (udp : sockets.UdpMemory UM UE U P Rows Addr) (s : Stack R MB) (u : fictionet_layer_udp.Udp UM U P Rows Addr)
    (asked : Bool) : Result Bool :=
  if owesNow s then ok true
  else if asked then do
    let wake ← fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.wake
      udp.fictionet_layer_udpmemoryMemoryInst u
    ok (wake = 0#u64)
  else ok false

variable {udp : sockets.UdpMemory UM UE U P Rows Addr} {u : fictionet_layer_udp.Udp UM U P Rows Addr}

/-- It goes on for one of the two reasons. -/
theorem goesOn_true {s : Stack R MB} {asked : Bool} (on : goesOn udp s u asked = ok true) :
    owesNow s = true ∨ asked = true ∧
      fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.wake
        udp.fictionet_layer_udpmemoryMemoryInst u = ok 0#u64 := by
  unfold goesOn at on
  split at on
  · exact .inl ‹_›
  · split at on
    · obtain ⟨wake, run, zero⟩ := Library.bind_ok_inv on
      obtain rfl : wake = 0#u64 := by simpa using Library.ok_inj zero
      exact .inr ⟨‹_›, run⟩
    · cases Library.ok_inj on

/-- It ends when neither holds. -/
theorem goesOn_false {s : Stack R MB} {asked : Bool} (off : goesOn udp s u asked = ok false) :
    owesNow s = false ∧ (asked = true →
      fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.wake
        udp.fictionet_layer_udpmemoryMemoryInst u ≠ ok 0#u64) := by
  unfold goesOn at off
  split at off
  · cases Library.ok_inj off
  · refine ⟨Bool.eq_false_iff.mpr ‹_›, ?_⟩
    rintro rfl now
    simp [now] at off

/-- It ends when the layers below have nothing to do now and UDP's next poll is later. -/
theorem goesOn_later {s : Stack R MB} {asked : Bool} {wake : U64} (none_ : owesNow s = false)
    (run : fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.wake
      udp.fictionet_layer_udpmemoryMemoryInst u = ok wake) (later : wake ≠ 0#u64) : goesOn udp s u asked = ok false := by
  unfold goesOn
  cases asked <;> simp [none_, run, later]

variable {TM TE B G C O : Type} {tcp : sockets.TcpMemory TM TE B G C O}
  {set set' : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr} {s s' : iface.InterfaceOf R MB}

/-- What IP and the sockets are told when the link took something itself. -/
abbrev linkTook (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr) (s : Stack R MB)
    (set : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr) :=
  Stack.link_took (sockets.SocketSet.Insts.Fictionet_stackUpper tcp udp) s set

/-- Resume for work ready now, give put-off lookups their turn, or finish egress. -/
theorem quiet_eq (asked changed : Bool) :
    iface.egress.InterfaceOf.quiet tcp udp s set asked changed = (do
      let resume ← goesOn udp s.stack set.udp.udp asked
      if resume then ok ((true, true), s, set)
      else if s.stack.lookups = .PutOff then
        linkTook tcp udp { s.stack with lookups := .Now } set >>=
          fun ⟨stack, out⟩ => ok ((true, true), { s with stack }, out)
      else ok ((changed, false), { s with stack := { s.stack with lookups := .Last } }, set)) := by
  unfold iface.egress.InterfaceOf.quiet goesOn owesNow
  simp only [last_now_eq, IpEffect.ip_ready_effect, Std.bind_ok, Tx.lookups_next_eq, uncurry_apply_pair]
  cases IpEffect.ipReady s.stack.ip s.stack.last_now with
  | true => simp
  | false =>
    by_cases up : s.stack.link.owed_up_len > 0#usize
    · simp [up]
    · simp only [Bool.false_or, up, decide_false, Bool.false_eq_true, ↓reduceIte]
      cases asked
      · simp only [Bool.false_eq_true, ↓reduceIte, Std.bind_ok, uncurry_apply_pair]
        by_cases off : s.stack.lookups = .PutOff
        · simp [off]
          exact congrArg (Std.bind _) (funext fun ⟨_, _⟩ => rfl)
        · simp [off]
      · simp only [↓reduceIte, Std.bind_ok, Std.bind_assoc, uncurry_apply_pair]
        refine congrArg (Std.bind _) (funext fun wake => ?_)
        by_cases ready : wake = 0#u64
        · simp [ready]
        · by_cases off : s.stack.lookups = .PutOff
          · simp [ready, off]
            exact congrArg (Std.bind _) (funext fun ⟨_, _⟩ => rfl)
          · simp [ready, off]

/-- When nothing else is ready, lookups put off have their turn. -/
theorem quiet_put_off {asked : Bool} (off : s.stack.lookups = .PutOff)
    (idle : goesOn udp s.stack set.udp.udp asked = ok false) (changed : Bool) :
    iface.egress.InterfaceOf.quiet tcp udp s set asked changed = (do
      let (stack, set) ← linkTook tcp udp { s.stack with lookups := .Now } set
      ok ((true, true), { s with stack }, set)) := by
  rw [quiet_eq, idle, Std.bind_ok]
  simp only [Bool.false_eq_true, off, ↓reduceIte]
  exact congrArg (Std.bind _) (funext fun ⟨_, _⟩ => rfl)

/-- With nothing to go on for and the lookups' last turn over, the egress ends as it is. -/
theorem quiet_last {asked : Bool} (last : s.stack.lookups = .Last)
    (idle : goesOn udp s.stack set.udp.udp asked = ok false) (changed : Bool) :
    iface.egress.InterfaceOf.quiet tcp udp s set asked changed = ok ((changed, false), s, set) := by
  have same : { s with stack := { s.stack with lookups := .Last } } = s := by rw [← last]
  rw [quiet_eq, idle, Std.bind_ok, same]
  simp [last]

/-- `quiet_last` when UDP was not asked. -/
theorem quiet_unasked (last : s.stack.lookups = .Last) (owes : owesNow s.stack = false) (changed : Bool) :
    iface.egress.InterfaceOf.quiet tcp udp s set false changed = ok ((changed, false), s, set) :=
  quiet_last last (by simp [goesOn, owes]) changed

/-- The outcome of a returned quiet call. -/
theorem quiet_ran {asked changed : Bool} {answer : Bool × Bool}
    (ran : iface.egress.InterfaceOf.quiet tcp udp s set asked changed = ok (answer, s', set')) :
    (goesOn udp s.stack set.udp.udp asked = ok true ∧
      answer = (true, true) ∧ s' = s ∧ set' = set) ∨
    (goesOn udp s.stack set.udp.udp asked = ok false ∧ s.stack.lookups = .PutOff ∧
      ∃ stack, linkTook tcp udp { s.stack with lookups := .Now } set = ok (stack, set') ∧
        answer = (true, true) ∧ s' = { s with stack }) ∨
    (goesOn udp s.stack set.udp.udp asked = ok false ∧ s.stack.lookups ≠ .PutOff ∧
      answer = (changed, false) ∧ s' = { s with stack := { s.stack with lookups := .Last } } ∧ set' = set) := by
  rw [quiet_eq] at ran
  obtain ⟨resume, on, ran⟩ := Library.bind_ok_inv ran
  cases resume
  · by_cases off : s.stack.lookups = .PutOff
    · simp only [Bool.false_eq_true, ↓reduceIte, off] at ran
      obtain ⟨⟨stack, _⟩, took, ran⟩ := Library.bind_ok_inv ran
      cases Library.ok_inj ran
      exact .inr (.inl ⟨on, off, stack, took, rfl, rfl⟩)
    · simp only [Bool.false_eq_true, ↓reduceIte, off] at ran
      cases Library.ok_inj ran
      exact .inr (.inr ⟨on, off, rfl, rfl, rfl⟩)
  · cases Library.ok_inj ran
    exact .inl ⟨on, rfl, rfl, rfl⟩

end StackEffect
