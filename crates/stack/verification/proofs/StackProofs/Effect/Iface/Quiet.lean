import StackProofs.Acceptance.OnMemory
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
open _root_.Ip.Calls (IpMemory)

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackEffect

variable {im : IpMemory}

/-- The layers below the sockets have something to do now: IP owes a message that it can offer at the clock of the
stack, or Link owes IP a notice. -/
def owesNow (s : stackOn! lm im) : Result Bool := do
  let ready ← fictionet_layer_ip.Ip.ready (stackMem im) s.ip s.last_now
  ok (ready || decide (s.link.owed_up_len > 0#usize))

theorem owesNow_of_ready {s : stackOn! lm im} (ready : fictionet_layer_ip.Ip.ready (stackMem im) s.ip s.last_now = ok true) :
    owesNow s = ok true := by
  simp [owesNow, ready]

/-- When they have nothing to do now, neither has. -/
theorem of_owes_nothing {s : stackOn! lm im} (nothing : owesNow s = ok false) :
    fictionet_layer_ip.Ip.ready (stackMem im) s.ip s.last_now = ok false ∧ s.link.owed_up_len = 0#usize := by
  obtain ⟨ready, ran, none_⟩ := Library.bind_ok_inv nothing
  obtain ⟨rfl, up⟩ := Bool.or_eq_false_iff.mp (Library.ok_inj none_)
  exact ⟨ran, UScalar.eq_of_val_eq (by simpa using up)⟩

theorem owesNow_empty {s : stackOn! lm im} (none_ : IpEffect.OwesNone s.ip.host) (up : s.link.owed_up_len = 0#usize) :
    owesNow s = ok false := by
  simp [owesNow, IpEffect.not_ready_empty none_, up]

variable {UM UE U P Rows Addr : Type}

/-- The egress goes on at the end of its output: a layer below has something to do now, or UDP was asked for
a datagram, gave none and still wants a poll now. -/
def goesOn (udp : sockets.UdpMemory UM UE U P Rows Addr) (s : stackOn! lm im) (u : fictionet_layer_udp.Udp UM U P Rows Addr)
    (asked : Bool) : Result Bool := do
  let owes ← owesNow s
  if owes then ok true
  else if asked then do
    let wake ← fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.wake
      udp.fictionet_layer_udpmemoryMemoryInst u
    ok (wake = 0#u64)
  else ok false

variable {udp : sockets.UdpMemory UM UE U P Rows Addr} {u : fictionet_layer_udp.Udp UM U P Rows Addr}

/-- It goes on for one of the two reasons. -/
theorem goesOn_true {s : stackOn! lm im} {asked : Bool} (on : goesOn udp s u asked = ok true) :
    owesNow s = ok true ∨ asked = true ∧
      fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.wake
        udp.fictionet_layer_udpmemoryMemoryInst u = ok 0#u64 := by
  obtain ⟨owes, ran, on⟩ := Library.bind_ok_inv on
  split at on
  · subst ‹owes = true›; exact .inl ran
  · split at on
    · obtain ⟨wake, run, zero⟩ := Library.bind_ok_inv on
      obtain rfl : wake = 0#u64 := by simpa using Library.ok_inj zero
      exact .inr ⟨‹_›, run⟩
    · cases Library.ok_inj on

/-- It ends when neither holds. -/
theorem goesOn_false {s : stackOn! lm im} {asked : Bool} (off : goesOn udp s u asked = ok false) :
    owesNow s = ok false ∧ (asked = true →
      fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.wake
        udp.fictionet_layer_udpmemoryMemoryInst u ≠ ok 0#u64) := by
  obtain ⟨owes, ran, off⟩ := Library.bind_ok_inv off
  split at off
  · cases Library.ok_inj off
  · rename_i none_
    refine ⟨by rw [ran, Bool.eq_false_iff.mpr none_], ?_⟩
    rintro rfl now
    simp [now] at off

/-- It ends when the layers below have nothing to do now and UDP's next poll is later. -/
theorem goesOn_later {s : stackOn! lm im} {asked : Bool} {wake : U64} (none_ : owesNow s = ok false)
    (run : fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.wake
      udp.fictionet_layer_udpmemoryMemoryInst u = ok wake) (later : wake ≠ 0#u64) : goesOn udp s u asked = ok false := by
  unfold goesOn
  cases asked <;> simp [none_, run, later]

variable {TM TE B G C O : Type} {tcp : sockets.TcpMemory TM TE B G C O}
  {set set' : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr} {s s' : ifaceOn! lm im}

/-- What IP and the sockets are told when the link took something itself. -/
abbrev linkTook (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr) (s : stackOn! lm im)
    (set : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr) :=
  Stack.link_took lm.mem im.mem (sockets.SocketSet.Insts.Fictionet_stackUpper tcp udp) s set

/-- Resume for work ready now, give put-off lookups their turn, or finish egress. -/
theorem quiet_eq (asked changed : Bool) :
    iface.egress.InterfaceOf.quiet lm.mem im.mem tcp udp s set asked changed = (do
      let resume ← goesOn udp s.stack set.udp.udp asked
      if resume then ok ((true, true), s, set)
      else if Tx.putOff s.stack.lookups then
        linkTook tcp udp { s.stack with lookups := .Now } set >>=
          fun ⟨stack, out⟩ => ok ((true, true), { s with stack }, out)
      else ok ((changed, false), { s with stack := { s.stack with lookups := .Last } }, set)) := by
  unfold iface.egress.InterfaceOf.quiet goesOn owesNow
  simp only [last_now_eq, Std.bind_ok, Std.bind_assoc, Tx.lookups_next_eq, uncurry_apply_pair]
  refine congrArg (Std.bind _) (funext fun ready => ?_)
  cases ready with
  | true => simp
  | false =>
    by_cases up : s.stack.link.owed_up_len > 0#usize
    · simp [up]
    · simp only [Bool.false_or, up, decide_false, Bool.false_eq_true, ↓reduceIte]
      cases asked
      · simp only [Bool.false_eq_true, ↓reduceIte, Std.bind_ok, uncurry_apply_pair]
        by_cases off : Tx.putOff s.stack.lookups
        · simp [off]
          exact congrArg (Std.bind _) (funext fun ⟨_, _⟩ => rfl)
        · simp [off]
      · simp only [↓reduceIte, Std.bind_ok, Std.bind_assoc, uncurry_apply_pair]
        refine congrArg (Std.bind _) (funext fun wake => ?_)
        by_cases ready : wake = 0#u64
        · simp [ready]
        · by_cases off : Tx.putOff s.stack.lookups
          · simp [ready, off]
            exact congrArg (Std.bind _) (funext fun ⟨_, _⟩ => rfl)
          · simp [ready, off]

/-- With nothing to go on for and the lookups' last turn over, the egress ends as it is. -/
theorem quiet_last {asked : Bool} (last : s.stack.lookups = .Last)
    (idle : goesOn udp s.stack set.udp.udp asked = ok false) (changed : Bool) :
    iface.egress.InterfaceOf.quiet lm.mem im.mem tcp udp s set asked changed = ok ((changed, false), s, set) := by
  have same : { s with stack := { s.stack with lookups := .Last } } = s := by rw [← last]
  rw [quiet_eq, idle, Std.bind_ok, same]
  simp [last, Tx.putOff]

/-- `quiet_last` when UDP was not asked. -/
theorem quiet_unasked (last : s.stack.lookups = .Last) (owes : owesNow s.stack = ok false) (changed : Bool) :
    iface.egress.InterfaceOf.quiet lm.mem im.mem tcp udp s set false changed = ok ((changed, false), s, set) :=
  quiet_last last (by simp [goesOn, owes]) changed

/-- The outcome of a returned quiet call. -/
theorem quiet_ran {asked changed : Bool} {answer : Bool × Bool}
    (ran : iface.egress.InterfaceOf.quiet lm.mem im.mem tcp udp s set asked changed = ok (answer, s', set')) :
    (goesOn udp s.stack set.udp.udp asked = ok true ∧
      answer = (true, true) ∧ s' = s ∧ set' = set) ∨
    (goesOn udp s.stack set.udp.udp asked = ok false ∧ Tx.putOff s.stack.lookups ∧
      ∃ stack, linkTook tcp udp { s.stack with lookups := .Now } set = ok (stack, set') ∧
        answer = (true, true) ∧ s' = { s with stack }) ∨
    (goesOn udp s.stack set.udp.udp asked = ok false ∧ ¬ Tx.putOff s.stack.lookups ∧
      answer = (changed, false) ∧ s' = { s with stack := { s.stack with lookups := .Last } } ∧ set' = set) := by
  rw [quiet_eq] at ran
  obtain ⟨resume, on, ran⟩ := Library.bind_ok_inv ran
  cases resume
  · by_cases off : Tx.putOff s.stack.lookups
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
