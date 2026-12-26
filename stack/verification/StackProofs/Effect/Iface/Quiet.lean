import FictionetStack.Groups.iface_egress_InterfaceOf_quiet
import IpLayer.Top.Ready
import Library
import StackProofs.Effect.Stack.LastNow
import StackProofs.Effect.Stack.LinkTook
import StackProofs.Effect.Tx.Lookups
import StackProofs.Effect.Tx.Memory

/-! # `InterfaceOf::quiet`, the one place proofs read it

It changes the turn of the lookups (`Stack.lookups`) and nothing else of the interface, unless lookups were put off: then
IP and the sockets are told that they may ask again (`linkTook`). -/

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

/-- Lookups put off have their turn, and what waits for them is asked for again. -/
theorem quiet_put_off (off : s.stack.lookups = .PutOff) (asked changed : Bool) :
    iface.egress.InterfaceOf.quiet tcp udp s set asked changed = (do
      let (stack, set) ← linkTook tcp udp { s.stack with lookups := .Now } set
      ok ((true, true), { s with stack }, set)) := by
  unfold iface.egress.InterfaceOf.quiet
  simp only [Tx.lookups_next_eq, off, bind_ok, decide_true, ↓reduceIte, uncurry_apply_pair]

/-- With none put off the layers decide, and of the interface only the turn of the lookups changes. -/
theorem quiet_eq (off : s.stack.lookups ≠ .PutOff) (asked changed : Bool) :
    iface.egress.InterfaceOf.quiet tcp udp s set asked changed = (do
      let resume ← goesOn udp s.stack set.udp.udp asked
      ok ((changed || resume, resume), { s with stack := { s.stack with lookups := .Last } }, set)) := by
  unfold iface.egress.InterfaceOf.quiet goesOn owesNow
  simp only [Tx.lookups_next_eq, off, bind_ok, decide_false, Bool.false_eq_true, ↓reduceIte, uncurry_apply_pair,
    last_now_eq, IpEffect.ip_ready_effect]
  cases IpEffect.ipReady s.stack.ip s.stack.last_now <;> cases asked <;>
    by_cases up : s.stack.link.owed_up_len > 0#usize <;> simp [up, Std.bind_assoc]

/-- With UDP not asked, the layers below decide. -/
theorem quiet_unasked (off : s.stack.lookups ≠ .PutOff) (changed : Bool) :
    iface.egress.InterfaceOf.quiet tcp udp s set false changed =
      ok ((changed || owesNow s.stack, owesNow s.stack), { s with stack := { s.stack with lookups := .Last } }, set) := by
  rw [quiet_eq off]
  unfold goesOn
  cases owesNow s.stack <;> simp

/-- What a run did: it told the layers above to ask again for the lookups put off, or it left the sockets alone. -/
theorem quiet_ran {asked changed : Bool} {answer : Bool × Bool}
    (ran : iface.egress.InterfaceOf.quiet tcp udp s set asked changed = ok (answer, s', set')) :
    (∃ stack, linkTook tcp udp { s.stack with lookups := .Now } set = ok (stack, set') ∧
      answer = (true, true) ∧ s' = { s with stack }) ∨
    ∃ resume, goesOn udp s.stack set.udp.udp asked = ok resume ∧ answer = (changed || resume, resume) ∧
      s' = { s with stack := { s.stack with lookups := .Last } } ∧ set' = set := by
  by_cases off : s.stack.lookups = .PutOff
  · rw [quiet_put_off off] at ran
    obtain ⟨⟨stack, _⟩, took, ran⟩ := Library.bind_ok_inv ran
    cases Library.ok_inj ran
    exact .inl ⟨stack, took, rfl, rfl⟩
  · rw [quiet_eq off] at ran
    obtain ⟨resume, on, ran⟩ := Library.bind_ok_inv ran
    cases Library.ok_inj ran
    exact .inr ⟨resume, on, rfl, rfl, rfl⟩

end StackEffect
