import FictionetStack.Groups.iface_egress_InterfaceOf_quiet
import IpLayer.Top.Ready
import Library
import StackProofs.Effect.Stack.LastNow
import StackProofs.Effect.Tx.Memory

/-! # `InterfaceOf::quiet`, the one place proofs read it -/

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

theorem quiet_eq (s : iface.InterfaceOf R MB) (asked changed : Bool) :
    iface.egress.InterfaceOf.quiet udp s u asked changed = (do
      let resume ← goesOn udp s.stack u asked
      ok (changed || resume, resume)) := by
  unfold iface.egress.InterfaceOf.quiet goesOn owesNow
  rw [last_now_eq, bind_ok, IpEffect.ip_ready_effect, bind_ok]
  cases IpEffect.ipReady s.stack.ip s.stack.last_now <;> simp

/-- With UDP not asked, the layers below decide. -/
theorem quiet_unasked (s : iface.InterfaceOf R MB) (changed : Bool) :
    iface.egress.InterfaceOf.quiet udp s u false changed = ok (changed || owesNow s.stack, owesNow s.stack) := by
  rw [quiet_eq]
  unfold goesOn
  cases owesNow s.stack <;> simp

end StackEffect
