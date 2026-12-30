import StackProofs.Top.Glue.PollUntold
import StackProofs.Top.Glue.TurnsBackKept

/-! # A datagram that UDP put off does not stay inside the host

It is for another host, or, over IPv6, the host still tests the source it names (`DatagramLeaves`). It was so when UDP put it off,
and nothing that decides it has changed since. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_core.addresses fictionet_stack
open _root_.Ip.Calls (IpMemory)
open IpLayerTop
open StackEffect.Tx (ipMem)

set_option autoImplicit false

namespace StackGlue.Poll

variable {lm : _root_.Link.Calls.LinkMemory}

variable {im : IpMemory} {start a b : stackOn! lm im} {source destination : Address}

/-- An IPv6 address of the interface that the host does not hold yet. -/
def UnderTest (a : stackOn! lm im) (own : U128) : Prop :=
  ∀ view, IpReads (ipMem im) a.ip view → view.holds6 own = false ∧ ∃ addr ∈ view.addresses6.configured, addr.address = own

/-- `Stack::turns_back` says that the destination is not the host's, or over IPv6 a source that the datagram names is under test. -/
def LeavesHost (a : stackOn! lm im) (source destination : Address) : Prop :=
  tx.Stack.turns_back lm.mem im.mem a destination = ok false ∨
    (∃ octets, destination = .V6 octets) ∧ ∀ own : U128, source = .V6 (core.num.U128.to_be_bytes own) → own ≠ 0#u128 → UnderTest a
        own

/-- A state of the stack where IP reads its routes at the stack's clock. -/
structure LeavesAt (start : stackOn! lm im) (source destination : Address) : Prop where
  ip : ∃ c₀ e4₀ g4 g6 six₀ ctor l h, IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor start.ip l h
  routes : IpRoutesNow start
  leaves : LeavesHost start source destination

def DatagramLeaves (a : stackOn! lm im) (source destination : Address) : Prop :=
  ∃ start : stackOn! lm im, LeavesAt start source destination ∧ HopsKept start.ip a.ip ∧ a.last_now = start.last_now ∧
    a.link.medium = start.link.medium

theorem LeavesAt.since (at_ : LeavesAt start source destination) (untold : Untold start a) : DatagramLeaves a source destination :=
  ⟨start, at_, untold.ip, untold.clock, untold.link.medium⟩

theorem DatagramLeaves.untold (leaves : DatagramLeaves a source destination) (untold : Untold a b) :
    DatagramLeaves b source destination :=
  have ⟨start, at_, hops, clock, medium⟩ := leaves
  ⟨start, at_, hops.trans untold.ip, untold.clock.trans clock, untold.link.medium.trans medium⟩

/-- So it is now. -/
theorem DatagramLeaves.now {c₀ e4₀ g4 g6 six₀ ctor l h} (leaves : DatagramLeaves a source destination)
    (after : IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor a.ip l h) (routes : IpRoutesNow a) : LeavesHost a source destination := by
  obtain ⟨start, ⟨⟨_, _, _, _, _, _, _, _, before⟩, old, leaves⟩, hops, clock, medium⟩ := leaves
  refine leaves.imp (turns_back_kept before after old routes clock hops medium _).trans
    (.imp_right fun test own is named view reads => ?_)
  obtain ⟨was, read⟩ := IpReads.exists StackDriven.ipMem_laws start.ip
  obtain ⟨_, reads', kept⟩ := hops was read
  cases reads'.unique reads
  have same : view.addresses6 = was.addresses6 := by rw [kept]
  simpa only [IpAdmissionView.holds6, same] using test own is named was read

#print axioms DatagramLeaves.now

end StackGlue.Poll
