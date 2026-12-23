import StackProofs.Top.Driven.Rel
import StackProofs.Top.Glue.PollNativeIpAdmissionBook

/-! A call decodes at most one Redirect, at one host, and makes one list of checks. So neither a
Redirect of another datagram nor a list with a stage left out fits the call, also where the
returned host would be the same. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip
open StackEffect.Tx (ipMem)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {call : IpCallAt R MB}

/-- A fragment completes one datagram, in one slot of one IP layer. -/
theorem Completes4.one {ip middle other : StackEffect.StackIp R MB} {now : U64}
    {link : fictionet_interface_packets.LinkCast} {packet : Slice U8} {slot place : Usize}
    (first : Completes4 ip middle now link packet slot) (second : Completes4 ip other now link packet place) :
    middle = other ∧ slot = place := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, a1, a2, a3, _, _, a4, a5, a6, a7, _, a8, a9, a10, a11, _, rfl⟩ := first
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, b1, b2, b3, _, _, b4, b5, b6, b7, _, b8, b9, b10, b11, _, rfl⟩ := second
  cases Library.ok_inj (a1.symm.trans b1)
  cases Library.ok_inj (a2.symm.trans b2)
  cases Library.ok_inj (a3.symm.trans b3)
  cases Library.ok_inj (a4.symm.trans b4)
  cases Library.ok_inj (a5.symm.trans b5)
  cases Library.ok_inj (a6.symm.trans b6)
  cases Library.ok_inj (a7.symm.trans b7)
  cases Library.ok_inj (a8.symm.trans b8)
  cases Library.ok_inj (a9.symm.trans b9)
  cases Library.ok_inj (a10.symm.trans b10)
  cases Library.ok_inj (a11.symm.trans b11)
  exact ⟨rfl, rfl⟩

theorem Ready4.one {first second : StackDifftest.StackHost R MB} (one : Ready4 call first) (two : Ready4 call second) :
    first = second := by
  obtain ⟨_, _, settled, a1, settles, _, _, a2, a3⟩ := one
  obtain ⟨_, _, other, b1, again, _, _, b2, b3⟩ := two
  obtain ⟨rfl, rfl⟩ := b1.one a1
  have same : settled = other := by
    rcases settles with ⟨full, run, _⟩ | ⟨free, rfl⟩ <;> rcases again with ⟨full', run', _⟩ | ⟨free', rfl⟩
    · exact Library.ok_inj (run.symm.trans run')
    · exact (free' full).elim
    · exact (free full').elim
    · rfl
  subst same
  cases Library.ok_inj (a2.symm.trans b2)
  exact Library.ok_inj (a3.symm.trans b3)

#print axioms Completes4.one

end StackGlue.Poll
