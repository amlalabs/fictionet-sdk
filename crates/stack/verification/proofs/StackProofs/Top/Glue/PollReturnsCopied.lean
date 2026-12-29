import StackProofs.Acceptance.OnMemory
import CoreProofs.Lemmas.Loop.For
import StackProofs.Effect.Stack.ConfigureLoops
import StackProofs.Top.Glue.PollStandardStackCopy

/-! # The copy of IP's addresses for the transports returns

Every index the copy reads is below the length of the arrays it reads, whatever they hold. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open _root_.Ip.Calls (IpMemory)

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

variable {im : IpMemory}

private theorem read_at {α : Type} {n : Usize} (a : Array α n) (i : Usize) (inside : i.val < n.val) :
    ∃ x, Array.index_usize a i = ok x :=
  let ⟨x, run, _⟩ := Library.ok_of_spec (Array.index_usize_spec a i (by simpa using inside)); ⟨x, run⟩

private theorem write_at {α : Type} {n : Usize} (a : Array α n) (i : Usize) (x : α) (inside : i.val < n.val) :
    ∃ b, Array.update a i x = ok b :=
  let ⟨b, run, _⟩ := Library.ok_of_spec (Array.update_spec a i x (by simpa using inside)); ⟨b, run⟩

theorem first_addresses_returns (s : stackOn! lm im) : ∃ a, Stack.first_addresses lm.mem im.mem s = ok a := by
  obtain ⟨a, four⟩ := read_at s.ip.host.v4 0#usize (by decide)
  obtain ⟨b, six⟩ := read_at s.ip.host.v6 0#usize (by decide)
  unfold Stack.first_addresses
  simp only [StackEffect.read_held]
  split <;> split <;> simp_all

private theorem all_addresses_loop_returns (stack : stackOn! lm im) (v4 : Array U32 4#usize) (v6 : Array U128 4#usize)
    (at_ : Usize) : ∃ r, Stack.all_addresses_loop lm.mem im.mem stack.ip.host v4 v6 at_ = ok r := by
  generalize left : 4 - at_.val = n
  induction n using Nat.strong_induction_on generalizing v4 v6 at_ with
  | _ n ih =>
  subst left
  rw [Stack.all_addresses_loop.eq_def]
  split
  · rename_i more
    have inside : at_.val < (4#usize : Usize).val := by
      have : at_.val < fictionet_layer_udp.memory.ADDRESSES.val := more
      unfold fictionet_layer_udp.memory.ADDRESSES at this
      exact this
    have four : (4#usize : Usize).val = 4 := rfl
    obtain ⟨one, oneRun⟩ : ∃ a, (if at_ < stack.ip.host.v4_len then do
        let table ← im.mem.coreconvertAsRefSelf_Addresses4SliceCidr4Inst.as_ref stack.ip.host.v4
        let c ← Slice.index_usize table at_; Array.update v4 at_ c.address else ok v4) = ok a := by
      split
      · obtain ⟨c, read⟩ := read_at stack.ip.host.v4 at_ inside
        simp only [StackEffect.read_held, read, Std.bind_ok]; exact write_at _ _ _ inside
      · exact ⟨_, rfl⟩
    obtain ⟨two, twoRun⟩ : ∃ a, (if at_ < stack.ip.host.v6_len then do
        let table ← im.mem.coreconvertAsRefSelf_Addresses6SliceCidr6Inst.as_ref stack.ip.host.v6
        let c ← Slice.index_usize table at_; Array.update v6 at_ c.address else ok v6) = ok a := by
      split
      · obtain ⟨c, read⟩ := read_at stack.ip.host.v6 at_ inside
        simp only [StackEffect.read_held, read, Std.bind_ok]; exact write_at _ _ _ inside
      · exact ⟨_, rfl⟩
    obtain ⟨next, added, nextVal⟩ := Loop.loopIndex_next at_ 4#usize inside
    rw [oneRun, Std.bind_ok, twoRun, Std.bind_ok, added, Std.bind_ok]
    exact ih _ (by omega) _ _ next rfl
  · exact ⟨_, rfl⟩

theorem all_addresses_returns (s : stackOn! lm im) : ∃ a, Stack.all_addresses lm.mem im.mem s = ok a := by
  obtain ⟨⟨_, _⟩, run⟩ := all_addresses_loop_returns s (Array.repeat 4#usize 0#u32)
    (Array.repeat 4#usize 0#u128) 0#usize
  unfold Stack.all_addresses fictionet_layer_ip.Ip.any_ip
  dsimp only
  rw [run, Std.bind_ok]
  exact ⟨_, bind_ok _ _⟩

theorem stack_copied_returns (s : stackOn! lm im) : ∃ s', Stack.copied lm.mem im.mem s = ok s' := by
  obtain ⟨sources, first⟩ := first_addresses_returns { s with generation := s.ip.host.six.changes }
  obtain ⟨_, all⟩ := all_addresses_returns { s with generation := s.ip.host.six.changes, sources }
  obtain ⟨s', run, _⟩ := stack_copied_of_address_reads s _ _ first all
  exact ⟨s', run⟩

theorem stack_sync6_returns (s : stackOn! lm im) : ∃ changed s', Stack.sync6 lm.mem im.mem s = ok (changed, s') := by
  obtain ⟨copied, run⟩ := stack_copied_returns s
  unfold Stack.sync6
  rw [fictionet_layer_ip.Host.configured6, Std.bind_ok]
  split
  · exact ⟨_, _, rfl⟩
  · rw [run, Std.bind_ok]; exact ⟨_, _, rfl⟩

#print axioms stack_sync6_returns

end StackGlue.Poll
