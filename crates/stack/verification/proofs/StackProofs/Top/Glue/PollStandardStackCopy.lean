import StackProofs.Acceptance.OnMemory
import FictionetStack.Groups.next_config_gen
import LinkLayer.Effect.Decide
import StackProofs.Lemmas.EffectSupport
import StackProofs.Top.Glue.PollConfigGenCount
import FictionetStack.Groups.Stack_copied

open Aeneas Aeneas.Std Result fictionet_stack
open _root_.Ip.Calls (IpMemory)

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

/-- The interface has no address. -/
structure Unaddressed {im : IpMemory} (s : stackOn! lm im) : Prop where
  no4 : s.ip.host.v4_len = 0#usize
  no6 : s.ip.host.v6_len = 0#usize
  off : s.ip.host.config.any_ip = false

/-- With no address the first of each family is 0. -/
theorem first_addresses_empty {im : IpMemory} {s : stackOn! lm im} (empty4 : s.ip.host.v4_len = 0#usize)
    (empty6 : s.ip.host.v6_len = 0#usize) : Stack.first_addresses lm.mem im.mem s = ok (0#u32, 0#u128) := by
  simp [Stack.first_addresses, empty4, empty6]

/-- With no address the list has none. -/
theorem all_addresses_empty {im : IpMemory} (s : stackOn! lm im)
    (empty4 : s.ip.host.v4_len = 0#usize) (empty6 : s.ip.host.v6_len = 0#usize) :
    Stack.all_addresses lm.mem im.mem s = ok { (fictionet_layer_udp.memory.AddressesArrayU324ArrayU1284.NONE) with
      any_ip := s.ip.host.config.any_ip } := by
  have read (idx : Usize) (remaining : Nat) (distance : idx.val + remaining = 4) :
      Stack.all_addresses_loop lm.mem im.mem s.ip.host (Array.repeat 4#usize 0#u32) (Array.repeat 4#usize 0#u128) idx =
        ok (Array.repeat 4#usize 0#u32, Array.repeat 4#usize 0#u128) := by
    induction remaining generalizing idx with
    | zero =>
      rw [Stack.all_addresses_loop]
      have outside : ¬ idx < fictionet_layer_udp.memory.ADDRESSES := by
        rw [fictionet_layer_udp.memory.ADDRESSES]
        change ¬ idx.val < 4
        omega
      simp [outside]
    | succ n ih =>
      have inside : idx < fictionet_layer_udp.memory.ADDRESSES := by
        rw [fictionet_layer_udp.memory.ADDRESSES]
        change idx.val < 4
        omega
      obtain ⟨next, run, value⟩ := StackDifftest.ok_of_spec
        (Usize.add_spec (x := idx) (y := 1#usize) (by scalar_tac))
      have nonnegative : ¬ idx < 0#usize := by
        change ¬ idx.val < 0
        omega
      rw [Stack.all_addresses_loop]
      simp only [inside, ↓reduceIte, empty4, empty6, nonnegative, Std.bind_ok, run]
      apply ih
      change next.val = idx.val + 1 at value
      omega
  simp [Stack.all_addresses, fictionet_layer_ip.Ip.any_ip, read 0#usize 4 rfl, fictionet_layer_udp.memory.AddressesArrayU324ArrayU1284.NONE]

/-- A configured stack with successful native address reads can copy its
source addresses and limits for the socket layers. -/
theorem stack_copied_of_address_reads {im : IpMemory} (s : stackOn! lm im)
    (sources : U32 × U128)
    (addresses : fictionet_layer_udp.memory.Addresses (Array U32 4#usize) (Array U128 4#usize))
    (first : Stack.first_addresses lm.mem im.mem { s with generation := s.ip.host.six.changes } = ok sources)
    (all : Stack.all_addresses lm.mem im.mem { s with generation := s.ip.host.six.changes, sources } = ok addresses) :
    ∃ s', Stack.copied lm.mem im.mem s = ok s' ∧ s'.sources = sources ∧ s'.addresses = addresses ∧
      s'.ip = s.ip ∧ s'.link = s.link ∧ s'.turn = s.turn ∧ s'.last_now = s.last_now ∧
      s'.sizes =
        (core.num.Usize.saturating_sub s.ip.host.config.mtu fictionet_layer_ip.v4.HEADER,
         if s.link.device_mtu < fictionet_layer_link.nd.MIN_LINK_MTU then 0#usize
         else core.num.Usize.saturating_sub s.ip.host.config.mtu fictionet_layer_ip.v6.HEADER) ∧
      s'.generation = s'.ip.host.six.changes ∧
      StackConfigGenMarked s'.config_gen := by
  rcases sources with ⟨v4, v6⟩
  obtain ⟨_, counted, _⟩ := next_config_gen_spec s.config_gen
  obtain ⟨s', run, post⟩ : ∃ s', Stack.copied lm.mem im.mem s = ok s' ∧
      s'.sources = (v4, v6) ∧ s'.addresses = addresses ∧ s'.ip = s.ip ∧ s'.link = s.link ∧
      s'.turn = s.turn ∧ s'.last_now = s.last_now ∧
      s'.sizes =
        (core.num.Usize.saturating_sub s.ip.host.config.mtu fictionet_layer_ip.v4.HEADER,
         if s.link.device_mtu < fictionet_layer_link.nd.MIN_LINK_MTU then 0#usize
         else core.num.Usize.saturating_sub s.ip.host.config.mtu fictionet_layer_ip.v6.HEADER) ∧
      s'.generation = s'.ip.host.six.changes := by
    unfold Stack.copied
    rw [fictionet_layer_ip.Host.configured6, Std.bind_ok, first, Std.bind_ok, all, Std.bind_ok]
    simp only [fictionet_layer_ip.Ip.mtu, lift, Std.bind_ok, LinkEffect.ipv6_disabled_eq]
    by_cases cut : s.link.device_mtu < fictionet_layer_link.nd.MIN_LINK_MTU <;>
      simp only [cut, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte, Std.bind_ok, counted] <;>
      exact ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨a, b, c, d, e, f, g, h⟩ := post
  exact ⟨s', run, a, b, c, d, e, f, g, h, stack_copied_config_gen_marked run⟩

/-- Copy the configured stack state after constructing it with empty address lists. -/
theorem standard_empty_stack_copied
    {im : IpMemory} (s : stackOn! lm im)
    (empty4 : s.ip.host.v4_len = 0#usize) (empty6 : s.ip.host.v6_len = 0#usize) :
    ∃ s', Stack.copied lm.mem im.mem s = ok s' := by
  have first := first_addresses_empty (s := { s with generation := s.ip.host.six.changes }) empty4 empty6
  have addresses := all_addresses_empty
    { s with generation := s.ip.host.six.changes, sources := (0#u32, 0#u128) } empty4 empty6
  obtain ⟨s', run, _⟩ := stack_copied_of_address_reads s _ _ first addresses
  exact ⟨s', run⟩

end StackGlue.Poll
