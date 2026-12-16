import FictionetStack.Groups.rotl64
import LinkLayer.Effect.Decide
import StackProofs.Lemmas.EffectSupport

open Aeneas Aeneas.Std Result fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

@[local step] private theorem rotate_returns (x : U64) (bits : U32)
    (low : 0 < bits.val) (high : bits.val < 64) :
    rotl64 x bits ⦃ _ => True ⦄ := by
  unfold rotl64
  step as ⟨_, _, _⟩
  step as ⟨n, hn⟩
  step

@[local step] private theorem config_hash_returns (v4 : U32) (v6 : U128) (s4 s6 : Usize) :
    config_gen_hash v4 v6 s4 s6 ⦃ _ => True ⦄ := by
  unfold config_gen_hash
  simp only [lift, Std.bind_ok, AUX_GEN_BIT]
  repeat' step

private theorem addresses_hash_loop_returns (v4 : Array U32 4#usize) (v6 : Array U128 4#usize)
    (remaining : Nat) (h : U64) (idx : Usize) (distance : idx.val + remaining = 4) :
    addresses_hash_loop v4 v6 h idx ⦃ _ => True ⦄ := by
  induction remaining generalizing h idx with
  | zero =>
    rw [addresses_hash_loop]
    have bound : ¬ idx < fictionet_layer_udp.memory.ADDRESSES := by
      change ¬ idx.val < fictionet_layer_udp.memory.ADDRESSES.val
      rw [fictionet_layer_udp.memory.ADDRESSES]
      change ¬ idx.val < 4
      omega
    simp [bound]
  | succ n ih =>
    have inside : idx < fictionet_layer_udp.memory.ADDRESSES := by
      change idx.val < fictionet_layer_udp.memory.ADDRESSES.val
      rw [fictionet_layer_udp.memory.ADDRESSES]
      change idx.val < 4
      omega
    rw [addresses_hash_loop]
    simp only [inside, ↓reduceIte, lift, Std.bind_ok]
    repeat' step

@[local step] private theorem addresses_hash_returns
    (a : fictionet_layer_udp.memory.Addresses (Array U32 4#usize) (Array U128 4#usize)) :
    addresses_hash a ⦃ _ => True ⦄ := by
  unfold addresses_hash
  obtain ⟨hash, run, _⟩ := StackDifftest.ok_of_spec
    (addresses_hash_loop_returns a.v4 a.v6 4 0#u64 0#usize rfl)
  simp [run, lift, Std.bind_ok]

private theorem read_empty_addresses {R MB : Usize} (s : Stack R MB)
    (empty4 : s.ip.host.v4_len = 0#usize) (empty6 : s.ip.host.v6_len = 0#usize) :
    Stack.all_addresses s = ok { (fictionet_layer_udp.memory.AddressesArrayU324ArrayU1284.NONE) with
      any_ip := s.ip.host.config.any_ip } := by
  have read (idx : Usize) (remaining : Nat) (distance : idx.val + remaining = 4) :
      Stack.all_addresses_loop s.ip.host (Array.repeat 4#usize 0#u32) (Array.repeat 4#usize 0#u128) idx =
        ok (s.ip.host, Array.repeat 4#usize 0#u32, Array.repeat 4#usize 0#u128) := by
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
  simp [Stack.all_addresses, read 0#usize 4 rfl, fictionet_layer_udp.memory.AddressesArrayU324ArrayU1284.NONE]

private theorem aux_bit : AUX_GEN_BIT = ok (9223372036854775808#u64) := by
  unfold AUX_GEN_BIT
  obtain ⟨z, run, val, _⟩ := Library.ok_of_spec
    (U64.ShiftLeft_IScalar_spec (x := 1#u64) (y := 63#i32) (by decide) (by decide))
  have eq : z = 9223372036854775808#u64 := UScalar.eq_of_val_eq (by
    simpa [U64.size, U64.numBits, IScalar.toNat] using val)
  rwa [eq] at run

/-- A configured stack with successful native address reads can copy its
source addresses and limits for the socket layers. -/
theorem stack_copied_of_address_reads {R MB : Usize} (s : Stack R MB)
    (sources : U32 × U128)
    (addresses : fictionet_layer_udp.memory.Addresses (Array U32 4#usize) (Array U128 4#usize))
    (first : Stack.first_addresses { s with generation := s.ip.host.six.changes } = ok sources)
    (all : Stack.all_addresses { s with generation := s.ip.host.six.changes, sources } = ok addresses) :
    ∃ s', Stack.copied s = ok s' ∧ s'.sources = sources ∧ s'.addresses = addresses ∧
      s'.ip = s.ip ∧ s'.link = s.link ∧ s'.turn = s.turn ∧ s'.last_now = s.last_now ∧
      s'.sizes =
        (core.num.Usize.saturating_sub s.ip.host.config.mtu fictionet_layer_ip.v4.HEADER,
         if s.link.device_mtu < fictionet_layer_link.nd.MIN_LINK_MTU then 0#usize
         else core.num.Usize.saturating_sub s.ip.host.config.mtu fictionet_layer_ip.v6.HEADER) ∧
      s'.generation = s'.ip.host.six.changes ∧
      (∃ raw : U64, s'.config_gen = (raw ||| 1#u64) &&& ~~~9223372036854775808#u64) := by
  rcases sources with ⟨v4, v6⟩
  obtain ⟨s', run, post⟩ := StackDifftest.ok_of_spec (show Stack.copied s ⦃ s' =>
      s'.sources = (v4, v6) ∧ s'.addresses = addresses ∧ s'.ip = s.ip ∧ s'.link = s.link ∧
      s'.turn = s.turn ∧ s'.last_now = s.last_now ∧
      s'.sizes =
        (core.num.Usize.saturating_sub s.ip.host.config.mtu fictionet_layer_ip.v4.HEADER,
         if s.link.device_mtu < fictionet_layer_link.nd.MIN_LINK_MTU then 0#usize
         else core.num.Usize.saturating_sub s.ip.host.config.mtu fictionet_layer_ip.v6.HEADER) ∧
      s'.generation = s'.ip.host.six.changes ∧
      (∃ raw : U64, s'.config_gen = (raw ||| 1#u64) &&& ~~~9223372036854775808#u64) ⦄ by
    unfold Stack.copied
    rw [fictionet_layer_ip.Host.configured6, Std.bind_ok, first, Std.bind_ok, all, Std.bind_ok]
    simp only [lift, Std.bind_ok, aux_bit, LinkEffect.ipv6_disabled_eq]
    by_cases cut : s.link.device_mtu < fictionet_layer_link.nd.MIN_LINK_MTU <;>
      simp only [cut, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte, Std.bind_ok] <;>
      (repeat' step) <;> exact ⟨_, rfl⟩)
  exact ⟨s', run, post⟩

/-- Copy the configured stack state after constructing it with empty address lists. -/
theorem standard_empty_stack_copied
    {R MB : Usize} (s : Stack R MB)
    (empty4 : s.ip.host.v4_len = 0#usize) (empty6 : s.ip.host.v6_len = 0#usize) :
    ∃ s', Stack.copied s = ok s' := by
  have first : Stack.first_addresses { s with generation := s.ip.host.six.changes } = ok (0#u32, 0#u128) := by
    simp [Stack.first_addresses, empty4, empty6]
  have addresses := read_empty_addresses
    { s with generation := s.ip.host.six.changes, sources := (0#u32, 0#u128) } empty4 empty6
  obtain ⟨s', run, _⟩ := stack_copied_of_address_reads s _ _ first addresses
  exact ⟨s', run⟩

end StackGlue.Poll
