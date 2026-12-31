module

public import FictionetCore
import all FictionetCore.Groups.addresses_Cidr_ANY_V4
import all FictionetCore.Groups.addresses_Cidr_ANY_V6
import all FictionetCore.Groups.addresses_Cidr_impl_address
import all FictionetCore.Groups.addresses_Cidr_impl_length
import all FictionetCore.Groups.addresses_PrefixTooLong

@[expose] public section

/-! # An address and its prefix length: making one, and reading it -/

open Aeneas Aeneas.Std Result
open fictionet_core

namespace CidrFacts

@[simp] theorem address_eq (cidr : addresses.Cidr) : addresses.Cidr.impl.address cidr = ok cidr.address := by
  unfold addresses.Cidr.impl.address; rfl

@[simp] theorem length_eq (cidr : addresses.Cidr) : addresses.Cidr.impl.length cidr = ok cidr.length := by
  unfold addresses.Cidr.impl.length; rfl

/-! A program has three ways to a `Cidr`: `Cidr::new`, `ANY_V4` and `ANY_V6`. None of them has a
prefix longer than its address (`new_ok`, `any_v4_ok`, `any_v6_ok`). That there is no fourth rests
on the private fields of the type, which Rust checks and no theorem here states. -/

/-- `Cidr::new` gives the address and the length it was given, and no prefix longer than the
address: 32 bits for IPv4, 128 for IPv6. -/
theorem new_ok {address : addresses.Address} {length : U8} {cidr : addresses.Cidr}
    (run : addresses.Cidr.new address length = ok (.Ok cidr)) :
    cidr = { address, length } ∧
      length.val ≤ match address with | .V4 _ => 32 | .V6 _ => 128 := by
  unfold addresses.Cidr.new at run
  cases address <;> simp only [bind_ok] at run <;> split at run <;> simp_all

/-- `Cidr::ANY_V4` has an IPv4 address and the length 0. -/
theorem any_v4_ok :
    ∃ octets, addresses.Cidr.ANY_V4 = { address := .V4 octets, length := 0#u8 } := by
  unfold addresses.Cidr.ANY_V4
  exact ⟨_, rfl⟩

/-- `Cidr::ANY_V6` has an IPv6 address and the length 0. -/
theorem any_v6_ok :
    ∃ octets, addresses.Cidr.ANY_V6 = { address := .V6 octets, length := 0#u8 } := by
  unfold addresses.Cidr.ANY_V6
  exact ⟨_, rfl⟩

end CidrFacts
