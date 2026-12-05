import FictionetEngineDhcp

/-! # `config::ADDRESSES`, the one place proofs read it

The number of IPv4 addresses, 2^32: the most addresses the pools count.

Form: a constant. `ADDRESSES_eq` is its equation lemma. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp

set_option autoImplicit false

namespace DhcpServerEffect

theorem ADDRESSES_eq : server.config.ADDRESSES = 4294967296#u64 := by
  unfold server.config.ADDRESSES
  rfl

theorem ADDRESSES_val : server.config.ADDRESSES.val = 4294967296 := by
  rw [ADDRESSES_eq]
  rfl

end DhcpServerEffect
