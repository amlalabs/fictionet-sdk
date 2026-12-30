import DhcpEngine.Record.Address

/-! # `broadcast_address`, the one place proofs read it

`broadcast_address address mask`: the limited broadcast address when the
subnet has one or two addresses, else `address` with every host bit set.

Form: value. `broadcast_address_eq` states it as `broadcastAddress`. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp

set_option autoImplicit false

namespace DhcpEffect

/-- The broadcast address of `address`'s subnet under `mask`. -/
def broadcastAddress (address mask : U32) : U32 :=
  if mask ||| 1#u32 = 4294967295#u32 then 4294967295#u32 else address ||| ~~~mask

/-- The effect lemma of `broadcast_address`. -/
theorem broadcast_address_eq (address mask : U32) :
    broadcast_address address mask = ok (broadcastAddress address mask) := by
  unfold broadcast_address broadcastAddress
  simp only [lift, bind_ok, DhcpAddress.max_eq]
  split <;> rfl

/-- The broadcast address of `address`'s subnet, as an address. -/
theorem broadcast_of_eq (address : core.net.ip_addr.Ipv4Addr) (mask : U32) :
    broadcast_of address mask =
      ok (DhcpAddress.addr (broadcastAddress (DhcpAddress.num address) mask)) := by
  simp only [broadcast_of, DhcpAddress.to_bits_eq, bind_ok, broadcast_address_eq,
    DhcpAddress.from_bits_eq]

end DhcpEffect
