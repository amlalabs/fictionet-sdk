import FictionetEngineDhcp.Groups.broadcast_address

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
  unfold broadcast_address broadcastAddress BROADCAST
  simp only [lift, bind_ok]
  split <;> rfl

end DhcpEffect
