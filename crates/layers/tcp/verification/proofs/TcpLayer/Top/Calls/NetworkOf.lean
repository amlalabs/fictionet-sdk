import AddressOctets
import Library
import TcpLayer.Effect.Tcp.AddressesOf
import TcpLayer.Effect.Tcp.NetworkOf

/-! # The ends of a connection between two addresses of one family -/

open Aeneas Aeneas.Std Result fictionet_core

set_option autoImplicit false

namespace TcpTop

theorem network_of_v4 (source destination : Std.Array U8 4#usize) :
    fictionet_layer_tcp.network_of (.V4 source) (.V4 destination) =
      ok (some (.V4 (core.num.U32.from_be_bytes source) (core.num.U32.from_be_bytes destination))) := by
  simp only [TcpEffect.network_of_eq, lift, bind_ok]

theorem network_of_v6 (source destination : Std.Array U8 16#usize) :
    fictionet_layer_tcp.network_of (.V6 source) (.V6 destination) =
      ok (some (.V6 (core.num.U128.from_be_bytes source) (core.num.U128.from_be_bytes destination))) := by
  simp only [TcpEffect.network_of_eq, lift, bind_ok]

/-- The two addresses of a network are those that it was made of. -/
theorem addresses_of_network_of {source destination here there : addresses.Address}
    {network : fictionet_proto_tcp.segment.Network}
    (made : fictionet_layer_tcp.network_of source destination = ok (some network))
    (read : fictionet_layer_tcp.addresses_of network = ok (here, there)) : here = source ∧ there = destination := by
  rw [TcpEffect.network_of_eq] at made
  cases source <;> cases destination <;>
    simp only [lift, Std.bind_ok, Result.ok.injEq, Option.some.injEq, reduceCtorEq] at made
  all_goals
    subst made
    simp only [TcpEffect.addresses_of_v4, TcpEffect.addresses_of_v6, AddressOctets.u32_to_from,
      AddressOctets.u128_to_from] at read
    exact (Library.ok_pair_inj read).imp Eq.symm Eq.symm

end TcpTop
