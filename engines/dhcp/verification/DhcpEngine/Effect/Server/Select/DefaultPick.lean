import DhcpEngine.Effect.Server.Lib

/-! # `select::default_pick`, the one place proofs read it

`default_pick config pool code`: nothing when the server does not recognize
the code (`Codes::has`); for option 28 the pool's subnet broadcast address
(`address_octets` of its network with every host bit set); else the Host
Requirements default (`host_requirement_bytes`), nothing when it has no
octets. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp
open DhcpServerEffect

set_option autoImplicit false

namespace DhcpServerSelect

/-- `default_pick` of a code the server does not recognize: nothing. -/
theorem default_pick_unrecognized (c : server.config.Config) (pool : Usize) (code : U8)
    (h : Codes.has c.recognized code = ok false) :
    server.select.default_pick c pool code = ok .Nothing := by
  unfold server.select.default_pick
  simp [h]

/-- `default_pick` of option 28: the pool's subnet broadcast address. -/
theorem default_pick_broadcast (c : server.config.Config) (pool : Usize) (a : Array U8 4#usize)
    (h : Codes.has c.recognized 28#u8 = ok true) (hp : pool.val < c.pools.val.length)
    (ha : server.select.address_octets
      (c.pools.val[pool.val].network ||| ~~~ c.pools.val[pool.val].mask) = ok a) :
    server.select.default_pick c pool 28#u8 = ok (.Default 4#usize a) := by
  unfold server.select.default_pick
  simp only [h, bind_ok, ↓reduceIte, index_ok c.pools pool hp, lift, ha]

/-- `default_pick` of a recognized code other than 28: the Host
Requirements default, nothing when it has no octets. -/
theorem default_pick_host (c : server.config.Config) (pool : Usize) (code : U8)
    (len : Usize) (bytes : Array U8 4#usize)
    (h : Codes.has c.recognized code = ok true) (h28 : code ≠ 28#u8)
    (hb : host_requirement_bytes c.host code = ok (len, bytes)) :
    server.select.default_pick c pool code =
      ok (if len = 0#usize then .Nothing else .Default len bytes) := by
  unfold server.select.default_pick
  simp only [h, bind_ok, ↓reduceIte, h28, hb]
  by_cases h0 : len = 0#usize <;> simp [h0]

end DhcpServerSelect
