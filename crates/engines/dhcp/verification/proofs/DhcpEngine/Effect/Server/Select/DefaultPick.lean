import DhcpEngine.Effect.BroadcastAddress
import DhcpEngine.Lemmas.Server.Lib

/-! # `select::default_pick`, the one place proofs read it

`default_pick config pool code`: nothing when the server does not recognize
the code (`Codes::has`); for option 28 the pool's subnet broadcast address
(`address_octets` of its `broadcastAddress`); else the Host Requirements
default (`host_requirement_bytes`), nothing when it has no octets.

Form: branching (four outcomes). `DefaultRun` has one constructor per
outcome and `default_pick_effect` is the iff; `default_pick_unrecognized`,
`default_pick_broadcast` and `default_pick_host` build a run. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp
open DhcpServerEffect

set_option autoImplicit false

namespace DhcpServerSelect

/-- A run of `default_pick`, one constructor per outcome. -/
inductive DefaultRun (c : server.config.Config) (pool : Usize) : U8 → server.select.Pick → Prop
  /-- The server does not recognize the code: nothing. -/
  | unrecognized {code : U8} (has : Codes.has c.rules.recognized code = ok false) :
      DefaultRun c pool code .Nothing
  /-- Option 28: the pool's subnet broadcast address. -/
  | broadcast {p : server.config.PoolRow} {a : Array U8 4#usize}
      (has : Codes.has c.rules.recognized 28#u8 = ok true)
      (row : Slice.index_usize c.pools pool = ok p)
      (octets : server.select.address_octets
        (DhcpEffect.broadcastAddress p.network p.mask) = ok a) :
      DefaultRun c pool 28#u8 (.Default 4#usize a)
  /-- Another code with no Host Requirements default: nothing. -/
  | host_none {code : U8} {bytes : Array U8 4#usize}
      (has : Codes.has c.rules.recognized code = ok true) (not28 : code ≠ 28#u8)
      (host : host_requirement_bytes c.rules.host code = ok (0#usize, bytes)) :
      DefaultRun c pool code .Nothing
  /-- Another code: its Host Requirements default. -/
  | host {code : U8} {len : Usize} {bytes : Array U8 4#usize}
      (has : Codes.has c.rules.recognized code = ok true) (not28 : code ≠ 28#u8)
      (host : host_requirement_bytes c.rules.host code = ok (len, bytes)) (some_ : len ≠ 0#usize) :
      DefaultRun c pool code (.Default len bytes)

/-- The effect lemma of `select::default_pick`. -/
theorem default_pick_effect (c : server.config.Config) (pool : Usize) (code : U8)
    (pk : server.select.Pick) :
    server.select.default_pick c pool code = ok pk ↔ DefaultRun c pool code pk := by
  unfold server.select.default_pick
  constructor
  · intro h
    obtain ⟨b, hb, h⟩ := bind_ok_iff.1 h
    cases b with
    | false => cases ok_inj h; exact .unrecognized hb
    | true =>
      simp only [↓reduceIte] at h
      by_cases h28 : code = 28#u8
      · subst h28
        simp only [↓reduceIte, DhcpEffect.broadcast_address_eq, bind_ok] at h
        obtain ⟨p, hp, h⟩ := bind_ok_iff.1 h
        obtain ⟨a, ha, h⟩ := bind_ok_iff.1 h
        cases ok_inj h; exact .broadcast hb hp ha
      · simp only [h28, ↓reduceIte] at h
        obtain ⟨⟨len, bytes⟩, hh, h⟩ := bind_ok_iff.1 h
        change (if len = 0#usize then ok .Nothing else ok (.Default len bytes)) = ok pk at h
        by_cases h0 : len = 0#usize
        · rw [ite_eq_left h0] at h
          rw [h0] at hh
          cases ok_inj h; exact .host_none hb h28 hh
        · rw [ite_eq_right h0] at h
          cases ok_inj h; exact .host hb h28 hh h0
  · intro hr
    cases hr with
    | unrecognized hb => simp [hb]
    | broadcast hb hp ha =>
      simp only [hb, bind_ok, ↓reduceIte, hp, DhcpEffect.broadcast_address_eq, ha]
    | host_none hb h28 hh => simp [hb, h28, hh]
    | host hb h28 hh h0 => simp [hb, h28, hh, h0]

/-- `default_pick` of a code the server does not recognize: nothing. -/
theorem default_pick_unrecognized (c : server.config.Config) (pool : Usize) (code : U8)
    (h : Codes.has c.rules.recognized code = ok false) :
    server.select.default_pick c pool code = ok .Nothing :=
  (default_pick_effect c pool code _).mpr (.unrecognized h)

/-- `default_pick` of option 28: the pool's subnet broadcast address. -/
theorem default_pick_broadcast (c : server.config.Config) (pool : Usize) (a : Array U8 4#usize)
    (h : Codes.has c.rules.recognized 28#u8 = ok true) (hp : pool.val < c.pools.val.length)
    (ha : server.select.address_octets
      (DhcpEffect.broadcastAddress c.pools.val[pool.val].network c.pools.val[pool.val].mask) =
        ok a) :
    server.select.default_pick c pool 28#u8 = ok (.Default 4#usize a) :=
  (default_pick_effect c pool _ _).mpr (.broadcast h (index_ok c.pools pool hp) ha)

/-- `default_pick` of a recognized code other than 28: the Host
Requirements default, nothing when it has no octets. -/
theorem default_pick_host (c : server.config.Config) (pool : Usize) (code : U8)
    (len : Usize) (bytes : Array U8 4#usize)
    (h : Codes.has c.rules.recognized code = ok true) (h28 : code ≠ 28#u8)
    (hb : host_requirement_bytes c.rules.host code = ok (len, bytes)) :
    server.select.default_pick c pool code =
      ok (if len = 0#usize then .Nothing else .Default len bytes) := by
  by_cases h0 : len = 0#usize
  · subst h0
    rw [ite_eq_left rfl]
    exact (default_pick_effect c pool code _).mpr (.host_none h h28 hb)
  · rw [ite_eq_right h0]
    exact (default_pick_effect c pool code _).mpr (.host h h28 hb h0)

end DhcpServerSelect
