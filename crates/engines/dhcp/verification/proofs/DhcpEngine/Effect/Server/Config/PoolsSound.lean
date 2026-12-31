import DhcpEngine.Lemmas.Server.Lib

/-! # `config::pools_sound`, the one place proofs read it

`pools_sound pools`: every pool row is sound (`pool_sound`), overlaps no later one
(`overlaps_later`), and no pool leases its server address (`leasing`); the answer is the first
row that fails, with the reason.

Form: `pools_sound_scans`, over the reason `poolRefusal` gives of a row. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp

set_option autoImplicit false

namespace DhcpServerEffect

/-- Why `pools_sound` refuses the pools at row `i`. -/
def poolRefusal (pools : Slice server.config.PoolRow) (i : Usize) (hi : i.val < pools.val.length) :
    Result (Option (core.result.Result Unit server.builder.BuildError)) := do
  let r ← server.config.pool_sound pools.val[i.val]
  match r with
  | .Err e => ok (some (.Err (.Pool i e)))
  | .Ok _ =>
    let later ← server.config.overlaps_later pools i
    match later with
    | some q => ok (some (.Err (.Pool i (.Overlaps q))))
    | none =>
      let leasing ← server.config.leasing pools pools.val[i.val].server_address
      match leasing with
      | some q => ok (some (.Err (.Pool q (.LeasesServerAddress i))))
      | none => ok none

/-- The effect lemma of `config::pools_sound`. -/
theorem pools_sound_scans (pools : Slice server.config.PoolRow) :
    Scans pools.val.length (poolRefusal pools) (.Ok ()) (server.config.pools_sound pools) :=
  scans pools.property (server.config.pools_sound_loop pools)
    (fun i z hi hz => by
      rw [server.config.pools_sound_loop]
      simp only [(len_lt pools i).2 hi, ↓reduceIte, index_ok pools i hi, bind_ok, hz, poolRefusal,
        Std.bind_assoc]
      refine bind_same _ fun r => ?_
      cases r with
      | Err e => simp
      | Ok u =>
        simp only [Std.bind_assoc]
        refine bind_same _ fun r => ?_
        cases r with
        | some q => simp
        | none =>
          simp only [Std.bind_assoc]
          refine bind_same _ fun r => ?_
          cases r <;> simp)
    (fun i hi => by
      rw [server.config.pools_sound_loop, ite_eq_right]
      rw [len_lt]
      omega)

end DhcpServerEffect
