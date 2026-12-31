import DhcpEngine.Lemmas.Server.Lib

/-! # `config::subnets_sound`, the one place proofs read it

`subnets_sound config`: the first subnet parameter `subnet_sound` refuses, with the reason. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp

set_option autoImplicit false

namespace DhcpServerEffect

/-- The effect lemma of `config::subnets_sound`. -/
theorem subnets_sound_scans (c : server.config.Config) :
    Scans c.subnets.val.length
      (fun i hi => refusal (fun e => .Err (.Parameter .Subnet i e))
        (server.config.subnet_sound c c.subnets.val[i.val]))
      (.Ok ()) (server.config.subnets_sound c) :=
  scans c.subnets.property
    (server.config.subnets_sound_loop c.pools c.values c.explicit c.clients c.classes c.subnets
      c.rules)
    (fun i z hi hz => by
      rw [server.config.subnets_sound_loop]
      simp only [(len_lt c.subnets i).2 hi, ↓reduceIte, index_ok c.subnets i hi, bind_ok, hz,
        refusal, Std.bind_assoc]
      refine bind_same _ fun r => ?_
      cases r <;> simp)
    (fun i hi => by
      rw [server.config.subnets_sound_loop, ite_eq_right]
      rw [len_lt]
      omega)

end DhcpServerEffect
