import DhcpEngine.Lemmas.Server.Lib

/-! # `config::clients_sound`, the one place proofs read it

`clients_sound config`: the first client parameter `client_sound` refuses, with the reason. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp

set_option autoImplicit false

namespace DhcpServerEffect

/-- The effect lemma of `config::clients_sound`. -/
theorem clients_sound_scans (c : server.config.Config) :
    Scans c.clients.val.length
      (fun i hi => refusal (fun e => .Err (.Parameter .Client i e))
        (server.config.client_sound c c.clients.val[i.val]))
      (.Ok ()) (server.config.clients_sound c) :=
  scans c.clients.property
    (server.config.clients_sound_loop c.pools c.values c.explicit c.clients c.classes c.subnets
      c.rules)
    (fun i z hi hz => by
      rw [server.config.clients_sound_loop]
      simp only [(len_lt c.clients i).2 hi, ↓reduceIte, index_ok c.clients i hi, bind_ok, hz,
        refusal, Std.bind_assoc]
      refine bind_same _ fun r => ?_
      cases r <;> simp)
    (fun i hi => by
      rw [server.config.clients_sound_loop, ite_eq_right]
      rw [len_lt]
      omega)

end DhcpServerEffect
