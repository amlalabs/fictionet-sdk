import DhcpEngine.Lemmas.Server.Lib

/-! # `config::classes_sound`, the one place proofs read it

`classes_sound config`: the first class parameter `class_sound` refuses, with the reason. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp

set_option autoImplicit false

namespace DhcpServerEffect

/-- The effect lemma of `config::classes_sound`. -/
theorem classes_sound_scans (c : server.config.Config) :
    Scans c.classes.val.length
      (fun i hi => refusal (fun e => .Err (.Parameter .Class i e))
        (server.config.class_sound c c.classes.val[i.val]))
      (.Ok ()) (server.config.classes_sound c) :=
  scans c.classes.property
    (server.config.classes_sound_loop c.pools c.values c.explicit c.clients c.classes c.subnets
      c.rules)
    (fun i z hi hz => by
      rw [server.config.classes_sound_loop]
      simp only [(len_lt c.classes i).2 hi, ↓reduceIte, index_ok c.classes i hi, bind_ok, hz,
        refusal, Std.bind_assoc]
      refine bind_same _ fun r => ?_
      cases r <;> simp)
    (fun i hi => by
      rw [server.config.classes_sound_loop, ite_eq_right]
      rw [len_lt]
      omega)

end DhcpServerEffect
