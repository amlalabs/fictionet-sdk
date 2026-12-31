import DhcpEngine.Lemmas.Server.Lib

/-! # `config::explicit_sound`, the one place proofs read it

`explicit_sound config`: the first explicit parameter `param_sound` refuses, with the reason. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp

set_option autoImplicit false

namespace DhcpServerEffect

/-- The effect lemma of `config::explicit_sound`. -/
theorem explicit_sound_scans (c : server.config.Config) :
    Scans c.explicit.val.length
      (fun i hi => refusal (fun e => .Err (.Parameter .All i e))
        (server.config.param_sound c c.explicit.val[i.val].code c.explicit.val[i.val].value))
      (.Ok ()) (server.config.explicit_sound c) :=
  scans c.explicit.property
    (server.config.explicit_sound_loop c.pools c.values c.explicit c.clients c.classes c.subnets
      c.rules)
    (fun i z hi hz => by
      rw [server.config.explicit_sound_loop]
      simp only [(len_lt c.explicit i).2 hi, ↓reduceIte, index_ok c.explicit i hi, bind_ok, hz,
        refusal, Std.bind_assoc]
      refine bind_same _ fun r => ?_
      cases r <;> simp)
    (fun i hi => by
      rw [server.config.explicit_sound_loop, ite_eq_right]
      rw [len_lt]
      omega)

end DhcpServerEffect
