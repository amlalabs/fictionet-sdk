import FictionetLayerTcp.Groups.Owed_Insts_CoreCmpPartialEqOwed_eq

/-! The translated Owed eq call. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

theorem owed_partial_eq_eq
  (self : Owed) (other : Owed) :
    Owed.Insts.CoreCmpPartialEqOwed.eq self other =
      ((do
      let b ← conn.Ends.Insts.CoreCmpPartialEqEnds.eq self.ends other.ends
      let b1 ← conn.opt_u8_eq self.hop_limit other.hop_limit
      ok (((((((((b && (self.seq = other.seq)) && (self.ack = other.ack)) &&
        (self.flags = other.flags)) && (self.syn_mss = other.syn_mss)) && (
        self.tos = other.tos)) && b1) && (self.ts_present = other.ts_present)) &&
        (self.ts_val = other.ts_val)) && (self.ts_ecr = other.ts_ecr))
      ) : Result Bool) := rfl

end TcpEffect
