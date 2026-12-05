import FictionetEngineDhcp.Groups.Client_elapsed
import DhcpEngine.Effect.Result

/-! # `Client::elapsed`, the one place proofs read it

The seconds since the exchange started ('secs', RFC 2131 §2), from the
clock and the start alone. `elapsed_congr` is the only proof that unfolds
`Client.elapsed`. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp

set_option autoImplicit false

namespace DhcpEffect

variable {B M V D W S : Type _} {OFFERS OUT : Usize}
  (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B)
  (inst : Memory M V D W S)

/-- `Client::elapsed` reads only the clock and the start of the exchange. -/
theorem elapsed_congr (c c' : Client B M V D W S OFFERS OUT) (hn : c'.now = c.now)
    (hs : c'.started_at = c.started_at) :
    Client.elapsed asRef cl inst c' = Client.elapsed asRef cl inst c := by
  unfold Client.elapsed
  rw [hn, hs]

end DhcpEffect
