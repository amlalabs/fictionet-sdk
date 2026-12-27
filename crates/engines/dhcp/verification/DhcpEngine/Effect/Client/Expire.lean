import FictionetEngineDhcp.Groups.Client_expire
import DhcpEngine.Effect.Result

/-! # `Client::expire`, the one place proofs read it

Form: iff (`expire_effect`), one outcome, stated as the notice and the restart it makes.

`expire` records the expired address as the previous one, queues the
notice that it stops (`Client.notice`), then restarts at once
(`Client.restart` with no delay). -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp

set_option autoImplicit false

namespace DhcpEffect

variable {B M V D W S E : Type} {OFFERS OUT : Usize}
  (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B)
  (inst : Memory M V D W S) (EInst : Entropy E)

/-- The effect lemma of `Client::expire`. -/
theorem expire_effect (c : Client B M V D W S OFFERS OUT) (entropy : E) (a : U32)
    (c' : Client B M V D W S OFFERS OUT) :
    Client.expire asRef cl inst EInst c entropy a = ok c' ↔
      ∃ c1, Client.notice asRef cl inst { c with previous_address := some a }
          (Notice.StopAddress a) = ok c1 ∧
        Client.restart asRef cl inst EInst c1 entropy 0#u64 = ok c' := by
  unfold Client.expire
  exact bind_eq_ok

end DhcpEffect
