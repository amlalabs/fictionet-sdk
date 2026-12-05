import FictionetEngineDhcp.Groups.Client_fail
import DhcpEngine.Effect.Result

/-! # `Client::fail`, the one place proofs read it

Form: iff (`fail_effect`).

`fail` gives up the exchange: a notice that the client fails and restarts,
then a restart with no extra delay. `fail_effect` is the only proof that
unfolds `Client.fail`. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp

set_option autoImplicit false

namespace DhcpEffect

variable {B M V D W S E : Type _} {OFFERS OUT : Usize}
  (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B)
  (inst : Memory M V D W S) (EInst : Entropy E)

/-- The effect lemma of `Client::fail`. -/
theorem fail_effect (c : Client B M V D W S OFFERS OUT) (entropy : E)
    (c' : Client B M V D W S OFFERS OUT) :
    Client.fail asRef cl inst EInst c entropy = ok c' ↔
      ∃ c₁, Client.notice asRef cl inst c Notice.FailedAndRestarting = ok c₁ ∧
        Client.restart asRef cl inst EInst c₁ entropy 0#u64 = ok c' := by
  unfold Client.fail
  exact bind_eq_ok

end DhcpEffect
