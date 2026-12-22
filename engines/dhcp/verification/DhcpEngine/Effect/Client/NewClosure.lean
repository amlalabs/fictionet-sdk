import FictionetEngineDhcp.Groups.Client_new_closure
import DhcpEngine.Effect.Result
import FictionetEngineDhcp.Groups.Client_new
import FictionetEngineDhcp.Groups.Client_new_closure_Insts_CoreOpsFunctionFnOnceTupleUsizeOptionOffer_call_once

/-! # The offer table's initializer in `Client::new`, the one place proofs read it

Form: one equation lemma (`new_closure_call_mut`), since the call always answers.

Every row starts empty (`new_closure_call_mut`), the only proof that
unfolds the closure's `call_mut`. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp

set_option autoImplicit false

namespace DhcpEffect

variable {B M V D W S : Type _} {OFFERS OUT : Usize}
  (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B)
  (inst : Memory M V D W S)

/-- Every row of the offer table starts empty. -/
theorem new_closure_call_mut (st : Client.new.closure B M V D W S OFFERS OUT) (i : Usize) :
    Client.new.closure.Insts.CoreOpsFunctionFnMutTupleUsizeOptionOffer.call_mut asRef cl inst st i =
      ok (none, st) := by
  unfold Client.new.closure.Insts.CoreOpsFunctionFnMutTupleUsizeOptionOffer.call_mut
  rfl

end DhcpEffect
