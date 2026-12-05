import FictionetEngineDhcp

/-! # `request::CLIENT_ID_START`, the one place proofs read it

`request::CLIENT_ID_START`: where the client identifier's region of the
joined-value arena starts.

Form: a constant. `CLIENT_ID_START_val` is its equation lemma. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp

set_option autoImplicit false

namespace DhcpServerReq

theorem CLIENT_ID_START_val : server.request.CLIENT_ID_START.val = 131014 := by
  unfold server.request.CLIENT_ID_START
  rfl

end DhcpServerReq
