import FictionetEngineDhcp

/-! # `request::REGION_BYTES`, the one place proofs read it

`request::REGION_BYTES`: the size of one region of the joined-value arena,
the longest message the codec decodes. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp

set_option autoImplicit false

namespace DhcpServerReq

theorem REGION_BYTES_val : server.request.REGION_BYTES.val = 65507 := by
  unfold server.request.REGION_BYTES
  rfl

end DhcpServerReq
