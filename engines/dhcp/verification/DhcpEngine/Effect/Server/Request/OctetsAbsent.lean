import FictionetEngineDhcp

/-! # `request::Octets::ABSENT`, the one place proofs read it

`Octets::ABSENT`: the span of an option the request does not carry.

Form: a constant. `ABSENT_eq` is its equation lemma. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp

set_option autoImplicit false

namespace DhcpServerReq

theorem ABSENT_eq :
    server.request.Octets.ABSENT = { present := false, start := 0#usize, length := 0#usize } := by
  unfold server.request.Octets.ABSENT
  rfl

end DhcpServerReq
