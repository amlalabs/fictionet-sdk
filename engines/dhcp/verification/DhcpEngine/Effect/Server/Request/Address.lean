import FictionetEngineDhcp

/-! # `request::address`, the one place proofs read it

`address octets joined`: an address option: absent, a valid address when it
is four octets (`values::be32`), invalid otherwise. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp

set_option autoImplicit false

namespace DhcpServerReq

/-- `address` of an option the request does not carry. -/
theorem address_absent (o : server.request.Octets) (j : Slice U8) (hp : o.present = false) :
    server.request.address o j = ok .Absent := by
  unfold server.request.address
  simp [hp]

/-- `address` of an option that is not four octets. -/
theorem address_invalid (o : server.request.Octets) (j : Slice U8) (hp : o.present = true)
    (h4 : o.length ≠ 4#usize) :
    server.request.address o j = ok .Invalid := by
  unfold server.request.address
  simp [hp, h4]

/-- `address` of a four-octet option: the word `be32` reads at its start. -/
theorem address_valid (o : server.request.Octets) (j : Slice U8) (w : U32)
    (hp : o.present = true) (h4 : o.length = 4#usize) (hw : values.be32 j o.start = ok w) :
    server.request.address o j = ok (.Valid w) := by
  unfold server.request.address
  simp [hp, h4, hw]

end DhcpServerReq
