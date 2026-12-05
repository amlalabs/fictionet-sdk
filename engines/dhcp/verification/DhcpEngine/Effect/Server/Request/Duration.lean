import FictionetEngineDhcp

/-! # `request::duration`, the one place proofs read it

`duration octets joined`: option 51: the duration of a four-octet value
(`values::be32`, `duration_of`), none otherwise. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp

set_option autoImplicit false

namespace DhcpServerReq

/-- `duration` of an option the request does not carry. -/
theorem duration_absent (o : server.request.Octets) (j : Slice U8) (hp : o.present = false) :
    server.request.duration o j = ok none := by
  unfold server.request.duration
  simp [hp]

/-- `duration` of an option that is not four octets. -/
theorem duration_invalid (o : server.request.Octets) (j : Slice U8) (hp : o.present = true)
    (h4 : o.length ≠ 4#usize) :
    server.request.duration o j = ok none := by
  unfold server.request.duration
  simp [hp, h4]

/-- `duration` of a four-octet option: `duration_of` the word `be32` reads
at its start. -/
theorem duration_valid (o : server.request.Octets) (j : Slice U8) (w : U32) (d : Duration)
    (hp : o.present = true) (h4 : o.length = 4#usize) (hw : values.be32 j o.start = ok w)
    (hd : duration_of w = ok d) :
    server.request.duration o j = ok (some d) := by
  unfold server.request.duration
  simp [hp, h4, hw, hd]

end DhcpServerReq
