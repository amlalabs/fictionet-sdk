import DhcpEngine.Effect.Server.Lib

/-! # `notice::Server::owns`, the one place proofs read it

`owns request interface address`: whether the client holds `address`: a
live binding of it in the client's row (`client_row`, `live_binding`), else
an offer of it to the client (`offered_to`). -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp

set_option autoImplicit false

namespace DhcpServerOwns

variable {M B O D J : Type}

/-- `owns` when the client's row holds no live binding of the address:
`offered_to`. -/
theorem owns_offered (inst : server.Memory M B O D J) (s : server.Server M B O D J)
    (r : server.request.Request) (iface a : U32) (row : Option Usize)
    (hrow : server.notice.Server.client_row inst s r iface = ok row)
    (hlb : server.acknowledge.Server.live_binding inst s row a = ok none) :
    server.notice.Server.owns inst s r iface a =
      server.notice.Server.offered_to inst s r iface a := by
  unfold server.notice.Server.owns
  rw [hrow, bind_ok, hlb, bind_ok]

/-- `owns` when the client's row holds a live binding of the address. -/
theorem owns_live (inst : server.Memory M B O D J) (s : server.Server M B O D J)
    (r : server.request.Request) (iface a : U32) (row : Option Usize) (b : server.Binding)
    (hrow : server.notice.Server.client_row inst s r iface = ok row)
    (hlb : server.acknowledge.Server.live_binding inst s row a = ok (some b)) :
    server.notice.Server.owns inst s r iface a = ok true := by
  unfold server.notice.Server.owns
  rw [hrow, bind_ok, hlb, bind_ok]

end DhcpServerOwns
