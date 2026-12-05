import DhcpEngine.Effect.Server.Lib

/-! # `notice::Server::client_row`, the one place proofs read it

`client_row request interface`: no row when the request's network
(`receive::net_of`) is on no pool (`config::pool_of`) or its client
identifier is longer than a key keeps (`KEY_BYTES_MAX`); else the client's
row of the bindings (`table::binding_for`) under its key (`Request::key`). -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp

set_option autoImplicit false

namespace DhcpServerNotice

variable {M B O D J : Type}

/-- `client_row` of a network on no pool. -/
theorem client_row_none (inst : server.Memory M B O D J) (s : server.Server M B O D J)
    (r : server.request.Request) (iface : U32) {x : U32}
    (hx : server.receive.net_of r iface = ok x)
    (ho : server.config.pool_of s.config.pools x = ok none) :
    server.notice.Server.client_row inst s r iface = ok none := by
  unfold server.notice.Server.client_row
  rw [hx, bind_ok, ho, bind_ok]

/-- `client_row` of a client identifier longer than a key keeps. -/
theorem client_row_long (inst : server.Memory M B O D J) (s : server.Server M B O D J)
    (r : server.request.Request) (iface : U32) {x : U32} {p : Usize}
    (hx : server.receive.net_of r iface = ok x)
    (ho : server.config.pool_of s.config.pools x = ok (some p))
    (hl : r.client_id.length > server.KEY_BYTES_MAX) :
    server.notice.Server.client_row inst s r iface = ok none := by
  unfold server.notice.Server.client_row
  rw [hx, bind_ok, ho, bind_ok]
  simp only [hl, ↓reduceIte]

/-- `client_row` of a client on pool row `p`: its row of the bindings. -/
theorem client_row_find (inst : server.Memory M B O D J) (s : server.Server M B O D J)
    (r : server.request.Request) (iface : U32) {x : U32} {p : Usize} {sj : Slice U8}
    {k : server.Key} {sb : Slice server.Binding}
    (hx : server.receive.net_of r iface = ok x)
    (ho : server.config.pool_of s.config.pools x = ok (some p))
    (hl : ¬ r.client_id.length > server.KEY_BYTES_MAX)
    (hj : core.convert.AsRef.as_ref inst.coreconvertAsRefSelf_JoinedSliceU8Inst
      s.arenas.joined = ok sj)
    (hk : server.request.Request.key r sj = ok k)
    (hb : core.convert.AsRef.as_ref inst.coreconvertAsRefSelf_BindingsSliceBindingInst
      s.arenas.bindings = ok sb) :
    server.notice.Server.client_row inst s r iface =
      server.table.binding_for sb s.bindings_len p k := by
  unfold server.notice.Server.client_row
  rw [hx, bind_ok, ho, bind_ok]
  simp only [hl, ↓reduceIte, hj, bind_ok, hk, hb]

end DhcpServerNotice
