import TcpLayer.Top.CallForm.PseudoHeaderOnesSumSwap
import TcpLayer.Effect.Tcp.PersistentListenerSlot
import TcpLayer.Effect.Cookie.CookieOverflow

/-! # The cookie hooks of a host whose rows are all CLOSED

With every row CLOSED no row keeps a port: `persistent_listener_slot` answers
`none` (`persistent_listener_slot_closed`), so `cookie_overflow` answers
nothing and keeps the host, with a cookie key or without one
(`cookie_overflow_closed`).
-/

open Aeneas Aeneas.Std Result fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerTop

variable {M Bf Rn Rw Ow : Type}

/-- No row of a host whose rows are all CLOSED keeps a port. -/
theorem persistent_listener_slot_closed {mem : memory.Memory M Bf Rn Rw Ow}
    (hRows : RowsLaw mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    (s : Tcp M Bf Rn Rw Ow) (n : Usize)
    (hcl : ClosedRows mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst n s.rows)
    (network : fictionet_proto_tcp.segment.Network) (port : U16) :
    Tcp.persistent_listener_slot mem s network port = ok none := by
  refine (TcpEffect.persistent_listener_slot_effect mem s network port none).mpr
    (.scan hcl.1 (.none fun j _ hj => ?_))
  obtain ⟨o, _, ho, -⟩ := hRows.1 s.rows j
  cases o with
  | none => exact .empty ho
  | some row =>
    have hst := (hcl.2 j row hj ho).1
    cases listener : row.listener_port with
    | none => exact .noPort ho listener
    | some held =>
      by_cases same : held = port
      · subst same
        cases kept : row.orphaned with
        | true => exact .released ho listener kept
        | false => exact .closed ho listener kept hst
      · exact .otherPort ho listener same

/-- On a host whose rows are all CLOSED, `cookie_overflow` answers nothing and keeps the
host, whether or not it has a cookie key. -/
theorem cookie_overflow_closed {mem : memory.Memory M Bf Rn Rw Ow}
    (hRows : RowsLaw mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    (s : Tcp M Bf Rn Rw Ow) (n : Usize)
    (hcl : ClosedRows mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst n s.rows)
    (network : fictionet_proto_tcp.segment.Network) (decoded : fictionet_proto_tcp.segment.Decoded)
    (seg : arrive.Seg) (now : U64) (mtu : U32) :
    cookie.Tcp.cookie_overflow mem s network decoded seg now mtu = ok (none, s) := by
  refine (TcpEffect.Cookie.cookie_overflow_effect mem s network decoded seg now mtu _).mpr ?_
  cases key : s.cookies with
  | none => exact .noKey key
  | some codec => exact .unbound key (persistent_listener_slot_closed hRows s n hcl network _)

end TcpLayerTop
