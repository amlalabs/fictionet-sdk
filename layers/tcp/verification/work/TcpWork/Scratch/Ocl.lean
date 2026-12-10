import FictionetLayerTcpCounted.Syns
import TcpWork.Calls.CookieTcpCookieOf
import TcpWork.Hosts.HeldSteps

/-! # The work of `cookie.Tcp.open_cookie_listener`

A completing ACK whose cookie checks opens the listener it names: the cookie
checked (`cookie_of`), then the listener's accept and ISS seat (row-level,
`K` each). The row it writes back still satisfies `P`
(`open_cookie_listener_held`, in `TcpWork.Hosts.HeldSteps`). -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

theorem scratchOcl0 {M Bf Rn Rw Ow : Type}
    (memoryMemoryInst : memory.Memory M Bf Rn Rw Ow) (self : Tcp M Bf Rn Rw Ow)
    («at» : Std.Usize) (network : fictionet_proto_tcp.segment.Network)
    (decoded : fictionet_proto_tcp.segment.Decoded) (seg : arrive.Seg) (syns : Syns)
    (now : Std.U64) (mtu : Std.U32) (laws : Machines.Storage.RowsLawful
      memoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    {P : conn.Conn Bf Rn → Prop} {n : Std.Usize} {F K : Nat}
    (rw : ArriveRowWork memoryMemoryInst P F K) (hh : RowsHeld memoryMemoryInst P n self.rows) :
    Bounded (cookie.Tcp.open_cookie_listener memoryMemoryInst self «at» network decoded seg syns
      now mtu) (800 + 2 * K) := by
  have hcookie := cookie.Tcp.cookie_of.work memoryMemoryInst self
  have accept := rw.accept
  have seat := rw.seat
  unfold cookie.Tcp.open_cookie_listener
  bound_walk
  all_goals sorry

theorem scratchOcl1 {M Bf Rn Rw Ow : Type}
    (memoryMemoryInst : memory.Memory M Bf Rn Rw Ow) (self : Tcp M Bf Rn Rw Ow)
    («at» : Std.Usize) (network : fictionet_proto_tcp.segment.Network)
    (decoded : fictionet_proto_tcp.segment.Decoded) (seg : arrive.Seg) (syns : Syns)
    (now : Std.U64) (mtu : Std.U32) (laws : Machines.Storage.RowsLawful
      memoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    {P : conn.Conn Bf Rn → Prop} {n : Std.Usize} {F K : Nat}
    (rw : ArriveRowWork memoryMemoryInst P F K) (hh : RowsHeld memoryMemoryInst P n self.rows) :
    Bounded (cookie.Tcp.open_cookie_listener memoryMemoryInst self «at» network decoded seg syns
      now mtu) (800 + 2 * K) := by
  have hcookie := cookie.Tcp.cookie_of.work memoryMemoryInst self
  have accept := rw.accept
  have seat := rw.seat
  unfold cookie.Tcp.open_cookie_listener
  bound_walk
  all_goals first | (bound_prep; scalar_tac) | sorry

theorem scratchOcl2 {M Bf Rn Rw Ow : Type}
    (memoryMemoryInst : memory.Memory M Bf Rn Rw Ow) (self : Tcp M Bf Rn Rw Ow)
    («at» : Std.Usize) (network : fictionet_proto_tcp.segment.Network)
    (decoded : fictionet_proto_tcp.segment.Decoded) (seg : arrive.Seg) (syns : Syns)
    (now : Std.U64) (mtu : Std.U32) (laws : Machines.Storage.RowsLawful
      memoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    {P : conn.Conn Bf Rn → Prop} {n : Std.Usize} {F K : Nat}
    (rw : ArriveRowWork memoryMemoryInst P F K) (hh : RowsHeld memoryMemoryInst P n self.rows) :
    Bounded (cookie.Tcp.open_cookie_listener memoryMemoryInst self «at» network decoded seg syns
      now mtu) (800 + 2 * K) := by
  have hcookie := cookie.Tcp.cookie_of.work memoryMemoryInst self
  have accept := rw.accept
  have seat := rw.seat
  unfold cookie.Tcp.open_cookie_listener
  bound_walk
  all_goals first | held_search laws rw | sorry

end fictionet_layer_tcp.Counted
