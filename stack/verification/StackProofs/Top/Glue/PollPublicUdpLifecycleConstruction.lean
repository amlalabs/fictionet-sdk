import StackProofs.Top.Glue.PollPublicUdpLifecycleAddScan
import FictionetStack.Groups.sockets_Capacities

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

variable {TM UM TE UE B G C O U P Rows Addr : Type}
local notation "UdpSocks" => sockets.udp.UdpSockets UM UE U P Rows Addr
local notation "Sockets" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr

/-- A successful actual constructor reads the physical UDP capacity and
checks that a public handle can represent its full row bound. -/
theorem socketSet_new_udp_capacity
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {id : U32} {tcpHost : fictionet_layer_tcp.Tcp TM B G C O} {tcpEntries : TE}
    {udpHost : Udp UM U P Rows Addr} {udpEntries : UE} {caps : sockets.Capacities} {set : Sockets}
    (run : sockets.SocketSet.new tcp udp id (tcpHost, tcpEntries) (udpHost, udpEntries) caps = ok (.Ok set)) :
    ∃ (capacity : Usize) (representable : U32),
      (udpRowsOf udp).count set.udp.udp.rows = ok capacity ∧
      sockets.row_u32 capacity = ok (some representable) := by
  unfold sockets.SocketSet.new sockets.tcp.TcpSockets.new sockets.udp.UdpSockets.new at run
  simp only [Std.bind_ok] at run
  obtain ⟨⟨tcpOk, _⟩, _, run⟩ := Library.bind_ok_inv run
  cases tcpOk
  · cases Library.ok_inj run
  · obtain ⟨⟨udpOk, _⟩, _, run⟩ := Library.bind_ok_inv run
    cases udpOk
    · cases Library.ok_inj run
    · obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      obtain ⟨tcpWidth, _, run⟩ := Library.bind_ok_inv run
      obtain ⟨capacity, count, run⟩ := Library.bind_ok_inv run
      obtain ⟨udpWidth, representable, run⟩ := Library.bind_ok_inv run
      cases udpWidth with
      | none =>
          cases tcpWidth <;> simp [core.option.Option.is_none] at run
      | some typed =>
          cases tcpWidth with
          | none => simp [core.option.Option.is_none] at run
          | some _ =>
              simp only [core.option.Option.is_none] at run
              obtain rfl := core.result.Result.Ok.inj (Library.ok_inj run)
              exact ⟨capacity, typed, count, representable⟩

/-- The exact constructor width witness covers every index the public add
scan can visit, including partially occupied tables. -/
theorem row_u32_below_representable {at_ capacity : Usize} {top : U32}
    (capacityOk : sockets.row_u32 capacity = ok (some top)) (inside : at_ ≤ capacity) :
    sockets.row_u32 at_ = ok (some (UScalar.cast .U32 at_)) := by
  unfold sockets.row_u32 at capacityOk ⊢
  simp only [lift, Std.bind_ok] at capacityOk ⊢
  have capOk : capacity ≤ (UScalar.cast .Usize core.num.U32.MAX : Usize) := by
    by_contra bad
    have tooLarge := lt_of_not_ge bad
    rw [ite_eq_left tooLarge] at capacityOk
    cases Library.ok_inj capacityOk
  rw [ite_eq_right (not_lt_of_ge (inside.trans capOk))]

/-- SocketSet's actual public add delegates to the same reclaim/allocate scan
and changes only the returned UDP facade. -/
theorem socketSet_add_udp_native_exact
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    (rows : RowsLawful (udpRowsOf udp))
    (entriesLaw : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    {capacity : Usize} {before after : Sockets} {answer : core.result.Result sockets.UdpHandle sockets.Full}
    (table : UdpSocketOccupiedTable udp before.udp capacity)
    (run : sockets.SocketSet.add_udp tcp udp before = ok (answer, after)) :
    UdpAddScan udp capacity before.udp 0#usize answer after.udp ∧
      UdpSocketOccupiedTable udp after.udp capacity ∧ after = { before with udp := after.udp } := by
  unfold sockets.SocketSet.add_udp at run
  obtain ⟨⟨res, returned⟩, add, rest⟩ := Library.bind_ok_inv run
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj rest)
  obtain ⟨scan, reached⟩ := udpSockets_add_native_exact rows entriesLaw table add
  exact ⟨scan, reached, rfl⟩

#print axioms socketSet_new_udp_capacity
#print axioms row_u32_below_representable
#print axioms socketSet_add_udp_native_exact

end StackGlue.Poll
