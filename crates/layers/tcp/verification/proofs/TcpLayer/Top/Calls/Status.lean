import AddressOctets
import FictionetLayerTcp.Groups.stream_Tcp_status
import TcpLayer.Inv.TopInv.RowDefs.EndsAndIss
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Effect.Conn.MatchesName
import TcpLayer.Effect.Ring.Room
import TcpLayer.Effect.Tcp.HostCall
import TcpLayer.Effect.Tcp.HostStatus
import TcpLayer.Effect.Tcp.StepClock
import TcpLayer.Effect.Tcp.TcpStatusOf
import TcpLayer.Top.CallForm.PseudoHeaderOnesSumSwap

/-! # `Tcp::status` and `TcpHostCall::Status`: STATUS by the connection's name

RFC 9293 sections 3.9.1.5 and 3.10.6. The name gives a row and a generation. It names a connection
when the row holds that generation, its user has not released it, and it is not CLOSED.
* `status_live`: the name names a connection, and STATUS answers every field of it;
* `status_none`: it names none, and STATUS answers none;
* `host_status_live`, `host_status_none`: the same of `Tcp::host_call` with `TcpHostCall::Status`,
  which also moves the host's clock to the call and changes nothing else. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp fictionet_interface_streams.tcp TcpLayerTopInv
open TcpEffect (listeningNetwork)
open TcpLayerStepClock (effNow step_clock_eq stepped_eq)
open scoped TcpLayerTop

set_option autoImplicit false

namespace TcpTop

/-- The returned addresses, decoded and paired with their ports, give the sockets of the lookup pair. -/
theorem addresses_of_pair {ends : conn.Ends} {here there : fictionet_core.addresses.Address}
    (made : addresses_of ends.network = ok (here, there)) :
    endsToPair ends =
      ⟨⟨toAddrN here, UInt16.ofNat ends.local_port.val⟩, ⟨toAddrN there, UInt16.ofNat ends.remote_port.val⟩⟩ := by
  cases net : ends.network with
  | V4 a b =>
    rw [net, TcpEffect.addresses_of_v4] at made
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj made
    simp only [endsToPair, net, AddressOctets.u32_from_to]
  | V6 a b =>
    rw [net, TcpEffect.addresses_of_v6] at made
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj made
    simp only [endsToPair, net, AddressOctets.u128_from_to]

/-- `status` is the STATUS of the live row `row`, field by field (RFC 9293 section 3.9.1.5).
Native parts LISTEN from the other states at `match state { TcpState::Listen => .. }` in
`tcp_status_of`. In LISTEN both sockets are what the passive OPEN gave: its local address
and port, and no remote socket, which is the unspecified address of the same family and
port 0. A listener on every local address answers the unspecified IPv4 address. In every
other state both sockets are the connection's. -/
structure StatusOf {B E : Type _} (refB : core.convert.AsRef B (Slice U8))
    (mutB : core.convert.AsMut B (Slice U8)) (row : conn.Conn B E) (status : TcpStatus) : Prop where
  state : tcp_state_of row.incarnation.state = ok (some status.state)
  ready : status.ready = row.recv_buffer.len
  queued : status.queued = row.send_buffer.len
  room : ring.Ring.room refB mutB row.send_buffer = ok status.room
  closed_here : status.closed_here = true ↔ row.incarnation.send.fin ≠ .None
  closed_there : status.closed_there = row.incarnation.recv.fin
  local_port : status.local_port = row.incarnation.ends.local_port
  listen : row.incarnation.state = .Listen →
    addresses_of (listeningNetwork row.bound) = ok (status.local_address, status.remote_address) ∧
    status.remote_port = 0#u16
  connected : row.incarnation.state ≠ .Listen →
    addresses_of row.incarnation.ends.network = ok (status.local_address, status.remote_address) ∧
    status.remote_port = row.incarnation.ends.remote_port

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}

/-- A row that is not CLOSED has a STATUS, with the fields `StatusOf` says. -/
theorem row_status {row : conn.Conn Bf Rn} (live : row.incarnation.state ≠ .Closed)
    (fits : row.send_buffer.len.val ≤ row.send_buffer.size.val) :
    ∃ status, tcp_status_of mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst row = ok (some status) ∧
      StatusOf mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst row status ∧
      status.room.val = row.send_buffer.size.val - row.send_buffer.len.val := by
  obtain ⟨room, free, roomVal, -⟩ := Library.ok_of_spec
    (UScalar.sub_spec (x := row.send_buffer.size)
      (y := row.send_buffer.len) fits)
  rw [← TcpEffect.room_eq] at free
  obtain ⟨state, stateOf⟩ : ∃ state, tcp_state_of row.incarnation.state = ok (some state) := by
    cases at_ : row.incarnation.state <;> first | exact absurd at_ live | exact ⟨_, TcpEffect.tcp_state_of_eq _⟩
  obtain ⟨here, there, ends⟩ := TcpEffect.addresses_of_returns (TcpEffect.statusNetwork row)
  refine ⟨_, TcpEffect.tcp_status_of_live _ _ row stateOf ends free, {
    state := stateOf, ready := rfl, queued := rfl, room := free, closed_there := rfl, local_port := rfl
    closed_here := by cases row.incarnation.send.fin <;> simp
    listen := fun listens => by
      simp only [TcpEffect.statusNetwork, TcpEffect.statusRemotePort, listens] at ends ⊢
      exact ⟨ends, trivial⟩
    connected := fun connects => by
      unfold TcpEffect.statusNetwork at ends
      unfold TcpEffect.statusRemotePort
      split at ends
      · exact absurd ‹_› connects
      · exact ⟨ends, by split <;> rfl⟩ }, roomVal⟩

/-- STATUS of a connection answers its fields, and as room the free octets of its send buffer. -/
theorem status_live {s : Tcp M Bf Rn Rw Ow} {nm : TcpName} {row : conn.Conn Bf Rn}
    (read : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows nm.row = ok (some row))
    (owned : row.generation = nm.generation ∧ row.orphaned = false)
    (live : row.incarnation.state ≠ .Closed)
    (fits : row.send_buffer.len.val ≤ row.send_buffer.size.val) :
    ∃ status, stream.Tcp.status mem s nm = ok (some status) ∧
      StatusOf mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst row status ∧
      status.room.val = row.send_buffer.size.val - row.send_buffer.len.val := by
  obtain ⟨status, run, said⟩ := row_status live fits
  refine ⟨status, ?_, said⟩
  unfold stream.Tcp.status
  rw [read, Std.bind_ok]
  simp only [conn.Conn.matches_name_eq, (TcpEffect.matchesName_iff row nm.generation).mpr owned, Std.bind_ok,
    ↓reduceIte, run]

/-- The same of a well-formed send ring, whose room is what the octets to send leave of its memory. -/
theorem status_held {s : Tcp M Bf Rn Rw Ow} {nm : TcpName} {row : conn.Conn Bf Rn}
    {law : PoolProofs.Lawful mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst}
    (read : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows nm.row = ok (some row))
    (owned : row.generation = nm.generation ∧ row.orphaned = false)
    (live : row.incarnation.state ≠ .Closed) (ring : RingWf law row.send_buffer) :
    ∃ status, stream.Tcp.status mem s nm = ok (some status) ∧
      StatusOf mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst row status ∧
      status.room.val = (law.view row.send_buffer.storage).length - row.send_buffer.len.val :=
  ring.stored ▸ status_live read owned live ring.sized.2.1

/-- STATUS of a name that names no connection answers none. -/
theorem status_none {s : Tcp M Bf Rn Rw Ow} {nm : TcpName} {held : Option (conn.Conn Bf Rn)}
    (read : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows nm.row = ok held)
    (gone : ∀ row, held = some row → row.generation = nm.generation ∧ row.orphaned = false →
      row.incarnation.state = .Closed) :
    stream.Tcp.status mem s nm = ok none := by
  unfold stream.Tcp.status
  rw [read, Std.bind_ok]
  cases held with
  | none => rfl
  | some row =>
    simp only [conn.Conn.matches_name_eq, Std.bind_ok]
    split
    next owned =>
      exact TcpEffect.tcp_status_of_closed _ _ row
        (gone row rfl ((TcpEffect.matchesName_iff row nm.generation).mp owned))
    next => rfl

/-- The host call STATUS of a connection answers its fields, and as room the free octets of its send buffer. -/
theorem host_status_live {s : Tcp M Bf Rn Rw Ow} {now : U64} {nm : TcpName}
    {row : conn.Conn Bf Rn}
    (read : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows nm.row = ok (some row))
    (owned : row.generation = nm.generation ∧ row.orphaned = false)
    (live : row.incarnation.state ≠ .Closed)
    (fits : row.send_buffer.len.val ≤ row.send_buffer.size.val) :
    ∃ status, Tcp.host_call mem s now (.Status nm) = ok (.Status status, { s with clock := effNow s now }) ∧
      StatusOf mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst row status ∧
      status.room.val = row.send_buffer.size.val - row.send_buffer.len.val := by
  obtain ⟨status, run, said⟩ := row_status live fits
  refine ⟨status, ?_, said⟩
  rw [TcpEffect.Tcp.host_call_eq, step_clock_eq, Std.bind_ok, stepped_eq]
  simp only [uncurry_apply_pair]
  rw [TcpEffect.Tcp.host_status_eq, read, Std.bind_ok]
  simp only [conn.Conn.matches_name_eq, (TcpEffect.matchesName_iff row nm.generation).mpr owned, Std.bind_ok,
    ↓reduceIte, run]

/-- The host call STATUS of a name that names no connection is refused: there is none. -/
theorem host_status_none {s : Tcp M Bf Rn Rw Ow} {now : U64} {nm : TcpName}
    {held : Option (conn.Conn Bf Rn)}
    (read : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows nm.row = ok held)
    (gone : ∀ row, held = some row → row.generation = nm.generation ∧ row.orphaned = false →
      row.incarnation.state = .Closed) :
    Tcp.host_call mem s now (.Status nm) =
      ok (.Refused .ConnectionDoesNotExist, { s with clock := effNow s now }) := by
  rw [TcpEffect.Tcp.host_call_eq, step_clock_eq, Std.bind_ok, stepped_eq]
  simp only [uncurry_apply_pair]
  rw [TcpEffect.Tcp.host_status_eq, read, Std.bind_ok]
  cases held with
  | none => simp only [Std.bind_ok]
  | some row =>
    simp only [conn.Conn.matches_name_eq, Std.bind_ok]
    split
    next owned =>
      simp only [TcpEffect.tcp_status_of_closed _ _ row
        (gone row rfl ((TcpEffect.matchesName_iff row nm.generation).mp owned)), Std.bind_ok]
    next => simp only [Std.bind_ok]

end TcpTop
