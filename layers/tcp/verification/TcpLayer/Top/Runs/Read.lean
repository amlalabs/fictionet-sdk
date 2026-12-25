import TcpLayer.Top.Calls.UnnamedRow
import TcpLayer.Top.Runs.RunHolds

/-! # What `Tcp::readable` says of the first run

For a host of the relation. The first run that is shown holds (`TcpRel.run_holds_first`), and a run that holds and
is ready lies in the first one (`RunHolds.le_first`). -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostCalls TcpLayerTopInv TcpLayerTopJoin

set_option autoImplicit false

namespace TcpTop

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : memory.Config} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey} {deviceMtu : U32}
  {s : Tcp M Bf Rn Rw Ow} {log : List TcpSettleEv} {h : List LayerEvSettle}
  {nm : fictionet_interface_streams.tcp.TcpName} {first second : Slice U8} {k : Nat}

private theorem receive_ring (rel : TcpRel mem laws config key cookieKey deviceMtu s log h) {i : Usize}
    {row : conn.Conn Bf Rn} (slot : SlotSome mem s i row) :
    RingWf (bufLaw laws) row.recv_buffer ∧
      ((bufLaw laws).view row.recv_buffer.storage).length = config.receive_bytes.val := by
  obtain ⟨-, _, base, -⟩ := rel
  obtain ⟨_, _, rows, -⟩ := base.witness
  have wf := rows.rows.slot_wf i row slot
  exact ⟨wf.recv_ring, wf.recv_storage⟩

/-- The start of a receive ring lies in the ring. -/
theorem TcpRel.run_holds (rel : TcpRel mem laws config key cookieKey deviceMtu s log h) (i : Usize) :
    RunHolds mem config s i 0 := fun row slot _ => by
  obtain ⟨⟨-, -, inside, empty⟩, size⟩ := receive_ring rel slot
  omega

/-- No octet is ready, or a row holds what is ready and the first run goes to the end of its ring. -/
private theorem ready_cases (rel : TcpRel mem laws config key cookieKey deviceMtu s log h)
    (runs : stream.Tcp.readable mem s nm = ok (first, second)) :
    first.length + second.length = 0 ∨ ∃ row, SlotSome mem s nm.row row ∧ row.orphaned = false ∧
      first.length + second.length = row.recv_buffer.len.val ∧
      first.length = min row.recv_buffer.len.val (config.receive_bytes.val - row.recv_buffer.start.val) := by
  cases (TcpEffect.readable_effect mem s nm _).mp runs with
  | missing => exact .inl rfl
  | @live row _ named ready =>
    cases (TcpEffect.named_effect mem s nm _).mp named with
    | live read owned =>
      obtain ⟨-, _, base, -⟩ := id rel
      obtain ⟨_, _, rows, -⟩ := base.witness
      have slot := slotSome_of_read laws (rows.rows.count_ok.imp fun _ => And.left) read
      obtain ⟨wf, size⟩ := receive_ring rel slot
      exact .inr ⟨row, slot, owned.2, by simpa using (owned_runs rel read owned runs).2,
        size ▸ TcpLayerTopDataRing.ring_front_first (bufLaw laws) row.recv_buffer wf ready⟩

/-- The two runs that are shown fit in the ring. -/
theorem readable_fits (rel : TcpRel mem laws config key cookieKey deviceMtu s log h)
    (runs : stream.Tcp.readable mem s nm = ok (first, second)) :
    first.length + second.length ≤ config.receive_bytes.val := by
  rcases ready_cases rel runs with none_ | ⟨row, slot, -, total, -⟩
  · omega
  · obtain ⟨wf, size⟩ := receive_ring rel slot
    have := wf.2.1
    omega

/-- The first run that is shown holds. -/
theorem TcpRel.run_holds_first (rel : TcpRel mem laws config key cookieKey deviceMtu s log h)
    (runs : stream.Tcp.readable mem s nm = ok (first, second)) : RunHolds mem config s nm.row first.length :=
  fun row slot open_ => by
  have inside := rel.run_holds nm.row row slot open_
  rcases ready_cases rel runs with none_ | ⟨_, found, -, -, size⟩
  · omega
  · obtain rfl := SlotSome.unique found slot
    omega

/-- Octets that are ready and in a run that holds are in the first run. -/
theorem RunHolds.le_first (holds : RunHolds mem config s nm.row k)
    (rel : TcpRel mem laws config key cookieKey deviceMtu s log h)
    (runs : stream.Tcp.readable mem s nm = ok (first, second)) (ready : k ≤ first.length + second.length) :
    k ≤ first.length := by
  rcases ready_cases rel runs with none_ | ⟨row, slot, owned, total, size⟩
  · omega
  · by_cases spent : Spent row
    · have : row.recv_buffer.len.val = 0 := by simpa using congrArg UScalar.val (spent.2 owned)
      omega
    · have := holds row slot spent
      omega

#print axioms TcpRel.run_holds
#print axioms readable_fits
#print axioms TcpRel.run_holds_first
#print axioms RunHolds.le_first

end TcpTop
