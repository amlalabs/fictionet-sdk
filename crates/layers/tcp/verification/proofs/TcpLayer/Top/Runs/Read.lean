import TcpLayer.Lemmas.RowsInvPlus.Host.Steps
import TcpLayer.Top.Calls.UnnamedRow
import TcpLayer.Top.Runs.RunHolds

/-! # What `Tcp::readable` says of the first run

For a host of the relation. The first run that is shown holds (`TcpRel.run_holds_first`), and a run that holds and
is ready lies in the first one (`RunHolds.le_first`). -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open fictionet_interface_streams.tcp (TcpName)
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostCalls TcpLayerTopInv TcpLayerTopJoin
open TcpLayerTopRowsInvPlus (slotRecordId_owned)

set_option autoImplicit false

namespace TcpTop

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : TcpHostConfig} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey} {deviceMtu : U32}
  {s : Tcp M Bf Rn Rw Ow} {log : List TcpSettleEv} {h : List LayerEvSettle}
  {nm : TcpName} {first second : Slice U8} {k : Nat}

private theorem receive_ring (rel : TcpRel mem laws config key cookieKey deviceMtu s log h) {i : Usize}
    {row : conn.Conn Bf Rn} (slot : SlotSome mem s i row) :
    RingWf (bufLaw laws) row.recv_buffer ∧
      ((bufLaw laws).view row.recv_buffer.storage).length = ((config.after log).receive_bytes (slotRecordId i row)).val := by
  obtain ⟨-, _, base, -⟩ := rel
  obtain ⟨_, _, rows, -⟩ := base.witness
  have wf := rows.rows.slot_wf i row slot
  exact ⟨wf.recv_ring, wf.recv_storage⟩

/-- The start of a receive ring lies in the ring. -/
theorem TcpRel.run_holds (rel : TcpRel mem laws config key cookieKey deviceMtu s log h)
    (nm : TcpName) : RunHolds mem ((config.after log).places (tcpNameId nm)) s nm 0 := fun row slot own _ => by
  obtain ⟨⟨-, -, inside, empty⟩, size⟩ := receive_ring rel slot
  rw [slotRecordId, own] at size
  change _ = ((config.after log).places (tcpNameId nm)).receive_bytes.val at size
  omega

/-- Two logs of one host say the same of a ring that lies ahead whole. -/
theorem RunHolds.whole {log' : List TcpSettleEv} {h' : List LayerEvSettle} {places : RowPlaces}
    (rel : TcpRel mem laws config key cookieKey deviceMtu s log h)
    (rel' : TcpRel mem laws config key cookieKey deviceMtu s log' h')
    (holds : RunHolds mem ((config.after log).places (tcpNameId nm)) s nm
      ((config.after log).places (tcpNameId nm)).receive_bytes.val)
    (is : places = (config.after log').places (tcpNameId nm)) :
    RunHolds mem places s nm places.receive_bytes.val := fun row slot own open_ => by
  have size := (receive_ring rel slot).2.symm.trans (receive_ring rel' slot).2
  rw [slotRecordId, own] at size
  change ((config.after log).places (tcpNameId nm)).receive_bytes.val =
    ((config.after log').places (tcpNameId nm)).receive_bytes.val at size
  have := holds row slot own open_
  rw [is]
  omega

/-- No octet is ready, or a row holds what is ready and the first run goes to the end of its ring. -/
private theorem ready_cases (rel : TcpRel mem laws config key cookieKey deviceMtu s log h)
    (runs : stream.Tcp.readable mem s nm = ok (first, second)) :
    first.length + second.length = 0 ∨ ∃ row, SlotSome mem s nm.row row ∧ TcpEffect.ownsName row nm.generation ∧
      first.length + second.length = row.recv_buffer.len.val ∧
      first.length = min row.recv_buffer.len.val
        (((config.after log).places (tcpNameId nm)).receive_bytes.val - row.recv_buffer.start.val) := by
  cases (TcpEffect.readable_effect mem s nm _).mp runs with
  | missing => exact .inl rfl
  | @live row _ named ready =>
    cases (TcpEffect.named_effect mem s nm _).mp named with
    | live read owned =>
      obtain ⟨-, _, base, -⟩ := id rel
      obtain ⟨_, _, rows, -⟩ := base.witness
      have slot := slotSome_of_read laws (rows.rows.count_ok.imp fun _ => And.left) read
      obtain ⟨wf, size⟩ := receive_ring rel slot
      rw [slotRecordId_owned owned] at size
      exact .inr ⟨row, slot, owned, by simpa using (owned_runs rel read owned runs).2,
        size ▸ TcpLayerTopDataRing.ring_front_first (bufLaw laws) row.recv_buffer wf ready⟩

/-- The two runs that are shown fit in the ring. -/
theorem readable_fits (rel : TcpRel mem laws config key cookieKey deviceMtu s log h)
    (runs : stream.Tcp.readable mem s nm = ok (first, second)) :
    first.length + second.length ≤ ((config.after log).places (tcpNameId nm)).receive_bytes.val := by
  rcases ready_cases rel runs with none_ | ⟨row, slot, owned, total, -⟩
  · omega
  · obtain ⟨wf, size⟩ := receive_ring rel slot
    rw [slotRecordId_owned owned] at size
    change _ = ((config.after log).places (tcpNameId nm)).receive_bytes.val at size
    have := wf.2.1
    omega

/-- The first run that is shown holds. -/
theorem TcpRel.run_holds_first (rel : TcpRel mem laws config key cookieKey deviceMtu s log h)
    (runs : stream.Tcp.readable mem s nm = ok (first, second)) :
    RunHolds mem ((config.after log).places (tcpNameId nm)) s nm first.length :=
  fun row slot own open_ => by
  have inside := rel.run_holds nm row slot own open_
  rcases ready_cases rel runs with none_ | ⟨_, found, -, -, size⟩
  · omega
  · obtain rfl := SlotSome.unique found slot
    omega

/-- Octets that are ready and in a run that holds are in the first run. -/
theorem RunHolds.le_first (holds : RunHolds mem ((config.after log).places (tcpNameId nm)) s nm k)
    (rel : TcpRel mem laws config key cookieKey deviceMtu s log h)
    (runs : stream.Tcp.readable mem s nm = ok (first, second)) (ready : k ≤ first.length + second.length) :
    k ≤ first.length := by
  rcases ready_cases rel runs with none_ | ⟨row, slot, owned, total, size⟩
  · omega
  · by_cases spent : Spent row
    · have : row.recv_buffer.len.val = 0 := by simpa using congrArg UScalar.val (spent.2 owned.2)
      omega
    · have := holds row slot owned.1 spent
      omega

#print axioms TcpRel.run_holds
#print axioms readable_fits
#print axioms TcpRel.run_holds_first
#print axioms RunHolds.le_first

end TcpTop
