import TcpLayer.Top.Ran.ReadStep
import TcpLayer.Top.Ran.WriteStep
import TcpLayer.Top.Calls.CallsRan

/-! # A call by place, as a run

A program that calls `write_send_at`, `read_recv_at`, `close_at` or `abort_at` knows the place of a connection. The run puts
the call on record under the name of the row there. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open TcpLayerTopDataRing (ringBytes)
open TcpLayerTopInv TcpLayerTopJoin TcpProtoSpec.HostCalls

set_option autoImplicit false

namespace TcpTop

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem} {config : TcpHostConfig}
  {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey} {deviceMtu : U32} {opens : Usize → Prop} {now : U64}
  {host next : Tcp M Bf Rn Rw Ow} {log : List TcpSettleEv} {events : List LayerEvSettle} {at_ count : Usize}

/-- At a place no name but that of the row has a STATUS. -/
theorem place_named {seat : Option (conn.Conn Bf Rn)}
    (read : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row host.rows at_ = ok seat) {generation : U64}
    (is : ∀ row, seat = some row → row.incarnation.state ≠ .Closed → row.orphaned = false → generation = row.generation)
    (other : U64) (apart : other ≠ generation) : stream.Tcp.status mem host ⟨at_, other⟩ = ok none :=
  status_none read fun row here owned => by_contra fun open_ => apart (owned.1.symm.trans (is row here open_ owned.2).symm)

/-- A write that took octets is a SEND of them, on the connection of the row there. -/
theorem CallsRan.of_write (live : TcpRel mem laws config key cookieKey deviceMtu host log events) {data taken : Slice U8}
    (ran : stream.Tcp.write_send_at mem host now at_ data = ok (.Ok count, next)) (some_ : count ≠ 0#usize)
    (is : taken.val = data.val.take count.val) :
    ∃ row, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row host.rows at_ = ok (some row) ∧
      CallsRan mem deviceMtu opens now host
        [(.inl (.SendWritten ⟨at_, row.generation⟩ (Slice.len taken) false, taken), .inl (.Taken, []))] next := by
  rcases TcpRan.write_ran (opens := opens) live ran with ⟨-, none_⟩ | ⟨_, row, same, read, -, ⟨open_, owned, fits⟩, -⟩
  · exact absurd (none_ _ rfl) some_
  cases same
  have size : taken.val.length = count.val := by rw [is, List.length_take]; exact Nat.min_eq_left fits
  have len : Slice.len taken = count := UScalar.eq_of_val_eq ((Slice.len_val taken).trans size)
  obtain ⟨_, told⟩ := TcpRan.status_of_row live read open_ owned
  exact ⟨row, read, .sent told (len.symm ▸ ran) (fun none_ => some_ (UScalar.eq_of_val_eq (by simpa [none_] using size.symm)))
    (is ▸ List.take_prefix ..) (.nil _)⟩

/-- A read that gave octets is a RECEIVE of as many, on the connection of the row there. -/
theorem CallsRan.of_read (live : TcpRel mem laws config key cookieKey deviceMtu host log events) {out filled : Slice U8}
    {owes : Bool} (data : Slice U8)
    (ran : stream.Tcp.read_recv_at mem host now at_ out = ok (.Ok (count, owes), next, filled)) (some_ : count ≠ 0#usize) :
    ∃ row, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row host.rows at_ = ok (some row) ∧
      CallsRan mem deviceMtu opens now host [(.inl (.ReceiveRead ⟨at_, row.generation⟩ count, data),
        .inl (.Received count, ringBytes (bufLaw laws) row.recv_buffer))] next := by
  rcases TcpRan.read_ran (opens := opens) live ran with ⟨-, none_⟩ | ⟨_, _, row, same, read, -, owned, unread, -⟩
  · exact absurd (none_ _ _ rfl) some_
  cases same
  obtain ⟨first, second, ready⟩ := readable_ok live ⟨at_, row.generation⟩
  obtain ⟨octets, size⟩ := owned_runs live read ⟨rfl, owned⟩ ready
  refine ⟨row, read, ?_⟩
  rw [octets]
  refine .received (nm := ⟨at_, row.generation⟩) ready (fun none_ => ?_) ran some_ (.nil _)
  rw [none_, readable_second_nil_of_first_nil live ready none_] at size
  exact unread.ne size

#print axioms place_named
#print axioms CallsRan.of_write
#print axioms CallsRan.of_read

end TcpTop
