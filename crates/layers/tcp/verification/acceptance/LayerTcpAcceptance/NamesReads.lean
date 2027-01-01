import LayerTcpAcceptance.StackCalls
import TcpLayer.Effect.Stream.NamedMut
import TcpLayer.Effect.Stream.SendRoom
import TcpLayer.Lemmas.Data.Send.FreeRunsLeft
import TcpLayer.Top.Answers.Send
import TcpLayer.Top.Calls.PlaceReads
import TcpLayer.Top.Calls.Reads
import TcpLayer.Top.Calls.Status

/-! # The runs of the reads by name

`names_of` puts the reads of `stackFns.names` together. `room_open` and `room_none` are the free room a name
is given, and `names_nothing` is all the reads of a name whose row, if any, is CLOSED and keeps nothing. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open TcpLayerTopInv TcpLayerTopJoin TcpTop TcpLayerAnswers
open fictionet_interface_streams.tcp (TcpName)

set_option autoImplicit false

namespace TcpLayerAcceptance

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {s : Tcp M Bf Rn Rw Ow} {who : TcpName} {row : conn.Conn Bf Rn}

/-- The reads of a name, together. -/
theorem names_of {status readable refusal room back} (isStatus : stream.Tcp.status mem s who = ok status)
    (isReadable : stream.Tcp.readable mem s who = ok readable)
    (isRefusal : stream.Tcp.read_refusal mem s who = ok refusal)
    (isRoom : stream.Tcp.send_room mem s who = ok (room, back)) :
    (stackFns mem).names s who = ok { status, readable, refusal, room } := by
  simp only [stackFns, isStatus, isReadable, isRefusal, isRoom, Std.bind_ok, Std.uncurry_apply_pair]

/-- An open row gives the room its send buffer has free, in two runs of which the first is not empty. -/
theorem room_open (laws : TcpStorageLaws mem) (present : SlotSome mem s who.row row)
    (live : TcpEffect.namesLiveRow who row) (ring : RingWf (bufLaw laws) row.send_buffer) :
    ∃ room back, stream.Tcp.send_room mem s who = ok (room, back) ∧
      match room with
      | none => sendSize row = row.send_buffer.len.val
      | some (first, second) => 0 < first.length ∧
          first.length + second.length + row.send_buffer.len.val = sendSize row := by
  obtain ⟨seat, back, read, select⟩ := laws.rows.1 s.rows who.row
  obtain rfl := Library.ok_inj (read.symm.trans present.choose_spec.2.2)
  obtain ⟨runs, put, free, -⟩ := TcpLayerTopDataSendRoom.free_runs_left (bufLaw laws) row.send_buffer ring
  have size := TcpLayerTopDataSendRoom.free_runs_size (bufLaw laws) ring free
  have fits : row.send_buffer.len.val ≤ sendSize row := ring.sized.2.1
  refine ⟨runs, _, (TcpEffect.send_room_effect mem s who _ _).mpr
    (.live (named := (TcpEffect.named_mut_effect mem s who _ _).mpr (.live (lookup := select) (current := live)))
      (free := free)), ?_⟩
  unfold sendSize at fits ⊢
  cases runs with
  | none => dsimp only at size ⊢; omega
  | some runs => obtain ⟨first, second⟩ := runs; exact ⟨size.1, by have := size.2; omega⟩

/-- A name that no open row has is given no room. -/
theorem room_none (laws : TcpStorageLaws mem)
    (closed : ∀ row, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows who.row = ok (some row) →
      ¬ TcpEffect.namesLiveRow who row) :
    ∃ back, stream.Tcp.send_room mem s who = ok (none, back) := by
  obtain ⟨seat, back, read, select⟩ := laws.rows.1 s.rows who.row
  have none_ {put} (named : TcpEffect.NamedMutRun mem s who none put) :
      ∃ back, stream.Tcp.send_room mem s who = ok (none, back) :=
    ⟨_, (TcpEffect.send_room_effect mem s who _ _).mpr
      (.missing (named := (TcpEffect.named_mut_effect mem s who _ _).mpr named))⟩
  cases seat with
  | none => exact none_ (.missing (lookup := select))
  | some row => exact none_ (.stale (lookup := select) (expired := closed row read))

/-- The reads of a name whose row, if any, is CLOSED and keeps nothing. -/
theorem names_nothing (laws : TcpStorageLaws mem)
    (rings : ∀ row, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows who.row = ok (some row) →
      TcpEffect.ownsName row who.generation → RingWf (bufLaw laws) row.recv_buffer)
    (gone : ∀ row, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows who.row = ok (some row) →
      TcpEffect.ownsName row who.generation → row.incarnation.state = .Closed ∧
        row.recv_buffer.len = 0#usize ∧ row.incarnation.recv.fin = false ∧ row.incarnation.ended = none) :
    ∃ r, (stackFns mem).names s who = ok r ∧ r.Nothing := by
  obtain ⟨seat, _, read, -⟩ := laws.rows.1 s.rows who.row
  obtain ⟨first, second, readable, empty, held⟩ := TcpLayerTopDataRecv.tcp_readable_spec mem laws s who rings
  obtain ⟨back, room⟩ := room_none laws fun row there live => live.1 (gone row there live.2).1
  have status : stream.Tcp.status mem s who = ok none :=
    status_none read fun row is owned => (gone row (is ▸ read) owned).1
  have none_ : first.val ++ second.val = [] := by
    cases seat with
    | none => exact empty read
    | some row =>
      by_cases owned : TcpEffect.ownsName row who.generation
      · refine List.eq_nil_of_length_eq_zero ?_
        rw [(held row read).1 owned, TcpLayerTopDataRing.ringBytes_length _ _ (rings row read owned), (gone row read owned).2.1]
        rfl
      · exact (held row read).2 owned
  have refusal : stream.Tcp.read_refusal mem s who = ok (some .ConnectionDoesNotExist) := by
    cases seat with
    | none => exact read_refusal_eq read
    | some row =>
      by_cases owned : TcpEffect.ownsName row who.generation
      · obtain ⟨closed, nothing, fin, ended⟩ := gone row read owned
        rw [read_refusal_nothing read owned.1 owned.2 nothing]
        simp [readEnd, TcpEffect.receiveEnd, toldAs, fin, closed, ended]
      · exact (read_refusal_eq read).trans (congrArg ok (ite_eq_right owned))
  obtain ⟨a, b⟩ := List.append_eq_nil_iff.mp none_
  exact ⟨_, names_of status readable refusal room, rfl, a, b, rfl, rfl⟩

end TcpLayerAcceptance
