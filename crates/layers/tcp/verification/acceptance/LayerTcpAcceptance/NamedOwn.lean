import LayerTcpAcceptance.NamedSendClose
import TcpLayer.Top.Join.CallFree

/-! # The answer to a call on a name, in the invariant's reading

`named_open` puts the calls together for a row that is not CLOSED. `closed_refused` is the row that is: every
call is refused with "connection does not exist", and RECEIVE too when the row keeps nothing. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopJoin TcpLayerAnswers TcpLayerStepClock TcpEffect TcpLayerTopFrameSendHeld
open fictionet_interface_streams.tcp (TcpHostAnswer TcpHostCall TcpName)

set_option autoImplicit false

namespace TcpLayerAcceptance

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : TcpHostConfig} {key : Std.Array U8 32#usize}
  {cookieKey : Option TcpCookieKey} {deviceMtu : U32}
  {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
  {row : conn.Conn Bf Rn} {inc : Inc Msg} {who : TcpName} {now : U64} {call : TcpHostCall}
  {octets : Slice U8} {answer : TcpHostAnswer} {read : List U8}

/-- The row that a RELEASE or a SET changes is the one that is there. -/
private theorem row_mut_of_present (laws : TcpStorageLaws mem) (present : SlotSome mem s who.row row) :
    ∃ back, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut (stepped s now).rows who.row =
      ok (some row, back) := by
  have holds : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row (stepped s now).rows
      who.row = ok (some row) := by
    rw [stepped_eq]
    exact present.choose_spec.2.2
  obtain ⟨entry, back, there, select⟩ := laws.rows.1 (stepped s now).rows who.row
  obtain rfl := Library.ok_inj (there.symm.trans holds)
  exact ⟨back, select⟩

/-- A call on a connection that is not CLOSED. -/
theorem named_open {log : List TcpSettleEv} (base : project log = l)
    (clock : ClockInv mem laws config key cookieKey deviceMtu s l)
    (reads : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog l) cs (tcpCookieTags cookieKey))
    (rows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (bounds : NotBeforeInv deviceMtu mem laws s cs l) (due : DueInv deviceMtu mem laws s cs l)
    (active : ActiveRowInc deviceMtu mem laws s cs l who.row row inc)
    (named : ownsName row who.generation) (asked : calledName call = some who)
    (run : inPlaceCall mem s now (call, octets) = ok ((answer, read), s'))
    {stands : Stands}
    (stand : stands = match row.state with | .Listen => .listens | _ => .connected) :
    NamedAnswer (sendSize row) inc.agreed (entries inc.log) (Reached log now) stands
      octets.val.length answer call := by
  have open_ : stands ≠ .closed := by rw [stand]; split <;> exact nofun
  have made := in_place_call run
  obtain ⟨back, select⟩ := row_mut_of_present laws (now := now) active.1
  cases call <;> cases asked
  case SendWritten => exact send_in_place reads rows bounds due active named run stand
  case ReceiveRead => exact receive_named reads rows active named made open_
  case Close => exact close_named rows active named made open_
  case Abort => exact abort_named base clock bounds active named made open_
  case Release => exact (taken_named named (release_answer select made)).2 active.2.1 stands open_
  case Set => exact (taken_named named (set_answer select made)).2 active.2.1 stands open_
  case Status => exact (status_named rows active.1 named made).2 active.2.1 stands open_

/-- A call on a CLOSED row. `silent` is that the row keeps nothing for a RECEIVE. -/
theorem closed_refused (rows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (bounds : NotBeforeInv deviceMtu mem laws s cs l) (due : DueInv deviceMtu mem laws s cs l)
    (present : SlotSome mem s who.row row) (closed : row.incarnation.state = .Closed)
    (named : ownsName row who.generation) (asked : calledName call = some who)
    (run : inPlaceCall mem s now (call, octets) = ok ((answer, read), s'))
    (silent : (∃ count, call = .ReceiveRead who count) →
      row.recv_buffer.len = 0#usize ∧ row.incarnation.recv.fin = false ∧ row.incarnation.ended = none) :
    answer = .Refused .ConnectionDoesNotExist := by
  have made := in_place_call run
  obtain ⟨back, select⟩ := row_mut_of_present laws (now := now) present
  have dead : ¬ namesLiveRow who row := fun live => live.1 closed
  cases call <;> cases asked
  case SendWritten =>
    obtain ⟨rows₁, held, sent⟩ := in_place_send (laws := laws) (fun other found => by
      obtain rfl := Option.some.inj (Library.ok_inj (present.choose_spec.2.2.symm.trans found))
      exact fun own => (rows.slot_wf who.row row present).send_wf (LetGo.not_of_held own.2)) run
    obtain ⟨rowsAfter, -, -⟩ := witness_of_rowsHeld held rows bounds due
    obtain ⟨row₁, present₁, _, rfl, -, -⟩ := held.slot_fwd present
    exact send_named_ended rowsAfter present₁ closed named sent
  case ReceiveRead count =>
    obtain ⟨len, fin, ended⟩ := silent ⟨count, rfl⟩
    obtain ⟨-, owned⟩ := receive_answer rows (by rw [stepped_eq]) present made
    obtain ⟨told, said, is⟩ := (owned named).1 .ConnectionDoesNotExist (by
      unfold receiveRefusal receiveEnd
      simp [len, fin, closed, ended])
    rw [tcp_error_of_eq] at said
    obtain rfl := Library.ok_inj said
    exact is
  case Close => exact close_named_ended rows present closed named made
  case Abort =>
    exact (abort_answer laws.rows (by rw [stepped_eq]; exact present.choose_spec.2.2) made).1 dead
  case Release => exact (release_answer select made).1 dead
  case Set => exact (set_answer select made).1 dead
  case Status => exact (status_named rows present named made).1 closed

end TcpLayerAcceptance
