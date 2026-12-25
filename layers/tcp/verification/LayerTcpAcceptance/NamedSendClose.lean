import LayerTcpAcceptance.NamedAnswers
import RfcFormTcpHeldEveryReading
import RfcFormTcpKept
import TcpLayer.Top.Answers.InPlace
import TcpLayer.Top.Answers.Send

/-! # The answers to SEND and CLOSE on a name, in the invariant's reading

`CloseAnswer` and `SendAnswer` for the row that holds the name. The count of a SEND is the octets it
wrote, which is what `inPlaceCall` hands the host. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerAnswers TcpLayerStepClock TcpEffect TcpLayerTopFrameSendHeld
open fictionet_interface_streams.tcp (TcpHostAnswer TcpName)

set_option autoImplicit false

namespace TcpLayerAcceptance

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
  {cookieKey : Option TcpCookieKey} {deviceMtu : U32}
  {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
  {row : conn.Conn Bf Rn} {inc : Inc Msg} {who : TcpName} {now : U64} {answer : TcpHostAnswer}

/-- CLOSE on a connection. -/
theorem close_named (rows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (active : ActiveRowInc deviceMtu mem laws s cs l who.row row inc)
    (named : ownsName row who.generation)
    (run : Tcp.host_close mem (stepped s now) (effNow s now) who = ok (answer, s'))
    {stands : Stands} (stand : stands ≠ .closed) :
    CloseAnswer (entries inc.log) answer stands := by
  have holds : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row (stepped s now).rows
      who.row = ok (some row) := by
    rw [stepped_eq]
    exact active.1.choose_spec.2.2
  obtain ⟨-, again, -, first⟩ := close_answer laws.rows holds run
  have called := closeCall_iff rows active
  suffices answer = if (entries inc.log).any Entry.closeCall then .Refused .ConnectionClosing
      else .Taken by
    cases stands with
    | closed => exact absurd rfl stand
    | listens | connected => exact this
  by_cases none_ : row.send.fin = .None
  · rw [ite_eq_right fun some_ => called.mp some_ none_]
    exact first named none_ active.2.1 fun closing => fin_of_closing active closing none_
  · rw [ite_eq_left (called.mpr none_)]
    exact again named none_

/-- CLOSE on a row that is CLOSED: its FIN is gone, so it is "connection does not exist". -/
theorem close_named_ended (rows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (present : SlotSome mem s who.row row) (closed : row.state = .Closed)
    (named : ownsName row who.generation)
    (run : Tcp.host_close mem (stepped s now) (effNow s now) who = ok (answer, s')) :
    answer = .Refused .ConnectionDoesNotExist := by
  have holds : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row (stepped s now).rows
      who.row = ok (some row) := by
    rw [stepped_eq]
    exact present.choose_spec.2.2
  exact (close_answer laws.rows holds run).2.2.1 named (rows.closed_fin_none who.row row present closed) closed

/-- SEND on a connection. `stands` is what the row's state says (`stands_of_active`). -/
theorem send_named {count : Usize} {urgent : Bool}
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog l) cs (tcpCookieTags cookieKey))
    (rows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (active : ActiveRowInc deviceMtu mem laws s cs l who.row row inc)
    (named : ownsName row who.generation)
    (run : Tcp.host_send mem (stepped s now) (effNow s now) who count urgent = ok (answer, s'))
    {stands : Stands}
    (stand : stands = match row.state with | .Listen => .listens | _ => .connected) :
    SendAnswer (sendSize laws row) inc.agreed (entries inc.log) count.val answer stands := by
  obtain ⟨-, owned⟩ := send_answer rows (by rw [stepped_eq]) active.1 run
  obtain ⟨refused, fits⟩ := owned named
  by_cases listens : row.state = .Listen
  · obtain rfl : stands = .listens := by rw [stand, listens]
    obtain ⟨told, said, is⟩ := refused _ (send_listen rows active.1 listens)
    rw [tcp_error_of_eq] at said
    obtain rfl := Library.ok_inj said
    exact is
  have open_ := active.2.1
  have four : HasFourTuple row.state := by
    cases state : row.state <;> trivial
  obtain rfl : stands = .connected := by
    rw [stand]
    cases state : row.state <;> first | rfl | exact absurd state listens
  obtain ⟨closing, before⟩ := send_connected reads rows active four
  have called := closeCall_iff rows active
  change if (entries inc.log).any Entry.closeCall = true then answer = .Refused .ConnectionClosing
    else (answer = .Taken ∧ written (entries inc.log) -
          ackedStreamOffset inc.agreed (proj (entries inc.log)) + count.val ≤ sendSize laws row) ∨
      (answer = .Refused .InsufficientResources ∧
        (sendSize laws row < written (entries inc.log) -
            ackedStreamOffset inc.agreed (proj (entries inc.log)) + count.val ∨
          streamEnd ≤ ackedStreamOffset inc.agreed (proj (entries inc.log)) + sendSize laws row))
  by_cases none_ : row.send.fin = .None
  · obtain ⟨free, queued, start⟩ := before none_
    rw [ite_eq_right fun some_ => called.mp some_ none_, queued]
    rcases fits free with ⟨is, room⟩ | ⟨is, full | past⟩
    · exact .inl ⟨is, room⟩
    · exact .inr ⟨is, .inl full⟩
    · exact .inr ⟨is, .inr (positions_used start (rows.iss_lt who.row row active.1) past)⟩
  · rw [ite_eq_left (called.mpr none_)]
    obtain ⟨told, said, is⟩ := refused _ (closing none_)
    rw [tcp_error_of_eq] at said
    obtain rfl := Library.ok_inj said
    exact is

/-- SEND on a row that is CLOSED. -/
theorem send_named_ended {count : Usize} {urgent : Bool}
    (rows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (present : SlotSome mem s who.row row) (closed : row.state = .Closed)
    (named : ownsName row who.generation)
    (run : Tcp.host_send mem (stepped s now) (effNow s now) who count urgent = ok (answer, s')) :
    answer = .Refused .ConnectionDoesNotExist := by
  obtain ⟨-, owned⟩ := send_answer rows (by rw [stepped_eq]) present run
  have none_ := rows.closed_fin_none who.row row present closed
  obtain ⟨told, said, is⟩ := (owned named).1 .ConnectionDoesNotExist (by
    change row.incarnation.send.fin = _ at none_
    change row.incarnation.state = _ at closed
    unfold sendRefusal
    rw [none_, closed])
  rw [tcp_error_of_eq] at said
  obtain rfl := Library.ok_inj said
  exact is

/-- A SEND of the application on a connection, with the octets it wrote. -/
theorem send_in_place {count : Usize} {urgent : Bool} {octets : Slice U8} {read : List U8}
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog l) cs (tcpCookieTags cookieKey))
    (rows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (bounds : NotBeforeInv deviceMtu mem laws s cs l) (due : DueInv deviceMtu mem laws s cs l)
    (active : ActiveRowInc deviceMtu mem laws s cs l who.row row inc)
    (named : ownsName row who.generation)
    (run : inPlaceCall mem s now (.SendWritten who count urgent, octets) = ok ((answer, read), s'))
    {stands : Stands}
    (stand : stands = match row.state with | .Listen => .listens | _ => .connected) :
    SendAnswer (sendSize laws row) inc.agreed (entries inc.log) octets.val.length answer stands := by
  obtain ⟨rows₁, held, sent⟩ := in_place_send (laws := laws) (fun other found => by
    obtain rfl := Option.some.inj (Library.ok_inj (active.1.choose_spec.2.2.symm.trans found))
    exact (rows.slot_wf who.row row active.1).send_ring) run
  obtain ⟨rowsAfter, -, -⟩ := witness_of_rowsHeld held rows bounds due
  obtain ⟨row₁, active₁, storage, rfl, size, -⟩ := active_of_held held active
  have answered := send_named reads rowsAfter active₁ named sent stand
  rw [Slice.len_val] at answered
  have same : sendSize laws { row with send_buffer := { row.send_buffer with storage := storage } } =
    sendSize laws row := size
  rw [same] at answered
  exact answered

/-- A record not given up whose last connection ended is held after its end. -/
theorem held_after_end
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog l) cs (tcpCookieTags cookieKey))
    (openFirst : OpenedLog (toHostLog l)) {nm : Nat} (inside : nm ∈ names (toHostLog l))
    (kept : ¬ RecordGivenUp (subLog nm (toHostLog l))) (member : inc ∈ cs nm)
    (over : ended inc.proto = true) : heldAfterEnd (entries inc.log) = true := by
  have none_ := Uniq.no_discards (reads.1 nm inside) (openFirst.first nm)
    (Uniq.passiveFirst_of_hostRules reads.2 nm) kept member
  change ended (proj (entries inc.log)) = true at over
  unfold heldAfterEnd
  rw [over, none_]
  rfl

end TcpLayerAcceptance
