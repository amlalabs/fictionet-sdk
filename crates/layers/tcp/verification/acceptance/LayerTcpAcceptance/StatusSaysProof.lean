import LayerTcpAcceptance.RowSays
import TcpLayer.Lemmas.Timers.Reset.OweWithResetExact
import TcpLayer.Top.Calls.Status
import TcpLayer.Top.Join.ListenEmpty

/-! # What STATUS answers is what the log says (RFC 9293 3.9.1.5, 3.10.6)

`status_says`: the STATUS of an open row (`StatusOf`) against a log that says what the row does (`RowSays`).
`listen_unacked`: a connection in LISTEN was given no octet to SEND. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopJoin TcpTop
open TcpEffect (listeningNetwork)
open TcpLayerTopHandshakeArriveDispatch
open TcpLayerTopTimersReset (tcpToAddr_v4_be tcpToAddr_v6_be)
open fictionet_interface_streams.tcp (TcpStatus)

set_option autoImplicit false

namespace TcpLayerAcceptance

section Sockets

variable {B E : Type} {refB : core.convert.AsRef B (Slice U8)} {mutB : core.convert.AsMut B (Slice U8)}
  {row : conn.Conn B E} {status : TcpStatus}

/-- In LISTEN: the socket the passive OPEN gave, and no other end. -/
theorem sockets_listen (of : StatusOf refB mutB row status) (listens : row.incarnation.state = .Listen) :
    SocketsOk status ⟨[], [⟨boundToAddr row.bound, UInt16.ofNat row.ends.local_port.val, none⟩]⟩ := by
  obtain ⟨named, port⟩ := of.listen listens
  have ends : ∃ here, AddressIs status.local_address (boundToAddr row.bound) ∧
      tcpToAddr status.remote_address = here ∧ unspecifiedSource here = true := by
    cases bound : row.bound with
    | Any | V4 here =>
      rw [bound, listeningNetwork, TcpEffect.addresses_of_v4] at named
      obtain ⟨own, other⟩ := Prod.mk.inj (Library.ok_inj named)
      rw [← own, ← other]
      exact ⟨_, by first | exact tcpToAddr_v4_be _ | (unfold AddressIs boundToAddr; rw [tcpToAddr_v4_be]; rfl),
        tcpToAddr_v4_be _, rfl⟩
    | V6 here =>
      rw [bound, listeningNetwork, TcpEffect.addresses_of_v6] at named
      obtain ⟨own, other⟩ := Prod.mk.inj (Library.ok_inj named)
      rw [← own, ← other]
      exact ⟨_, tcpToAddr_v6_be _, tcpToAddr_v6_be _, rfl⟩
  obtain ⟨here, own, other, none_⟩ := ends
  refine ⟨own, by rw [of.local_port], ?_, by rw [port]; rfl⟩
  change unspecifiedSource (tcpToAddr status.remote_address) = true
  rw [other, none_]

/-- Past LISTEN: the sockets of the connection. -/
theorem sockets_connected (of : StatusOf refB mutB row status) (past : row.incarnation.state ≠ .Listen) :
    SocketsOk status ⟨[endsToPair row.ends], []⟩ := by
  obtain ⟨named, port⟩ := of.connected past
  change addresses_of row.ends.network = _ at named
  have local_ : status.local_port = row.ends.local_port := of.local_port
  change status.remote_port = row.ends.remote_port at port
  unfold SocketsOk endsToPair
  rw [local_, port]
  cases network : row.ends.network with
  | V4 here there =>
    rw [network, TcpEffect.addresses_of_v4] at named
    obtain ⟨own, other⟩ := Prod.mk.inj (Library.ok_inj named)
    rw [← own, ← other]
    exact ⟨tcpToAddr_v4_be _, rfl, tcpToAddr_v4_be _, rfl⟩
  | V6 here there =>
    rw [network, TcpEffect.addresses_of_v6] at named
    obtain ⟨own, other⟩ := Prod.mk.inj (Library.ok_inj named)
    rw [← own, ← other]
    exact ⟨tcpToAddr_v6_be _, rfl, tcpToAddr_v6_be _, rfl⟩

/-- The STATUS of a row says what the log does, where the log says what the row does. -/
theorem status_says (of : StatusOf refB mutB row status) {a : Agreed} {tr : List (Entry Msg)}
    {record : Lookup.Records AddressesRoutes.Address} {buffer : Nat} (spoken : RowSays row a tr (standsOf record))
    (queued : row.send_buffer.len.val = unacked a tr)
    (room : status.room.val + row.send_buffer.len.val = buffer) (sockets : SocketsOk status record) :
    StatusSays buffer a tr record status := by
  have told : stateTold row.incarnation.state = some status.state := by
    have told := of.state
    rw [TcpEffect.tcp_state_of_eq] at told
    cases at_ : row.incarnation.state <;> rw [at_] at told <;> exact Library.ok_inj told
  refine ⟨spoken.state.symm.trans told, by rw [of.ready]; exact spoken.unread,
    by rw [of.queued]; exact queued, by rw [of.queued]; exact room, ?_,
    of.closed_there.trans spoken.peerFin.symm, sockets⟩
  exact Bool.eq_iff_iff.mpr (of.closed_here.trans spoken.closed.symm)

end Sockets

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : TcpHostConfig} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey} {deviceMtu : U32}
  {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {cs : Nat → List (Inc Msg)}
  {i : Usize} {row : conn.Conn Bf Rn} {inc : Inc Msg}

/-- A SEND is refused in LISTEN, so nothing was given to it. -/
theorem listen_unacked (active : ActiveRowInc deviceMtu mem laws s cs l i row inc) (listens : row.state = .Listen) :
    unacked inc.agreed (entries inc.log) = 0 := by
  obtain ⟨-, -, -, -, calls, -⟩ := active.2.2.2.listen_sync listens
  have none_ : sendStream (entries inc.log) = [] := by
    unfold sendStream
    rw [List.filterMap_eq_nil_iff.mpr fun e member => ?_]
    · rfl
    have may := calls e member
    cases e with
    | user t call => cases call <;> first | rfl | cases may
    | _ => rfl
  unfold unacked written
  rw [none_]
  exact Nat.zero_sub _

/-- The octets an open row has queued are those given to SEND and not acknowledged, in every state. -/
theorem queued_own
    (reads : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l)
      cs (tcpCookieTags cookieKey))
    (rows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (active : ActiveRowInc deviceMtu mem laws s cs l i row inc) (empty : TcpEffect.ListenEmpty row) :
    row.send_buffer.len.val = unacked inc.agreed (entries inc.log) := by
  by_cases listens : row.state = .Listen
  · rw [empty listens, listen_unacked active listens]
    rfl
  · refine queued_of_active reads rows active ?_
    have open_ := active.2.1
    cases state : row.state <;> trivial

end TcpLayerAcceptance
