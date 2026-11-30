import Modbus.Witnesses.Fixtures

section

namespace Modbus
set_option maxRecDepth 100000

-- [TCP] 4.4.1.3: gateway replies identify the requested serial device.
example : clientReceive [⟨1, .readCoils 0 1, .gateway 7, 0, 0⟩]
    { transactionId := 1, protocolId := 0, unitId := 8, pdu := [1, 1, 1] } =
    .confirmation ⟨1, .readCoils 0 1, .gateway 7, 0, 0⟩ (.negative .badUnitId) := by rfl
-- A directly connected server's Unit Identifier is discarded.
example : clientReceive [⟨1, .readCoils 0 1, .direct, 0, 0⟩]
    { transactionId := 1, protocolId := 0, unitId := 8, pdu := [1, 1, 1] } =
    .confirmation ⟨1, .readCoils 0 1, .direct, 0, 0⟩
      (.positive (.normal (.readCoils [true]))) := by rfl

-- [TCP] 4.2.3: an unconfigured peer is denied in security mode.
example : ¬ ConnectionAuthorized true (fun _ => none) 1 := by
  simp [ConnectionAuthorized]
-- [TCP] 4.1: an additional service port does not replace port 502.
example : ¬ ListeningPortsOk 1502 [1502] := by
  simp [ListeningPortsOk]

-- [APP] 6.21: repeating an object from an earlier page is not a continuation.
example :
    let client : Client :=
      { maxTransactions := 2, maxRetries := 1, connected := true,
        pending := [⟨2, .readDeviceIdentification .basic 1, .direct, 0, 0⟩],
        deviceIdStreams :=
          [⟨0, .direct,
            { code := .basic, conformity := 1, moreFollows := true,
              nextObjectId := 1, objects := [(0, []), (2, [])] }, [0, 2]⟩] }
    client.receive
      { transactionId := 2, protocolId := 0, unitId := 0xFF,
        pdu := [0x2B, 0x0E, 1, 1, 0, 0, 2, 1, 0, 2, 0] } =
      .confirmation ⟨2, .readDeviceIdentification .basic 1, .direct, 0, 0⟩
        (.negative .badDeviceIdStream) := by rfl

-- [APP] 6.21: the last page completes the same stream in its device order.
example :
    let client : Client :=
      { maxTransactions := 2, maxRetries := 1, connected := true,
        pending := [⟨2, .readDeviceIdentification .basic 1, .direct, 0, 0⟩],
        deviceIdStreams :=
          [⟨0, .direct,
            { code := .basic, conformity := 1, moreFollows := true,
              nextObjectId := 1, objects := [(0, []), (2, [])] }, [0, 2]⟩] }
    client.receive
      { transactionId := 2, protocolId := 0, unitId := 0xFF,
        pdu := [0x2B, 0x0E, 1, 1, 0, 0, 1, 1, 0] } =
      .confirmation ⟨2, .readDeviceIdentification .basic 1, .direct, 0, 0⟩
        (.positive (.normal (.readDeviceIdentification
          { code := .basic, conformity := 1, moreFollows := false,
            nextObjectId := 0, objects := [(1, [])] }))) := by rfl


example : clientReceive []
    ⟨0x1501, 0, 0xFF, [3, 2, 0, 1]⟩ = .discard := by rfl
example : clientReceive [⟨0x1501, .readHoldingRegisters 4 1, .direct, 0, 0⟩]
    ⟨0x1501, 1, 0xFF, [3, 2, 0, 1]⟩ =
    .confirmation ⟨0x1501, .readHoldingRegisters 4 1, .direct, 0, 0⟩
      (.negative .badProtocolId) := by rfl

-- TCP figures 11-12: a named protocol-level demand/confirmation trace.
example :
    ClientStep exampleClientIdle (.demand .direct (.readHoldingRegisters 4 1))
      exampleClientWaiting [.send exampleRequestAdu] ∧
    ClientStep exampleClientWaiting (.response exampleResponseAdu)
      exampleClientIdle [.positive 0x1501 (.normal (.readHoldingRegisters [42]))] := by
  constructor
  · refine ⟨exampleClientsValid.1, exampleClientsValid.2, rfl, rfl, rfl,
      Or.inl ⟨by decide, exampleRequestAdu, ?_, rfl, rfl, rfl⟩⟩
    refine ⟨rfl, by decide, by decide, rfl, Or.inl rfl, ?_, trivial⟩
    have encoded : EncodesRequest (.readHoldingRegisters 4 1)
        (encodeRequest (.readHoldingRegisters 4 1)) := rfl
    simp [ClientPendingOk, exampleRequestAdu, exampleClientIdle, encoded]
  · exact ⟨exampleClientsValid.2, exampleClientsValid.1, rfl, rfl, rfl, rfl, rfl, rfl⟩

-- A named bad trace confirms a different value than the received register.
example : ¬ ClientStep exampleClientWaiting (.response exampleResponseAdu)
    exampleClientIdle exampleBadClientActions := by
  intro h
  have wrong := h.2.2.2.2.2.2.2
  exact (by decide : exampleBadClientActions ≠
    [.positive 0x1501 (.normal (.readHoldingRegisters [42]))]) wrong


end Modbus

end

section

set_option autoImplicit false
namespace Modbus.ClientWitness
open Modbus Modbus.RoundTrip
set_option maxRecDepth 100000
/-! ## The do-nothing client does not meet the rules -/

/-- A demand is answered: the request is sent, or the user application is
told that no transaction is available ([TCP] figure 12). -/
theorem demand_acts {c c' : Client} {tg : UnitTarget} {rq : Request} {op : Nat}
    {acts : List ClientAction} (h : ClientStep c (.demand tg rq op) c' acts) : acts ≠ [] := by
  obtain ⟨-, -, -, -, -, h⟩ := h
  rcases h with ⟨-, -, -, -, -, rfl⟩ | ⟨-, -, rfl⟩ <;> simp

/-- A response to a pending transaction is confirmed ([TCP] 4.4.1.3: "the
response must be parsed in order to send a MODBUS Confirmation to the User
Application (positive or negative confirmation)"). -/
theorem response_acts {c c' : Client} {a : Adu} {acts : List ClientAction}
    (h : ClientStep c (.response a) c' acts) (hp : ∃ t ∈ c.pending, t.tid = a.transactionId) :
    acts ≠ [] := by
  obtain ⟨-, -, -, -, -, h⟩ := h
  simp only at h
  split at h
  · rename_i hr
    obtain ⟨t, ht, he⟩ := hp
    exact absurd he (receive_discard hr t ht)
  · rw [h.2.2]; simp
  · rw [h.2.2]; simp

/-- A response timer of a pending transaction expiring leads to a retry or
a negative confirmation ([TCP] figure 11). -/
theorem timer_acts {c c' : Client} {tid : Nat} {acts : List ClientAction}
    (h : ClientStep c (.timerExpired tid) c' acts) (hp : tid ∈ c.pending.map Txn.tid) :
    acts ≠ [] := by
  obtain ⟨-, -, -, -, -, h⟩ := h
  simp only at h
  split at h
  · rename_i hf
    obtain ⟨t, ht, he⟩ := List.mem_map.1 hp
    have := List.find?_eq_none.1 hf t ht
    simp [he] at this
  · rcases h with ⟨-, -, -, -, -, rfl⟩ | ⟨-, -, -, rfl⟩ <;> simp

theorem budget_zero {c : Client} (h : Inv c) (hb : budget c = 0) : c.pending = [] := by
  cases hp : c.pending with
  | nil => rfl
  | cons t l =>
    have hr := h.retries t (by rw [hp]; exact List.mem_cons_self ..)
    unfold budget at hb
    rw [hp] at hb
    simp only [List.map_cons, List.sum_cons] at hb
    omega

end Modbus.ClientWitness

end

section

set_option autoImplicit false

/-!
# The TCP connection rules ([TCP] 4.1-4.3)

* Never stuck: a server with a well-formed connection pool can take every
  incoming connection request to an allowed outcome (`accept_total`); a
  client can open a connection whenever it picks a fresh source port
  above 1024 (`open_total`); either side can accept the peer's close of any
  connection (`remoteClose_total`).
* Do-nothing: a server that refuses an authorized, unmarked peer while its
  ordinary pool has room does not meet the rules (`accept_not_refused`).
* Satisfiable at once: `modbus_satisfiable` puts together a device that
  starts as a new server and answers every PDU with an allowed step, a new
  client that has an allowed step for every event, and a configuration
  that meets every connection, port, address, socket and flow rule.
-/

namespace Modbus.Witness

open Modbus Modbus.RoundTrip Modbus.ClientWitness

set_option maxRecDepth 100000

theorem filter_append_server (q : TcpConnection → Bool) (l : List TcpConnection) (x : TcpConnection)
    (hx : q x = false) : (l ++ [x]).filter q = l.filter q := by
  simp [List.filter_append, hx]

/-- A server does not refuse an authorized, unmarked peer while its
ordinary pool has room ([TCP] 4.2.1.1, 4.2.3). -/
theorem accept_not_refused {p : ConnectionPolicy} {ports : List Nat} {cs cs' : List TcpConnection}
    {x : TcpConnection} (h : AcceptConnection p ports cs x cs' false)
    (ha : ConnectionAuthorized p.securityMode p.permission x.peer) (hm : p.marked x.peer = false)
    (hroom : (poolConnections p false cs).length < p.ordinaryCapacity) : False := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, h⟩ := h
  simp [ha, hm, hroom] at h

/-- Either side accepts the peer's close of any connection ([TCP] 4.2.1
rule 2: "the MODBUS client must be capable of accepting a close request
from the server and closing the connection"; 4.2.1.1). -/
theorem remoteClose_total (p : ConnectionPolicy) (ports : List Nat) (cs : List TcpConnection)
    (v : TcpConnection) (hcs : TcpConnectionsOk ports cs) (hp : PoolsOk p cs) (hv : v ∈ cs) :
    ConnectionClose p true cs v (cs.filter fun c => c.id ≠ v.id) :=
  ⟨hp, poolsOk_filter _ hp, hcs.2.1, hv, Or.inl rfl, rfl⟩

end Modbus.Witness

end
