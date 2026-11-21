import ModbusAduWitness
import ModbusClientWitness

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

theorem exists_oldest : ∀ (l : List TcpConnection), l ≠ [] →
    ∃ o ∈ l, ∀ c ∈ l, o.openedAt ≤ c.openedAt
  | [], h => absurd rfl h
  | [x], _ => ⟨x, by simp, by simp⟩
  | x :: y :: l, _ => by
    obtain ⟨o, ho, hmin⟩ := exists_oldest (y :: l) (by simp)
    by_cases hxo : x.openedAt ≤ o.openedAt
    · refine ⟨x, by simp, fun c hc => ?_⟩
      rcases List.mem_cons.1 hc with rfl | hc
      · exact le_refl _
      · exact Nat.le_trans hxo (hmin c hc)
    · refine ⟨o, List.mem_cons_of_mem _ ho, fun c hc => ?_⟩
      rcases List.mem_cons.1 hc with rfl | hc
      · omega
      · exact hmin c hc

theorem connectionsOk_append {ports : List Nat} {cs : List TcpConnection} {x : TcpConnection}
    (h : TcpConnectionsOk ports cs) (hid : x.id ∉ cs.map TcpConnection.id)
    (hport : x.localPort < 65536) (hr1 : 1 ≤ x.remotePort) (hr2 : x.remotePort < 65536)
    (hrole : match x.role with | .client => 1024 < x.localPort | .server => x.localPort ∈ ports)
    (hcl : x.role = .client → x.localPort ∉ (cs.filter fun c => c.role = .client).map TcpConnection.localPort) :
    TcpConnectionsOk ports (cs ++ [x]) := by
  obtain ⟨hl, hids, hcp, hall⟩ := h
  refine ⟨hl, ?_, ?_, ?_⟩
  · rw [List.map_append, List.nodup_append]
    refine ⟨hids, by simp, ?_⟩
    intro a ha b hb
    simp only [List.map_cons, List.map_nil, List.mem_singleton] at hb
    subst hb
    intro he
    exact hid (he ▸ ha)
  · rw [List.filter_append, List.map_append, List.nodup_append]
    refine ⟨hcp, ?_, ?_⟩
    · cases hxr : x.role <;> simp [hxr]
    · intro a ha b hb heq
      cases hxr : x.role
      · simp [hxr] at hb; subst hb; exact hcl hxr (heq ▸ ha)
      · simp [hxr] at hb
  · intro c hc
    rcases List.mem_append.1 hc with hc | hc
    · exact hall c hc
    · simp at hc; subst hc; exact ⟨hport, hr1, hr2, hrole⟩

theorem filter_filter_sublist {α : Type} (q r : α → Bool) (l : List α) :
    ((l.filter q).filter r).Sublist (l.filter r) := by
  rw [List.filter_filter, show (fun a => r a && q a) = fun a => q a && r a from
    funext fun a => Bool.and_comm _ _, ← List.filter_filter]
  exact List.filter_sublist

theorem connectionsOk_filter {ports : List Nat} {cs : List TcpConnection} (q : TcpConnection → Bool)
    (h : TcpConnectionsOk ports cs) : TcpConnectionsOk ports (cs.filter q) := by
  obtain ⟨hl, hids, hcp, hall⟩ := h
  exact ⟨hl, hids.sublist (List.filter_sublist.map _), hcp.sublist ((filter_filter_sublist _ _ _).map _),
    fun c hc => hall c (List.mem_of_mem_filter hc)⟩

theorem poolsOk_filter {p : ConnectionPolicy} {cs : List TcpConnection} (q : TcpConnection → Bool)
    (h : PoolsOk p cs) : PoolsOk p (cs.filter q) := by
  obtain ⟨hw, hc, hpr, hor, hpeer⟩ := h
  have sub : ∀ b, (poolConnections p b (cs.filter q)).Sublist (poolConnections p b cs) :=
    fun b => filter_filter_sublist _ _ _
  refine ⟨hw, Nat.le_trans (filter_filter_sublist _ _ _).length_le hc, Nat.le_trans (sub true).length_le hpr,
    Nat.le_trans (sub false).length_le hor, fun peer hm => Nat.le_trans ?_ (hpeer peer hm)⟩
  exact ((sub true).filter _).length_le

theorem pool_append_same (p : ConnectionPolicy) (b : Bool) (cs : List TcpConnection) (x : TcpConnection)
    (h : ¬ (x.role = .server ∧ p.marked x.peer = b)) :
    poolConnections p b (cs ++ [x]) = poolConnections p b cs := by
  unfold poolConnections
  rw [List.filter_append]
  have : [x].filter (fun c => decide (c.role = .server) && decide (p.marked c.peer = b)) = [] := by
    simp only [List.filter_cons, List.filter_nil]
    split
    · rename_i hc
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      exact absurd hc h
    · rfl
  rw [this, List.append_nil]

theorem pool_append_add (p : ConnectionPolicy) (b : Bool) (cs : List TcpConnection) (x : TcpConnection)
    (h : x.role = .server ∧ p.marked x.peer = b) :
    poolConnections p b (cs ++ [x]) = poolConnections p b cs ++ [x] := by
  unfold poolConnections
  rw [List.filter_append]
  congr 1
  simp [h.1, h.2]

theorem clients_append_server (cs : List TcpConnection) (x : TcpConnection) (hx : x.role = .server) :
    (cs ++ [x]).filter (fun c => c.role = .client) = cs.filter (fun c => c.role = .client) := by
  rw [List.filter_append]
  simp [hx]

/-- A server connection joins its pool when the pool and, for a marked
peer, the peer's quota have room. -/
theorem poolsOk_append {p : ConnectionPolicy} {cs : List TcpConnection} {x : TcpConnection}
    (h : PoolsOk p cs) (hx : x.role = .server)
    (hroom : (poolConnections p (p.marked x.peer) cs).length <
      (if p.marked x.peer then p.priorityCapacity else p.ordinaryCapacity))
    (hquota : p.marked x.peer = true →
      ((poolConnections p true cs).filter fun c => c.peer = x.peer).length < p.priorityPeerLimit x.peer) :
    PoolsOk p (cs ++ [x]) := by
  obtain ⟨hw, hc, hpr, hor, hpeer⟩ := h
  refine ⟨hw, by rw [clients_append_server _ _ hx]; exact hc, ?_, ?_, ?_⟩
  · by_cases hm : p.marked x.peer = true
    · rw [pool_append_add p true cs x ⟨hx, hm⟩]
      simp only [hm, ↓reduceIte] at hroom
      simp; omega
    · rw [pool_append_same p true cs x (fun ⟨_, h⟩ => hm h)]; exact hpr
  · by_cases hm : p.marked x.peer = false
    · rw [pool_append_add p false cs x ⟨hx, hm⟩]
      simp only [hm, Bool.false_eq_true, ↓reduceIte] at hroom
      simp; omega
    · rw [pool_append_same p false cs x (fun ⟨_, h⟩ => hm h)]; exact hor
  · intro peer hmp
    by_cases hm : p.marked x.peer = true
    · rw [pool_append_add p true cs x ⟨hx, hm⟩, List.filter_append]
      by_cases hpe : x.peer = peer
      · subst hpe
        have := hquota hm
        simp; omega
      · simp [hpe]; exact hpeer peer hmp
    · rw [pool_append_same p true cs x (fun ⟨_, h⟩ => hm h)]; exact hpeer peer hmp

theorem listening_lt {ports : List Nat} {cs : List TcpConnection} (h : TcpConnectionsOk ports cs) {pt : Nat}
    (hp : pt ∈ ports) : pt < 65536 := (h.1.2.2 pt hp).2

/-- Every incoming connection request reaches an allowed outcome, from
every well-formed pool ([TCP] 4.2.1.1, 4.2.3). -/
theorem accept_total (p : ConnectionPolicy) (ports : List Nat) (cs : List TcpConnection)
    (x : TcpConnection) (hcs : TcpConnectionsOk ports cs) (hp : PoolsOk p cs) (hrole : x.role = .server)
    (hport : x.localPort ∈ ports) (hr1 : 1 ≤ x.remotePort) (hr2 : x.remotePort < 65536)
    (hid : x.id ∉ cs.map TcpConnection.id) (hnew : ∀ c ∈ cs, c.openedAt ≤ x.openedAt) :
    ∃ cs' accepted, AcceptConnection p ports cs x cs' accepted := by
  have hlt := listening_lt hcs hport
  have hcon : TcpConnectionsOk ports (cs ++ [x]) :=
    connectionsOk_append hcs hid hlt hr1 hr2 (by rw [hrole]; exact hport) (fun h => by rw [hrole] at h; cases h)
  have pre := fun cs' acc (h1 : TcpConnectionsOk ports cs') (h2 : PoolsOk p cs')
      (hb : if ¬ ConnectionAuthorized p.securityMode p.permission x.peer then acc = false ∧ cs' = cs
        else if p.marked x.peer then
          if (poolConnections p true cs).length < p.priorityCapacity ∧
             ((poolConnections p true cs).filter fun c => c.peer = x.peer).length <
               p.priorityPeerLimit x.peer then acc = true ∧ cs' = cs ++ [x]
          else acc = false ∧ cs' = cs
        else if (poolConnections p false cs).length < p.ordinaryCapacity then acc = true ∧ cs' = cs ++ [x]
        else if p.ordinaryCapacity = 0 then acc = false ∧ cs' = cs
        else acc = true ∧ ∃ oldest ∈ poolConnections p false cs,
          (∀ c ∈ poolConnections p false cs, oldest.openedAt ≤ c.openedAt) ∧
          cs' = (cs.filter fun c => c.id ≠ oldest.id) ++ [x]) =>
    (⟨cs', acc, hcs, hp, h1, h2, hrole, hport, hr1, hr2, hid, hnew, hb⟩ :
      ∃ cs' accepted, AcceptConnection p ports cs x cs' accepted)
  by_cases ha : ConnectionAuthorized p.securityMode p.permission x.peer
  · by_cases hm : p.marked x.peer = true
    · by_cases hroom : (poolConnections p true cs).length < p.priorityCapacity ∧
          ((poolConnections p true cs).filter fun c => c.peer = x.peer).length < p.priorityPeerLimit x.peer
      · exact pre (cs ++ [x]) true hcon
          (poolsOk_append hp hrole (by simp only [hm, ↓reduceIte]; exact hroom.1) (fun _ => hroom.2))
          (by simp [ha, hm, hroom])
      · exact pre cs false hcs hp (by simp only [ha, hm, hroom]; simp)
    · have hm' : p.marked x.peer = false := by simpa using hm
      by_cases hroom : (poolConnections p false cs).length < p.ordinaryCapacity
      · exact pre (cs ++ [x]) true hcon
          (poolsOk_append hp hrole (by simp only [hm', Bool.false_eq_true, ↓reduceIte]; exact hroom)
            (fun h => by rw [hm'] at h; cases h))
          (by simp [ha, hm', hroom])
      · by_cases hz : p.ordinaryCapacity = 0
        · exact pre cs false hcs hp (by simp [ha, hm', hz])
        · -- the ordinary pool is full: the oldest ordinary connection makes room
          have hne : poolConnections p false cs ≠ [] := by
            intro he; rw [he] at hroom; simp at hroom; omega
          obtain ⟨o, ho, hmin⟩ := exists_oldest _ hne
          let cs1 := cs.filter fun c => c.id ≠ o.id
          have hcs1 := connectionsOk_filter (fun c => decide (c.id ≠ o.id)) hcs
          have hp1 := poolsOk_filter (fun c => decide (c.id ≠ o.id)) hp
          have hid1 : x.id ∉ cs1.map TcpConnection.id := fun hm1 =>
            hid ((List.filter_sublist.map _).subset hm1)
          have hcon1 : TcpConnectionsOk ports (cs1 ++ [x]) :=
            connectionsOk_append hcs1 hid1 hlt hr1 hr2 (by rw [hrole]; exact hport)
              (fun h => by rw [hrole] at h; cases h)
          have hshrink : (poolConnections p false cs1).length < (poolConnections p false cs).length := by
            unfold poolConnections
            rw [List.filter_filter]
            rw [show (fun a : TcpConnection => (a.role = .server && p.marked a.peer = false) &&
                decide (a.id ≠ o.id)) = fun a => decide (a.id ≠ o.id) &&
                (a.role = .server && p.marked a.peer = false) from funext fun a => Bool.and_comm _ _,
              ← List.filter_filter]
            rw [List.length_filter_lt_length_iff_exists]
            exact ⟨o, ho, by simp⟩
          have hpool := hp.2.2.2.1
          refine pre (cs1 ++ [x]) true hcon1
            (poolsOk_append hp1 hrole (by simp only [hm', Bool.false_eq_true, ↓reduceIte]; omega)
              (fun h => by rw [hm'] at h; cases h)) ?_
          simp only [ha, hm', hroom, hz, not_true_eq_false, Bool.false_eq_true, ↓reduceIte]
          exact ⟨trivial, o, ho, hmin, rfl⟩
  · exact pre cs false hcs hp (by simp [ha])

/-- A server does not refuse an authorized, unmarked peer while its
ordinary pool has room ([TCP] 4.2.1.1, 4.2.3). -/
theorem accept_not_refused {p : ConnectionPolicy} {ports : List Nat} {cs cs' : List TcpConnection}
    {x : TcpConnection} (h : AcceptConnection p ports cs x cs' false)
    (ha : ConnectionAuthorized p.securityMode p.permission x.peer) (hm : p.marked x.peer = false)
    (hroom : (poolConnections p false cs).length < p.ordinaryCapacity) : False := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, h⟩ := h
  simp [ha, hm, hroom] at h

/-- A client can open a connection whenever it picks a fresh source port
above 1024 ([TCP] 4.2.1.1, 4.2.1.2, figure 7). -/
theorem open_total (p : ConnectionPolicy) (ports : List Nat) (cs : List TcpConnection)
    (x : TcpConnection) (established : Bool) (hcs : TcpConnectionsOk ports cs) (hp : PoolsOk p cs)
    (hrole : x.role = .client) (hlo : 1024 < x.localPort) (hhi : x.localPort < 65536)
    (hr1 : 1 ≤ x.remotePort) (hr2 : x.remotePort < 65536) (hid : x.id ∉ cs.map TcpConnection.id)
    (hnew : ∀ c ∈ cs, c.openedAt ≤ x.openedAt)
    (hfresh : x.localPort ∉ (cs.filter fun c => c.role = .client).map TcpConnection.localPort) :
    ∃ cs' opened, OpenClientConnection p ports cs x cs' opened established := by
  have pre := fun cs' op (h1 : TcpConnectionsOk ports cs') (h2 : PoolsOk p cs')
      (hb : if established = false then op = false ∧ cs' = cs
        else if (cs.filter fun c => c.role = .client).length < p.clientCapacity then
          op = true ∧ cs' = cs ++ [x]
        else (op = false ∧ cs' = cs) ∨
          (op = true ∧ ∃ unused ∈ (cs.filter fun c => c.role = .client).filter TcpConnection.unused,
            cs' = (cs.filter fun c => c.id ≠ unused.id) ++ [x])) =>
    (⟨cs', op, hcs, hp, h1, h2, hrole, hlo, hhi, hr1, hr2, hid, hnew, hb⟩ :
      ∃ cs' opened, OpenClientConnection p ports cs x cs' opened established)
  by_cases he : established = false
  · exact pre cs false hcs hp (by simp [he])
  by_cases hroom : (cs.filter fun c => c.role = .client).length < p.clientCapacity
  · have hcon : TcpConnectionsOk ports (cs ++ [x]) :=
      connectionsOk_append hcs hid hhi hr1 hr2 (by rw [hrole]; exact hlo) (fun _ => hfresh)
    have hpools : PoolsOk p (cs ++ [x]) := by
      obtain ⟨hw, hc, hpr, hor, hpeer⟩ := hp
      have hsame : ∀ b, poolConnections p b (cs ++ [x]) = poolConnections p b cs :=
        fun b => pool_append_same p b cs x (fun ⟨h, _⟩ => by rw [hrole] at h; cases h)
      refine ⟨hw, ?_, by rw [hsame]; exact hpr, by rw [hsame]; exact hor, fun peer hm => by
        rw [hsame]; exact hpeer peer hm⟩
      rw [List.filter_append]
      simp [hrole]
      omega
    exact pre (cs ++ [x]) true hcon hpools (by simp [he, hroom])
  · exact pre cs false hcs hp (by simp [he, hroom])

/-- Either side accepts the peer's close of any connection ([TCP] 4.2.1
rule 2: "the MODBUS client must be capable of accepting a close request
from the server and closing the connection"; 4.2.1.1). -/
theorem remoteClose_total (p : ConnectionPolicy) (ports : List Nat) (cs : List TcpConnection)
    (v : TcpConnection) (hcs : TcpConnectionsOk ports cs) (hp : PoolsOk p cs) (hv : v ∈ cs) :
    ConnectionClose p true cs v (cs.filter fun c => c.id ≠ v.id) :=
  ⟨hp, poolsOk_filter _ hp, hcs.2.1, hv, Or.inl rfl, rfl⟩

/-! ## Everything at once -/

/-- A new client: up to four transactions, two retries, no connection yet. -/
def newClient : Client :=
  { maxTransactions := 4, maxRetries := 2, pending := [], connected := false, deviceIdStreams := [] }

theorem newClient_initial : ClientInitial newClient :=
  ⟨⟨⟨by simp [newClient], by decide, by decide, by simp [newClient], by simp [newClient]⟩,
    by simp [newClient], by simp [newClient]⟩, rfl, rfl, rfl⟩

/-- The connection policy: no access control, no marked peers, two
ordinary server connections and one client connection. -/
def demoPolicy : ConnectionPolicy :=
  { securityMode := false, permission := fun _ => none, marked := fun _ => false,
    priorityCapacity := 0, ordinaryCapacity := 2, priorityPeerLimit := fun _ => 0,
    prioritySlots := [], clientCapacity := 1 }

/-- A server connection from 10.0.0.2 and a client connection to 10.0.0.3. -/
def demoConnections : List TcpConnection :=
  [⟨1, 0x0A000002, 502, 40000, .server, 0, false⟩, ⟨2, 0x0A000003, 1025, 502, .client, 1, false⟩]

/-- A read request and its response, each one ADU in one TCP segment. -/
def demoRequestAdu : Adu := ⟨1, 0, 0xFF, [0x03, 0x00, 0x00, 0x00, 0x01]⟩

theorem demoPolicy_wf : demoPolicy.WellFormed :=
  ⟨by simp [demoPolicy], fun peer => by simp [demoPolicy]⟩

theorem demo_connections_ok : TcpConnectionsOk [502] demoConnections := by
  refine ⟨⟨by simp [defaultServerPort], by simp, by simp⟩, by decide, by decide, ?_⟩
  intro c hc
  simp only [demoConnections, List.mem_cons, List.mem_nil_iff, or_false] at hc
  rcases hc with rfl | rfl <;> decide

theorem demo_pools_ok : PoolsOk demoPolicy demoConnections := by
  refine ⟨demoPolicy_wf, by decide, by decide, by decide, ?_⟩
  intro peer hm
  simp [demoPolicy] at hm

/-- The rules of the Modbus documents are satisfiable at once by behaviour
that does the work. A device that starts as a new server ([APP] 6.8.1,
6.9) has, for every request PDU, the step of `serve`, which the server
rules allow, and an allowed step for every request ADU; it answers a read
of a register it has with that register's value. A new client has, for
every event, the step of `act`, which the client rules allow, and sends a
read request on a demand. The configuration meets every connection, port,
address, socket and flow rule of [TCP] 4.1-4.3 and accepts a new peer. -/
theorem modbus_satisfiable :
    ServerInitial demoServer ∧
      (∀ pdu, ServerStep demoServer pdu (serve demoServer pdu).1 (serve demoServer pdu).2) ∧
      (∀ a, ∃ s' rsp, ServerAduStep demoServer a s' rsp) ∧
      (serve demoServer demoRequestAdu.pdu).2 = .normal (.readHoldingRegisters [42]) ∧
      ClientInitial newClient ∧
      (∀ ev, (∀ tg rq op, ev = .demand tg rq op → DemandOk newClient tg rq op) →
        ClientStep newClient ev (act newClient ev).1 (act newClient ev).2) ∧
      (act newClient (.demand .direct (.readHoldingRegisters 0 1))).2 =
        [.send ⟨0, 0, 0xFF, encodeRequest (.readHoldingRegisters 0 1)⟩] ∧
      ListeningPortsOk defaultServerPort [502] ∧ TcpConnectionsOk [502] demoConnections ∧
      PoolsOk demoPolicy demoConnections ∧
      AcceptConnection demoPolicy [502] demoConnections ⟨3, 0x0A000004, 502, 40001, .server, 2, false⟩
        (demoConnections ++ [⟨3, 0x0A000004, 502, 40001, .server, 2, false⟩]) true ∧
      IpConfigurationOk 0x0A000001 0xFF000000 0x0A0000FE ∧
      SocketBuffersOk 4096 4096 65536 ∧ SocketOptionsRecommended true true true ∧
      SeparateFlows [(1, FlowRole.server), (2, FlowRole.client)]
        [(1, false, AduKind.request), (1, true, AduKind.response),
         (2, true, AduKind.request), (2, false, AduKind.response)] ∧
      OneAduPerSegment [encodeAdu demoRequestAdu] ∧
      ClientConnectionLifetime false false false ∧
      AutomaticManagementByDefault false true ∧
      ClientConnectionsMinimal (fun _ => 1) demoConnections ∧
      RebootSourcePortsFresh [1024] demoConnections := by
  refine ⟨demoServer_initial, fun pdu => serve_step _ pdu demoServer_initial.1,
    fun a => serverAdu_total _ a demoServer_initial.1, rfl, newClient_initial,
    fun ev hd => act_step _ ev (inv_initial newClient_initial) hd, rfl,
    by unfold ListeningPortsOk defaultServerPort; decide, demo_connections_ok, demo_pools_ok, ?_,
    by unfold IpConfigurationOk; decide, by unfold SocketBuffersOk; decide,
    by unfold SocketOptionsRecommended; decide, ?_, ?_, by unfold ClientConnectionLifetime; decide,
    by unfold AutomaticManagementByDefault; decide, ?_, ?_⟩
  · refine ⟨demo_connections_ok, demo_pools_ok, ?_, ?_, rfl, by simp, by decide, by decide, by decide,
      ?_, ?_⟩
    · refine ⟨⟨by simp [defaultServerPort], by simp, by simp⟩, by decide, by decide, ?_⟩
      intro c hc
      simp only [demoConnections, List.cons_append, List.nil_append, List.mem_cons, List.mem_nil_iff,
        or_false] at hc
      rcases hc with rfl | rfl | rfl <;> decide
    · refine ⟨demoPolicy_wf, by decide, by decide, by decide, ?_⟩
      intro peer hm
      simp [demoPolicy] at hm
    · intro c hc
      simp only [demoConnections, List.mem_cons, List.mem_nil_iff, or_false] at hc
      rcases hc with rfl | rfl <;> decide
    · simp [ConnectionAuthorized, demoPolicy, poolConnections, demoConnections]
  · refine ⟨by decide, ?_⟩
    intro conn sent k hm
    simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact ⟨.server, by simp, rfl⟩
    · exact ⟨.server, by simp, rfl⟩
    · exact ⟨.client, by simp, rfl⟩
    · exact ⟨.client, by simp, rfl⟩
  · refine ⟨[demoRequestAdu], fun a ha => ?_, by simp, fun b hb => hb⟩
    simp only [List.mem_singleton] at ha
    subst ha
    decide
  · intro peer
    simp only [demoConnections, List.filter_cons, List.filter_nil]
    split <;> split <;> simp_all
  · intro c hc
    simp only [demoConnections, List.mem_cons, List.mem_nil_iff, or_false] at hc
    rcases hc with rfl | rfl <;> simp

#print axioms accept_total
#print axioms open_total
#print axioms modbus_satisfiable

end Modbus.Witness
