import HostIndexProofs
import TcpHostSpec
import TcpEngineRefines.View.Items
import TcpEngineRefines.View.TcbOf
import TcpEngineSpec.HostEngine
import RowWorld

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_engine_tcp

namespace TcpHostProofs

def addressOf : net.header.Address → TcpSpec.Address
  | .V4 a => .v4 (UInt32.ofNat a.val)
  | .V6 a => .v6 ⟨a.val, by have := a.hmax; scalar_tac⟩

def socketOf (s : host.Socket) : TcpSpec.Socket :=
  ⟨addressOf s.address, UInt16.ofNat s.port.val⟩

def pairOf (p : host.SocketPair) : TcpSpec.SocketPair :=
  ⟨socketOf p.local, socketOf p.remote⟩

theorem address_group (a : net.header.Address) :
    EndpointsProofs.isGroup a = (addressOf a).group := by
  cases a with
  | V4 a =>
    rw [Bool.eq_iff_iff]
    simp [EndpointsProofs.isGroup, addressOf, TcpSpec.Address.group, UInt32.toNat_ofNat']
  | V6 a =>
    rw [Bool.eq_iff_iff]
    simp [EndpointsProofs.isGroup, addressOf, TcpSpec.Address.group]

theorem addressOf_injective : Function.Injective addressOf := by
  intro a b h
  cases a <;> cases b <;> simp only [addressOf, TcpSpec.Address.v4.injEq,
    TcpSpec.Address.v6.injEq, reduceCtorEq] at h
  · have hv := congrArg UInt32.toNat h
    simp only [UInt32.toNat_ofNat'] at hv
    rw [Nat.mod_eq_of_lt (by scalar_tac), Nat.mod_eq_of_lt (by scalar_tac)] at hv
    exact congrArg net.header.Address.V4 (UScalar.eq_of_val_eq hv)
  · exact congrArg net.header.Address.V6 (UScalar.eq_of_val_eq (congrArg Fin.val h))

theorem portOf_injective : Function.Injective (fun p : U16 => UInt16.ofNat p.val) := by
  intro a b h
  have hv := congrArg UInt16.toNat h
  simp only [UInt16.toNat_ofNat'] at hv
  rw [Nat.mod_eq_of_lt (by scalar_tac), Nat.mod_eq_of_lt (by scalar_tac)] at hv
  exact UScalar.eq_of_val_eq hv

theorem socketOf_injective : Function.Injective socketOf := by
  intro a b h
  obtain ⟨a, p⟩ := a
  obtain ⟨b, q⟩ := b
  simp only [socketOf, TcpSpec.Socket.mk.injEq] at h
  rw [addressOf_injective h.1, portOf_injective h.2]

theorem pairOf_injective : Function.Injective pairOf := by
  intro a b h
  obtain ⟨a, p⟩ := a
  obtain ⟨b, q⟩ := b
  simp only [pairOf, TcpSpec.SocketPair.mk.injEq] at h
  rw [socketOf_injective h.1, socketOf_injective h.2]

def bindingOf (b : endpoints.Binding) : TcpSpec.Binding :=
  ⟨b.address.map addressOf, UInt16.ofNat b.port.val, none⟩

theorem bindingOf_injective : Function.Injective bindingOf := by
  intro a b h
  obtain ⟨aa, ap⟩ := a
  obtain ⟨ba, bp⟩ := b
  simp only [bindingOf, TcpSpec.Binding.mk.injEq, and_true] at h
  have hp := portOf_injective h.2
  have ha : aa = ba := Option.map_injective addressOf_injective h.1
  rw [ha, hp]

theorem overlap_bindingOf (a b : endpoints.Binding) :
    TcpHostSpec.overlap (bindingOf a) (bindingOf b) = EndpointsProofs.overlap a b := by
  obtain ⟨aa, ap⟩ := a
  obtain ⟨ba, bp⟩ := b
  have ports : (UInt16.ofNat ap.val == UInt16.ofNat bp.val) = decide (ap = bp) := by
    rw [Bool.eq_iff_iff]
    simp only [beq_iff_eq, decide_eq_true_eq]
    exact ⟨fun h => portOf_injective h, fun h => congrArg (fun p : U16 => UInt16.ofNat p.val) h⟩
  simp only [TcpHostSpec.overlap, bindingOf, EndpointsProofs.overlap, ports]
  cases aa <;> cases ba <;> simp only [Option.map_none, Option.map_some, Option.isNone_none,
    Option.isNone_some, Bool.true_or, Bool.or_true, Bool.false_or, Bool.or_false,
    beq_self_eq_true, decide_true, Option.some.injEq]
  congr 1
  rw [Bool.eq_iff_iff]
  simp only [beq_iff_eq, decide_eq_true_eq, Option.some.injEq]
  exact ⟨fun h => addressOf_injective h, fun h => congrArg addressOf h⟩

/-- The codec's ports belong to the incoming envelope, outside the connection engine. -/
def incomingOf {B : Type} (view : B → Slice U8) (i : host.Incoming B) : TcpSpec.Incoming :=
  let a := TcpEngineRefines.arrival view i.arrival
  ⟨addressOf i.source, addressOf i.destination,
    { a with segment := { a.segment with header := { a.segment.header with
      srcPort := UInt16.ofNat i.source_port.val, dstPort := UInt16.ofNat i.destination_port.val } } }⟩

theorem incoming_pair {B : Type} (view : B → Slice U8) (i : host.Incoming B) :
    host.Incoming.pair i = ok
      ⟨⟨i.destination, i.destination_port⟩, ⟨i.source, i.source_port⟩⟩ ∧
    pairOf ⟨⟨i.destination, i.destination_port⟩, ⟨i.source, i.source_port⟩⟩ =
      (incomingOf view i).pair := ⟨rfl, rfl⟩

structure AdviceView where
  positive : Bool
  localAddress : TcpSpec.Address
  remote : TcpSpec.Address
  tos : Nat

def adviceOf (a : endpoints.Advice) : AdviceView :=
  ⟨a.positive, addressOf a.local_address, addressOf a.remote, a.tos.val⟩

inductive AnswerView where
  | bound (address : Option TcpSpec.Address) (port : UInt16)
      (result : Except endpoints.BindError TcpSpec.Binding)
  | connected (result : Except host.ConnectError TcpSpec.SocketPair)
  | called (pair : TcpSpec.SocketPair) (result : Except host.CallError Unit)
  | source (remote : TcpSpec.Address) (tos : Nat) (result : Option TcpSpec.Address)
  | maxSizes (localAddress remote : TcpSpec.Address) (tos receive send : Nat)
  | advised (advice : AdviceView)

def answerOf : host.Answer → AnswerView
  | .Bound a p r => .bound (a.map addressOf) (UInt16.ofNat p.val)
      (match r with | .Ok b => .ok (bindingOf b) | .Err e => .error e)
  | .Connected r => .connected
      (match r with | .Ok p => .ok (pairOf p) | .Err e => .error e)
  | .Called p r => .called (pairOf p)
      (match r with | .Ok u => .ok u | .Err e => .error e)
  | .Source r t a => .source (addressOf r) t.val (a.map addressOf)
  | .MaxSizes l r t receive send => .maxSizes (addressOf l) (addressOf r) t.val receive.val send.val
  | .Advised a => .advised (adviceOf a)

inductive OutputView where
  | send (handed : TcpSpec.Handed)
  | advise (advice : AdviceView)

/-- What IP is handed: the request with the DSCP and the receiver's
permission it leaves with (`TcpSpec.Handed`). -/
def outputOf {B : Type} (view : B → Slice U8) : host.IpOutput B → OutputView
  | .Send p r diffserv limit =>
    .send ⟨TcpEngineRefines.ipOutput view (pairOf p) r, UInt8.ofNat diffserv.val, limit.val⟩
  | .Advise a => .advise (adviceOf a)

/-- A Rust row's engine TCB in the spec's terms, for the two values a
request leaving it is handed with (`host::leaving`): `tcbOf` relates the
DSCP, the family and the peer's MSS exactly. -/
def leavingTcb (t : control.Tcb) : TcpSpec.Tcb := TcpEngineRefines.tcbOf {} t

/-- The inventory retains parked bindings for endpoint allocation. The engine
host contains only listeners that can receive another connection. Answers
and pending advice are the host's own service outputs, not TCP effects.
The report observation is also backed by a pending TCP IP source in `Rel`. -/
structure HostView where
  protocol : TcpSpec.Host
  engine : TcpSpec.HostEngine
  listenerLimits : List (Nat × Nat)
  answer : Option AnswerView
  report : Option OutputView
  pending : Option AdviceView

/-- A report waits as one IP source, with the DSCP and permission it is
handed with, alongside the host's service outputs. -/
def HostView.withReport (h : HostView) (handed : TcpSpec.Handed) : HostView :=
  { h with
    protocol := h.protocol.pendIp handed.diffserv handed.receiverLimit [handed.output]
    engine := { h.engine with
      host := h.engine.host.pendIp handed.diffserv handed.receiverLimit [handed.output] }
    report := some (.send handed) }

variable {P B W : Type} {N M H SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER : Usize}

abbrev State (P B W : Type) (N M H SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER : Usize) :=
  host.TcpHost P B W N M H SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER

def listenerRows (s : State P B W N M H SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER) :=
  s.listeners.table.rows.val.filterMap id

structure ListenRel (s : State P B W N M H SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER) (h : HostView) : Prop where
  bindings : (listenerRows s).map (fun r => bindingOf r.1) =
    h.protocol.listeners.map (·.binding)
  limits : (listenerRows s).map (fun r => (r.2.backlog.val, r.2.half_open.val)) = h.listenerLimits
  valid : TcpHostSpec.ListenersOk h.protocol.listeners
  available : (((listenerRows s).filter (fun r => decide (r.2.half_open.val < r.2.backlog.val))).map
    (fun r => bindingOf r.1)).Perm (h.engine.host.listeners.map (·.binding))
  parked : (((listenerRows s).filter (fun r => decide (r.2.backlog.val ≤ r.2.half_open.val))).map
    (fun r => bindingOf r.1)).Perm (h.engine.parked.map (·.binding))
  counts : ∀ r ∈ listenerRows s,
    r.2.backlog.val = h.engine.backlog (bindingOf r.1) ∧
    r.2.half_open.val = h.engine.host.halfOpen (bindingOf r.1) ∧
    r.2.half_open.val ≤ r.2.backlog.val
  engineValid : TcpHostSpec.ListenersOk h.engine.host.listeners
  listening : ∀ l ∈ h.engine.host.listeners, l.tcb.state = .listen

theorem ListenRel.available_binding
    (s : State P B W N M H SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER)
    (h : HostView) (rel : ListenRel s h) (b : endpoints.Binding) :
    bindingOf b ∈ h.engine.host.listeners.map (·.binding) ↔
      ∃ row, (b, row) ∈ listenerRows s ∧ row.half_open.val < row.backlog.val := by
  rw [← rel.available.mem_iff]
  constructor
  · intro member
    obtain ⟨⟨key, row⟩, member, same⟩ := List.mem_map.mp member
    have eq : key = b := bindingOf_injective same
    subst key
    exact ⟨row, (List.mem_filter.mp member).1,
      of_decide_eq_true (List.mem_filter.mp member).2⟩
  · rintro ⟨row, member, room⟩
    exact List.mem_map.mpr ⟨(b, row), List.mem_filter.mpr ⟨member, by simpa using room⟩, rfl⟩

theorem ListenRel.parked_binding
    (s : State P B W N M H SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER)
    (h : HostView) (rel : ListenRel s h) (b : endpoints.Binding) :
    bindingOf b ∈ h.engine.parked.map (·.binding) ↔
      ∃ row, (b, row) ∈ listenerRows s ∧ row.half_open.val = row.backlog.val := by
  rw [← rel.parked.mem_iff]
  constructor
  · intro member
    obtain ⟨⟨key, row⟩, member, same⟩ := List.mem_map.mp member
    have eq : key = b := bindingOf_injective same
    subst key
    obtain ⟨member, full⟩ := List.mem_filter.mp member
    exact ⟨row, member, Nat.le_antisymm (rel.counts (b, row) member).2.2
      (of_decide_eq_true full)⟩
  · rintro ⟨row, member, full⟩
    exact List.mem_map.mpr ⟨(b, row), List.mem_filter.mpr ⟨member, by simp [full]⟩, rfl⟩

/-- An admitted SYN either leaves room for accept or exactly fills the
backlog for fill. The count cannot exceed the bound on this route. -/
theorem ListenRel.syn_count_cases
    (s : State P B W N M H SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER)
    (h : HostView) (rel : ListenRel s h) (b : endpoints.Binding) (row : host.Listener)
    (member : (b, row) ∈ listenerRows s) (room : row.half_open.val < row.backlog.val) :
    (h.engine.host.halfOpen (bindingOf b) + 1 < h.engine.backlog (bindingOf b) ∧
      row.half_open.val + 1 < row.backlog.val) ∨
    (h.engine.host.halfOpen (bindingOf b) + 1 = h.engine.backlog (bindingOf b) ∧
      row.half_open.val + 1 = row.backlog.val) := by
  obtain ⟨backlog, count, _⟩ := rel.counts (b, row) member
  simp only at backlog count
  omega

def keyAt (s : State P B W N M H SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER) (r : Usize) : Option host.SocketPair :=
  (s.connections.rows.val[r.val]?).bind TableProofs.keyOf

def rowAt (s : State P B W N M H SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER) (r : Usize) :=
  (s.connections.rows.val[r.val]?).bind TableProofs.valueOf

/-- Both directions include retired rows, so the checked cache and index agree. -/
structure ConnRel (s : State P B W N M H SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER) (h : TcpSpec.Host) (m : Map) : Prop where
  shape : ∃ k, H.val = 2 ^ k
  index : HashedRel H s.index m
  keys : ∀ p r, m.row p = some r ↔ keyAt s r = some p
  distinct : TableProofs.Distinct s.connections.rows.val
  live : ∀ p, pairOf p ∈ h.connections.map (·.engine.pair) ↔
    ∃ r row, m.row p = some r ∧ rowAt s r = some row ∧ row.retired = false

/-- Each live row carries the connection machine's state, invariant and wake.
Its spec connection keeps that engine, including its queues and clock.
Retired rows instead retain their remaining queues as pending sources;
empty queues are omitted, just as `Host.collect` omits them. -/
structure RelOver (E : Env B W) (source : TcpSpec.IssSource)
    (s : State P B W N M H SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER)
    (h : TcpSpec.Host) : Prop where
  states : ∀ p r row c, keyAt s r = some p → rowAt s r = some row →
    row.retired = false → c ∈ h.connections → c.engine.pair = pairOf p →
    c.engine.tcb.state = TcpEngineRefines.state row.engine.tcb.state
  origins : ∀ p r row c, keyAt s r = some p → rowAt s r = some row →
    row.retired = false → c ∈ h.connections → c.engine.pair = pairOf p →
    c.engine.tcb.state = .synReceived → c.listener = row.origin.map bindingOf
  live : ∀ p r row, keyAt s r = some p → rowAt s r = some row →
    row.retired = false → ∃ start a c,
      TcpEngineRefines.RelOver (rowWorld E source (pairOf p)) row.engine a ∧
      (TcpEngineRefines.machine (rowWorld E source (pairOf p)) start).Inv a ∧
      row.wake = (TcpEngineRefines.machine (rowWorld E source (pairOf p)) start).wake a ∧
      c ∈ h.connections ∧ c.engine.pair = pairOf p ∧ c.engine = a.1.engine ∧
      c.listener = row.origin.map bindingOf
  retired : ∀ p r row, keyAt s r = some p → rowAt s r = some row →
    row.retired = true → ∃ connectionName ip user,
      QueueProofs.Holds row.engine.ip ip ∧ QueueProofs.Holds row.engine.user user ∧
      ((ip.map (TcpEngineRefines.ipOutput E.view (pairOf p))) = [] ∨
        ⟨(leavingTcb row.engine.tcb).diffserv, (leavingTcb row.engine.tcb).receiverLimit,
          ip.map (TcpEngineRefines.ipOutput E.view (pairOf p))⟩ ∈ h.ipPending) ∧
      ((user.map (fun u => (connectionName, TcpEngineRefines.notice E.view u))) = [] ∨
        user.map (fun u => (connectionName, TcpEngineRefines.notice E.view u)) ∈ h.userPending)
  represented : ∀ c ∈ h.connections, ∃ p r row start a,
    keyAt s r = some p ∧ rowAt s r = some row ∧ row.retired = false ∧
    TcpEngineRefines.RelOver (rowWorld E source (pairOf p)) row.engine a ∧
    (TcpEngineRefines.machine (rowWorld E source (pairOf p)) start).Inv a ∧
    c.engine = a.1.engine

/-- IP's current sizes, in TCP's units. The send size excludes the IP
header; the host's path construction adds it with saturation. -/
def IpSizes (ip : endpoints.Ip P) (network : P) (services : TcpSpec.IpServices) : Prop :=
  ∀ pair : host.SocketPair, ∃ receive send : Usize,
    ip.max_sizes network pair.local.address pair.remote.address 0#u8 = ok (receive, send) ∧
    services.pathMtu (pairOf pair) =
      min (2 ^ 64 - 1) (send.val + (if (addressOf pair.local.address).isV6 then 40 else 20)) ∧
    services.receiveMms (addressOf pair.local.address) = receive.val

structure Rel (ip : endpoints.Ip P) (E : Env B W) (source : TcpSpec.IssSource) (view : B → Slice U8)
    (s : State P B W N M H SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER) (h : HostView) : Prop where
  listeners : ListenRel s h
  connections : ∃ m, ConnRel s h.engine.host m
  answer : s.answer.map answerOf = h.answer
  report : s.report.map (outputOf view) = h.report
  pending : s.pending.map adviceOf = h.pending
  quiet : s.quiet_until.map (·.val) = h.engine.host.quietUntil
  host : h.engine.host = { h.protocol with listeners := h.engine.host.listeners }
  capacity : M.val ≤ H.val / 2
  engines : RelOver E source s h.engine.host
  viewed : view = E.view
  reportSource : ∀ out, s.report = some out → ∃ reset,
    outputOf view out = .send reset ∧
      ⟨reset.diffserv, reset.receiverLimit, [reset.output]⟩ ∈ h.engine.host.ipPending
  configured : h.engine.host.engineIpCapacity = IPQ.val ∧
    h.engine.host.engineUserCapacity = USERQ.val ∧
    h.engine.host.engineBatchReserve = s.settings.config.batch_reserve.val
  rowChoices : ∀ p r row, keyAt s r = some p → rowAt s r = some row →
    TcpEngineRefines.choice row.engine.choice = TcpEngineRefines.configChoice s.settings.config
  ipView : IpSizes ip s.ip h.engine.host.ip
  sourceKey : ∀ p : fictionet_engine_tcp.host.SocketPair, ∃ offset,
    endpoints.isn_hash fictionet_core.entropy.ChaCha20.Insts.Fictionet_coreEntropyGenerator ()
      s.isn_key p.local.address p.local.port p.remote.address p.remote.port = ok offset ∧
    source.keyed source.key (pairOf p).key = offset.val

variable {ip : endpoints.Ip P} {E : Env B W} {source : TcpSpec.IssSource}

/-- The host's offset service uses the source's keyed offset on every pair. -/
theorem Rel.keyed_offset (view : B → Slice U8)
    (s : State P B W N M H SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER)
    (h : HostView) (rel : Rel ip E source view s h) (p : host.SocketPair) :
    ∃ offset, host.TcpHost.iss_offset ip E.asRef E.asMut E.clone E.world s p = ok offset ∧
      offset.val = source.keyed source.key (pairOf p).key := by
  obtain ⟨offset, call, value⟩ := rel.sourceKey p
  exact ⟨offset, call, value.symm⟩

/-- The host settings' choice is admissible for every live connection. -/
theorem Rel.connection_choices (view : B → Slice U8)
    (s : State P B W N M H SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER)
    (h : HostView) (rel : Rel ip E source view s h) :
    ∀ c ∈ h.engine.host.connections,
      TcpSpec.Allowed c.engine.tcb (TcpEngineRefines.configChoice s.settings.config) := by
  intro c member
  obtain ⟨p, r, row, start, a, key, value, _, rowRel, inv, engine⟩ :=
    rel.engines.represented c member
  have choices := rowRel.frame.choice.symm.trans (rel.rowChoices p r row key value)
  have allowed : TcpSpec.Allowed a.1.engine.tcb a.1.choice := inv.1.2.2.2.1
  simpa only [engine, choices] using allowed

/-- Every represented connection is between shell steps, with no pending batch. -/
theorem Rel.connection_batches (view : B → Slice U8)
    (s : State P B W N M H SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER)
    (h : HostView) (rel : Rel ip E source view s h) :
    ∀ c ∈ h.engine.host.connections, c.engine.tcb.batchPending = false := by
  intro c member
  obtain ⟨p, r, row, start, a, _, _, _, _, inv, engine⟩ :=
    rel.engines.represented c member
  simpa only [engine] using inv.1.2.2.2.2.2.2.1

/-- Copying settings into a listener does not itself make them admissible. -/
theorem zero_ack_delay_not_allowed (config : Config) (t : TcpSpec.Tcb)
    (zero : config.ack_delay = some 0#u64) :
    ¬ TcpSpec.Allowed t (TcpEngineRefines.configChoice config) := by
  intro allowed
  have positive := (allowed 0 (by simp [TcpEngineRefines.configChoice, zero])).1
  exact (Nat.lt_irrefl 0) positive

/-- Every related row uses the choice constructed from host settings. -/
theorem Rel.row_choice (view : B → Slice U8)
    (s : State P B W N M H SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER)
    (h : HostView) (rel : Rel ip E source view s h)
    (p : host.SocketPair) (r : Usize) (row : host.Row _ _)
    (key : keyAt s r = some p) (value : rowAt s r = some row)
    (a : TcpSpec.Shell × Machines.Trace (types.Below B) (types.Notice B)
      (types.Command B) (types.IpOutput B))
    (rowRel : TcpEngineRefines.RelOver (rowWorld E source (pairOf p)) row.engine a) :
    a.1.choice = TcpEngineRefines.configChoice s.settings.config :=
  rowRel.frame.choice.symm.trans (rel.rowChoices p r row key value)

/-- Read the complete machine witness for a live connection. -/
theorem Rel.live_row (view : B → Slice U8)
    (s : State P B W N M H SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER)
    (h : HostView) (rel : Rel ip E source view s h)
    (p : host.SocketPair) (r : Usize) (row : host.Row _ _)
    (key : keyAt s r = some p) (value : rowAt s r = some row)
    (live : row.retired = false) :
    ∃ start a c,
      TcpEngineRefines.RelOver (rowWorld E source (pairOf p)) row.engine a ∧
      (TcpEngineRefines.machine (rowWorld E source (pairOf p)) start).Inv a ∧
      row.wake = (TcpEngineRefines.machine (rowWorld E source (pairOf p)) start).wake a ∧
      c ∈ h.engine.host.connections ∧ c.engine.pair = pairOf p ∧ c.engine = a.1.engine ∧
      c.listener = row.origin.map bindingOf :=
  rel.engines.live p r row key value live

/-- A full report slot is a singleton pending source for TCP's IP output. -/
theorem Rel.pending_report (view : B → Slice U8)
    (s : State P B W N M H SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER)
    (h : HostView) (rel : Rel ip E source view s h)
    (out : host.IpOutput B) (full : s.report = some out) :
    ∃ reset, outputOf view out = .send reset ∧
      ⟨reset.diffserv, reset.receiverLimit, [reset.output]⟩ ∈ h.engine.host.ipPending :=
  rel.reportSource out full

/-- Exact engine equality includes the row's capacities and clock. -/
theorem Rel.live_engine_configuration (view : B → Slice U8)
    (s : State P B W N M H SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER)
    (h : HostView) (rel : Rel ip E source view s h)
    (p : host.SocketPair) (r : Usize) (row : host.Row _ _)
    (key : keyAt s r = some p) (value : rowAt s r = some row)
    (live : row.retired = false) :
    ∃ c ∈ h.engine.host.connections, c.engine.pair = pairOf p ∧
      c.engine.ipCapacity = IPQ.val ∧ c.engine.userCapacity = USERQ.val ∧
      c.engine.batchReserve = row.engine.batch_reserve.val ∧
      row.engine.tcb.now.val = c.engine.tcb.now := by
  obtain ⟨start, a, c, machineRel, _, _, member, pair, engine, _⟩ :=
    rel.live_row view s h p r row key value live
  refine ⟨c, member, pair, ?_⟩
  rw [engine]
  exact ⟨machineRel.frame.ipCapacity, machineRel.frame.userCapacity,
    machineRel.frame.batchReserve, machineRel.body.tcb.now⟩

/-- Read the remaining pending sources of a retired row. -/
theorem Rel.retired_sources (view : B → Slice U8)
    (s : State P B W N M H SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER)
    (h : HostView) (rel : Rel ip E source view s h)
    (p : host.SocketPair) (r : Usize) (row : host.Row _ _)
    (key : keyAt s r = some p) (value : rowAt s r = some row)
    (retired : row.retired = true) :
    ∃ connectionName ip user,
      QueueProofs.Holds row.engine.ip ip ∧ QueueProofs.Holds row.engine.user user ∧
      (ip.map (TcpEngineRefines.ipOutput E.view (pairOf p)) = [] ∨
        ⟨(leavingTcb row.engine.tcb).diffserv, (leavingTcb row.engine.tcb).receiverLimit,
          ip.map (TcpEngineRefines.ipOutput E.view (pairOf p))⟩ ∈ h.engine.host.ipPending) ∧
      (user.map (fun u => (connectionName, TcpEngineRefines.notice E.view u)) = [] ∨
        user.map (fun u => (connectionName, TcpEngineRefines.notice E.view u)) ∈
          h.engine.host.userPending) :=
  rel.engines.retired p r row key value retired

theorem ConnRel.cache (s : State P B W N M H SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER) (h : TcpSpec.Host) (m : Map) (rel : ConnRel s h m)
    (cache : Option (host.SocketPair × Usize)) :
    ConnRel { s with located := cache } h m := { rel with }

theorem Rel.slots (view : B → Slice U8) (s : State P B W N M H SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER) (h : HostView) (rel : Rel ip E source view s h)
    (answer : Option host.Answer) (pending : Option endpoints.Advice) :
    Rel ip E source view { s with answer, pending }
      { h with answer := answer.map answerOf, pending := pending.map adviceOf } := by
  obtain ⟨m, hr⟩ := rel.connections
  exact ⟨{ rel.listeners with }, ⟨m, { hr with }⟩, rfl, rel.report, rfl, rel.quiet,
    rel.host, rel.capacity, { rel.engines with }, rel.viewed, rel.reportSource, rel.configured, rel.rowChoices, rel.ipView, rel.sourceKey⟩

/-- The checked cache and loss counters are invisible to the host engine. -/
theorem Rel.bookkeeping (view : B → Slice U8)
    (s : State P B W N M H SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER)
    (h : HostView) (rel : Rel ip E source view s h) (cache : Option (host.SocketPair × Usize))
    (drops : Array U64 8#usize) :
    Rel ip E source view { s with located := cache, drops } h := by
  obtain ⟨m, conn⟩ := rel.connections
  exact ⟨{ rel.listeners with }, ⟨m, { conn with }⟩, rel.answer, rel.report,
    rel.pending, rel.quiet, rel.host, rel.capacity, { rel.engines with },
    rel.viewed, rel.reportSource, rel.configured, rel.rowChoices, rel.ipView, rel.sourceKey⟩

/-- Installing a report with DSCP 0 and the permission `limit` appends
exactly its singleton pending IP source, handed with those two values. -/
theorem Rel.queue_report (view : B → Slice U8)
    (s : State P B W N M H SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER)
    (h : HostView) (rel : Rel ip E source view s h)
    (pair : host.SocketPair) (request : types.IpOutput B) (limit : U32) :
    Rel ip E source view
      { s with report := some (.Send pair request 0#u8 limit) }
      (h.withReport ⟨TcpEngineRefines.ipOutput view (pairOf pair) request, 0, limit.val⟩) := by
  obtain ⟨m, conn⟩ := rel.connections
  refine ⟨{ rel.listeners with }, ⟨m, { conn with }⟩, rel.answer, ?_, rel.pending,
    rel.quiet, ?_, rel.capacity, ?_, rel.viewed, ?_, rel.configured, rel.rowChoices, rel.ipView, rel.sourceKey⟩
  · simp [outputOf, HostView.withReport]
  · exact congrArg (fun host : TcpSpec.Host =>
      host.pendIp 0 limit.val [TcpEngineRefines.ipOutput view (pairOf pair) request]) rel.host
  · refine { rel.engines with retired := ?_ }
    intro p r row key value retired
    obtain ⟨connectionName, ip, user, holdsIp, holdsUser, pendingIp, pendingUser⟩ :=
      rel.engines.retired p r row key value retired
    refine ⟨connectionName, ip, user, holdsIp, holdsUser, ?_, pendingUser⟩
    exact pendingIp.imp id (fun member => List.mem_append_left _ member)
  · intro out full
    have same : host.IpOutput.Send pair request 0#u8 limit = out := Option.some.inj full
    subst out
    refine ⟨_, rfl, ?_⟩
    simp [HostView.withReport, TcpSpec.Host.pendIp]

theorem Rel.protocol_connections (view : B → Slice U8)
    (s : State P B W N M H SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER)
    (h : HostView) (rel : Rel ip E source view s h) : ∃ m, ConnRel s h.protocol m := by
  obtain ⟨m, conn⟩ := rel.connections
  refine ⟨m, { conn with live := ?_ }⟩
  have same := congrArg TcpSpec.Host.connections rel.host
  simpa only [same] using conn.live

theorem Rel.protocol_quiet (view : B → Slice U8)
    (s : State P B W N M H SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER)
    (h : HostView) (rel : Rel ip E source view s h) :
    s.quiet_until.map (·.val) = h.protocol.quietUntil := by
  have same := congrArg TcpSpec.Host.quietUntil rel.host
  exact rel.quiet.trans same

theorem bind_success {α β : Type} {x : Result α} {f : α → Result β} {y : β}
    (run : (do let a ← x; f a) = ok y) : ∃ a, x = ok a ∧ f a = ok y := by
  cases x with
  | ret a => exact ⟨a, rfl, by simpa using run⟩
  | vis e k => simp at run
  | div => simp at run

/-- Successful index construction establishes its capacity bound and shape. -/
theorem empty_index_shape (H rows : Usize) (k0 k1 : U64) (index : host.index.Hashed H)
    (run : host.index.Hashed.empty H rows k0 k1 = ok (some index)) :
    (∃ k, H.val = 2 ^ k) ∧ rows.val ≤ H.val / 2 ∧ HashedRel H index [] := by
  classical
  unfold host.index.Hashed.empty at run
  simp only [core.num.Usize.is_power_of_two, UScalar.is_power_of_two, bind_ok] at run
  split at run
  next power =>
    obtain ⟨half, hd, hv⟩ := TableProofs.ok_of_spec
      (Usize.div_spec (x := H) (y := 2#usize) (by simp))
    rw [hd, bind_ok] at run
    split at run
    · simp at run
    next room =>
      have shape : ∃ k, H.val = 2 ^ k := by
        exact @of_decide_eq_true _ (@Nat.instDecidableIsPowerOfTwo H.val) power
      have capacity : rows.val ≤ H.val / 2 := by
        simp only [UScalar.lt_equiv] at room
        simp at hv
        omega
      obtain ⟨expected, call, rel⟩ := hashed_empty H shape rows k0 k1 capacity
      have same : index = expected := by
        have original : host.index.Hashed.empty H rows k0 k1 = ok (some index) := by
          simp only [host.index.Hashed.empty, core.num.Usize.is_power_of_two,
            UScalar.is_power_of_two, bind_ok, power, ↓reduceIte, hd, room]
          exact run
        simpa only [call, ok.injEq, Option.some.injEq] using original.symm
      exact ⟨shape, capacity, same ▸ rel⟩
  · simp at run

/-- Every host returned by the constructor carries the index size invariant. -/
theorem new_index_invariant (ip : endpoints.Ip P)
    (asRef : core.convert.AsRef B (Slice U8)) (asMut : core.convert.AsMut B (Slice U8))
    (clone : core.clone.Clone B) (world : host.World W B)
    (config : host.Config) (network : P) (settings : host.Settings W)
    (entropy entropy' : fictionet_core.entropy.Stream fictionet_core.entropy.ChaCha20)
    (s : State P B W N M H SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER)
    (run : host.TcpHost.new N M H SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER
      ip asRef asMut clone world config network settings entropy = ok (some s, entropy')) :
    (∃ k, H.val = 2 ^ k) ∧ M.val ≤ H.val / 2 ∧ HashedRel H s.index [] := by
  unfold host.TcpHost.new at run
  split at run
  · simp at run
  split at run
  · simp at run
  obtain ⟨admitted, _, run⟩ := bind_success run
  cases admitted
  · simp at run
  simp only [↓reduceIte] at run
  obtain ⟨octets, _, run⟩ := bind_success run
  obtain ⟨drawable, _, run⟩ := bind_success run
  cases drawable
  · simp at run
  simp only [↓reduceIte] at run
  obtain ⟨⟨bytes, back⟩, _, run⟩ := bind_success run
  obtain ⟨⟨entropy1, bytes1⟩, _, run⟩ := bind_success run
  obtain ⟨⟨bytes2, back2⟩, _, run⟩ := bind_success run
  obtain ⟨⟨entropy2, bytes3⟩, _, run⟩ := bind_success run
  obtain ⟨⟨key0, entropy3⟩, _, run⟩ := bind_success run
  obtain ⟨⟨key1, entropy4⟩, _, run⟩ := bind_success run
  obtain ⟨index, indexed, run⟩ := bind_success run
  cases index with
  | none => simp at run
  | some index =>
    obtain ⟨⟨next, entropy5⟩, _, run⟩ := bind_success run
    obtain ⟨listeners, _, run⟩ := bind_success run
    obtain ⟨connections, _, run⟩ := bind_success run
    obtain ⟨queue, _, run⟩ := bind_success run
    obtain ⟨quiet, _, run⟩ := bind_success run
    have same : index = s.index := by
      have eq := congrArg (fun x => x.1.map (·.index)) (Result.ok.injEq.mp run)
      exact Option.some.inj eq
    rw [← same]
    exact empty_index_shape H M key0 key1 index indexed

/-- The empty host abstraction leaves the IP environment as an input. -/
def initialView (addresses : List TcpSpec.Address) (services : TcpSpec.IpServices)
    (quiet : Option Nat) (ipCapacity userCapacity batchReserve : Nat) : HostView :=
  let h : TcpSpec.Host :=
    { addresses := addresses
      ip := services
      quietUntil := quiet
      engineIpCapacity := ipCapacity
      engineUserCapacity := userCapacity
      engineBatchReserve := batchReserve }
  { protocol := h
    engine := { host := h, backlog := fun _ => 0, config := fun _ => {}, parked := [] }
    listenerLimits := []
    answer := none
    report := none
    pending := none }

/-- A successful constructor establishes the empty host relation for the
source defined by its drawn key, including the table-to-index size bound. -/
theorem new_rel (ip : endpoints.Ip P)
    (asRef : core.convert.AsRef B (Slice U8)) (asMut : core.convert.AsMut B (Slice U8))
    (clone : core.clone.Clone B) (world : host.World W B)
    (E : Env B W) (source : TcpSpec.IssSource)
    (addresses : List TcpSpec.Address) (services : TcpSpec.IpServices)
    (config : host.Config) (network : P) (settings : host.Settings W)
    (networkSizes : IpSizes ip network services)
    (entropy entropy' : fictionet_core.entropy.Stream fictionet_core.entropy.ChaCha20)
    (s : State P B W N M H SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER)
    (sourceKey : ∀ p : fictionet_engine_tcp.host.SocketPair, ∃ offset,
      endpoints.isn_hash fictionet_core.entropy.ChaCha20.Insts.Fictionet_coreEntropyGenerator ()
        s.isn_key p.local.address p.local.port p.remote.address p.remote.port = ok offset ∧
      source.keyed source.key (pairOf p).key = offset.val)
    (run : host.TcpHost.new N M H SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER
      ip asRef asMut clone world config network settings entropy = ok (some s, entropy')) :
    Rel ip E source E.view s (initialView addresses services
      (if config.recovery then some host.QUIET.val else none)
      IPQ.val USERQ.val settings.config.batch_reserve.val) := by
  have invariant := new_index_invariant ip asRef asMut clone world config network settings
    entropy entropy' s run
  unfold host.TcpHost.new at run
  split at run
  · simp at run
  split at run
  · simp at run
  obtain ⟨admitted, _, run⟩ := bind_success run
  cases admitted
  · simp at run
  simp only [↓reduceIte] at run
  obtain ⟨octets, _, run⟩ := bind_success run
  obtain ⟨drawable, _, run⟩ := bind_success run
  cases drawable
  · simp at run
  simp only [↓reduceIte] at run
  obtain ⟨⟨bytes, back⟩, _, run⟩ := bind_success run
  obtain ⟨⟨entropy1, bytes1⟩, _, run⟩ := bind_success run
  obtain ⟨⟨bytes2, back2⟩, _, run⟩ := bind_success run
  obtain ⟨⟨entropy2, bytes3⟩, _, run⟩ := bind_success run
  obtain ⟨⟨key0, entropy3⟩, _, run⟩ := bind_success run
  obtain ⟨⟨key1, entropy4⟩, _, run⟩ := bind_success run
  obtain ⟨index, _, run⟩ := bind_success run
  cases index with
  | none => simp at run
  | some index =>
    obtain ⟨⟨next, entropy5⟩, _, run⟩ := bind_success run
    obtain ⟨listeners, listenerCall, run⟩ := bind_success run
    obtain ⟨connections, connectionCall, run⟩ := bind_success run
    obtain ⟨queue, _, run⟩ := bind_success run
    obtain ⟨quiet, quietCall, run⟩ := bind_success run
    obtain ⟨expectedListeners, expectedCall, listenerRowsEq⟩ := EndpointsProofs.new_spec host.Listener N
    rw [listenerCall, ok.injEq] at expectedCall
    subst expectedListeners
    obtain ⟨expectedConnections, expectedCall, connectionRowsEq⟩ :=
      TableProofs.new_spec host.SocketPair _ M
    rw [connectionCall, ok.injEq] at expectedCall
    subst expectedConnections
    have quietEq : quiet.map (·.val) =
        (if config.recovery then some host.QUIET.val else none) := by
      cases recovery : config.recovery <;> simp only [recovery, ↓reduceIte,
        Bool.false_eq_true, ok.injEq] at quietCall <;> subst quiet <;> rfl
    have stateEq := (Prod.mk.inj (Result.ok.injEq.mp run)).1
    have stateEq := Option.some.inj stateEq
    subst s
    obtain ⟨shape, capacity, indexRel⟩ := invariant
    have noListeners : listenerRows
        (show State P B W N M H SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER from
          { ip := network, config, settings, listeners, connections, index,
            isn_key := back bytes1, port_key := back2 bytes3, next_ephemeral := next,
            answer := none, report := none, report_turn := false, pending := none,
            holding := 0#usize, unbinding := none, located := none, sending := queue,
            earliest := none,
            quiet_until := quiet, now := 0#u64, drops := Array.repeat 8#usize 0#u64 }) = [] := by
      simp [listenerRows, listenerRowsEq]
    constructor
    · constructor <;> simp [noListeners, initialView, TcpHostSpec.ListenersOk]
    · refine ⟨[], shape, indexRel, ?_, ?_, ?_⟩
      · intro p r
        simp only [Map.row, List.lookup_nil, reduceCtorEq, keyAt, connectionRowsEq,
          List.getElem?_replicate]
        split <;> simp [TableProofs.keyOf]
      · intro i j hi hj p key
        simp only [connectionRowsEq, List.getElem_replicate, TableProofs.keyOf] at key
        cases key
      · intro p
        simp [initialView, Map.row]
    · rfl
    · rfl
    · rfl
    · exact quietEq
    · rfl
    · exact capacity
    · constructor
      · intro p r row c key value live member
        simp only [initialView, List.not_mem_nil] at member
      · intro p r row c key value live member
        simp only [initialView, List.not_mem_nil] at member
      · intro p r row key value live
        simp only [keyAt, connectionRowsEq, List.getElem?_replicate] at key
        split at key <;> simp [TableProofs.keyOf] at key
      · intro p r row key value retired
        simp only [keyAt, connectionRowsEq, List.getElem?_replicate] at key
        split at key <;> simp [TableProofs.keyOf] at key
      · intro c member
        simp only [initialView, List.not_mem_nil] at member
    · rfl
    · intro out report
      cases report
    · exact ⟨rfl, rfl, rfl⟩
    · intro p r row key value
      simp only [keyAt, connectionRowsEq, List.getElem?_replicate] at key
      split at key <;> simp [TableProofs.keyOf] at key
    · exact networkSizes
    · exact sourceKey

#print axioms addressOf_injective
#print axioms address_group
#print axioms portOf_injective
#print axioms socketOf_injective
#print axioms pairOf_injective
#print axioms bindingOf_injective
#print axioms overlap_bindingOf
#print axioms incoming_pair
#print axioms ListenRel.available_binding
#print axioms ListenRel.parked_binding
#print axioms ListenRel.syn_count_cases
#print axioms ConnRel.cache
#print axioms Rel.live_row
#print axioms Rel.keyed_offset
#print axioms Rel.connection_choices
#print axioms Rel.connection_batches
#print axioms zero_ack_delay_not_allowed
#print axioms Rel.row_choice
#print axioms Rel.pending_report
#print axioms Rel.live_engine_configuration
#print axioms Rel.retired_sources
#print axioms Rel.slots
#print axioms Rel.bookkeeping
#print axioms Rel.queue_report
#print axioms Rel.protocol_connections
#print axioms Rel.protocol_quiet
#print axioms bind_success
#print axioms empty_index_shape
#print axioms new_index_invariant
#print axioms new_rel

end TcpHostProofs
