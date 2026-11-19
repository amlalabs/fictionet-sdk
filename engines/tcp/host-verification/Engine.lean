import HostIndexProofs
import TcpHostSpec
import TcpEngineRefines.View.Items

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
  | send (output : TcpSpec.IpOutput)
  | advise (advice : AdviceView)

def outputOf {B : Type} (view : B → Slice U8) : host.IpOutput B → OutputView
  | .Send p r => .send (TcpEngineRefines.ipOutput view (pairOf p) r)
  | .Advise a => .advise (adviceOf a)

/-- Service slots and listener limits supplement the RFC host's protocol records. -/
structure HostView where
  protocol : TcpSpec.Host
  listenerLimits : List (Nat × Nat)
  answer : Option AnswerView
  report : Option OutputView
  pending : Option AdviceView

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

/-- The per-connection relation will extend this interface without adding assumptions here. -/
structure RelOver : Prop where

structure Rel (view : B → Slice U8) (s : State P B W N M H SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER) (h : HostView) : Prop where
  listeners : ListenRel s h
  connections : ∃ m, ConnRel s h.protocol m
  answer : s.answer.map answerOf = h.answer
  report : s.report.map (outputOf view) = h.report
  pending : s.pending.map adviceOf = h.pending
  quiet : s.quiet_until.map (·.val) = h.protocol.quietUntil

theorem ConnRel.cache (s : State P B W N M H SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER) (h : TcpSpec.Host) (m : Map) (rel : ConnRel s h m)
    (cache : Option (host.SocketPair × Usize)) :
    ConnRel { s with located := cache } h m := { rel with }

theorem Rel.slots (view : B → Slice U8) (s : State P B W N M H SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER) (h : HostView) (rel : Rel view s h)
    (answer : Option host.Answer) (pending : Option endpoints.Advice) :
    Rel view { s with answer, pending }
      { h with answer := answer.map answerOf, pending := pending.map adviceOf } := by
  obtain ⟨m, hr⟩ := rel.connections
  exact ⟨{ rel.listeners with }, ⟨m, { hr with }⟩, rfl, rel.report, rfl, rel.quiet⟩

#print axioms addressOf_injective
#print axioms address_group
#print axioms portOf_injective
#print axioms socketOf_injective
#print axioms pairOf_injective
#print axioms bindingOf_injective
#print axioms overlap_bindingOf
#print axioms incoming_pair
#print axioms ConnRel.cache
#print axioms Rel.slots

end TcpHostProofs
