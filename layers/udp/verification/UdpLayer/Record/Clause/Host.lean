import Udp.Spec.HostSpec

/-! # The clauses of `rfc/udp`'s host rules, by name

As `Record/Clause/Proto.lean`, for the host rules: each clause of
`Udp.Host.ArrivalAllowedIn`, `BindRefusalAllowed`, `ReceiveAllowed`,
`ReceivePort.Sent`, `IcmpAllowed` and `SendAllowed` with more than four
facts and witnesses is a structure with one named field per fact, in the
spec's order, and `<clause>_iff` turns the clause into it and back. `mk_iff`
states each structure as its chain of fields (`<structure>_fields`), so no
proof here reads a clause by position; the spec itself is unchanged. -/

set_option autoImplicit false

namespace UdpClause

open Udp.Host

/-- The facts of `ArrivalAllowedIn` at `.deliver`, by name. -/
@[mk_iff deliver_fields]
structure Deliver (st : State) (ctx : Udp.RecvCtx) (a : Arrival) (p : ReceivePort)
    (d : Udp.Delivered) (options : Udp.Bytes) (tos : Option UInt8) : Prop where
  receive : Udp.Receive ctx a.bytes (.accept d)
  port_held : p ∈ st.ports
  receives : p.Receives d
  options_eq : options = a.options
  tos_eq : tos = none ∨ tos = some a.tos

theorem deliver_iff {st : State} {s : ReceiveSettings} {ctx : Udp.RecvCtx} {a : Arrival}
    {p : ReceivePort} {d : Udp.Delivered} {options : Udp.Bytes} {tos : Option UInt8} :
    ArrivalAllowedIn st s ctx a (.deliver p d options tos) ↔ Deliver st ctx a p d options tos := by
  simp only [deliver_fields]
  exact Iff.rfl

/-- `ArrivalAllowed`, by name, in the context `ctx` of the datagram's IP
header. -/
@[mk_iff arrivalIn_fields]
structure ArrivalIn (st : State) (s : ReceiveSettings) (a : Arrival) (r : ArrivalResult)
    (ctx : Udp.RecvCtx) : Prop where
  ctx_eq : a.ctx s = some ctx
  allowed : ArrivalAllowedIn st s ctx a r

theorem arrivalAllowed_iff {st : State} {s : ReceiveSettings} {a : Arrival} {r : ArrivalResult} :
    ArrivalAllowed st s a r ↔ ∃ ctx, ArrivalIn st s a r ctx := by
  simp only [arrivalIn_fields]
  exact Iff.rfl

/-- The facts of `ArrivalAllowedIn` at `.lost`, by name. Four facts, but
`ArrivalAllowed` adds its context and that context's equation to them. -/
@[mk_iff lost_fields]
structure Lost (st : State) (s : ReceiveSettings) (ctx : Udp.RecvCtx) (a : Arrival)
    (p : ReceivePort) (d : Udp.Delivered) : Prop where
  receive : Udp.Receive ctx a.bytes (.accept d)
  port_held : p ∈ st.ports
  receives : p.Receives d
  cause : st.Waiting p ∨ s.ExceedsBuffer a d

theorem lost_iff {st : State} {s : ReceiveSettings} {ctx : Udp.RecvCtx} {a : Arrival}
    {p : ReceivePort} {d : Udp.Delivered} :
    ArrivalAllowedIn st s ctx a (.lost p d) ↔ Lost st s ctx a p d := by
  simp only [lost_fields]
  exact Iff.rfl

/-- The facts of `BindRefusalAllowed` at `.familyMismatch`, by name. -/
@[mk_iff familyMismatch_fields]
structure FamilyMismatch (req : BindRequest) (la ra : Address) (rp : Nat) : Prop where
  address : req.address = some la
  remote : req.remote = some (ra, rp)
  differ : la.sameFamily ra = false

theorem familyMismatch_iff {hostAddresses : List Address} {ports : List ReceivePort}
    {f : Udp.Ephemeral.Facts} {d : Udp.Ephemeral.Draw} {req : BindRequest} {maxPorts : Option Nat} :
    BindRefusalAllowed hostAddresses ports f d req maxPorts .familyMismatch ↔
      ∃ la ra rp, FamilyMismatch req la ra rp := by
  simp only [familyMismatch_fields]
  exact Iff.rfl

/-- `BindAllowed` at `.refused .familyMismatch` is that clause of
`BindRefusalAllowed`. -/
theorem bind_familyMismatch_iff {hostAddresses : List Address} {ports : List ReceivePort}
    {f : Udp.Ephemeral.Facts} {d : Udp.Ephemeral.Draw} {req : BindRequest} {maxPorts : Option Nat} :
    BindAllowed hostAddresses ports f d req maxPorts (.refused .familyMismatch) ↔
      ∃ la ra rp, FamilyMismatch req la ra rp :=
  familyMismatch_iff (hostAddresses := hostAddresses) (ports := ports) (f := f) (d := d)
    (maxPorts := maxPorts)

/-- The ephemeral arm of `BindAllowed` at `.bound p`, by name: the request
asks for no port, and `p` is the request at a port the selection gives. -/
@[mk_iff ephemeralBound_fields]
structure EphemeralBound (f : Udp.Ephemeral.Facts) (d : Udp.Ephemeral.Draw) (ports : List ReceivePort)
    (req : BindRequest) (p : ReceivePort) : Prop where
  zero : req.port = 0
  selected : ∃ port, p = req.withPort port ∧ EphemeralSelects f d ports req (some port)

/-- The facts of `BindAllowed` at `.bound p`, by name. -/
@[mk_iff bound_fields]
structure Bound (hostAddresses : List Address) (ports : List ReceivePort) (f : Udp.Ephemeral.Facts)
    (d : Udp.Ephemeral.Draw) (req : BindRequest) (p : ReceivePort) : Prop where
  address_held : ∀ a, req.address = some a → a ∈ hostAddresses
  remote_ok : ∀ ra rp, req.remote = some (ra, rp) →
    1 ≤ rp ∧ rp < 65536 ∧ ∀ la, req.address = some la → la.sameFamily ra = true
  fresh : p ∉ ports
  port : (p = req.receivePort ∧ req.port < 65536) ∨ EphemeralBound f d ports req p

theorem bound_iff {hostAddresses : List Address} {ports : List ReceivePort}
    {f : Udp.Ephemeral.Facts} {d : Udp.Ephemeral.Draw} {req : BindRequest} {maxPorts : Option Nat}
    {p : ReceivePort} :
    BindAllowed hostAddresses ports f d req maxPorts (.bound p) ↔ Bound hostAddresses ports f d req p := by
  simp only [bound_fields, ephemeralBound_fields]
  exact Iff.rfl

/-- The facts of `Udp.Ephemeral.SelectsFor`, by name, with the check `check`. -/
@[mk_iff selection_fields]
structure Selection (f : Udp.Ephemeral.Facts) (d : Udp.Ephemeral.Draw) (unique inUse : Nat → Prop)
    (result : Option Nat) (check : Nat → Bool) : Prop where
  permitted : f.Permitted
  valid : d.Valid f
  suitable : Udp.Ephemeral.SuitableCheck unique inUse f.unavailable check
  result_eq : result = (Udp.Ephemeral.candidatesFor f d).find? check

theorem selectsFor_iff {f : Udp.Ephemeral.Facts} {d : Udp.Ephemeral.Draw} {unique inUse : Nat → Prop}
    {result : Option Nat} :
    Udp.Ephemeral.SelectsFor f d unique inUse result ↔ ∃ check, Selection f d unique inUse result check := by
  unfold Udp.Ephemeral.SelectsFor
  simp only [selection_fields, exists_and_left]

/-- The facts of `ReceiveAllowed` at `some h`, by name: `h` sits between
`pre` and `post` in `held`. -/
@[mk_iff taken_fields]
structure Taken (held : List Held) (p : ReceivePort) (h : Held) (held' : List Held)
    (pre post : List Held) : Prop where
  split : held = pre ++ h :: post
  port : h.port = p
  rest : held' = pre ++ post

theorem taken_iff {held : List Held} {p : ReceivePort} {h : Held} {held' : List Held} :
    ReceiveAllowed held p (some h) held' ↔ ∃ pre post, Taken held p h held' pre post := by
  simp only [taken_fields]
  exact Iff.rfl

section Icmp

variable {Message : Type}

/-- The facts of `ReceivePort.Sent`, by name, with the quoted ports `sp`,
`dp` and the original header's addresses `q`. -/
@[mk_iff sentBy_fields]
structure SentBy (hostAddresses : List Address) (p : ReceivePort) (e : IcmpError Message)
    (sp dp : Nat) (q : Udp.IpAddrs) : Prop where
  protocol : e.protocol = Udp.protocolNumber.toNat
  ports : e.ports = some (sp, dp)
  port : p.port = sp
  original : e.original = some q
  src_held : q.src ∈ hostAddresses.map Address.octets
  address : p.address = none ∨ p.address.map Address.octets = some q.src
  remote : match p.remote with
    | none => True
    | some (ra, rp) => ra.octets = q.dst ∧ rp = dp

theorem sent_iff {hostAddresses : List Address} {p : ReceivePort} {e : IcmpError Message} :
    p.Sent hostAddresses e ↔ ∃ sp dp q, SentBy hostAddresses p e sp dp q := by
  unfold ReceivePort.Sent
  simp only [sentBy_fields, exists_and_left]
  exact Iff.rfl

/-- The facts of `IcmpAllowed` at `.passedUp`, by name. -/
@[mk_iff passedUp_fields]
structure PassedUp (ports : List ReceivePort) (hostAddresses : List Address)
    (sendTunnelPorts : Udp.TunnelPorts) (e : IcmpError Message) (p : ReceivePort)
    (e' : IcmpError Message) : Prop where
  whole : e' = e
  not_quench : sourceQuench e.isV4 e.type = false
  port_held : p ∈ ports
  sent : p.Sent hostAddresses e
  act_ok : IcmpActOk ports hostAddresses sendTunnelPorts e

theorem passedUp_iff {ports : List ReceivePort} {hostAddresses : List Address}
    {sendTunnelPorts : Udp.TunnelPorts} {e : IcmpError Message} {p : ReceivePort}
    {e' : IcmpError Message} :
    IcmpAllowed ports hostAddresses sendTunnelPorts e (.passedUp p e') ↔
      PassedUp ports hostAddresses sendTunnelPorts e p e' := by
  simp only [passedUp_fields]
  exact Iff.rfl

/-- The facts of the sender `IcmpActOk` asks for on port `port`, by name: a
receive port that sent the reported datagram, of port `port`, with a
zero-checksum tunnel enabled on `port` or the quoted destination port `dp`. -/
@[mk_iff tunnelSender_fields]
structure TunnelSender (ports : List ReceivePort) (hostAddresses : List Address)
    (sendTunnelPorts : Udp.TunnelPorts) (e : IcmpError Message) (dp port : Nat)
    (p : ReceivePort) : Prop where
  port_held : p ∈ ports
  sent : p.Sent hostAddresses e
  port_eq : p.port = port
  tunnel : Udp.TunnelEnabled sendTunnelPorts port ∨ Udp.TunnelEnabled sendTunnelPorts dp

theorem tunnelSender_iff {ports : List ReceivePort} {hostAddresses : List Address}
    {sendTunnelPorts : Udp.TunnelPorts} {e : IcmpError Message} {dp port : Nat} :
    (∃ p ∈ ports, p.Sent hostAddresses e ∧ p.port = port ∧
        (Udp.TunnelEnabled sendTunnelPorts port ∨ Udp.TunnelEnabled sendTunnelPorts dp)) ↔
      ∃ p, TunnelSender ports hostAddresses sendTunnelPorts e dp port p := by
  simp only [tunnelSender_fields]

end Icmp

/-- The facts of `SendFits`, by name. -/
@[mk_iff fit_fields]
structure Fit (f : SendFacts) (req : SendRequest) : Prop where
  datagram : (Udp.Datagram.mk req.srcPort req.dstPort req.data).Fits
  options : req.destination.isV4 = true → req.options.length ≤ 40
  length : Udp.headerLen + req.data.length ≤
    lengthLimit req.destination.isV4 (effectiveOptionLen f req)
  mms : (f.localFragmentation = false ∨ req.dontFragment = true) →
    Udp.headerLen + req.data.length + effectiveOptionLen f req ≤ f.mmsS

theorem sendFits_iff {f : SendFacts} {req : SendRequest} : SendFits f req ↔ Fit f req := by
  simp only [fit_fields]
  exact Iff.rfl

/-- The facts of `SendAllowed` at `.sent`, by name, with the source `src`. -/
@[mk_iff sent_fields]
structure Sent (f : SendFacts) (req : SendRequest) (o : IpSend) (reported : Option Address)
    (src : Address) : Prop where
  addressed : o.Addressed src req.destination
  protocol : o.protocol = Udp.protocolNumber.toNat
  options : o.options = req.options
  hop_limit : o.hopLimit = req.ttl.map UInt8.toNat
  tos : o.tos = sendTos req.tos
  dont_fragment : o.dontFragment = req.dontFragment
  initializing : o.initializing = InitializationSend f src req.destination
  receiver_limit : o.receiverLimit = req.receiverLimit
  source : sendSource f req = some src
  reported_eq : ∀ a, reported = some a → a = src
  source_ok : SourceOk f src req.destination
  owns_port : f.ownsSourcePort = true
  fits : SendFits f req
  encoded : ∃ addrs, ipAddrs src req.destination = some addrs ∧
    Udp.Encodes (sendCtx f req addrs) ⟨req.srcPort, req.dstPort, req.data⟩ o.payload

theorem sent_allowed_iff {f : SendFacts} {req : SendRequest} {o : IpSend}
    {reported : Option Address} :
    SendAllowed f req (.sent o reported) ↔ ∃ src, Sent f req o reported src := by
  simp only [sent_fields]
  exact Iff.rfl

/-- The facts of `ReceivePort.Overlaps`, by name. -/
@[mk_iff overlapping_fields]
structure Overlapping (p q : ReceivePort) : Prop where
  port : p.port = q.port
  address : p.address = none ∨ q.address = none ∨ p.address = q.address
  remote : p.remote = none ∨ q.remote = none ∨ p.remote = q.remote
  family : p.family = none ∨ q.family = none ∨ p.family = q.family

theorem overlaps_iff {p q : ReceivePort} : p.Overlaps q ↔ Overlapping p q := by
  simp only [overlapping_fields]
  exact Iff.rfl

end UdpClause
