import Udp.Spec.HostSpec

/-! # The clauses of `rfc/udp`'s host rules, by name

As `Record/Clause/Proto.lean`, for the host rules: each clause of
`Udp.Host.ArrivalAllowedIn`, `BindRefusalAllowed`, `ReceiveAllowed`,
`ReceivePort.Sent`, `IcmpAllowed` and `SendAllowed` with more than four
facts and witnesses is a structure with one named field per fact, in the
spec's order, and `<clause>_iff` turns the clause into it and back. These
lemmas are the only place the clauses are read by position; the spec itself
is unchanged. -/

set_option autoImplicit false

namespace UdpClause

open Udp.Host

/-- The facts of `ArrivalAllowedIn` at `.deliver`, by name. -/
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
  constructor
  · rintro ⟨h0, h1, h2, h3, h4⟩
    exact ⟨h0, h1, h2, h3, h4⟩
  · rintro ⟨h0, h1, h2, h3, h4⟩
    exact ⟨h0, h1, h2, h3, h4⟩

/-- The facts of `ArrivalAllowedIn` at `.lost`, by name. Four facts, but
`ArrivalAllowed` adds its context and that context's equation to them. -/
structure Lost (st : State) (s : ReceiveSettings) (ctx : Udp.RecvCtx) (a : Arrival)
    (p : ReceivePort) (d : Udp.Delivered) : Prop where
  receive : Udp.Receive ctx a.bytes (.accept d)
  port_held : p ∈ st.ports
  receives : p.Receives d
  cause : st.Waiting p ∨ s.ExceedsBuffer a d

theorem lost_iff {st : State} {s : ReceiveSettings} {ctx : Udp.RecvCtx} {a : Arrival}
    {p : ReceivePort} {d : Udp.Delivered} :
    ArrivalAllowedIn st s ctx a (.lost p d) ↔ Lost st s ctx a p d := by
  constructor
  · rintro ⟨h0, h1, h2, h3⟩
    exact ⟨h0, h1, h2, h3⟩
  · rintro ⟨h0, h1, h2, h3⟩
    exact ⟨h0, h1, h2, h3⟩

/-- The facts of `BindRefusalAllowed` at `.familyMismatch`, by name. -/
structure FamilyMismatch (req : BindRequest) (la ra : Address) (rp : Nat) : Prop where
  address : req.address = some la
  remote : req.remote = some (ra, rp)
  differ : la.sameFamily ra = false

theorem familyMismatch_iff {hostAddresses : List Address} {ports : List ReceivePort}
    {f : Udp.Ephemeral.Facts} {d : Udp.Ephemeral.Draw} {req : BindRequest} {maxPorts : Option Nat} :
    BindRefusalAllowed hostAddresses ports f d req maxPorts .familyMismatch ↔
      ∃ la ra rp, FamilyMismatch req la ra rp := by
  constructor
  · rintro ⟨la, ra, rp, h0, h1, h2⟩
    exact ⟨la, ra, rp, ⟨h0, h1, h2⟩⟩
  · rintro ⟨la, ra, rp, ⟨h0, h1, h2⟩⟩
    exact ⟨la, ra, rp, h0, h1, h2⟩

/-- `BindAllowed` at `.refused .familyMismatch` is that clause of
`BindRefusalAllowed`. -/
theorem bind_familyMismatch_iff {hostAddresses : List Address} {ports : List ReceivePort}
    {f : Udp.Ephemeral.Facts} {d : Udp.Ephemeral.Draw} {req : BindRequest} {maxPorts : Option Nat} :
    BindAllowed hostAddresses ports f d req maxPorts (.refused .familyMismatch) ↔
      ∃ la ra rp, FamilyMismatch req la ra rp :=
  familyMismatch_iff (hostAddresses := hostAddresses) (ports := ports) (f := f) (d := d)
    (maxPorts := maxPorts)

/-- The facts of `ReceiveAllowed` at `some h`, by name: `h` sits between
`pre` and `post` in `held`. -/
structure Taken (held : List Held) (p : ReceivePort) (h : Held) (held' : List Held)
    (pre post : List Held) : Prop where
  split : held = pre ++ h :: post
  port : h.port = p
  rest : held' = pre ++ post

theorem taken_iff {held : List Held} {p : ReceivePort} {h : Held} {held' : List Held} :
    ReceiveAllowed held p (some h) held' ↔ ∃ pre post, Taken held p h held' pre post := by
  constructor
  · rintro ⟨pre, post, h0, h1, h2⟩
    exact ⟨pre, post, ⟨h0, h1, h2⟩⟩
  · rintro ⟨pre, post, ⟨h0, h1, h2⟩⟩
    exact ⟨pre, post, h0, h1, h2⟩

section Icmp

variable {Message : Type}

/-- The facts of `ReceivePort.Sent`, by name, with the quoted ports `sp`,
`dp` and the original header's addresses `q`. -/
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
  constructor
  · rintro ⟨h0, sp, dp, q, h1, h2, h3, h4, h5, h6⟩
    exact ⟨sp, dp, q, ⟨h0, h1, h2, h3, h4, h5, h6⟩⟩
  · rintro ⟨sp, dp, q, ⟨h0, h1, h2, h3, h4, h5, h6⟩⟩
    exact ⟨h0, sp, dp, q, h1, h2, h3, h4, h5, h6⟩

/-- The facts of `IcmpAllowed` at `.passedUp`, by name. -/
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
  constructor
  · rintro ⟨h0, h1, h2, h3, h4⟩
    exact ⟨h0, h1, h2, h3, h4⟩
  · rintro ⟨h0, h1, h2, h3, h4⟩
    exact ⟨h0, h1, h2, h3, h4⟩

/-- The facts of the sender `IcmpActOk` asks for on port `port`, by name: a
receive port that sent the reported datagram, of port `port`, with a
zero-checksum tunnel enabled on `port` or the quoted destination port `dp`. -/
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
  constructor
  · rintro ⟨p, h0, h1, h2, h3⟩
    exact ⟨p, ⟨h0, h1, h2, h3⟩⟩
  · rintro ⟨p, ⟨h0, h1, h2, h3⟩⟩
    exact ⟨p, h0, h1, h2, h3⟩

end Icmp

/-- The facts of `SendFits`, by name. -/
structure Fit (f : SendFacts) (req : SendRequest) : Prop where
  datagram : (Udp.Datagram.mk req.srcPort req.dstPort req.data).Fits
  options : req.destination.isV4 = true → req.options.length ≤ 40
  length : Udp.headerLen + req.data.length ≤
    lengthLimit req.destination.isV4 (effectiveOptionLen f req)
  mms : (f.localFragmentation = false ∨ req.dontFragment = true) →
    Udp.headerLen + req.data.length + effectiveOptionLen f req ≤ f.mmsS

theorem sendFits_iff {f : SendFacts} {req : SendRequest} : SendFits f req ↔ Fit f req := by
  constructor
  · rintro ⟨h0, h1, h2, h3⟩
    exact ⟨h0, h1, h2, h3⟩
  · rintro ⟨h0, h1, h2, h3⟩
    exact ⟨h0, h1, h2, h3⟩

/-- The facts of `SendAllowed` at `.sent`, by name, with the source `src`. -/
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
  constructor
  · rintro ⟨src, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩
    exact ⟨src, ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩⟩
  · rintro ⟨src, ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩⟩
    exact ⟨src, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩

end UdpClause
