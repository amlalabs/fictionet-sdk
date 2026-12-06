module
public import DhcpProtoSpec
import DhcpConformsCheck
@[expose] public section

/-! # DHCP behavior across messages

The server's binding database and the client's state machine, stated as
the RFC MUSTs over the wire types of `DhcpProtoSpec`. They relate messages
to each other over time; `DhcpProtoSpec` keeps one message's format,
content and addressing. Both are the protocol spec, and the MUST table in
`DhcpProtoSpec` names the definitions of both modules. -/

namespace Dhcp

/-! ## Part 4: behavior -/

/-! ### Server -/

/- RFC text (verbatim):
RFC 2131 4.2:
  A DHCP server needs to use some unique identifier to associate a
  client with its lease.  The client MAY choose to explicitly provide
  the identifier through the 'client identifier' option.  If the client
  supplies a 'client identifier', the client MUST use the same 'client
  identifier' in all subsequent messages, and the server MUST use that
  identifier to identify the client.  If the client does not provide a
  'client identifier' option, the server MUST use the contents of the
  'chaddr' field to identify the client. It is crucial for a DHCP
  client to use an identifier unique within the subnet to which the
  client is attached in the 'client identifier' option.  Use of
  'chaddr' as the client's unique identifier may cause unexpected
  results, as that identifier may be associated with a hardware
  interface that could be moved to a new client.  Some sites may choose
  to use a manufacturer's serial number as the 'client identifier', to
  avoid unexpected changes in a clients network address due to transfer
  of hardware interfaces among computers.  Sites may also choose to use
  a DNS name as the 'client identifier', causing address leases to be
  associated with the DNS name rather than a specific hardware box.

RFC 2132 9.14:
  Identifiers SHOULD be treated as opaque objects by DHCP servers.
-/
/-- RFC 2131 §4.2: the client is identified by its 'client identifier' if
present, else by the contents of 'chaddr'. -/
inductive ClientKey
  | clientId (id : Bytes)
  | hw (htype : UInt8) (addr : Bytes)
  /-- RFC 2131 §2.1: identifiers are scoped to an IP subnet. -/
  | scoped (subnet : IPv4) (client : ClientKey)
  deriving DecidableEq

/- RFC text (verbatim):
RFC 2131 4.2:
  A DHCP server needs to use some unique identifier to associate a
  client with its lease.  The client MAY choose to explicitly provide
  the identifier through the 'client identifier' option.  If the client
  supplies a 'client identifier', the client MUST use the same 'client
  identifier' in all subsequent messages, and the server MUST use that
  identifier to identify the client.  If the client does not provide a
  'client identifier' option, the server MUST use the contents of the
  'chaddr' field to identify the client. It is crucial for a DHCP
  client to use an identifier unique within the subnet to which the
  client is attached in the 'client identifier' option.  Use of
  'chaddr' as the client's unique identifier may cause unexpected
  results, as that identifier may be associated with a hardware
  interface that could be moved to a new client.  Some sites may choose
  to use a manufacturer's serial number as the 'client identifier', to
  avoid unexpected changes in a clients network address due to transfer
  of hardware interfaces among computers.  Sites may also choose to use
  a DNS name as the 'client identifier', causing address leases to be
  associated with the DNS name rather than a specific hardware box.
-/
def Message.key (m : Message) : ClientKey :=
  match m.opts 61 with
  | some id => .clientId id
  | none => .hw m.htype m.hwAddr

/- RFC text (verbatim):
RFC 2131 3.3:
  A client acquires a lease for a network address for a fixed period of
  time (which may be infinite).  Throughout the protocol, times are to
  be represented in units of seconds.  The time value of 0xffffffff is
  reserved to represent "infinity".
-/
/-- Ordered moments on one clock; `none` is never (infinity). Server
database moments are seconds; client state moments below are milliseconds. -/
def ltT : Option Nat → Option Nat → Bool
  | some x, some y => x < y
  | some _, none => true
  | none, _ => false

/- RFC text (verbatim):
RFC 2131 3.3:
  As clients and servers may not have synchronized clocks, times are
  represented in DHCP messages as relative times, to be interpreted
  with respect to the client's local clock.  Representing relative
  times in units of seconds in an unsigned 32 bit word gives a range of
  relative times from 0 to approximately 100 years, which is sufficient
  for the relative times to be measured using DHCP.
-/
/-- The time from `now` to the moment `t`, as a message carries it
(§3.3: "times are represented in DHCP messages as relative times"). -/
def relTo (now : Nat) : Option Nat → Duration
  | some t => .seconds (t - now)
  | none => .infinity

/- RFC text (verbatim):
RFC 2131 4.3.1:
  o The client's previous address as recorded in the client's (now
    expired or released) binding, if that address is in the server's
    pool of available addresses and not already allocated, ELSE

RFC 2131 4.3.4:
  Upon receipt of a DHCPRELEASE message, the server marks the network
  address as not allocated.  The server SHOULD retain a record of the
  client's initialization parameters for possible reuse in response to
  subsequent requests from the client.
-/
/-- A binding (RFC 2131 §2.1, §4.3): the client's address, the expiry and
T1 and T2 the server committed (moments on the server's clock, `none` =
infinity), the configuration parameters recorded for the client, and
whether the client released it (§4.3.4: the address is "not allocated";
"The server SHOULD retain a record of the client's initialization
parameters"). A binding past its expiry, or released, is the client's
"previous address" of §4.3.1. -/
structure Binding where
  addr : IPv4
  expiry : Option Nat
  t1 : Option Nat
  t2 : Option Nat
  params : UInt8 → Option Bytes
  released : Bool

/- RFC text (verbatim):
RFC 2131 4.3.1:
  While not required for correct operation of DHCP, the server SHOULD
  NOT reuse the selected network address before the client responds to
  the server's DHCPOFFER message.  The server may choose to record the
  address as offered to the client.
-/
/-- The server's binding database (RFC 2131 §2.1, §4). -/
structure ServerDb where
  binding : ClientKey → Option Binding
  /-- Addresses marked "not available" (§4.3.3). -/
  unavailable : IPv4 → Prop
  /-- §4.3.1: "The server may choose to record the address as offered to
  the client": the client an address is on record as offered to. -/
  offered : IPv4 → Option ClientKey
  /-- Server clock moment (in seconds) when an address was marked unavailable
  by a DHCPDECLINE (§4.3.3), used to govern optional probation clearing on
  server tick steps (`ServerTickStep`). -/
  declinedAt : IPv4 → Option Nat := fun _ => none

/- RFC text (verbatim):
RFC 2131 4.3.2:
  Note that the client may choose to collect several DHCPOFFER
  messages and select the "best" offer.  The client indicates its
  selection by identifying the offering server in the DHCPREQUEST
  message.  If the client receives no acceptable offers, the client
  may choose to try another DHCPDISCOVER message.  Therefore, the
  servers may not receive a specific DHCPREQUEST from which they can
  decide whether or not the client has accepted the offer.  Because
  the servers have not committed any network address assignments on
  the basis of a DHCPOFFER, servers are free to reuse offered
  network addresses in response to subsequent requests.  As an
  implementation detail, servers SHOULD NOT reuse offered addresses
  and may use an implementation-specific timeout mechanism to decide
  when to reuse an offered address.
-/
/-- The step leaves bindings and unavailable addresses as they were. The
record of offers is the server's own bookkeeping: "servers have not
committed any network address assignments on the basis of a DHCPOFFER" and
"may use an implementation-specific timeout mechanism to decide when to
reuse an offered address" (§4.3.2), so the MUSTs leave it free. -/
def ServerDb.sameLeases (db db' : ServerDb) : Prop :=
  db'.binding = db.binding ∧ db'.unavailable = db.unavailable ∧ db'.declinedAt = db.declinedAt

/- RFC text (verbatim):
RFC 2131 4.3.1:
  o The client's current address as recorded in the client's current
    binding, ELSE
-/
/-- The client's current binding at `now`: recorded, not released, not
expired. -/
def ServerDb.active (db : ServerDb) (now : Nat) (k : ClientKey) : Option Binding :=
  match db.binding k with
  | some b => if !b.released && ltT (some now) b.expiry then some b else none
  | none => none

/- RFC text (verbatim):
RFC 2131 4.3.1:
  o The client's previous address as recorded in the client's (now
    expired or released) binding, if that address is in the server's
    pool of available addresses and not already allocated, ELSE
-/
/-- §4.3.1: "The client's previous address as recorded in the client's (now
expired or released) binding". -/
def ServerDb.previous (db : ServerDb) (now : Nat) (k : ClientKey) : Option IPv4 :=
  match db.binding k, db.active now k with
  | some b, none => some b.addr
  | _, _ => none

/- RFC text (verbatim):
RFC 2131 1.6:
  o Guarantee that any specific network address will not be in
    use by more than one DHCP client at a time,
-/
/-- An address may be given to `k` at `now`: not marked unavailable
(§4.3.3) and not allocated to another client by a current binding (§1.6:
"Guarantee that any specific network address will not be in use by more
than one DHCP client at a time"; an expired lease frees its address). -/
def ServerDb.mayGive (db : ServerDb) (now : Nat) (k : ClientKey) (a : IPv4) : Prop :=
  ¬ db.unavailable a ∧ ∀ k', k' ≠ k → ∀ b, db.active now k' = some b → b.addr ≠ a

/- RFC text (verbatim):
RFC 2131 3.1:
     requesting client.  The combination of 'client identifier' or
     'chaddr' and assigned network address constitute a unique
     identifier for the client's lease and are used by both the client
     and server to identify a lease referred to in any DHCP messages.

RFC 2131 4.3.1:
  While not required for correct operation of DHCP, the server SHOULD
  NOT reuse the selected network address before the client responds to
  the server's DHCPOFFER message.  The server may choose to record the
  address as offered to the client.
-/
/-- The address `a` is `k`'s at `now`: its current lease, or on record as
offered to it. A message from `k` that names `a` refers to `k`'s own lease
(§3.1 step 4: the client identity and the assigned address "are used by
both the client and server to identify a lease referred to in any DHCP
messages"). -/
def ServerDb.holds (db : ServerDb) (now : Nat) (k : ClientKey) (a : IPv4) : Prop :=
  (∃ b, db.active now k = some b ∧ b.addr = a) ∨ db.offered a = some k

/- RFC text (verbatim):
RFC 2131 4.3.1:
  o The client's previous address as recorded in the client's (now
    expired or released) binding, if that address is in the server's
    pool of available addresses and not already allocated, ELSE

  o IF the client has not requested a specific lease in the
    DHCPDISCOVER message and the client does not have an assigned
    network address, the server assigns a locally configured default
    lease time, ELSE

  -- IF the server has been explicitly configured with a default
     value for the parameter, the server MUST include that value
     in an appropriate option in the 'option' field, ELSE

  o Any parameters specific to this client (as identified by
    the contents of 'chaddr' or 'client identifier' in the DHCPDISCOVER
    or DHCPREQUEST message), e.g., as configured by the network
    administrator,

  o Any parameters specific to this client's class (as identified
    by the contents of the 'vendor class identifier'
    option in the DHCPDISCOVER or DHCPREQUEST message),
    e.g., as configured by the network administrator; the parameters
    MUST be identified by an exact match between the client's vendor
    class identifiers and the client's classes identified in the
    server,

  o Parameters with non-default values on the client's subnet.

RFC 2131 4.3.2:
  The DHCPREQUEST from a REBINDING client is intended to accommodate
  sites that have multiple DHCP servers and a mechanism for
  maintaining consistency among leases managed by multiple servers.
  A DHCP server MAY extend a client's lease only if it has local
  administrative authority to do so.
-/
/-- What a server is configured with (RFC 2131 §4.3.1). `netOf` locates
the client's network and `subnetOf` converts that address to the canonical
subnet used by binding, parameter and address-pool lookups. -/
structure ServerConfig where
  /-- "the server has been explicitly configured with a default value for
  the parameter". -/
  explicit : UInt8 → Option Bytes
  /-- Actual Host Requirements parameter recognition, fixed for the run
  (RFC 2131 §4.3.1), not a per-response omission choice. -/
  recognizesHostParameter : UInt8 → Bool
  /-- The bounded keepalive default; the shared HostDefaults catalog
  determines values, not a caller-supplied table. Client capability flags
  do not restrict what a server can supply to other hosts. -/
  hostContext : DhcpHostDefaults.Context := {}
  /-- "parameters specific to this client (as identified by the contents of
  'chaddr' or 'client identifier' ...)". -/
  perClient : ClientKey → UInt8 → Option Bytes
  /-- "parameters specific to this client's class", keyed by the class
  identifier octets, so the lookup is the "exact match between the client's
  vendor class identifiers and the client's classes identified in the
  server". -/
  perClass : Bytes → UInt8 → Option Bytes
  /-- "Parameters with non-default values on the client's subnet". -/
  perSubnet : IPv4 → UInt8 → Option Bytes
  /-- "the server's pool of available addresses" for a subnet. -/
  pool : IPv4 → IPv4 → Prop
  /-- RFC 2131 §2.1, §4.3.2: the canonical subnet number of an address,
  determined by the local or remote subnet mask. Addresses on the same
  subnet have the same number, including different relay addresses. -/
  subnetOf : IPv4 → IPv4
  /-- RFC 1122 §3.3.6: the actual mask for each canonical client subnet,
  including remote subnets. Used to derive its standard broadcast. -/
  subnetMask : IPv4 → IPv4
  /-- RFC 2131 §4.1: the server's knowledge of which of its addresses is
  reachable from a client's subnet. This is network knowledge, not a
  per-response permission to disregard reachability. -/
  reachable : IPv4 → IPv4 → Prop
  /-- RFC 2132 §9.13: class identifiers this server can interpret. -/
  understandsClass : Bytes → Bool
  /-- RFC 2132 §8.4: whether vendor-specific information can be
  interpreted, including through configuration when option 60 is absent. -/
  understandsVendor : Option Bytes → Bool
  /-- RFC 2131 §4.1: whether the network interface can deliver a unicast
  to this IP and hardware address. The broadcast fallback is conditional
  on this capability, not a free choice on each reply. -/
  canUnicast : IPv4 → Bytes → Bool
  /-- "a locally configured default lease time". -/
  defaultLease : Duration
  /-- §4.3.2: addresses whose leases the server has "local administrative
  authority" to extend. -/
  authority : IPv4 → Prop
  /-- §4.3.3: optional probation period (in seconds) after which a tick step
  (`ServerTickStep`) may clear a DHCPDECLINE unavailability mark. `none` keeps
  declined addresses unavailable until administrative clearing. -/
  declineProbation : Option Nat := none

/- RFC text (verbatim):
RFC 2131 4.3.1:
  -- IF the server recognizes the parameter as a parameter
     defined in the Host Requirements Document, the server MUST
     include the default value for that parameter as given in the
     Host Requirements Document in an appropriate option in the
     'option' field, ELSE
-/
/-- RFC 2131 §4.3.1: only recognized parameters with an actual default
given by the Host Requirements Document qualify. Bounds and host-specific
values are not invented defaults; use `explicit` for configured values.
The complete parameter/default catalog is in `HostDefaults`. -/
def ServerConfig.hostReq (cfg : ServerConfig) (net : IPv4) (code : UInt8) : Option Bytes :=
  if cfg.recognizesHostParameter code then
    (DhcpHostDefaults.subnetDefault cfg.hostContext (cfg.subnetOf net)
      (cfg.subnetMask (cfg.subnetOf net)) code.toNat).map (·.bytes)
  else none

/- RFC text (verbatim):
RFC 2131 4.3.1:
  o A new address allocated from the server's pool of available
    addresses; the address is selected based on the subnet from which
    the message was received (if 'giaddr' is 0) or on the address of
    the relay agent that forwarded the message ('giaddr' when not 0).

RFC 2131 4.3.5:
  The server responds to a DHCPINFORM message by sending a DHCPACK
  message directly to the address given in the 'ciaddr' field of the
  DHCPINFORM message.  The server MUST NOT send a lease expiration time
  to the client and SHOULD NOT fill in 'yiaddr'.  The server includes
  other parameters in the DHCPACK message as defined in section 4.3.1.
-/
/-- Sections 3.4 and 4.3.5: an INFORM client's configured address locates
the subnet whose parameters it requests, including relayed INFORM.
Section 4.3.1 uses giaddr or the receiving interface for allocation;
section 4.3.2 uses ciaddr for a routed configured client's unicast. -/
def netOf (req : Message) (rxIface : IPv4) : IPv4 :=
  if req.msgType == some .inform && req.ciaddr != 0 then req.ciaddr
  else if req.giaddr ≠ 0 then req.giaddr
  else if req.ciaddr ≠ 0 then req.ciaddr else rxIface

/- RFC text (verbatim):
RFC 2131 4.3.2:
  Determining whether a client in the INIT-REBOOT state is on the
  correct network is done by examining the contents of 'giaddr', the
  'requested IP address' option, and a database lookup. If the DHCP
  server detects that the client is on the wrong net (i.e., the
  result of applying the local subnet mask or remote subnet mask (if
  'giaddr' is not zero) to 'requested IP address' option value
  doesn't match reality), then the server SHOULD send a DHCPNAK
  message to the client.
-/
/-- RFC 2131 §4.3.2 and §3.4: the observed arrival network, independent
of the address the client claims. It is used for consistency checks on
relayed or local broadcast requests, not to locate a routed unicast's
client subnet. -/
def arrivalNetOf (req : Message) (rxIface : IPv4) : IPv4 :=
  if req.giaddr ≠ 0 then req.giaddr else rxIface

/- RFC text (verbatim):
RFC 2131 4.3.2:
  Determining whether a client in the INIT-REBOOT state is on the
  correct network is done by examining the contents of 'giaddr', the
  'requested IP address' option, and a database lookup. If the DHCP
  server detects that the client is on the wrong net (i.e., the
  result of applying the local subnet mask or remote subnet mask (if
  'giaddr' is not zero) to 'requested IP address' option value
  doesn't match reality), then the server SHOULD send a DHCPNAK
  message to the client.
-/
/-- RFC 2131 §4.3.2: test the local or remote subnet mask. -/
def ServerConfig.onSubnet (cfg : ServerConfig) (net addr : IPv4) : Prop :=
  cfg.subnetOf net = cfg.subnetOf addr

/- RFC text (verbatim):
RFC 2131 4.2:
  A DHCP server needs to use some unique identifier to associate a
  client with its lease.  The client MAY choose to explicitly provide
  the identifier through the 'client identifier' option.  If the client
  supplies a 'client identifier', the client MUST use the same 'client
  identifier' in all subsequent messages, and the server MUST use that
  identifier to identify the client.  If the client does not provide a
  'client identifier' option, the server MUST use the contents of the
  'chaddr' field to identify the client. It is crucial for a DHCP
  client to use an identifier unique within the subnet to which the
  client is attached in the 'client identifier' option.  Use of
  'chaddr' as the client's unique identifier may cause unexpected
  results, as that identifier may be associated with a hardware
  interface that could be moved to a new client.  Some sites may choose
  to use a manufacturer's serial number as the 'client identifier', to
  avoid unexpected changes in a clients network address due to transfer
  of hardware interfaces among computers.  Sites may also choose to use
  a DNS name as the 'client identifier', causing address leases to be
  associated with the DNS name rather than a specific hardware box.
-/
/-- RFC 2131 §2.1 and §4.2: the subnet and the opaque client identity
together identify a binding. -/
def ServerConfig.key (cfg : ServerConfig) (req : Message) (rxIface : IPv4) : ClientKey :=
  .scoped (cfg.subnetOf (netOf req rxIface)) req.key

/- RFC text (verbatim):
RFC 2131 3.4:
  The server SHOULD check the network address in a DHCPINFORM message
  for consistency, but MUST NOT check for an existing lease.  The
  server forms a DHCPACK message containing the configuration
  parameters for the requesting client and sends the DHCPACK message
  directly to the client.

RFC 2131 4.3.1:
  Once the network address and lease have been determined, the server
  constructs a DHCPOFFER message with the offered configuration
  parameters.  It is important for all DHCP servers to return the same
  parameters (with the possible exception of a newly allocated network
  address) to ensure predictable client behavior regardless of which
  server the client selects.  The configuration parameters MUST be
  selected by applying the following rules in the order given below.
  The network administrator is responsible for configuring multiple
  DHCP servers to ensure uniform responses from those servers.  The
  server MUST return to the client:

  o Any parameters from the existing binding that differ from the Host
    Requirements Document defaults,

  o Any parameters specific to this client (as identified by
    the contents of 'chaddr' or 'client identifier' in the DHCPDISCOVER
    or DHCPREQUEST message), e.g., as configured by the network
    administrator,

  o Any parameters specific to this client's class (as identified
    by the contents of the 'vendor class identifier'
    option in the DHCPDISCOVER or DHCPREQUEST message),
    e.g., as configured by the network administrator; the parameters
    MUST be identified by an exact match between the client's vendor
    class identifiers and the client's classes identified in the
    server,

  o Parameters with non-default values on the client's subnet.
-/
/-- RFC 2131 §4.3.1, the rules after the requested parameters, "in the
order given": "Any parameters from the existing binding that differ from
the Host Requirements Document defaults", "Any parameters specific to this
client", "Any parameters specific to this client's class", "Parameters
with non-default values on the client's subnet"; the first rule that
supplies a value for `c`. `binding` is the client's existing binding
(`none` for DHCPINFORM, where the server "MUST NOT check for an existing
lease" per RFC 2131 §3.4). -/
def ServerConfig.later (cfg : ServerConfig) (binding : Option Binding) (net : IPv4)
    (req : Message) (c : UInt8) : Option Bytes :=
  let differs : Option Bytes → Option Bytes := fun v =>
    match v with
    | some x => if cfg.hostReq net c = some x then none else some x
    | none => none
  let fromBinding := differs (binding.bind (fun b => b.params c))
  let fromClient := cfg.perClient (.scoped (cfg.subnetOf net) req.key) c
  let fromClass := (req.opts 60).bind (fun cls =>
    if cfg.understandsClass cls then cfg.perClass cls c else none)
  let fromSubnet := differs (cfg.perSubnet (cfg.subnetOf net) c)
  fromBinding <|> fromClient <|> fromClass <|> fromSubnet

/- RFC text (verbatim):
RFC 2131 4.3.1:
  Once the network address and lease have been determined, the server
  constructs a DHCPOFFER message with the offered configuration
  parameters.  It is important for all DHCP servers to return the same
  parameters (with the possible exception of a newly allocated network
  address) to ensure predictable client behavior regardless of which
  server the client selects.  The configuration parameters MUST be
  selected by applying the following rules in the order given below.
  The network administrator is responsible for configuring multiple
  DHCP servers to ensure uniform responses from those servers.  The
  server MUST return to the client:

  o The client's network address, as determined by the rules given
    earlier in this section,

  o The expiration time for the client's lease, as determined by the
    rules given earlier in this section,

  o Parameters requested by the client, according to the following
    rules:

  -- IF the server has been explicitly configured with a default
     value for the parameter, the server MUST include that value
     in an appropriate option in the 'option' field, ELSE

  -- IF the server recognizes the parameter as a parameter
     defined in the Host Requirements Document, the server MUST
     include the default value for that parameter as given in the
     Host Requirements Document in an appropriate option in the
     'option' field, ELSE

     -- The server MUST NOT return a value for that parameter,
  The server MUST supply as many of the requested parameters as
  possible and MUST omit any parameters it cannot provide.  The
  server MUST include each requested parameter only once unless
  explicitly allowed in the DHCP Options and BOOTP Vendor
  Extensions document.

  o Any parameters from the existing binding that differ from the Host
    Requirements Document defaults,

  o Any parameters specific to this client (as identified by
    the contents of 'chaddr' or 'client identifier' in the DHCPDISCOVER
    or DHCPREQUEST message), e.g., as configured by the network
    administrator,

  o Any parameters specific to this client's class (as identified
    by the contents of the 'vendor class identifier'
    option in the DHCPDISCOVER or DHCPREQUEST message),
    e.g., as configured by the network administrator; the parameters
    MUST be identified by an exact match between the client's vendor
    class identifiers and the client's classes identified in the
    server,
-/
/-- RFC 2131 §4.3.1: configured parameter value for `c` when requested by
the client, applying the more-specific configuration scopes (client,
class, subnet, existing binding) before the global explicit default. -/
def ServerConfig.configured (cfg : ServerConfig) (binding : Option Binding) (net : IPv4)
    (req : Message) (c : UInt8) : Option Bytes :=
  let fromBinding := binding.bind (fun b => b.params c)
  let fromClient := cfg.perClient (.scoped (cfg.subnetOf net) req.key) c
  let fromClass := (req.opts 60).bind (fun cls =>
    if cfg.understandsClass cls then cfg.perClass cls c else none)
  let fromSubnet := cfg.perSubnet (cfg.subnetOf net) c
  fromClient <|> fromClass <|> fromSubnet <|> fromBinding <|> cfg.explicit c

/-- RFC 2131 §4.3.1: apply the rules in the stated order. A requested
parameter takes its configured value (client, class, subnet, existing
binding, or explicit default), otherwise the recognized Host Requirements
default, otherwise no value (the explicit MUST NOT). For unrequested
parameters the first applicable binding, client, class or subnet rule
supplies the value. -/
def ServerConfig.choices (cfg : ServerConfig) (binding : Option Binding) (net : IPv4)
    (req : Message) (c : UInt8) : List (Option Bytes) :=
  if req.requests c then
    [cfg.configured binding net req c <|> cfg.hostReq net c]
  else [cfg.later binding net req c]

/- RFC text (verbatim):
RFC 2131 4.3.1:
  Once the network address and lease have been determined, the server
  constructs a DHCPOFFER message with the offered configuration
  parameters.  It is important for all DHCP servers to return the same
  parameters (with the possible exception of a newly allocated network
  address) to ensure predictable client behavior regardless of which
  server the client selects.  The configuration parameters MUST be
  selected by applying the following rules in the order given below.
  The network administrator is responsible for configuring multiple
  DHCP servers to ensure uniform responses from those servers.  The
  server MUST return to the client:

  o The client's network address, as determined by the rules given
    earlier in this section,

  o The expiration time for the client's lease, as determined by the
    rules given earlier in this section,

  o Parameters requested by the client, according to the following
    rules:

  -- IF the server has been explicitly configured with a default
     value for the parameter, the server MUST include that value
     in an appropriate option in the 'option' field, ELSE

  -- IF the server recognizes the parameter as a parameter
     defined in the Host Requirements Document, the server MUST
     include the default value for that parameter as given in the
     Host Requirements Document in an appropriate option in the
     'option' field, ELSE

     -- The server MUST NOT return a value for that parameter,
  The server MUST supply as many of the requested parameters as
  possible and MUST omit any parameters it cannot provide.  The
  server MUST include each requested parameter only once unless
  explicitly allowed in the DHCP Options and BOOTP Vendor
  Extensions document.

  o Any parameters from the existing binding that differ from the Host
    Requirements Document defaults,

  o Any parameters specific to this client (as identified by
    the contents of 'chaddr' or 'client identifier' in the DHCPDISCOVER
    or DHCPREQUEST message), e.g., as configured by the network
    administrator,

  o Any parameters specific to this client's class (as identified
    by the contents of the 'vendor class identifier'
    option in the DHCPDISCOVER or DHCPREQUEST message),
    e.g., as configured by the network administrator; the parameters
    MUST be identified by an exact match between the client's vendor
    class identifiers and the client's classes identified in the
    server,
-/
/-- A selection `want` of every parameter's value obeys §4.3.1. -/
def ServerConfig.SelectOk (cfg : ServerConfig) (binding : Option Binding) (net : IPv4)
    (req : Message) (want : UInt8 → Option Bytes) : Prop :=
  ∀ c, want c ∈ cfg.choices binding net req c

/- RFC text (verbatim):
RFC 2131 3.3:
  The algorithm for lease duration interpretation given in the previous
  paragraph assumes that client and server clocks are stable relative
  to each other.  If there is drift between the two clocks, the server
  may consider the lease expired before the client does.  To
  compensate, the server may return a shorter lease duration to the
  client than the server commits to its local database of client
  information.

RFC 2131 4.3.1:
  The server must also choose an expiration time for the lease, as
  follows:

  o IF the client has not requested a specific lease in the
    DHCPDISCOVER message and the client already has an assigned network
    address, the server returns the lease expiration time previously
    assigned to that address (note that the client must explicitly
    request a specific lease to extend the expiration time on a
    previously assigned address), ELSE

  o IF the client has not requested a specific lease in the
    DHCPDISCOVER message and the client does not have an assigned
    network address, the server assigns a locally configured default
    lease time, ELSE
-/
/-- RFC 2131 §4.3.1, the lease expiration in a DHCPOFFER: with no lease
requested and a current address, "the lease expiration time previously
assigned to that address"; with no lease requested and no address, "a
locally configured default lease time"; with a lease requested, the
server's choice. RFC 2131 §3.3: "the server may return a shorter lease
duration to the client than the server commits". -/
def OfferLeaseMust (cfg : ServerConfig) (db : ServerDb) (now : Nat) (rxIface : IPv4)
    (req m : Message) : Prop :=
  ∃ d, m.durationOpt 51 = some d ∧
    ((req.durationOpt 51).isNone = true →
      match db.active now (cfg.key req rxIface) with
      | some b => durLe d (relTo now b.expiry) = true
      | none => durLe d cfg.defaultLease = true)

/- RFC text (verbatim):
RFC 2131 3.1:
  4. The servers receive the DHCPREQUEST broadcast from the client.
     Those servers not selected by the DHCPREQUEST message use the
     message as notification that the client has declined that server's
     offer.  The server selected in the DHCPREQUEST message commits the
     binding for the client to persistent storage and responds with a
     DHCPACK message containing the configuration parameters for the
     requesting client.  The combination of 'client identifier' or
     'chaddr' and assigned network address constitute a unique
     identifier for the client's lease and are used by both the client
     and server to identify a lease referred to in any DHCP messages.
     Any configuration parameters in the DHCPACK message SHOULD NOT
     conflict with those in the earlier DHCPOFFER message to which the
     client is responding.  The server SHOULD NOT check the offered
     network address at this point. The 'yiaddr' field in the DHCPACK
     messages is filled in with the selected network address.

RFC 2131 4.3.1:
  o A new address allocated from the server's pool of available
    addresses; the address is selected based on the subnet from which
    the message was received (if 'giaddr' is 0) or on the address of
    the relay agent that forwarded the message ('giaddr' when not 0).

RFC 2131 4.3.2:
  The DHCPREQUEST from a REBINDING client is intended to accommodate
  sites that have multiple DHCP servers and a mechanism for
  maintaining consistency among leases managed by multiple servers.
  A DHCP server MAY extend a client's lease only if it has local
  administrative authority to do so.
-/
/-- A DHCPACK to a DHCPREQUEST commits the binding (§3.1 step 4: "commits
the binding for the client to persistent storage"): the acknowledged
address is on the client's subnet (in the pool or already held by this
client's active binding) and may be given to the client, the new binding
holds it unexpired, the lease sent is at most the one committed (§3.3),
and an extension needs "local administrative authority" (§4.3.2): without
it for the acknowledged address, a lease the client holds of it keeps its
expiry, and a DHCPREQUEST that answers no DHCPOFFER (INIT-REBOOT, RENEWING,
REBINDING: no 'server identifier') is acknowledged only for an address
the client holds. -/
def AckCommits (cfg : ServerConfig) (db db' : ServerDb) (now : Nat) (rxIface : IPv4)
    (req m : Message) : Prop :=
  let k := cfg.key req rxIface
  let net := netOf req rxIface
  cfg.onSubnet net m.yiaddr ∧
  (cfg.pool (cfg.subnetOf net) m.yiaddr ∨ ∃ b, db.active now k = some b ∧ b.addr = m.yiaddr) ∧
  db.mayGive now k m.yiaddr ∧
  (∃ b', db'.binding k = some b' ∧ b'.addr = m.yiaddr ∧ b'.released = false ∧
    ltT (some now) b'.expiry = true ∧
    (∃ d, m.durationOpt 51 = some d ∧ durLe d (relTo now b'.expiry) = true) ∧
    (∀ c v, isConfigParam c = true → m.opts c = some v → b'.params c = some v) ∧
    (req.ciaddr ≠ 0 → ¬ cfg.authority req.ciaddr →
      ∃ b, db.active now k = some b ∧ b.addr = req.ciaddr ∧ b.expiry = b'.expiry) ∧
    (¬ cfg.authority m.yiaddr →
      ∀ b, db.active now k = some b → b.addr = m.yiaddr → b'.expiry = b.expiry) ∧
    (req.has 54 = false → ¬ cfg.authority m.yiaddr →
      ∃ b, db.active now k = some b ∧ b.addr = m.yiaddr)) ∧
  db'.unavailable = db.unavailable ∧
  db'.declinedAt = db.declinedAt ∧
  -- RFC 2131 section 4.3.4 recommends retaining initialization history;
  -- it does not require keeping released or expired records forever.
  -- Eviction may remove only a closed record, never another active lease.
  (∀ k', k' ≠ k → db'.binding k' = db.binding k' ∨
    (db.active now k' = none ∧ db'.binding k' = none))

/- RFC text (verbatim):
  None: this definition states no RFC rule (conjunction of the reply rules, each quoted at its definition).
-/
/-- All server MUSTs on one reply datagram, with `want` the §4.3.1
selection. -/
def ServerEncodeMust (self : IPv4 → Prop) (want : UInt8 → Option Bytes)
    (s : ServerSend) (m : Message) (b : Bytes) : Prop :=
  Conforms b m ∧ ServerSendMust self s m ∧ ServerTimesMust m ∧
    ServerParamsMust self want s m ∧ ServerBytesMust s b ∧ ServerOrderMust s m b ∧
    ServerAddressMust s m

/- RFC text (verbatim):
  None: this definition states no RFC rule (conjunction of the reply rules, each quoted at its definition).
-/
/-- The complete contract for an actual reply, including selected
parameters, routing, size, source ownership and server reachability.
An INFORM intentionally has no existing-binding input to selection. -/
def ServerReplyOk (self : IPv4 → Prop) (cfg : ServerConfig) (rxIface : IPv4)
    (db : ServerDb) (req : Message) (x : ServerSend × Message × Bytes × Dest) : Prop :=
  let binding := match x.1 with
    | .ackInform _ => none
    | _ => db.binding (cfg.key req rxIface)
  (∃ want, cfg.SelectOk binding (netOf req rxIface) req want ∧
    ServerEncodeMust self want x.1 x.2.1 x.2.2.1) ∧
    ReplyDestOk cfg.canUnicast x.1 x.2.1 x.2.2.2 ∧
    DatagramSizeOk x.2.2.1 x.2.2.2 ∧
    x.2.2.1.length + x.2.2.2.ipHeaderLength + 8 ≤
      ((req.u16Opt 57).map UInt16.toNat).getD 576 ∧
    (∃ a, x.2.2.2.srcIp = some a ∧ self a) ∧
    (∃ a, x.2.1.serverId = some a ∧ cfg.reachable (cfg.subnetOf (netOf req rxIface)) a)

/- RFC text (verbatim):
RFC 2131 3.4:
  The server SHOULD check the network address in a DHCPINFORM message
  for consistency, but MUST NOT check for an existing lease.  The
  server forms a DHCPACK message containing the configuration
  parameters for the requesting client and sends the DHCPACK message
  directly to the client.

RFC 2131 4.2:
  DHCP servers are not required to respond to every DHCPDISCOVER and
  DHCPREQUEST message they receive.  For example, a network
  administrator, to retain stringent control over the clients attached
  to the network, may choose to configure DHCP servers to respond only
  to clients that have been previously registered through some external
  mechanism.  The DHCP specification describes only the interactions
  between clients and servers when the clients and servers choose to
  interact; it is beyond the scope of the DHCP specification to
  describe all of the administrative controls that system
  administrators might want to use.  Specific DHCP server
  implementations may incorporate any controls or policies desired by a
  network administrator.

RFC 2131 4.3.1:
  As described in section 4.2, a server MAY, for administrative
  reasons, assign an address other than the one requested, or may
  refuse to allocate an address to a particular client even though free
  addresses are available.

RFC 2131 4.3.2:
  Note that the client may choose to collect several DHCPOFFER
  messages and select the "best" offer.  The client indicates its
  selection by identifying the offering server in the DHCPREQUEST
  message.  If the client receives no acceptable offers, the client
  may choose to try another DHCPDISCOVER message.  Therefore, the
  servers may not receive a specific DHCPREQUEST from which they can
  decide whether or not the client has accepted the offer.  Because
  the servers have not committed any network address assignments on
  the basis of a DHCPOFFER, servers are free to reuse offered
  network addresses in response to subsequent requests.  As an
  implementation detail, servers SHOULD NOT reuse offered addresses
  and may use an implementation-specific timeout mechanism to decide
  when to reuse an offered address.

  If the network is correct, then the DHCP server should check if
  the client's notion of its IP address is correct. If not, then the
  server SHOULD send a DHCPNAK message to the client. If the DHCP
  server has no record of this client, then it MUST remain silent,
  and MAY output a warning to the network administrator. This
  behavior is necessary for peaceful coexistence of non-
  communicating DHCP servers on the same wire.

RFC 2131 4.3.3:
  If the server receives a DHCPDECLINE message, the client has
  discovered through some other means that the suggested network
  address is already in use.  The server MUST mark the network address
  as not available and SHOULD notify the local system administrator of
  a possible configuration problem.

RFC 2131 4.3.4:
  Upon receipt of a DHCPRELEASE message, the server marks the network
  address as not allocated.  The server SHOULD retain a record of the
  client's initialization parameters for possible reuse in response to
  subsequent requests from the client.

RFC 2131 4.1:
  The 'server identifier' field is used both to identify a DHCP server
  in a DHCP message and as a destination address from clients to
  servers.  A server with multiple network addresses MUST be prepared
  to to accept any of its network addresses as identifying that server
  in a DHCP message.

RFC 2131 4.3.1:
  o A new address allocated from the server's pool of available
    addresses; the address is selected based on the subnet from which
    the message was received (if 'giaddr' is 0) or on the address of
    the relay agent that forwarded the message ('giaddr' when not 0).

RFC 2131 4.3.2:
  If the DHCPREQUEST message contains a 'server identifier' option,
  the message is in response to a DHCPOFFER message.  Otherwise, the
  message is a request to verify or extend an existing lease.

RFC 2131 4.4.4:
  Because the client is declining the use of the IP address supplied by
  the server, the client broadcasts DHCPDECLINE messages.

RFC 2131 4.3.5:
  The server responds to a DHCPINFORM message by sending a DHCPACK
  message directly to the address given in the 'ciaddr' field of the
  DHCPINFORM message.  The server MUST NOT send a lease expiration time
  to the client and SHOULD NOT fill in 'yiaddr'.  The server includes
  other parameters in the DHCPACK message as defined in section 4.3.1.
-/
/-- One server step at time `now` on receiving `req` on the interface with
address `rxIface` (RFC 2131 §3.1, §3.2, §3.4, §4.2, §4.3): the reply it
may send (or none) and the new database. Servers "are not required to
respond to every DHCPDISCOVER and DHCPREQUEST" (§4.2). -/
def ServerStep (self : IPv4 → Prop) (cfg : ServerConfig) (now : Nat) (rxIface : IPv4)
    (db : ServerDb) (req : Message) (reply : Option (ServerSend × Message)) (db' : ServerDb) :
    Prop :=
  let k := cfg.key req rxIface
  let net := netOf req rxIface
  match req.op, req.msgType with
  | .bootRequest, some .discover =>
    -- §3.1 step 2, §4.3.1: an OFFER of an available on-subnet address (from
    -- the pool or the client's current active binding), or nothing.
    -- "servers have not committed any network address assignments on the
    -- basis of a DHCPOFFER" (§4.3.2).
    db.sameLeases db' ∧
    (reply = none ∨ ∃ m, reply = some (.offer req, m) ∧
      cfg.onSubnet net m.yiaddr ∧
      (cfg.pool (cfg.subnetOf net) m.yiaddr ∨ ∃ b, db.active now k = some b ∧ b.addr = m.yiaddr) ∧
      db.mayGive now k m.yiaddr ∧
      OfferLeaseMust cfg db now rxIface req m)
  | .bootRequest, some .request =>
    if req.has 54 = true then
      match req.serverId with
      | some sid =>
        -- §3.1 step 4: the selected server commits the binding and ACKs, or
        -- NAKs if it cannot satisfy the request.
        (self sid →
          (reply = none ∧ db.sameLeases db') ∨
          (∃ m, reply = some (.nak req, m) ∧ db.sameLeases db') ∨
          (∃ m, reply = some (.ackRequest req, m) ∧ AckCommits cfg db db' now rxIface req m)) ∧
        -- §3.1 step 4: a server not selected takes it as a decline of its
        -- offer and does not answer.
        (¬ self sid → reply = none ∧ db.sameLeases db')
      | none =>
        -- Malformed option 54: cannot identify a server; remain silent.
        reply = none ∧ db.sameLeases db'
    else
      -- §4.3.2 INIT-REBOOT: with the network correct, "If the DHCP server
      -- has no record of this client, then it MUST remain silent"; an
      -- unknown client on INIT-REBOOT is never ACKed.
      (req.isInitRebootRequest = true → db.binding k = none →
        (∀ r, req.requestedIp = some r → cfg.onSubnet net r) → reply = none) ∧
      ((reply = none ∧ db.sameLeases db') ∨
       (∃ m, reply = some (.nak req, m) ∧ db.sameLeases db') ∨
       (∃ m, reply = some (.ackRequest req, m) ∧
         (req.isInitRebootRequest = true → ∃ b, db.binding k = some b) ∧
         AckCommits cfg db db' now rxIface req m))
  | .bootRequest, some .decline =>
    -- §4.1, Table 5, §4.3.3, §4.4.4: DHCPDECLINE is broadcast with option 54
    -- naming the issuing server; only that server marks the address not
    -- available and releases any matching binding. The address is "the
    -- suggested network address" of §4.3.3: the client's own lease or
    -- offer (§3.1 step 4, `ServerDb.holds`). A DHCPDECLINE of an address
    -- that is not the client's refers to no lease of the client's, and
    -- changes nothing.
    reply = none ∧
    match req.serverId with
    | some sid =>
      (self sid →
        ((∃ a, req.requestedIp = some a ∧ db.holds now k a) →
          (∀ a, db'.unavailable a ↔ (db.unavailable a ∨ req.requestedIp = some a)) ∧
          (∀ a, db'.declinedAt a = if req.requestedIp = some a then some now else db.declinedAt a) ∧
          (match db.binding k with
           | none => db'.binding k = none
           | some b => if req.requestedIp = some b.addr then
               db'.binding k = none ∨ db'.binding k = some { b with released := true }
             else db'.binding k = some b) ∧
          (∀ k', k' ≠ k → db'.binding k' = db.binding k')) ∧
        (¬ (∃ a, req.requestedIp = some a ∧ db.holds now k a) → db.sameLeases db')) ∧
      (¬ self sid → db.sameLeases db')
    | none => db.sameLeases db'
  | .bootRequest, some .release =>
    -- §4.1, Table 5, §4.3.4: only the server named by option 54 marks the
    -- network address as not allocated (the lease is named by the client and
    -- 'ciaddr', §3.1 step 6); retaining initialization parameters is a SHOULD.
    reply = none ∧
    match req.serverId with
    | some sid =>
      (self sid →
        db'.unavailable = db.unavailable ∧
        db'.declinedAt = db.declinedAt ∧
        (match db.binding k with
         | some b => if b.addr = req.ciaddr then
             db'.binding k = none ∨ db'.binding k = some { b with released := true }
           else db'.binding k = db.binding k
         | none => db'.binding k = none) ∧
        (∀ k', k' ≠ k → db'.binding k' = db.binding k')) ∧
      (¬ self sid → db.sameLeases db')
    | none => db.sameLeases db'
  | .bootRequest, some .inform =>
    -- §3.4, §4.3.5: an ACK with local parameters, no address allocation;
    -- the server "MUST NOT check for an existing lease". "The server
    -- responds to a DHCPINFORM message by sending a DHCPACK message"
    -- (§4.3.5), and §4.2 excepts no DHCPINFORM: "DHCP servers are not
    -- required to respond to every DHCPDISCOVER and DHCPREQUEST message
    -- they receive". So the server is silent only when no reply meets
    -- every rule. All reply rules must hold together: parameter selection
    -- and client-subnet reachability (sections 4.3.1 and 4.1), direct
    -- addressing (section 4.3.5, never to 'ciaddr' 0), and encoding and
    -- size. Testing the core message alone could demand a reply with no
    -- valid server identifier.
    db.sameLeases db' ∧
      ((reply = none ∧ ¬ ∃ x, x.1 = .ackInform req ∧
        ServerReplyOk self cfg rxIface db req x) ∨
       ∃ m, reply = some (.ackInform req, m))
  | _, _ =>
    -- §4.3: a server receives DHCPDISCOVER, DHCPREQUEST, DHCPDECLINE,
    -- DHCPRELEASE and DHCPINFORM from clients only.
    reply = none ∧ db.sameLeases db'

/- RFC text (verbatim):
  None: this definition states no RFC rule (conjunction of `ServerStep` and `ServerReplyOk`, each quoted at its definition).
-/
/-- A whole server step is correct when the step is allowed and its reply
(message, datagram and addressing) meets every MUST. -/
def ServerStepOk (self : IPv4 → Prop) (cfg : ServerConfig) (now : Nat) (rxIface : IPv4)
    (db : ServerDb) (req : Message) (reply : Option (ServerSend × Message × Bytes × Dest))
    (db' : ServerDb) : Prop :=
  ServerStep self cfg now rxIface db req (reply.map fun x => (x.1, x.2.1)) db' ∧
  ∀ x, reply = some x → ServerReplyOk self cfg rxIface db req x

/- RFC text (verbatim):
RFC 2131 2:
  To work around some clients that cannot accept IP unicast datagrams
  before the TCP/IP software is configured as discussed in the previous
  paragraph, DHCP uses the 'flags' field [21].  The leftmost bit is
  defined as the BROADCAST (B) flag.  The semantics of this flag are
  discussed in section 4.1 of this document.  The remaining bits of the
  flags field are reserved for future use.  They MUST be set to zero by
  clients and ignored by servers and relay agents.  Figure 2 gives the
  format of the 'flags' field.

RFC 2132 8.4:
  This option is used by clients and servers to exchange vendor-
  specific information.  The information is an opaque object of n
  octets, presumably interpreted by vendor-specific code on the clients
  and servers.  The definition of this information is vendor specific.
  The vendor is indicated in the vendor class identifier option.
  Servers not equipped to interpret the vendor-specific information
  sent by a client MUST ignore it (although it may be reported).
  Clients which do not receive desired vendor-specific information
  SHOULD make an attempt to operate without it, although they may do so
  (and announce they are doing so) in a degraded mode.

RFC 2132 9.13:
  This option is used by DHCP clients to optionally identify the vendor
  type and configuration of a DHCP client.  The information is a string
  of n octets, interpreted by servers.  Vendors may choose to define
  specific vendor class identifiers to convey particular configuration
  or other identification information about a client.  For example, the
  identifier may encode the client's hardware configuration.  Servers
  not equipped to interpret the class-specific information sent by a
  client MUST ignore it (although it may be reported). Servers that
  respond SHOULD only use option 43 to return the vendor-specific
  information to the client.
-/
/-- RFC 2131 §2 and RFC 2132 §8.4, §9.13: fields the server must ignore
cannot influence its decision. Reserved flags are still copied to replies
as Table 3 requires. Vendor data and class identifiers are ignored when
the server does not interpret that vendor's information. -/
def ServerConfig.effectiveRequest (cfg : ServerConfig) (req : Message) : Message :=
  let vendor := cfg.understandsVendor (req.opts 60)
  let cls := (req.opts 60).any cfg.understandsClass
  { req with reservedFlags := 0, opts := fun c =>
      if (c == 43 && !vendor) || (c == 60 && !cls) then none else req.opts c }

/- RFC text (verbatim):
RFC 2131 4.3.1:
  Field      DHCPOFFER            DHCPACK             DHCPNAK
  -----      ---------            -------             -------
  'op'       BOOTREPLY            BOOTREPLY           BOOTREPLY
  'htype'    (From "Assigned Numbers" RFC)
  'hlen'     (Hardware address length in octets)
  'hops'     0                    0                   0
  'xid'      'xid' from client    'xid' from client   'xid' from client
             DHCPDISCOVER         DHCPREQUEST         DHCPREQUEST
             message              message             message
  'secs'     0                    0                   0
  'ciaddr'   0                    'ciaddr' from       0
                                  DHCPREQUEST or 0
  'yiaddr'   IP address offered   IP address          0
             to client            assigned to client
  'siaddr'   IP address of next   IP address of next  0
             bootstrap server     bootstrap server
  'flags'    'flags' from         'flags' from        'flags' from
             client DHCPDISCOVER  client DHCPREQUEST  client DHCPREQUEST
             message              message             message
  'giaddr'   'giaddr' from        'giaddr' from       'giaddr' from
             client DHCPDISCOVER  client DHCPREQUEST  client DHCPREQUEST
             message              message             message
  'chaddr'   'chaddr' from        'chaddr' from       'chaddr' from
             client DHCPDISCOVER  client DHCPREQUEST  client DHCPREQUEST
             message              message             message
  'sname'    Server host name     Server host name    (unused)
             or options           or options
  'file'     Client boot file     Client boot file    (unused)
             name or options      name or options
  'options'  options              options
-/
/-- RFC 2131 Table 3: compare reply decisions after removing the copied
reserved bits and the embedded request. Padding and option splitting are
encoding choices, so the comparison is on decoded messages and routing. -/
def serverReplyMeaning (out : Option (ServerSend × Message × Bytes × Dest)) :
    Option (Message × Dest) :=
  out.map (fun x => ({ x.2.1 with reservedFlags := 0 }, x.2.2.2))

/- RFC text (verbatim):
RFC 2131 4.4.1:
  Field      DHCPDISCOVER          DHCPREQUEST           DHCPDECLINE,
             DHCPINFORM                                  DHCPRELEASE
  -----      ------------          -----------           -----------
  'op'       BOOTREQUEST           BOOTREQUEST           BOOTREQUEST
  'htype'    (From "Assigned Numbers" RFC)
  'hlen'     (Hardware address length in octets)
  'hops'     0                     0                     0
  'xid'      selected by client    'xid' from server     selected by
                                   DHCPOFFER message     client
  'secs'     0 or seconds since    0 or seconds since    0
             DHCP process started  DHCP process started
  'flags'    Set 'BROADCAST'       Set 'BROADCAST'       0
             flag if client        flag if client
             requires broadcast    requires broadcast
             reply                 reply
  'ciaddr'   0 (DHCPDISCOVER)      0 or client's         0 (DHCPDECLINE)
             client's              network address       client's network
             network address       (BOUND/RENEW/REBIND)  address
             (DHCPINFORM)                                (DHCPRELEASE)
  'yiaddr'   0                     0                     0
  'siaddr'   0                     0                     0
  'giaddr'   0                     0                     0
  'chaddr'   client's hardware     client's hardware     client's hardware
             address               address               address
  'sname'    options, if           options, if           (unused)
             indicated in          indicated in
             'sname/file'          'sname/file'
             option; otherwise     option; otherwise
             unused                unused
  'file'     options, if           options, if           (unused)
             indicated in          indicated in
             'sname/file'          'sname/file'
             option; otherwise     option; otherwise
             unused                unused
  'options'  options               options               (unused)

  Option                     DHCPDISCOVER  DHCPREQUEST      DHCPDECLINE,
                             DHCPINFORM                     DHCPRELEASE
  ------                     ------------  -----------      -----------
  Requested IP address       MAY           MUST (in         MUST
                             (DISCOVER)    SELECTING or     (DHCPDECLINE),
                             MUST NOT      INIT-REBOOT)     MUST NOT
                             (INFORM)      MUST NOT (in     (DHCPRELEASE)
                                           BOUND or
                                           RENEWING)
  IP address lease time      MAY           MAY              MUST NOT
                             (DISCOVER)
                             MUST NOT
                             (INFORM)
  Use 'file'/'sname' fields  MAY           MAY              MAY
  DHCP message type          DHCPDISCOVER/ DHCPREQUEST      DHCPDECLINE/
                             DHCPINFORM                     DHCPRELEASE
  Client identifier          MAY           MAY              MAY
  Vendor class identifier    MAY           MAY              MUST NOT
  Server identifier          MUST NOT      MUST (after      MUST
                                           SELECTING)
                                           MUST NOT (after
                                           INIT-REBOOT,
                                           BOUND, RENEWING
                                           or REBINDING)
  Parameter request list     MAY           MAY              MUST NOT
  Maximum message size       MAY           MAY              MUST NOT
  Message                    SHOULD NOT    SHOULD NOT       SHOULD
  Site-specific              MAY           MAY              MUST NOT
  All others                 MAY           MAY              MUST NOT
-/
/-- RFC 2131 §2, §3 and Table 5: a client request that breaks no client
rule, allowing the relay to change hops and giaddr and allowing reserved
flags that the server is required to ignore. The server contract does not
depend on it (`ServerImplOk` binds every request); the examples use it to
show their requests are ones a conforming client sends. -/
def ServerRequestOk (req : Message) : Prop :=
  ∃ b intent, Conforms b req ∧
    ClientSendMust req.htype req.hwAddr intent
      { req with hops := 0, giaddr := 0, reservedFlags := 0 }

/- RFC text (verbatim):
RFC 2131 2:
  To work around some clients that cannot accept IP unicast datagrams
  before the TCP/IP software is configured as discussed in the previous
  paragraph, DHCP uses the 'flags' field [21].  The leftmost bit is
  defined as the BROADCAST (B) flag.  The semantics of this flag are
  discussed in section 4.1 of this document.  The remaining bits of the
  flags field are reserved for future use.  They MUST be set to zero by
  clients and ignored by servers and relay agents.  Figure 2 gives the
  format of the 'flags' field.

                                    1 1 1 1 1 1
                0 1 2 3 4 5 6 7 8 9 0 1 2 3 4 5
                +-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+
                |B|             MBZ             |
                +-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+

                B:  BROADCAST flag

                MBZ:  MUST BE ZERO (reserved for future use)

                Figure 2:  Format of the 'flags' field

RFC 2131 4.3.3:
  If the server receives a DHCPDECLINE message, the client has
  discovered through some other means that the suggested network
  address is already in use.  The server MUST mark the network address
  as not available and SHOULD notify the local system administrator of
  a possible configuration problem.

RFC 2131 4.3.5:
  The server responds to a DHCPINFORM message by sending a DHCPACK
  message directly to the address given in the 'ciaddr' field of the
  DHCPINFORM message.
-/
/-- RFC 2131 §2, §3.4, §4.3.5 and RFC 2132 §8.4, §9.13: a server
implementation, with its explicit internal/random state `σ`, obeys each
step contract, for every message its decoder hands it. The server rules
of the RFC are not conditional on the client's conduct: §4.3.3 "If the
server receives a DHCPDECLINE message ... The server MUST mark the network
address as not available" and Table 3 bind the server whatever client rule
the request breaks (a DHCPDECLINE with a nonzero 'secs', say). A step may
always stay silent on such a request, except to a DHCPINFORM a full reply
exists for; what it does send or record obeys every rule. For the same
state, ignored input fields cannot change its reply or lease updates.
DHCPINFORM replies cannot depend on any existing binding, even indirectly
through optional parameters or whether to answer. This relational
obligation cannot be expressed by checking a single output alone.

The rules bind the server on what it receives, a message read from a
datagram (`decode`): "If the server receives", "The server responds to a
DHCPINFORM message". A `Message` value no datagram reads as (reserved
'flags' bits at or above 2^15, where Figure 2 has 15 of them) is never
received. The server has some state to be in (`Nonempty σ`). -/
def ServerImplOk {σ : Type} (self : IPv4 → Prop) (cfg : ServerConfig)
    (step : σ → Nat → IPv4 → ServerDb → Message →
      Option (ServerSend × Message × Bytes × Dest) × ServerDb) : Prop :=
  Nonempty σ ∧
  (∀ st now iface db req, (∃ b rd, decode b = .ok rd ∧ rd.msg = req) →
    let out := step st now iface db req
    ServerStepOk self cfg now iface db req out.1 out.2) ∧
  (∀ st now iface db a b, (∃ p rd, decode p = .ok rd ∧ rd.msg = a) →
    (∃ p rd, decode p = .ok rd ∧ rd.msg = b) →
    cfg.effectiveRequest a = cfg.effectiveRequest b →
    let x := step st now iface db a
    let y := step st now iface db b
    serverReplyMeaning x.1 = serverReplyMeaning y.1 ∧
      x.2.binding = y.2.binding ∧ x.2.unavailable = y.2.unavailable ∧
      x.2.declinedAt = y.2.declinedAt) ∧
  (∀ st now iface db db' req, (∃ b rd, decode b = .ok rd ∧ rd.msg = req) →
    req.msgType = some .inform →
    serverReplyMeaning (step st now iface db req).1 =
      serverReplyMeaning (step st now iface db' req).1)

/- RFC text (verbatim):
RFC 2131 1.6:
  o Guarantee that any specific network address will not be in
    use by more than one DHCP client at a time,

RFC 2131 3.1:
  The server selected in the DHCPREQUEST message commits the
  binding for the client to persistent storage and responds with a
  DHCPACK message containing the configuration parameters for the
  requesting client.

RFC 2131 4.3.2:
  Because the servers have not committed any network address assignments on
  the basis of a DHCPOFFER, servers are free to reuse offered
  network addresses in response to subsequent requests.  As an
  implementation detail, servers SHOULD NOT reuse offered addresses
  and may use an implementation-specific timeout mechanism to decide
  when to reuse an offered address.

RFC 2131 4.3.3:
  If the server receives a DHCPDECLINE message, the client has
  discovered through some other means that the suggested network
  address is already in use.  The server MUST mark the network address
  as not available and SHOULD notify the local system administrator of
  a possible configuration problem.
-/
/-- A time-driven server tick at server clock `now` (in seconds): active
unexpired bindings MUST be preserved intact; expired or released bindings may
be kept, marked released/inactive, or evicted; held offers may be kept or
reclaimed; and a decline mark (§4.3.3) may be cleared only once the configured
probation period (`cfg.declineProbation = some d`) has elapsed since the
decline (`t0 + d ≤ now`). -/
def ServerTickStep (cfg : ServerConfig) (now : Nat) (db db' : ServerDb) : Prop :=
  (∀ k b, db.active now k = some b → db'.binding k = some b) ∧
  (∀ k, db.active now k = none →
    db'.binding k = db.binding k ∨ db'.binding k = none ∨
    ∃ b, db.binding k = some b ∧ db'.binding k = some { b with released := true }) ∧
  (∀ a, db'.unavailable a → db.unavailable a) ∧
  (∀ a, db.unavailable a → ¬ db'.unavailable a →
    ∃ d t0, cfg.declineProbation = some d ∧ db.declinedAt a = some t0 ∧ t0 + d ≤ now) ∧
  (∀ a, db'.unavailable a → db'.declinedAt a = db.declinedAt a) ∧
  (∀ a, ¬ db'.unavailable a → db'.declinedAt a = none) ∧
  (∀ a, db'.offered a = db.offered a ∨ db'.offered a = none)

/- RFC text (verbatim):
  None: this definition states no RFC rule (trace event type).
-/
/-- One event in a server run: a received message step or a time-driven tick. -/
inductive ServerRunEvent
  | recv (rxIface : IPv4) (req : Message) (reply : Option (ServerSend × Message × Bytes × Dest))
  | tick

/- RFC text (verbatim):
  None: this definition states no RFC rule (trace record type).
-/
/-- One step of a server's run: clock time (seconds), database before, event,
and database after. -/
structure ServerRunStep where
  now : Nat
  db : ServerDb
  ev : ServerRunEvent
  db' : ServerDb

/- RFC text (verbatim):
  None: this definition states no RFC rule (dispatch to `ServerStepOk` or `ServerTickStep`).
-/
/-- One step of a server run obeys `ServerStepOk` on a received message or
`ServerTickStep` on a time-driven tick. -/
def ServerRunStepOk (self : IPv4 → Prop) (cfg : ServerConfig) (r : ServerRunStep) : Prop :=
  match r.ev with
  | .recv rxIface req reply => ServerStepOk self cfg r.now rxIface r.db req reply r.db'
  | .tick => ServerTickStep cfg r.now r.db r.db'

/- RFC text (verbatim):
RFC 2131 1.6:
  o Guarantee that any specific network address will not be in
    use by more than one DHCP client at a time,

RFC 2131 3.1:
  The server selected in the DHCPREQUEST message commits the
  binding for the client to persistent storage and responds with a
  DHCPACK message containing the configuration parameters for the
  requesting client.

RFC 2131 4.3.3:
  If the server receives a DHCPDECLINE message, the client has
  discovered through some other means that the suggested network
  address is already in use.  The server MUST mark the network address
  as not available and SHOULD notify the local system administrator of
  a possible configuration problem.
-/
/-- A server run over a sequence of message and tick steps is correct when
each step's resulting database feeds the next step (`run[i].db' = run[i+1].db`),
server time does not move backwards, and every step obeys `ServerRunStepOk`. -/
def ServerRunOk (self : IPv4 → Prop) (cfg : ServerConfig) (run : List ServerRunStep) : Prop :=
  (∀ i (h : i + 1 < run.length), run[i].db' = run[i + 1].db) ∧
  (∀ i (h : i + 1 < run.length), run[i].now ≤ run[i + 1].now) ∧
  (∀ r ∈ run, ServerRunStepOk self cfg r)

/- RFC text (verbatim):
RFC 2131 4.3.1:
  Field      DHCPOFFER            DHCPACK             DHCPNAK
  -----      ---------            -------             -------
  'op'       BOOTREPLY            BOOTREPLY           BOOTREPLY
  'htype'    (From "Assigned Numbers" RFC)
  'hlen'     (Hardware address length in octets)
  'hops'     0                    0                   0
  'xid'      'xid' from client    'xid' from client   'xid' from client
             DHCPDISCOVER         DHCPREQUEST         DHCPREQUEST
             message              message             message

RFC 2131 4.3.2:
  If the DHCPREQUEST message contains a 'server identifier' option,
  the message is in response to a DHCPOFFER message.  Otherwise, the
  message is a request to verify or extend an existing lease.
-/
/-- The DHCPOFFER a DHCPREQUEST with 'xid' `x` from the client the server
identifies as `k` responds to, in a run: the latest DHCPOFFER the run sends to
that client with that 'xid' (Table 3: the DHCPOFFER carries the 'xid' of
the DHCPDISCOVER, and the client's DHCPREQUEST in response to it carries
the same). -/
def offerTo (cfg : ServerConfig) (run : List ServerRunStep) (k : ClientKey) (x : UInt32) :
    Option Message :=
  (run.filterMap fun r => match r.ev with
    | .recv rxIface req (some (.offer _, m, _, _)) =>
      if cfg.key req rxIface = k ∧ m.xid = x then some m else none
    | _ => none).getLast?

/- RFC text (verbatim):
RFC 2131 3.1:
  4. The servers receive the DHCPREQUEST broadcast from the client.
     Those servers not selected by the DHCPREQUEST message use the
     message as notification that the client has declined that server's
     offer.  The server selected in the DHCPREQUEST message commits the
     binding for the client to persistent storage and responds with a
     DHCPACK message containing the configuration parameters for the
     requesting client.  The combination of 'client identifier' or
     'chaddr' and assigned network address constitute a unique
     identifier for the client's lease and are used by both the client
     and server to identify a lease referred to in any DHCP messages.
     Any configuration parameters in the DHCPACK message SHOULD NOT
     conflict with those in the earlier DHCPOFFER message to which the
     client is responding.  The server SHOULD NOT check the offered
     network address at this point. The 'yiaddr' field in the DHCPACK
     messages is filled in with the selected network address.

RFC 2131 4.3.2:
  If the DHCPREQUEST message contains a 'server identifier' option,
  the message is in response to a DHCPOFFER message.  Otherwise, the
  message is a request to verify or extend an existing lease.
-/
/-- `ServerSendShould` on every reply of a server run: the selection `want`
is the §4.3.1 one of `ServerReplyOk`, and the DHCPOFFER a DHCPACK must not
conflict with is, for a DHCPREQUEST carrying a 'server identifier' ("in
response to a DHCPOFFER message", §4.3.2), the one the run sent earlier to
that client with the request's 'xid' (`offerTo`). `self` is the server's
own addresses, as in `ServerRunOk`. -/
def ServerRunSendShould (self : IPv4 → Prop) (cfg : ServerConfig) (run : List ServerRunStep) :
    Prop :=
  ∀ i (h : i < run.length), match run[i].ev with
    | .recv rxIface req (some x) =>
      ∀ want, cfg.SelectOk
          (match x.1 with
           | .ackInform _ => none
           | _ => run[i].db.binding (cfg.key req rxIface))
          (netOf req rxIface) req want →
        ServerSendShould self want x.1
          (if req.has 54 = true then offerTo cfg (run.take i) (cfg.key req rxIface) req.xid
           else none) x.2.1
    | _ => True

/- RFC text (verbatim):
RFC 2131 4.4.5:
  A client MAY choose to renew or extend its lease prior to T1.  The
  server MAY choose to extend the client's lease according to policy
  set by the network administrator.  The server SHOULD return T1 and
  T2, and their values SHOULD be adjusted from their original values to
  take account of the time remaining on the lease.
-/
/-- §4.4.5 "The server SHOULD return T1 and T2" as `ServerSendShould` first
stated it, on every reply of a server run where it can hold: every DHCPOFFER
and every DHCPACK to a DHCPREQUEST carries T1 and T2 (`TimersBoth`) whenever
a reply that differs from it only in its unrequested timers and in content
the server MAY leave out meets every MUST and carries both
(`TimersBothPossible`), under the §4.3.1 selection `want` of `ServerReplyOk`.
`run_send_should_timers_both` derives it from `ServerRunSendShould`. -/
def ServerRunTimersBoth (self : IPv4 → Prop) (cfg : ServerConfig) (run : List ServerRunStep) :
    Prop :=
  ∀ i (h : i < run.length), match run[i].ev with
    | .recv rxIface req (some x) =>
      ∀ want, cfg.SelectOk
          (match x.1 with
           | .ackInform _ => none
           | _ => run[i].db.binding (cfg.key req rxIface))
          (netOf req rxIface) req want →
        TimersBothPossible self want x.1 x.2.1 →
        match x.1 with
        | .offer _ | .ackRequest _ => TimersBoth x.2.1
        | _ => True
    | _ => True

/-- A run that meets `ServerRunSendShould` returns both timers wherever a
reply can carry them. -/
theorem run_send_should_timers_both {self : IPv4 → Prop} {cfg : ServerConfig}
    {run : List ServerRunStep} (h : ServerRunSendShould self cfg run) :
    ServerRunTimersBoth self cfg run := by
  intro i hi
  have hs := h i hi
  revert hs
  split
  next rxIface req x _ =>
    intro hs want hsel hp
    have h' := hs want hsel
    rcases x with ⟨s, m, rest⟩
    cases s with
    | offer _ => exact send_should_timers_both h' (Or.inl rfl) hp
    | ackRequest _ => exact send_should_timers_both h' (Or.inr rfl) hp
    | ackInform _ => trivial
    | nak _ => trivial
  · intro _
    trivial

/- RFC text (verbatim):
RFC 2131 4.2:
  A DHCP server needs to use some unique identifier to associate a
  client with its lease.  The client MAY choose to explicitly provide
  the identifier through the 'client identifier' option.  If the client
  supplies a 'client identifier', the client MUST use the same 'client
  identifier' in all subsequent messages, and the server MUST use that
  identifier to identify the client.  If the client does not provide a
  'client identifier' option, the server MUST use the contents of the
  'chaddr' field to identify the client. It is crucial for a DHCP
  client to use an identifier unique within the subnet to which the
  client is attached in the 'client identifier' option.  Use of
  'chaddr' as the client's unique identifier may cause unexpected
  results, as that identifier may be associated with a hardware
  interface that could be moved to a new client.  Some sites may choose
  to use a manufacturer's serial number as the 'client identifier', to
  avoid unexpected changes in a clients network address due to transfer
  of hardware interfaces among computers.  Sites may also choose to use
  a DNS name as the 'client identifier', causing address leases to be
  associated with the DNS name rather than a specific hardware box.

RFC 2132 9.14:
  This option is used by DHCP clients to specify their unique
  identifier.  DHCP servers use this value to index their database of
  address bindings.  This value is expected to be unique for all
  clients in an administrative domain.

  For correct identification of clients, each client's client-
  identifier MUST be unique among the client-identifiers used on the
  subnet to which the client is attached.  Vendors and system
  administrators are responsible for choosing client-identifiers that
  meet this requirement for uniqueness.
-/
/-- RFC 2131 §2 and RFC 2132 §9.14: client identifiers assigned to
different interfaces on one subnet must be distinct. This is an
obligation on the actual population and its administrative assignment,
not a requirement that a client discover other clients' identifiers. -/
def ClientIdentifiersMust {ι : Type} (subnet : ι → IPv4) (id : ι → Option Bytes) : Prop :=
  ∀ a b v, subnet a = subnet b → id a = some v → id b = some v → a = b

/- RFC text (verbatim):
RFC 2131 2.2:
  In some environments it will be necessary to reassign network
  addresses due to exhaustion of available addresses.  In such
  environments, the allocation mechanism will reuse addresses whose
  lease has expired.  The server should use whatever information is
  available in the configuration information repository to choose an
  address to reuse.  For example, the server may choose the least
  recently assigned address.  As a consistency check, the allocating
  server SHOULD probe the reused address before allocating the address,
  e.g., with an ICMP echo request, and the client SHOULD probe the
  newly received address, e.g., with ARP.

RFC 2131 3.1:
  5. The client receives the DHCPACK message with configuration
     parameters.  The client SHOULD perform a final check on the
     parameters (e.g., ARP for allocated network address), and notes the
     duration of the lease specified in the DHCPACK message.  At this
     point, the client is configured.  If the client detects that the
     address is already in use (e.g., through the use of ARP), the
     client MUST send a DHCPDECLINE message to the server and restarts
     the configuration process.  The client SHOULD wait a minimum of ten
     seconds before restarting the configuration process to avoid
     excessive network traffic in case of looping.

RFC 2131 4.4.1:
  The client SHOULD perform a check on the suggested address to ensure
  that the address is not already in use.  For example, if the client
  is on a network that supports ARP, the client may issue an ARP
  request for the suggested request.  When broadcasting an ARP request
  for the suggested address, the client must fill in its own hardware
  address as the sender's hardware address, and 0 as the sender's IP
  address, to avoid confusing ARP caches in other hosts on the same
  subnet.
-/
/-- RFC 2131 §4.4.1: when probing a proposed address with ARP before
configuration, use the client's hardware address and a zero sender IP.
The result of that external probe is the client's `inUse` input. -/
def ClientArpProbeMust (hw senderHw : Bytes) (senderIp : IPv4) : Prop :=
  senderHw = hw ∧ senderIp = 0

/- RFC text (verbatim):
RFC 2131 4.3.1:
  When a server receives a DHCPDISCOVER message from a client, the
  server chooses a network address for the requesting client.  If no
  address is available, the server may choose to report the problem to
  the system administrator. If an address is available, the new address
  SHOULD be chosen as follows:

  o The client's current address as recorded in the client's current
    binding, ELSE

  o The client's previous address as recorded in the client's (now
    expired or released) binding, if that address is in the server's
    pool of available addresses and not already allocated, ELSE

  o The address requested in the 'Requested IP Address' option, if that
    address is valid and not already allocated, ELSE

  o A new address allocated from the server's pool of available
    addresses; the address is selected based on the subnet from which
    the message was received (if 'giaddr' is 0) or on the address of
    the relay agent that forwarded the message ('giaddr' when not 0).

RFC 2131 2.2:
   allocation mechanism (the collection of DHCP servers) guarantees not
   to reallocate that address within the requested time and attempts to
   return the same network address each time the client requests an
   address.

   In some environments it will be necessary to reassign network
   addresses due to exhaustion of available addresses.  In such
   environments, the allocation mechanism will reuse addresses whose
   lease has expired.
-/
/-- A new address is one no binding records while such an address is
available: RFC 2131 §2.2, the servers attempt "to return the same network
address each time the client requests an address", and "will reuse
addresses whose lease has expired" when "it will be necessary to reassign
network addresses due to exhaustion of available addresses". Before that,
RFC 2131 §4.3.1: "If an address is available, the new address
SHOULD be chosen as follows:

   o The client's current address as recorded in the client's current
     binding, ELSE

   o The client's previous address as recorded in the client's (now
     expired or released) binding, if that address is in the server's
     pool of available addresses and not already allocated, ELSE

   o The address requested in the 'Requested IP Address' option, if that
     address is valid and not already allocated, ELSE

   o A new address allocated from the server's pool of available
     addresses; the address is selected based on the subnet from which
     the message was received (if 'giaddr' is 0) or on the address of
     the relay agent that forwarded the message ('giaddr' when not 0)." -/
def OfferAddrShould (cfg : ServerConfig) (db : ServerDb) (now : Nat) (net : IPv4)
    (req : Message) (a : IPv4) : Prop :=
  let k := ClientKey.scoped (cfg.subnetOf net) req.key
  let usable := fun p => cfg.pool (cfg.subnetOf net) p ∧ db.mayGive now k p
  let prevUnusable := ∀ p, db.previous now k = some p → ¬ usable p
  let reqUnusable := ∀ r, req.requestedIp = some r → ¬ usable r
  (∀ b, db.active now k = some b → a = b.addr) ∧
  (db.active now k = none → ∀ p, db.previous now k = some p → usable p → a = p) ∧
  (db.active now k = none → prevUnusable → ∀ r, req.requestedIp = some r → usable r → a = r) ∧
  (db.active now k = none → prevUnusable → reqUnusable → cfg.pool (cfg.subnetOf net) a) ∧
  (db.active now k = none → prevUnusable → reqUnusable →
    (∃ p, usable p ∧ ∀ k' b, db.binding k' = some b → b.addr ≠ p) →
    ∀ k' b, db.binding k' = some b → b.addr ≠ a)

/- RFC text (verbatim):
RFC 2131 3.2:
      If the client's request is invalid (e.g., the client has moved
      to a new subnet), servers SHOULD respond with a DHCPNAK message to
      the client. Servers SHOULD NOT respond if their information is not
      guaranteed to be accurate.  For example, a server that identifies a
      request for an expired binding that is owned by another server SHOULD
      NOT respond with a DHCPNAK unless the servers are using an explicit
      mechanism to maintain coherency among the servers.

RFC 2131 4.3.2:
      The DHCPREQUEST from a REBINDING client is intended to accommodate
      sites that have multiple DHCP servers and a mechanism for
      maintaining consistency among leases managed by multiple servers.
      A DHCP server MAY extend a client's lease only if it has local
      administrative authority to do so.
-/
/-- §3.2's "expired binding that is owned by another server": a lease the
client did not release, past its expiry, of an address the server has no
"local administrative authority" over (§4.3.2), so another mechanism owns
it and the server's information on it "is not guaranteed to be accurate". -/
def Binding.ownedElsewhere (b : Binding) (cfg : ServerConfig) (now : Nat) : Prop :=
  b.released = false ∧ ltT (some now) b.expiry = false ∧ ¬ cfg.authority b.addr

/- RFC text (verbatim):
RFC 2131 4.3.2:
      'server identifier' MUST NOT be filled in, 'requested IP address'
      option MUST be filled in with client's notion of its previously
      assigned address. 'ciaddr' MUST be zero. The client is seeking to
      verify a previously allocated, cached configuration. Server SHOULD
      send a DHCPNAK message to the client if the 'requested IP address'
      is incorrect, or is on the wrong network.

      If the network is correct, then the DHCP server should check if
      the client's notion of its IP address is correct. If not, then the
      server SHOULD send a DHCPNAK message to the client. If the DHCP
      server has no record of this client, then it MUST remain silent,
      and MAY output a warning to the network administrator. This
      behavior is necessary for peaceful coexistence of non-
      communicating DHCP servers on the same wire.

RFC 2131 3.2:
      If the client's request is invalid (e.g., the client has moved
      to a new subnet), servers SHOULD respond with a DHCPNAK message to
      the client. Servers SHOULD NOT respond if their information is not
      guaranteed to be accurate.  For example, a server that identifies a
      request for an expired binding that is owned by another server SHOULD
      NOT respond with a DHCPNAK unless the servers are using an explicit
      mechanism to maintain coherency among the servers.
-/
/-- §4.3.2 on an INIT-REBOOT DHCPREQUEST: a DHCPNAK when the requested
address "is on the wrong network", or when the server's record of the
client says "the client's notion of its IP address" is not correct: the
binding holds another address, or the address is no longer one the client
may have (another client's lease or marked not available, `mayGive`; or
outside the pool once the client's own lease of it is over). The record is
not one to act on when it is an expired binding "owned by another server"
(§3.2, `Binding.ownedElsewhere`). -/
def InitRebootNakShould (cfg : ServerConfig) (now : Nat) (rxIface : IPv4) (db : ServerDb)
    (req : Message) (reply : Option (ServerSend × Message)) : Prop :=
  let k := cfg.key req rxIface
  let net := netOf req rxIface
  req.isInitRebootRequest = true → ∀ r, req.requestedIp = some r →
    (¬ cfg.onSubnet net r ∨ ∃ b, db.binding k = some b ∧ ¬ b.ownedElsewhere cfg now ∧
      (b.addr ≠ r ∨ ¬ db.mayGive now k r ∨
        ¬ (cfg.pool (cfg.subnetOf net) r ∨ db.active now k = some b))) →
    ∃ m, reply = some (.nak req, m)

/- RFC text (verbatim):
RFC 2131 4.3.1:
  o IF the client has not requested a specific lease in the
    DHCPDISCOVER message and the client already has an assigned network
    address, the server returns the lease expiration time previously
    assigned to that address (note that the client must explicitly
    request a specific lease to extend the expiration time on a
    previously assigned address), ELSE
-/
/-- §4.3.1 on the DHCPACK that completes a client's DHCPDISCOVER (a
DHCPREQUEST with a 'server identifier'): when the client asks for no lease
and already holds the acknowledged address, the binding keeps "the lease
expiration time previously assigned to that address", since "the client
must explicitly request a specific lease to extend the expiration time on a
previously assigned address". -/
def SelectingExpiryShould (cfg : ServerConfig) (now : Nat) (rxIface : IPv4) (db : ServerDb)
    (req : Message) (reply : Option (ServerSend × Message)) (db' : ServerDb) : Prop :=
  let k := cfg.key req rxIface
  ∀ m b b', reply = some (.ackRequest req, m) → req.has 54 = true →
    req.durationOpt 51 = none → db.active now k = some b → b.addr = m.yiaddr →
    db'.binding k = some b' → b'.expiry = b.expiry

/- RFC text (verbatim):
RFC 2131 3.1:
  If the selected server is unable to satisfy the DHCPREQUEST message
  (e.g., the requested network address has been allocated), the
  server SHOULD respond with a DHCPNAK message.

RFC 2131 3.2:
  Figure 4: Timeline diagram of messages exchanged between DHCP
            client and servers when reusing a previously allocated
            network address
   If the client's request is invalid (e.g., the client has moved
   to a new subnet), servers SHOULD respond with a DHCPNAK message to
   the client. Servers SHOULD NOT respond if their information is not
   guaranteed to be accurate.  For example, a server that identifies a
   request for an expired binding that is owned by another server SHOULD
   NOT respond with a DHCPNAK unless the servers are using an explicit
   mechanism to maintain coherency among the servers.

RFC 2131 3.4:
  The server SHOULD check the network address in a DHCPINFORM message
  for consistency, but MUST NOT check for an existing lease.  The
  server forms a DHCPACK message containing the configuration
  parameters for the requesting client and sends the DHCPACK message
  directly to the client.

RFC 2131 3.5:
  If a server receives a DHCPREQUEST message with an invalid 'requested
  IP address', the server SHOULD respond to the client with a DHCPNAK
  message and may choose to report the problem to the system
  administrator.  The server may include an error message in the
  'message' option.

RFC 2131 4.1:
  The 'server identifier' field is used both to identify a DHCP server
  in a DHCP message and as a destination address from clients to
  servers.  A server with multiple network addresses MUST be prepared
  to to accept any of its network addresses as identifying that server
  in a DHCP message.  To accommodate potentially incomplete network
  connectivity, a server MUST choose an address as a 'server
  identifier' that, to the best of the server's knowledge, is reachable
  from the client.  For example, if the DHCP server and the DHCP client
  are connected to the same subnet (i.e., the 'giaddr' field in the
  message from the client is zero), the server SHOULD select the IP
  address the server is using for communication on that subnet as the
  'server identifier'.  If the server is using multiple IP addresses on
  that subnet, any such address may be used.  If the server has
  received a message through a DHCP relay agent, the server SHOULD
  choose an address from the interface on which the message was
  recieved as the 'server identifier' (unless the server has other,
  better information on which to make its choice).  DHCP clients MUST
  use the IP address provided in the 'server identifier' option for any
  unicast requests to the DHCP server.

RFC 2131 4.3.1:
  While not required for correct operation of DHCP, the server SHOULD
  NOT reuse the selected network address before the client responds to
  the server's DHCPOFFER message.  The server may choose to record the
  address as offered to the client.

RFC 2131 4.3.2:
  Note that the client may choose to collect several DHCPOFFER
  messages and select the "best" offer.  The client indicates its
  selection by identifying the offering server in the DHCPREQUEST
  message.  If the client receives no acceptable offers, the client
  may choose to try another DHCPDISCOVER message.  Therefore, the
  servers may not receive a specific DHCPREQUEST from which they can
  decide whether or not the client has accepted the offer.  Because
  the servers have not committed any network address assignments on
  the basis of a DHCPOFFER, servers are free to reuse offered
  network addresses in response to subsequent requests.  As an
  implementation detail, servers SHOULD NOT reuse offered addresses
  and may use an implementation-specific timeout mechanism to decide
  when to reuse an offered address.

  'server identifier' MUST NOT be filled in, 'requested IP address'
  option MUST be filled in with client's notion of its previously
  assigned address. 'ciaddr' MUST be zero. The client is seeking to
  verify a previously allocated, cached configuration. Server SHOULD
  send a DHCPNAK message to the client if the 'requested IP address'
  is incorrect, or is on the wrong network.

  If the network is correct, then the DHCP server should check if
  the client's notion of its IP address is correct. If not, then the
  server SHOULD send a DHCPNAK message to the client. If the DHCP
  server has no record of this client, then it MUST remain silent,
  and MAY output a warning to the network administrator. This
  behavior is necessary for peaceful coexistence of non-
  communicating DHCP servers on the same wire.

  A client MAY choose to renew or extend its lease prior to T1.  The
  server may choose not to extend the lease (as a policy decision by
  the network administrator), but should return a DHCPACK message
  regardless.

  'server identifier' MUST NOT be filled in, 'requested IP address'
  option MUST NOT be filled in, 'ciaddr' MUST be filled in with
  client's IP address. In this situation, the client is completely
  configured, and is trying to extend its lease. This message MUST
  be broadcast to the 0xffffffff IP broadcast address.  The DHCP
  server SHOULD check 'ciaddr' for correctness before replying to
  the DHCPREQUEST.

RFC 2131 4.4.5:
  A client MAY choose to renew or extend its lease prior to T1.  The
  server MAY choose to extend the client's lease according to policy
  set by the network administrator.  The server SHOULD return T1 and
  T2, and their values SHOULD be adjusted from their original values to
  take account of the time remaining on the lease.

RFC 2131 4.3.1:
  o IF the client has not requested a specific lease in the
    DHCPDISCOVER message and the client already has an assigned network
    address, the server returns the lease expiration time previously
    assigned to that address (note that the client must explicitly
    request a specific lease to extend the expiration time on a
    previously assigned address), ELSE
-/
/-- RFC 2131 SHOULDs on a server step: `rxDst` is the actual received IP
destination, distinguishing routed unicast from local broadcast.
The address choice of §4.3.1; T1 and
T2 "adjusted from their original values to take account of the time
remaining on the lease" (§4.4.5): they name the same moments as the
binding's; the DHCPACK to a SELECTING request that asks for no lease
keeps the expiry of the client's current lease of the address, since "the
client must explicitly request a specific lease to extend the expiration
time on a previously assigned address" (§4.3.1); a NAK when the selected
server "is unable to satisfy the DHCPREQUEST" (§3.1 step 4); for
INIT-REBOOT a NAK when the client "is on the wrong net" or "the client's
notion of its IP address" is not correct (§4.3.2): the binding holds
another address, or the address is no longer one the client may have
(another client's lease, marked not available, or outside the pool once
the client's lease is over), unless the binding is an expired one "owned
by another server" (§3.2, `Binding.ownedElsewhere`); for RENEWING "should
return a DHCPACK message regardless"
(§4.3.2); for REBINDING "SHOULD check 'ciaddr' for correctness before
replying" (§4.3.2); the 'server identifier' "the IP address the server
is using for communication on that subnet" (giaddr zero) or "an address
from the interface on which the message was recieved" (through a relay),
§4.1, both an address of the server on the receiving interface's subnet;
"the server SHOULD NOT reuse the selected network address before the
client responds to the server's DHCPOFFER message" (§4.3.1) and "servers
SHOULD NOT reuse offered addresses" (§4.3.2): an offer is recorded, and an
address on record as offered to another client is not offered or
acknowledged; "The server SHOULD check the network address in a
DHCPINFORM message for consistency" (§3.4): `checked a` says the server
checks the address `a` of a DHCPINFORM for consistency. §3.4 does not say
what the check compares or what the server does with its result, so the
rule is the check alone. -/
def ServerStepShould (self : IPv4 → Prop) (cfg : ServerConfig) (now : Nat) (rxIface : IPv4)
    (rxDst : IPv4) (checked : IPv4 → Prop)
    (db : ServerDb) (req : Message) (reply : Option (ServerSend × Message)) (db' : ServerDb) :
    Prop :=
  let k := cfg.key req rxIface
  let net := netOf req rxIface
  (∀ m, reply = some (.offer req, m) → OfferAddrShould cfg db now net req m.yiaddr) ∧
  (∀ m b, reply = some (.offer req, m) → req.has 51 = false → db.active now k = some b →
    m.durationOpt 58 = some (relTo now b.t1) ∧ m.durationOpt 59 = some (relTo now b.t2)) ∧
  (∀ m b', reply = some (.ackRequest req, m) → db'.binding k = some b' →
    m.durationOpt 58 = some (relTo now b'.t1) ∧ m.durationOpt 59 = some (relTo now b'.t2)) ∧
  SelectingExpiryShould cfg now rxIface db req reply db' ∧
  (∀ sid r, req.msgType = some .request → req.serverId = some sid → self sid →
    req.requestedIp = some r → ¬ db.mayGive now k r → ∃ m, reply = some (.nak req, m)) ∧
  InitRebootNakShould cfg now rxIface db req reply ∧
  (req.msgType = some .request → req.has 54 = false → req.ciaddr ≠ 0 →
    (∃ b, db.active now k = some b ∧ b.addr = req.ciaddr) →
    ∃ m, reply = some (.ackRequest req, m)) ∧
  (∀ m, reply = some (.ackRequest req, m) → req.ciaddr ≠ 0 →
    (req.giaddr ≠ 0 ∨ rxDst = limitedBroadcast) →
    cfg.onSubnet (arrivalNetOf req rxIface) req.ciaddr) ∧
  (∀ x m, reply = some (x, m) →
    ∃ a, m.serverId = some a ∧ (a = rxIface ∨ (self a ∧ cfg.onSubnet rxIface a))) ∧
  (∀ m, reply = some (.offer req, m) → db'.offered m.yiaddr = some k) ∧
  (∀ m k', (reply = some (.offer req, m) ∨ reply = some (.ackRequest req, m)) →
    db.offered m.yiaddr = some k' → k' = k) ∧
  (req.op = .bootRequest → req.msgType = some .inform → checked req.ciaddr) ∧
  (req.msgType = some .release → ∀ b, db.binding k = some b → b.addr = req.ciaddr →
    db'.binding k = some { b with released := true })

/-! ### Client (RFC 2131 Figure 5, §3.1, §3.2, §4.4) -/

-- RFC text (verbatim):
-- RFC 2131 4.4:
--   Figure 5 gives a state-transition diagram for a DHCP client.  A
--   client can receive the following messages from a server:
--
--   o DHCPOFFER
--
--   o DHCPACK
--
--   o DHCPNAK
--
--   The DHCPINFORM message is not shown in figure 5.  A client simply
--   sends the DHCPINFORM and waits for DHCPACK messages.  Once the client
--   has selected its parameters, it has completed the configuration
--   process.
--
--   Table 5 gives the use of the fields and options in a DHCP message by
--   a client.  The remainder of this section describes the action of the
--   DHCP client for each possible incoming message.  The description in
--   the following section corresponds to the full configuration procedure
--   previously described in section 3.1, and the text in the subsequent
--   section corresponds to the abbreviated configuration procedure
--   described in section 3.2.
--
--    --------                               -------
--   |        | +-------------------------->|       |<-------------------+
--   | INIT-  | |     +-------------------->| INIT  |                    |
--   | REBOOT |DHCPNAK/         +---------->|       |<---+               |
--   |        |Restart|         |            -------     |               |
--    --------  |  DHCPNAK/     |               |                        |
--       |      Discard offer   |      -/Send DHCPDISCOVER               |
--   -/Send DHCPREQUEST         |               |                        |
--       |      |     |      DHCPACK            v        |               |
--    -----------     |   (not accept.)/   -----------   |               |
--   |           |    |  Send DHCPDECLINE |           |                  |
--   | REBOOTING |    |         |         | SELECTING |<----+            |
--   |           |    |        /          |           |     |DHCPOFFER/  |
--    -----------     |       /            -----------   |  |Collect     |
--       |            |      /                  |   |       |  replies   |
--   DHCPACK/         |     /  +----------------+   +-------+            |
--   Record lease, set|    |   v   Select offer/                         |
--   timers T1, T2   ------------  send DHCPREQUEST      |               |
--       |   +----->|            |             DHCPNAK, Lease expired/   |
--       |   |      | REQUESTING |                  Halt network         |
--       DHCPOFFER/ |            |                       |               |
--       Discard     ------------                        |               |
--       |   |        |        |                   -----------           |
--       |   +--------+     DHCPACK/              |           |          |
--       |              Record lease, set    -----| REBINDING |          |
--       |                timers T1, T2     /     |           |          |
--       |                     |        DHCPACK/   -----------           |
--       |                     v     Record lease, set   ^               |
--       +----------------> -------      /timers T1,T2   |               |
--                  +----->|       |<---+                |               |
--                  |      | BOUND |<---+                |               |
--     DHCPOFFER, DHCPACK, |       |    |            T2 expires/   DHCPNAK/
--      DHCPNAK/Discard     -------     |             Broadcast  Halt network
--                  |       | |         |            DHCPREQUEST         |
--                  +-------+ |        DHCPACK/          |               |
--                       T1 expires/   Record lease, set |               |
--                    Send DHCPREQUEST timers T1, T2     |               |
--                    to leasing server |                |               |
--                            |   ----------             |               |
--                            |  |          |------------+               |
--                            +->| RENEWING |                            |
--                               |          |----------------------------+
--                                ----------
--             Figure 5:  State-transition diagram for DHCP clients
inductive ClientPhase
  | init | selecting | requesting | initReboot | rebooting | bound | renewing | rebinding
  | informing | informed
  deriving DecidableEq, Repr

/- RFC text (verbatim):
RFC 2131 4.4.5:
  The client maintains two times, T1 and T2, that specify the times at
  which the client tries to extend its lease on its network address.
  T1 is the time at which the client enters the RENEWING state and
  attempts to contact the server that originally issued the client's
  network address.  T2 is the time at which the client enters the
  REBINDING state and attempts to contact any server. T1 MUST be
  earlier than T2, which, in turn, MUST be earlier than the time at
  which the client's lease will expire.

  To avoid the need for synchronized clocks, T1 and T2 are expressed in
  options as relative times [2].
-/
/-- A lease as the client records it; times are milliseconds on the
client's clock (`ltT`). RFC 2131 section 4.4.5 permits fractional-second
default T1 and T2 even though lease options are integral wire seconds. -/
structure Lease where
  addr : IPv4
  server : IPv4
  t1 : Option Nat
  t2 : Option Nat
  expiry : Option Nat

/- RFC text (verbatim):
RFC 2131 3.2:
  If the client receives a DHCPNAK message, it cannot reuse its
  remembered network address.  It must instead request a new
  address by restarting the configuration process, this time
  using the (non-abbreviated) procedure described in section
  3.1.  This action also corresponds to the client moving to
  the INIT state in the DHCP state diagram.

RFC 2131 4.4.1:
  The client generates and records a random transaction identifier and
  inserts that identifier into the 'xid' field.  The client records its
  own local time for later use in computing the lease expiration.  The
  client then broadcasts the DHCPDISCOVER on the local hardware
  broadcast address to the 0xffffffff IP broadcast address and 'DHCP
  server' UDP port.

RFC 6842 3:
  When a client receives a DHCP message containing a 'client
  identifier' option, the client MUST compare that client identifier to
  the one it is configured to send.  If the two client identifiers do
  not match, the client MUST silently discard the message.
-/
structure ClientState where
  phase : ClientPhase
  /-- 'xid' of the request now outstanding. -/
  xid : UInt32
  /-- The local time the lease will count from: recorded at the DHCPDISCOVER
  for the discovery exchange (§4.4.1 "The client records its own local time
  for later use in computing the lease expiration"), then at the DHCPREQUEST
  of SELECTING, the request the DHCPACK answers (§4.4.1 "the time at which
  the original request was sent"), at the INIT-REBOOT DHCPREQUEST (§4.4.2),
  and at the DHCPREQUEST of RENEWING and REBINDING (§4.4.5). -/
  sentAt : Nat
  /-- Table 5: the beginning of the current DHCP initialization or renewal
  process, used by the elapsed 'secs' field. -/
  processStartedAt : Nat
  /-- 'secs' of the DHCPDISCOVER (§3.1 step 3). -/
  discoverSecs : UInt16
  /-- IP destination of the DHCPDISCOVER (§3.1 step 3). -/
  discoverDst : IPv4
  offers : List Message
  /-- The DHCPOFFER selected in SELECTING. -/
  chosen : Option Message
  lease : Option Lease
  /-- The lease remembered from before, verified from INIT-REBOOT (§3.2,
  §4.4.2). -/
  remembered : Option Lease
  /-- The externally configured address used for this DHCPINFORM exchange
  (§4.4.3), retained for retransmission. -/
  informAddr : Option IPv4
  /-- §4.4.4: finite remaining unicast retries before falling back to
  broadcast. Chosen once per exchange; no fixed retry count is required. -/
  unicastLeft : Nat
  /-- The actual destination of the last initialization request. -/
  lastDst : IPv4
  /-- Whether this exchange has tried the broadcast fallback (§4.4.4). -/
  broadcastTried : Bool
  /-- The 'client identifier' the client "is configured to send" (RFC 6842
  §3), if any. No step changes it. -/
  clientId : Option Bytes
  /-- The interface's hardware type and address, the 'htype' and 'chaddr'
  of every message the client sends (Table 5). No step changes them. -/
  htype : UInt8
  hw : Bytes
  /-- Addresses the client may not reuse through INIT-REBOOT: §3.2 step 3,
  "If the client receives a DHCPNAK message, it cannot reuse its
  remembered network address. It must instead request a new address by
  restarting the configuration process, this time using the
  (non-abbreviated) procedure described in section 3.1." An address leaves
  the list when that procedure gives it to the client again. -/
  noReuse : List IPv4
  /-- The lease of a DHCPACK whose address the client is checking before it
  uses it: §3.1 step 5, "The client SHOULD perform a final check on the
  parameters (e.g., ARP for allocated network address)", and §4.4.1, "The
  client SHOULD perform a check on the suggested address to ensure that
  the address is not already in use". The DHCPACK has arrived, so the
  request is answered while the check runs. -/
  checking : Option Lease := none
  /-- Minimum lease duration in seconds (`LeaseFromWithMin`, see
  `rfc/dhcp/DEVIATIONS.md`). Default `0` is strict RFC 2131 §4.4.5
  (`LeaseFrom`). No step changes it. -/
  minLease : Nat := 0

/- RFC text (verbatim):
RFC 2131 4.4.4:
  When the DHCP client knows the address of a DHCP server, in either
  INIT or REBOOTING state, the client may use that address in the
  DHCPDISCOVER or DHCPREQUEST rather than the IP broadcast address.
  The client may also use unicast to send DHCPINFORM messages to a
  known DHCP server.  If the client receives no response to DHCP
  messages sent to the IP address of a known DHCP server, the DHCP
  client reverts to using the IP broadcast address.
-/
/-- §4.4.4: an unanswered exchange may keep unicasting only while its
finite retry budget remains. Once broadcast is used, subsequent retries
continue to use it. The budget decreases in each retransmission step. -/
def ClientState.fallbackDestOk (s : ClientState) (dst : IPv4) : Prop :=
  dst = limitedBroadcast ∨
    (dst = s.lastDst ∧ dst ≠ limitedBroadcast ∧ 0 < s.unicastLeft)

/- RFC text (verbatim):
RFC 2131 4.4.5:
  The client maintains two times, T1 and T2, that specify the times at
  which the client tries to extend its lease on its network address.
  T1 is the time at which the client enters the RENEWING state and
  attempts to contact the server that originally issued the client's
  network address.  T2 is the time at which the client enters the
  REBINDING state and attempts to contact any server. T1 MUST be
  earlier than T2, which, in turn, MUST be earlier than the time at
  which the client's lease will expire.
-/
/-- §4.4.5: "T1 MUST be earlier than T2, which, in turn, MUST be earlier
than the time at which the client's lease will expire." -/
def LeaseTimesOk (t1 t2 expiry : Option Nat) : Prop :=
  (ltT t1 t2 ∧ ltT t2 expiry) ∨ (expiry = none ∧ t1 = none ∧ t2 = none)

/- RFC text (verbatim):
RFC 2131 4.4.5:
  Times T1 and T2 are configurable by the server through options.  T1
  defaults to (0.5 * duration_of_lease).  T2 defaults to (0.875 *
  duration_of_lease).  Times T1 and T2 SHOULD be chosen with some
  random "fuzz" around a fixed value, to avoid synchronization of
  client reacquisition.
-/
/-- §4.4.5: the default T1 (`num/den` = 1/2) or T2 (7/8) of a lease of `d`
timed from `sentAt`, in milliseconds; never (`none`) for an infinite lease. -/
def defaultTimer (sentAt num den : Nat) : Duration → Option Nat
  | .seconds n => some (sentAt + 1000 * n * num / den)
  | .infinity => none

/- RFC text (verbatim):
RFC 2132 9.11:
  This option specifies the time interval from address assignment until
  the client transitions to the RENEWING state.

RFC 2132 9.12:
  This option specifies the time interval from address assignment until
  the client transitions to the REBINDING state.
-/
/-- §4.4.5 and RFC 2132 §9.11, §9.12: the T1 (option 58) or T2 (option 59)
a DHCPACK gives, timed from `sentAt`, else the default `fallback`. -/
def givenTimer (sentAt : Nat) (ack : Message) (code : UInt8) (fallback : Option Nat) :
    Option Nat :=
  match ack.durationOpt code with
  | some (.seconds n) => some (sentAt + 1000 * n)
  | some .infinity => none
  | none => fallback

/- RFC text (verbatim):
RFC 2131 4.4.5:
  The client maintains two times, T1 and T2, that specify the times at
  which the client tries to extend its lease on its network address.
  T1 is the time at which the client enters the RENEWING state and
  attempts to contact the server that originally issued the client's
  network address.  T2 is the time at which the client enters the
  REBINDING state and attempts to contact any server. T1 MUST be
  earlier than T2, which, in turn, MUST be earlier than the time at
  which the client's lease will expire.
-/
/-- §4.4.5: the client's T1 and T2 for the lease `l` a DHCPACK gives. "T1
MUST be earlier than T2, which, in turn, MUST be earlier than the time at
which the client's lease will expire" is a rule on the client's times, and
"T1 defaults to (0.5 * duration_of_lease). T2 defaults to (0.875 *
duration_of_lease)": when the server's T1 and T2 (with the default for a
missing one) are in order (`LeaseTimesOk`), each the server gives is the
client's; a missing one, and one out of order, takes the default, which the
client may fuzz (`LeaseTimesShould`), so it is only held in order. A missing
timer of an infinite lease is never. Only a lease too short for even the
defaults to be in order (zero seconds) has its timers at its expiry, which
has then come: the lease has expired at once (§4.4.5).

Weakened: stricter-than-RFC check removed. The spec required the server's T1
and T2 to be in order for the ACK to give a lease at all; RFC 2131 does not
say to refuse such an ACK, and the client now takes the lease with the
defaults. -/
def LeaseTimers (sentAt : Nat) (ack : Message) (l : Lease) : Prop :=
  ∃ d, ack.durationOpt 51 = some d ∧
    (LeaseTimesOk (givenTimer sentAt ack 58 (defaultTimer sentAt 1 2 d))
        (givenTimer sentAt ack 59 (defaultTimer sentAt 7 8 d)) l.expiry →
      (∀ x, ack.durationOpt 58 = some x → l.t1 = givenTimer sentAt ack 58 none) ∧
      (∀ x, ack.durationOpt 59 = some x → l.t2 = givenTimer sentAt ack 59 none)) ∧
    (d = .infinity →
      (ack.durationOpt 58 = none → l.t1 = none) ∧ (ack.durationOpt 59 = none → l.t2 = none)) ∧
    (LeaseTimesOk l.t1 l.t2 l.expiry ∨
      (¬ LeaseTimesOk (defaultTimer sentAt 1 2 d) (defaultTimer sentAt 7 8 d) l.expiry ∧
        l.t1 = l.expiry ∧ l.t2 = l.expiry))

/- RFC text (verbatim):
RFC 2131 4.1:
  The 'server identifier' field is used both to identify a DHCP server
  in a DHCP message and as a destination address from clients to
  servers.  A server with multiple network addresses MUST be prepared
  to to accept any of its network addresses as identifying that server
  in a DHCP message.  To accommodate potentially incomplete network
  connectivity, a server MUST choose an address as a 'server
  identifier' that, to the best of the server's knowledge, is reachable
  from the client.  For example, if the DHCP server and the DHCP client
  are connected to the same subnet (i.e., the 'giaddr' field in the
  message from the client is zero), the server SHOULD select the IP
  address the server is using for communication on that subnet as the
  'server identifier'.  If the server is using multiple IP addresses on
  that subnet, any such address may be used.  If the server has
  received a message through a DHCP relay agent, the server SHOULD
  choose an address from the interface on which the message was
  recieved as the 'server identifier' (unless the server has other,
  better information on which to make its choice).  DHCP clients MUST
  use the IP address provided in the 'server identifier' option for any
  unicast requests to the DHCP server.
-/
/-- A lease the client may record from DHCPACK `ack` to a request sent at
`sentAt` (§3.3, §4.4.1, §4.4.2, §4.4.5): expiry = send time + lease time;
client moments are milliseconds, wire durations are seconds. T1 and T2 are
`LeaseTimers`: the intervals RFC 2132 §9.11 and §9.12 give, measured from
that send time, when they are in order, else the defaults, with the random
fuzz in `LeaseTimesShould`. The ACK names its server (Table 3: 'server
identifier' MUST), which the client keeps for RENEWING and DHCPRELEASE
("DHCP clients MUST use the IP address provided in the 'server identifier'
option for any unicast requests to the DHCP server", RFC 2131 §4.1), and
its 'yiaddr' is an address a host may have (RFC 1122 §3.2.1.3,
`usableAddress`): the client sends its renewals from it (RFC 2131 §4.4.5). -/
def LeaseFrom (sentAt : Nat) (ack : Message) (l : Lease) : Prop :=
  l.addr = ack.yiaddr ∧
  ack.serverId = some l.server ∧
  usableAddress ack.yiaddr (ack.addrOpt 1) = true ∧
  (match ack.durationOpt 51 with
   | some (.seconds n) => l.expiry = some (sentAt + 1000 * n)
   | some .infinity => l.expiry = none
   | none => False) ∧
  LeaseTimers sentAt ack l ∧
  -- RFC 2131 §4.1, "DHCP clients MUST use the IP address provided in the
  -- 'server identifier' option for any unicast requests to the DHCP
  -- server": the renewals of RENEWING and the DHCPRELEASE go to it, so it
  -- is an address a host may have (`hostAddress`, RFC 1122 §3.2.1.3).
  hostAddress l.server = true

/-- Effective lease duration under a client minimum lease floor `minLease`
(seconds): a finite lease shorter than `minLease` is raised to `minLease`;
infinity stays infinite. `minLease = 0` leaves every duration unchanged
(the RFC 2131 §4.4.5 rule). -/
def floorDuration (minLease : Nat) : Duration → Duration
  | .seconds n => .seconds (max n minLease)
  | .infinity => .infinity

/-- Profile clause for `LeaseTimers` under a client minimum lease floor
`minLease` (seconds, default 20 s; see `rfc/dhcp/DEVIATIONS.md`). With
`minLease = 0`, this is equivalent to `LeaseTimers`. -/
def LeaseTimersWithMin (minLease sentAt : Nat) (ack : Message) (l : Lease) : Prop :=
  ∃ raw, ack.durationOpt 51 = some raw ∧
    let d := floorDuration minLease raw
    (LeaseTimesOk (givenTimer sentAt ack 58 (defaultTimer sentAt 1 2 d))
        (givenTimer sentAt ack 59 (defaultTimer sentAt 7 8 d)) l.expiry →
      (∀ x, ack.durationOpt 58 = some x → l.t1 = givenTimer sentAt ack 58 none) ∧
      (∀ x, ack.durationOpt 59 = some x → l.t2 = givenTimer sentAt ack 59 none)) ∧
    (d = .infinity →
      (ack.durationOpt 58 = none → l.t1 = none) ∧ (ack.durationOpt 59 = none → l.t2 = none)) ∧
    (LeaseTimesOk l.t1 l.t2 l.expiry ∨
      (¬ LeaseTimesOk (defaultTimer sentAt 1 2 d) (defaultTimer sentAt 7 8 d) l.expiry ∧
        l.t1 = l.expiry ∧ l.t2 = l.expiry))

/-- Profile clause for `LeaseFrom` under a client minimum lease floor
`minLease` (seconds, default 20 s; see `rfc/dhcp/DEVIATIONS.md`).
* `minLease = 0` recovers RFC 2131's `LeaseFrom` (`leaseFromWithMin_zero_iff`).
* Any ACK granting at least `minLease` seconds (or infinity) agrees with
  `LeaseFrom` (`leaseFromWithMin_of_ge_iff`).
* A finite lease shorter than `minLease` seconds is raised to `minLease`
  seconds, giving expiry `sentAt + 1000 * minLease`
  (`leaseFromWithMin_expiry_of_lt`) and T1/T2 from `LeaseTimersWithMin`. -/
def LeaseFromWithMin (minLease sentAt : Nat) (ack : Message) (l : Lease) : Prop :=
  l.addr = ack.yiaddr ∧
  ack.serverId = some l.server ∧
  usableAddress ack.yiaddr (ack.addrOpt 1) = true ∧
  (match ack.durationOpt 51 with
   | some (.seconds n) => l.expiry = some (sentAt + 1000 * max n minLease)
   | some .infinity => l.expiry = none
   | none => False) ∧
  LeaseTimersWithMin minLease sentAt ack l ∧
  hostAddress l.server = true

private theorem floorDuration_of_ge {minLease : Nat} {d : Duration}
    (hge : ∀ n, d = .seconds n → minLease ≤ n) : floorDuration minLease d = d := by
  cases d with
  | seconds n => simp [floorDuration, Nat.max_eq_left (hge n rfl)]
  | infinity => rfl

/-- When the ACK grants at least `minLease` seconds (or infinity),
`LeaseTimersWithMin` agrees with `LeaseTimers`. -/
theorem leaseTimersWithMin_of_ge_iff (minLease sentAt : Nat) (ack : Message) (l : Lease)
    (hge : ∀ n, ack.durationOpt 51 = some (.seconds n) → minLease ≤ n) :
    LeaseTimersWithMin minLease sentAt ack l ↔ LeaseTimers sentAt ack l := by
  unfold LeaseTimersWithMin LeaseTimers
  constructor
  · rintro ⟨raw, h51, hrest⟩
    have hfl : floorDuration minLease raw = raw :=
      floorDuration_of_ge fun n hn => hge n (hn ▸ h51)
    refine ⟨raw, h51, ?_⟩
    dsimp only at hrest
    rwa [hfl] at hrest
  · rintro ⟨raw, h51, hrest⟩
    have hfl : floorDuration minLease raw = raw :=
      floorDuration_of_ge fun n hn => hge n (hn ▸ h51)
    refine ⟨raw, h51, ?_⟩
    dsimp only
    rwa [hfl]

/-- When the ACK grants at least `minLease` seconds (or infinity),
`LeaseFromWithMin` agrees with RFC 2131's `LeaseFrom`. -/
theorem leaseFromWithMin_of_ge_iff (minLease sentAt : Nat) (ack : Message) (l : Lease)
    (hge : ∀ n, ack.durationOpt 51 = some (.seconds n) → minLease ≤ n) :
    LeaseFromWithMin minLease sentAt ack l ↔ LeaseFrom sentAt ack l := by
  unfold LeaseFromWithMin LeaseFrom
  have htm := leaseTimersWithMin_of_ge_iff minLease sentAt ack l hge
  cases h51 : ack.durationOpt 51 with
  | none => simp [htm]
  | some d =>
    cases d with
    | infinity => simp [htm]
    | seconds n =>
      have hmax : max n minLease = n := Nat.max_eq_left (hge n h51)
      simp [hmax, htm]

/-- Setting the floor to `0` recovers RFC 2131's `LeaseFrom` exactly. -/
theorem leaseFromWithMin_zero_iff (sentAt : Nat) (ack : Message) (l : Lease) :
    LeaseFromWithMin 0 sentAt ack l ↔ LeaseFrom sentAt ack l :=
  leaseFromWithMin_of_ge_iff 0 sentAt ack l fun _ _ => Nat.zero_le _

/-- Under a floor `minLease`, a finite lease shorter than `minLease` seconds
expires `1000 * minLease` ms after `sentAt`. -/
theorem leaseFromWithMin_expiry_of_lt (minLease sentAt n : Nat) (ack : Message) (l : Lease)
    (h : LeaseFromWithMin minLease sentAt ack l)
    (h51 : ack.durationOpt 51 = some (.seconds n)) (hlt : n < minLease) :
    l.expiry = some (sentAt + 1000 * minLease) := by
  have hexp := h.2.2.2.1
  rw [h51] at hexp
  dsimp only at hexp
  rw [Nat.max_eq_right (Nat.le_of_lt hlt)] at hexp
  exact hexp

/-- A finite lease with no T1 or T2 given whose timers are in order has
`LeaseTimers`. -/
theorem leaseTimers_of_ordered {sentAt : Nat} {ack : Message} {l : Lease} {d : Duration}
    (hd : ack.durationOpt 51 = some d) (h58 : ack.durationOpt 58 = none)
    (h59 : ack.durationOpt 59 = none)
    (hinf : d = .infinity → l.t1 = none ∧ l.t2 = none)
    (hok : LeaseTimesOk l.t1 l.t2 l.expiry) : LeaseTimers sentAt ack l :=
  ⟨d, hd, fun _ => ⟨fun _ h => (by rw [h58] at h; cases h), fun _ h => (by rw [h59] at h; cases h)⟩,
    fun hi => ⟨fun _ => (hinf hi).1, fun _ => (hinf hi).2⟩, Or.inl hok⟩

/- RFC text (verbatim):
RFC 2131 4.4.5:
  Times T1 and T2 are configurable by the server through options.  T1
  defaults to (0.5 * duration_of_lease).  T2 defaults to (0.875 *
  duration_of_lease).  Times T1 and T2 SHOULD be chosen with some
  random "fuzz" around a fixed value, to avoid synchronization of
  client reacquisition.
-/
/-- §4.4.5: "Times T1 and T2 are configurable by the server through
options. T1 defaults to (0.5 * duration_of_lease). T2 defaults to
(0.875 * duration_of_lease). Times T1 and T2 SHOULD be chosen with some
random "fuzz" around a fixed value, to avoid synchronization of client
reacquisition." Server values when given; the fuzz is stated as within
`fuzz`. Stated for the server's values in order: out of order, `LeaseTimers`
pins each timer out of order to its default (weakened: the fuzz is not
claimed there). -/
def LeaseTimesShould (fuzz sentAt : Nat) (ack : Message) (l : Lease) : Prop :=
  match ack.durationOpt 51 with
  | some (.seconds n) =>
    let base1 := match ack.durationOpt 58 with | some (.seconds x) => 1000 * x | _ => 1000 * n / 2
    let base2 := match ack.durationOpt 59 with | some (.seconds x) => 1000 * x | _ => 1000 * n * 7 / 8
    LeaseTimesOk (givenTimer sentAt ack 58 (defaultTimer sentAt 1 2 (.seconds n)))
      (givenTimer sentAt ack 59 (defaultTimer sentAt 7 8 (.seconds n))) (some (sentAt + 1000 * n)) →
    (∃ x, l.t1 = some x ∧ sentAt + base1 ≤ x + fuzz ∧ x ≤ sentAt + base1 + fuzz) ∧
    (∃ x, l.t2 = some x ∧ sentAt + base2 ≤ x + fuzz ∧ x ≤ sentAt + base2 + fuzz)
  | _ => True

/-- Profile clause for `LeaseTimesShould` under a client minimum lease floor
`minLease` (seconds, default 20 s; see `rfc/dhcp/DEVIATIONS.md`). With
`minLease = 0` or a granted lease of at least `minLease` seconds, this is
equivalent to `LeaseTimesShould`. -/
def LeaseTimesShouldWithMin (minLease fuzz sentAt : Nat) (ack : Message) (l : Lease) : Prop :=
  match ack.durationOpt 51 with
  | some (.seconds n) =>
    let eff := max n minLease
    let base1 := match ack.durationOpt 58 with | some (.seconds x) => 1000 * x | _ => 1000 * eff / 2
    let base2 := match ack.durationOpt 59 with | some (.seconds x) => 1000 * x | _ => 1000 * eff * 7 / 8
    LeaseTimesOk (givenTimer sentAt ack 58 (defaultTimer sentAt 1 2 (.seconds eff)))
      (givenTimer sentAt ack 59 (defaultTimer sentAt 7 8 (.seconds eff))) (some (sentAt + 1000 * eff)) →
    (∃ x, l.t1 = some x ∧ sentAt + base1 ≤ x + fuzz ∧ x ≤ sentAt + base1 + fuzz) ∧
    (∃ x, l.t2 = some x ∧ sentAt + base2 ≤ x + fuzz ∧ x ≤ sentAt + base2 + fuzz)
  | _ => True

/-- When the ACK grants at least `minLease` seconds (or infinity),
`LeaseTimesShouldWithMin` agrees with `LeaseTimesShould`. -/
theorem leaseTimesShouldWithMin_of_ge_iff (minLease fuzz sentAt : Nat) (ack : Message) (l : Lease)
    (hge : ∀ n, ack.durationOpt 51 = some (.seconds n) → minLease ≤ n) :
    LeaseTimesShouldWithMin minLease fuzz sentAt ack l ↔ LeaseTimesShould fuzz sentAt ack l := by
  unfold LeaseTimesShouldWithMin LeaseTimesShould
  cases h51 : ack.durationOpt 51 with
  | none => rfl
  | some d =>
    cases d with
    | infinity => rfl
    | seconds n =>
      have hmax : max n minLease = n := Nat.max_eq_left (hge n h51)
      simp [hmax]

/-- Setting the floor to `0` recovers `LeaseTimesShould` exactly. -/
theorem leaseTimesShouldWithMin_zero_iff (fuzz sentAt : Nat) (ack : Message) (l : Lease) :
    LeaseTimesShouldWithMin 0 fuzz sentAt ack l ↔ LeaseTimesShould fuzz sentAt ack l :=
  leaseTimesShouldWithMin_of_ge_iff 0 fuzz sentAt ack l fun _ _ => Nat.zero_le _

/- RFC text (verbatim):
RFC 6842 2:
  The problem may get aggravated when a client receives a response from
  the server without 'client identifier' and with the 'chaddr' value
  set to zero, as it cannot guarantee that the response is intended for
  it.  This is due to the fact that even though the 'xid' field is
  present to map responses with requests, this field alone cannot
  guarantee that a particular response is for a particular client, as
  'xid' values generated by multiple clients within a subnet need not
  be unique.

RFC 6842 3:
  When a client receives a DHCP message containing a 'client
  identifier' option, the client MUST compare that client identifier to
  the one it is configured to send.  If the two client identifiers do
  not match, the client MUST silently discard the message.
-/
/-- Messages the client is waiting for: BOOTREPLY with the outstanding
'xid' (§4.4.1, §4.4.2, §4.4.3, §4.4.5) that names this client. A reply
names its client as §4.2 identifies clients: by the 'client identifier'
when the reply carries one, else by the hardware address. With an
identifier, RFC 6842 §3: "the client MUST compare that client identifier
to the one it is configured to send. If the two client identifiers do not
match, the client MUST silently discard the message". Without one, the
reply's 'htype' and 'chaddr' are the request's (Table 3: "'chaddr' from
client DHCPDISCOVER message"), so a reply with another hardware address
answers another client: the 'xid' "alone cannot guarantee that a
particular response is for a particular client, as 'xid' values generated
by multiple clients within a subnet need not be unique" (RFC 6842 §2).
Every other message falls to a discard step. -/
def ClientState.matches (s : ClientState) (m : Message) : Prop :=
  m.op = .bootReply ∧ m.xid = s.xid ∧
    match m.opts 61 with
    | some id => s.clientId = some id
    | none => m.htype = s.htype ∧ m.hwAddr = s.hw

/- RFC text (verbatim):
RFC 2131 4.4.1:
  If the parameters are acceptable, the client records the address of
  the server that supplied the parameters from the 'server identifier'
  field and sends that address in the 'server identifier' field of a
  DHCPREQUEST broadcast message.  Once the DHCPACK message from the
  server arrives, the client is initialized and moves to BOUND state.
  The DHCPREQUEST message contains the same 'xid' as the DHCPOFFER
  message.  The client records the lease expiration time as the sum of
  the time at which the original request was sent and the duration of
  the lease from the DHCPACK message.    The client SHOULD perform a
  check on the suggested address to ensure that the address is not
  already in use.  For example, if the client is on a network that
  supports ARP, the client may issue an ARP request for the suggested
  request.  When broadcasting an ARP request for the suggested address,
  the client must fill in its own hardware address as the sender's
  hardware address, and 0 as the sender's IP address, to avoid
  confusing ARP caches in other hosts on the same subnet.  If the
  network address appears to be in use, the client MUST send a
  DHCPDECLINE message to the server. The client SHOULD broadcast an ARP
  reply to announce the client's new IP address and clear any outdated
  ARP cache entries in hosts on the client's subnet.
-/
/-- A DHCPOFFER the client can select: it names its server (Table 3:
'server identifier' MUST; in RFC 2131 §4.4.1, the client "records the address
of the server that supplied the parameters from the 'server identifier'
field") and offers an address a host may have (RFC 1122 §3.2.1.3,
`hostAddress`; the client would put it in the 'requested IP address'
option, §3.1 step 3). -/
def selectableOffer (m : Message) : Prop :=
  m.msgType = some .offer ∧ m.serverId.isSome = true ∧ hostAddress m.yiaddr = true

/- RFC text (verbatim):
RFC 2131 4.3.6:
  ---------------------------------------------------------------------
  |              |INIT-REBOOT  |SELECTING    |RENEWING     |REBINDING |
  ---------------------------------------------------------------------
  |broad/unicast |broadcast    |broadcast    |unicast      |broadcast |
  |server-ip     |MUST NOT     |MUST         |MUST NOT     |MUST NOT  |
  |requested-ip  |MUST         |MUST         |MUST NOT     |MUST NOT  |
  |ciaddr        |zero         |zero         |IP address   |IP address|
  ---------------------------------------------------------------------
-/
/-- The address the outstanding DHCPREQUEST asks for (Table 4): the chosen
offer's 'yiaddr' in REQUESTING, the remembered address in REBOOTING, the
leased address in RENEWING and REBINDING. -/
def ClientState.requested (s : ClientState) : Option IPv4 :=
  match s.phase with
  | .requesting => s.chosen.map (·.yiaddr)
  | .rebooting => s.remembered.map (·.addr)
  | .renewing | .rebinding => s.lease.map (·.addr)
  | _ => none

/- RFC text (verbatim):
RFC 2131 3.1:
  4. The servers receive the DHCPREQUEST broadcast from the client.
     Those servers not selected by the DHCPREQUEST message use the
     message as notification that the client has declined that server's
     offer.  The server selected in the DHCPREQUEST message commits the
     binding for the client to persistent storage and responds with a
     DHCPACK message containing the configuration parameters for the
     requesting client.  The combination of 'client identifier' or
     'chaddr' and assigned network address constitute a unique
     identifier for the client's lease and are used by both the client
     and server to identify a lease referred to in any DHCP messages.
     Any configuration parameters in the DHCPACK message SHOULD NOT
     conflict with those in the earlier DHCPOFFER message to which the
     client is responding.  The server SHOULD NOT check the offered
     network address at this point. The 'yiaddr' field in the DHCPACK
     messages is filled in with the selected network address.

RFC 2131 4.1:
  DHCP uses UDP as its transport protocol.  DHCP messages from a client
  to a server are sent to the 'DHCP server' port (67), and DHCP
  messages from a server to a client are sent to the 'DHCP client' port
  (68). A server with multiple network address (e.g., a multi-homed
  host) MAY use any of its network addresses in outgoing DHCP messages.
-/
/-- The lease a DHCPACK gives for the outstanding DHCPREQUEST, timed from
`sentAt` under the client's minimum lease floor (`LeaseFromWithMin`, which
equals `LeaseFrom` at `minLease = 0`), the time the DHCPREQUEST was sent.
§3.1 step 4: "The 'yiaddr' field in the DHCPACK messages is filled in with the
selected network address", so a DHCPACK for another address does not answer the
request. Its 'server identifier' may be any address of the server: "A server
with multiple network address (e.g., a multi-homed host) MAY use any of its
network addresses in outgoing DHCP messages" (§4.1). -/
def ClientState.LeaseOf (s : ClientState) (ack : Message) (l : Lease) : Prop :=
  LeaseFromWithMin s.minLease s.sentAt ack l ∧ s.requested = some l.addr

-- RFC text (verbatim):
-- RFC 2131 4.4:
--   Figure 5 gives a state-transition diagram for a DHCP client.  A
--   client can receive the following messages from a server:
--
--   o DHCPOFFER
--
--   o DHCPACK
--
--   o DHCPNAK
--
--   The DHCPINFORM message is not shown in figure 5.  A client simply
--   sends the DHCPINFORM and waits for DHCPACK messages.  Once the client
--   has selected its parameters, it has completed the configuration
--   process.
--
--   Table 5 gives the use of the fields and options in a DHCP message by
--   a client.  The remainder of this section describes the action of the
--   DHCP client for each possible incoming message.  The description in
--   the following section corresponds to the full configuration procedure
--   previously described in section 3.1, and the text in the subsequent
--   section corresponds to the abbreviated configuration procedure
--   described in section 3.2.
--
--    --------                               -------
--   |        | +-------------------------->|       |<-------------------+
--   | INIT-  | |     +-------------------->| INIT  |                    |
--   | REBOOT |DHCPNAK/         +---------->|       |<---+               |
--   |        |Restart|         |            -------     |               |
--    --------  |  DHCPNAK/     |               |                        |
--       |      Discard offer   |      -/Send DHCPDISCOVER               |
--   -/Send DHCPREQUEST         |               |                        |
--       |      |     |      DHCPACK            v        |               |
--    -----------     |   (not accept.)/   -----------   |               |
--   |           |    |  Send DHCPDECLINE |           |                  |
--   | REBOOTING |    |         |         | SELECTING |<----+            |
--   |           |    |        /          |           |     |DHCPOFFER/  |
--    -----------     |       /            -----------   |  |Collect     |
--       |            |      /                  |   |       |  replies   |
--   DHCPACK/         |     /  +----------------+   +-------+            |
--   Record lease, set|    |   v   Select offer/                         |
--   timers T1, T2   ------------  send DHCPREQUEST      |               |
--       |   +----->|            |             DHCPNAK, Lease expired/   |
--       |   |      | REQUESTING |                  Halt network         |
--       DHCPOFFER/ |            |                       |               |
--       Discard     ------------                        |               |
--       |   |        |        |                   -----------           |
--       |   +--------+     DHCPACK/              |           |          |
--       |              Record lease, set    -----| REBINDING |          |
--       |                timers T1, T2     /     |           |          |
--       |                     |        DHCPACK/   -----------           |
--       |                     v     Record lease, set   ^               |
--       +----------------> -------      /timers T1,T2   |               |
--                  +----->|       |<---+                |               |
--                  |      | BOUND |<---+                |               |
--     DHCPOFFER, DHCPACK, |       |    |            T2 expires/   DHCPNAK/
--      DHCPNAK/Discard     -------     |             Broadcast  Halt network
--                  |       | |         |            DHCPREQUEST         |
--                  +-------+ |        DHCPACK/          |               |
--                       T1 expires/   Record lease, set |               |
--                    Send DHCPREQUEST timers T1, T2     |               |
--                    to leasing server |                |               |
--                            |   ----------             |               |
--                            |  |          |------------+               |
--                            +->| RENEWING |                            |
--                               |          |----------------------------+
--                                ----------
--             Figure 5:  State-transition diagram for DHCP clients
--
-- RFC 2131 4.4.1:
--   The client begins in INIT state and forms a DHCPDISCOVER message.
--   The client SHOULD wait a random time between one and ten seconds to
--   desynchronize the use of DHCP at startup.
--
-- RFC 2131 4.4.2:
--   The client begins in INIT-REBOOT state and sends a DHCPREQUEST
--   message.
--
-- RFC 2131 3.1:
--   5. The client receives the DHCPACK message with configuration
--      parameters.  The client SHOULD perform a final check on the
--      parameters (e.g., ARP for allocated network address), and notes the
--      duration of the lease specified in the DHCPACK message.  At this
--      point, the client is configured.  If the client detects that the
--      address is already in use (e.g., through the use of ARP), the
--      client MUST send a DHCPDECLINE message to the server and restarts
--      the configuration process.
inductive ClientEvent
  /-- Start, or restart from INIT, with no remembered lease (INIT) or
  with one (INIT-REBOOT). -/
  | boot (remembered : Option Lease) (now : Nat)
  /-- Start with an externally configured address (§4.4.3). -/
  | startInform (addr : IPv4) (now : Nat)
  /-- A message arrives. `inUse`: the client's check of the address in a
  DHCPACK found it in use (§3.1 step 5, §3.2 step 3, §4.4.1). -/
  | recv (m : Message) (inUse : Bool) (now : Nat)
  /-- The client picks a collected DHCPOFFER (§4.4.1). -/
  | select (offer : Message) (now : Nat)
  | timeT1 (now : Nat)
  | timeT2 (now : Nat)
  | expire (now : Nat)
  | retransmit (now : Nat)
  /-- Retransmissions gave no answer (§3.1 step 5, §3.2 step 3, §4.4.3). -/
  | giveUp (now : Nat)
  | release (now : Nat)
  /-- The client's check of the address of a DHCPACK it holds ends: the
  address is in use or not (§3.1 step 5, §4.4.1). -/
  | checked (inUse : Bool) (now : Nat)
  /-- The client begins in INIT, with no remembered lease, or in
  INIT-REBOOT, with one (§4.4.1 "The client begins in INIT state", §4.4.2
  "The client begins in INIT-REBOOT state"), and waits before it sends
  (§4.4.1 "The client SHOULD wait a random time between one and ten
  seconds"); `boot` is the send. -/
  | begin (remembered : Option Lease) (now : Nat)

/- RFC text (verbatim):
  None: this definition states no RFC rule (event accessor).
-/
/-- The time an event happens, on the client's clock. -/
def ClientEvent.time : ClientEvent → Nat
  | .boot _ t | .startInform _ t | .recv _ _ t | .select _ t | .timeT1 t | .timeT2 t
  | .expire t | .retransmit t | .giveUp t | .release t | .checked _ t | .begin _ t => t

/- RFC text (verbatim):
  None: this definition states no RFC rule (event accessor).
-/
def ClientEvent.isRetransmit : ClientEvent → Bool
  | .retransmit _ => true
  | _ => false

-- RFC text (verbatim):
-- RFC 2131 3.1:
--   5. The client receives the DHCPACK message with configuration
--      parameters.  The client SHOULD perform a final check on the
--      parameters (e.g., ARP for allocated network address), and notes the
--      duration of the lease specified in the DHCPACK message.  At this
--      point, the client is configured.  If the client detects that the
--      address is already in use (e.g., through the use of ARP), the
--      client MUST send a DHCPDECLINE message to the server and restarts
--      the configuration process.  The client SHOULD wait a minimum of ten
--      seconds before restarting the configuration process to avoid
--      excessive network traffic in case of looping.
--
--   The client times out and retransmits the DHCPREQUEST message if the
--   client receives neither a DHCPACK or a DHCPNAK message.  The client
--   retransmits the DHCPREQUEST according to the retransmission
--   algorithm in section 4.1.  The client should choose to retransmit
--   the DHCPREQUEST enough times to give adequate probability of
--   contacting the server without causing the client (and the user of
--   that client) to wait overly long before giving up; e.g., a client
--   retransmitting as described in section 4.1 might retransmit the
--   DHCPREQUEST message four times, for a total delay of 60 seconds,
--   before restarting the initialization procedure.  If the client
--   receives neither a DHCPACK or a DHCPNAK message after employing the
--   retransmission algorithm, the client reverts to INIT state and
--   restarts the initialization process.  The client SHOULD notify the
--   user that the initialization process has failed and is restarting.
--
-- RFC 2131 3.2:
--   If the client detects that the IP address in the DHCPACK message
--   is already in use, the client MUST send a DHCPDECLINE message to the
--   server and restarts the configuration process by requesting a
--   new network address.  This action corresponds to the client
--   moving to the INIT state in the DHCP state diagram, which is
--   described in section 4.4.
--
--   The client times out and retransmits the DHCPREQUEST message if
--   the client receives neither a DHCPACK nor a DHCPNAK message.  The
--   client retransmits the DHCPREQUEST according to the retransmission
--   algorithm in section 4.1.  The client should choose to retransmit
--   the DHCPREQUEST enough times to give adequate probability of
--   contacting the server without causing the client (and the user of
--   that client) to wait overly long before giving up; e.g., a client
--   retransmitting as described in section 4.1 might retransmit the
--   DHCPREQUEST message four times, for a total delay of 60 seconds,
--   before restarting the initialization procedure.  If the client
--   receives neither a DHCPACK or a DHCPNAK message after employing
--   the retransmission algorithm, the client MAY choose to use the
--   previously allocated network address and configuration parameters
--   for the remainder of the unexpired lease.  This corresponds to
--   moving to BOUND state in the client state transition diagram shown
--   in figure 5.
--
-- RFC 2131 4.3.2:
--   A client MAY choose to renew or extend its lease prior to T1.  The
--   server may choose not to extend the lease (as a policy decision by
--   the network administrator), but should return a DHCPACK message
--   regardless.
--
-- RFC 2131 4.4:
--    --------                               -------
--   |        | +-------------------------->|       |<-------------------+
--   | INIT-  | |     +-------------------->| INIT  |                    |
--   | REBOOT |DHCPNAK/         +---------->|       |<---+               |
--   |        |Restart|         |            -------     |               |
--    --------  |  DHCPNAK/     |               |                        |
--       |      Discard offer   |      -/Send DHCPDISCOVER               |
--   -/Send DHCPREQUEST         |               |                        |
--       |      |     |      DHCPACK            v        |               |
--    -----------     |   (not accept.)/   -----------   |               |
--   |           |    |  Send DHCPDECLINE |           |                  |
--   | REBOOTING |    |         |         | SELECTING |<----+            |
--   |           |    |        /          |           |     |DHCPOFFER/  |
--    -----------     |       /            -----------   |  |Collect     |
--       |            |      /                  |   |       |  replies   |
--   DHCPACK/         |     /  +----------------+   +-------+            |
--   Record lease, set|    |   v   Select offer/                         |
--   timers T1, T2   ------------  send DHCPREQUEST      |               |
--       |   +----->|            |             DHCPNAK, Lease expired/   |
--       |   |      | REQUESTING |                  Halt network         |
--       DHCPOFFER/ |            |                       |               |
--       Discard     ------------                        |               |
--       |   |        |        |                   -----------           |
--       |   +--------+     DHCPACK/              |           |          |
--       |              Record lease, set    -----| REBINDING |          |
--       |                timers T1, T2     /     |           |          |
--       |                     |        DHCPACK/   -----------           |
--       |                     v     Record lease, set   ^               |
--       +----------------> -------      /timers T1,T2   |               |
--                  +----->|       |<---+                |               |
--                  |      | BOUND |<---+                |               |
--     DHCPOFFER, DHCPACK, |       |    |            T2 expires/   DHCPNAK/
--      DHCPNAK/Discard     -------     |             Broadcast  Halt network
--                  |       | |         |            DHCPREQUEST         |
--                  +-------+ |        DHCPACK/          |               |
--                       T1 expires/   Record lease, set |               |
--                    Send DHCPREQUEST timers T1, T2     |               |
--                    to leasing server |                |               |
--                            |   ----------             |               |
--                            |  |          |------------+               |
--                            +->| RENEWING |                            |
--                               |          |----------------------------+
--                                ----------
--             Figure 5:  State-transition diagram for DHCP clients
--
-- RFC 2131 4.4.1:
--   The client generates and records a random transaction identifier and
--   inserts that identifier into the 'xid' field.  The client records its
--   own local time for later use in computing the lease expiration.  The
--   client then broadcasts the DHCPDISCOVER on the local hardware
--   broadcast address to the 0xffffffff IP broadcast address and 'DHCP
--   server' UDP port.
--
--   If the 'xid' of an arriving DHCPOFFER message does not match the
--   'xid' of the most recent DHCPDISCOVER message, the DHCPOFFER message
--   must be silently discarded.  Any arriving DHCPACK messages must be
--   silently discarded.
--
--   If the parameters are acceptable, the client records the address of
--   the server that supplied the parameters from the 'server identifier'
--   field and sends that address in the 'server identifier' field of a
--   DHCPREQUEST broadcast message.  Once the DHCPACK message from the
--   server arrives, the client is initialized and moves to BOUND state.
--   The DHCPREQUEST message contains the same 'xid' as the DHCPOFFER
--   message.  The client records the lease expiration time as the sum of
--   the time at which the original request was sent and the duration of
--   the lease from the DHCPACK message.    The client SHOULD perform a
--   check on the suggested address to ensure that the address is not
--   already in use.  For example, if the client is on a network that
--   supports ARP, the client may issue an ARP request for the suggested
--   request.  When broadcasting an ARP request for the suggested address,
--   the client must fill in its own hardware address as the sender's
--   hardware address, and 0 as the sender's IP address, to avoid
--   confusing ARP caches in other hosts on the same subnet.  If the
--   network address appears to be in use, the client MUST send a
--   DHCPDECLINE message to the server. The client SHOULD broadcast an ARP
--   reply to announce the client's new IP address and clear any outdated
--   ARP cache entries in hosts on the client's subnet.
--
-- RFC 2131 4.4.3:
--   If the client does not receive a DHCPACK within a reasonable period
--   of time (60 seconds or 4 tries if using timeout suggested in section
--   4.1), then it SHOULD display a message informing the user of the
--   problem, and then SHOULD begin network processing using suitable
--   defaults as per Appendix A.
--
-- RFC 2131 4.4.4:
--   When the DHCP client knows the address of a DHCP server, in either
--   INIT or REBOOTING state, the client may use that address in the
--   DHCPDISCOVER or DHCPREQUEST rather than the IP broadcast address.
--   The client may also use unicast to send DHCPINFORM messages to a
--   known DHCP server.  If the client receives no response to DHCP
--   messages sent to the IP address of a known DHCP server, the DHCP
--   client reverts to using the IP broadcast address.
--
-- RFC 2131 4.4.5:
--   Any DHCPACK messages that arrive with an 'xid' that does not match
--   the 'xid' of the client's DHCPREQUEST message are silently discarded.
--   When the client receives a DHCPACK from the server, the client
--   computes the lease expiration time as the sum of the time at which
--   the client sent the DHCPREQUEST message and the duration of the lease
--   in the DHCPACK message.  The client has successfully reacquired its
--   network address, returns to BOUND state and may continue network
--   processing.
--
--   If the lease expires before the client receives a DHCPACK, the client
--   moves to INIT state, MUST immediately stop any other network
--   processing and requests network initialization parameters as if the
--   client were uninitialized.  If the client then receives a DHCPACK
--   allocating that client its previous network address, the client
--   SHOULD continue network processing.  If the client is given a new
--   network address, it MUST NOT continue using the previous network
--   address and SHOULD notify the local users of the problem.
/-- One client step: from `s` on event `e` to `s'`, sending `out` (each a
message with the data its rules refer to). Every sent message must also
satisfy `ClientSendMust` and `ClientDestOk`. `hw` and `htype` identify the
interface. -/
inductive ClientStep : ClientState → ClientEvent → ClientState → List (ClientSend × Message) → Prop
  /-- INIT: send DHCPDISCOVER with a fresh 'xid', go to SELECTING (§4.4.1). -/
  | discover (s : ClientState) (now : Nat) (dst : IPv4) (budget : Nat) (m : Message) :
      ClientStep s (.boot none now)
        { s with phase := .selecting, xid := m.xid, sentAt := now, processStartedAt := now,
                 discoverSecs := m.secs,
                 discoverDst := dst, offers := [], chosen := none, lease := none,
                 remembered := none, informAddr := none, unicastLeft := budget,
                 lastDst := dst, broadcastTried := dst == limitedBroadcast }
        [(.discover dst, m)]
  /-- INIT-REBOOT: send DHCPREQUEST with the remembered address, go to
  REBOOTING (§4.4.2), unless a DHCPNAK took that address (§3.2 step 3). -/
  | reboot (s : ClientState) (l : Lease) (now : Nat) (dst : IPv4) (budget : Nat) (m : Message) :
      (s.phase = .init ∨ s.phase = .initReboot) →
      s.remembered = some l →
      LeaseTimesOk l.t1 l.t2 l.expiry →
      l.addr ∉ s.noReuse →
      ClientStep s (.boot (some l) now)
        { s with phase := .rebooting, xid := m.xid, sentAt := now, processStartedAt := now,
                 offers := [], chosen := none,
                 lease := none, remembered := some l, informAddr := none,
                 unicastLeft := budget, lastDst := dst, broadcastTried := dst == limitedBroadcast }
        [(.requestInitReboot l.addr, m)]
  /-- §4.4.3: send DHCPINFORM with the client's externally configured host address. -/
  | inform (s : ClientState) (a : IPv4) (now : Nat) (dst : IPv4) (budget : Nat) (m : Message) :
      hostAddress a = true →
      ClientStep s (.startInform a now)
        { s with phase := .informing, xid := m.xid, sentAt := now, processStartedAt := now,
                 informAddr := some a,
                 lease := none, remembered := none, chosen := none, offers := [],
                 unicastLeft := budget, lastDst := dst, broadcastTried := dst == limitedBroadcast }
        [(.inform a, m)]
  /-- SELECTING: collect the selectable DHCPOFFERs with the DHCPDISCOVER's
  'xid'. -/
  | collect (s : ClientState) (m : Message) (u : Bool) (now : Nat) :
      s.phase = .selecting → s.matches m → selectableOffer m →
      ClientStep s (.recv m u now) { s with offers := s.offers ++ [m] } []
  /-- SELECTING: an offer with another 'xid' "must be silently discarded";
  "Any arriving DHCPACK messages must be silently discarded" (§4.4.1). An
  offer the client cannot select (`selectableOffer`) is not kept either. -/
  | selectingDiscard (s : ClientState) (m : Message) (u : Bool) (now : Nat) :
      s.phase = .selecting → ¬ (s.matches m ∧ selectableOffer m) →
      ClientStep s (.recv m u now) s []
  /-- SELECTING: pick an offer carrying a server identifier and broadcast
  the DHCPREQUEST, go to REQUESTING (§3.1 step 3, §4.4.1). The lease counts
  from this DHCPREQUEST (`sentAt := now`): §4.4.1 describes the DHCPREQUEST
  just before "The client records the lease expiration time as the sum of
  the time at which the original request was sent and the duration of the
  lease from the DHCPACK message", and §4.4.2 and §4.4.5 time the lease from
  the DHCPREQUEST ("the sum of the time at which the client sent the
  DHCPREQUEST message and the duration of the lease in the DHCPACK
  message"). The DHCPDISCOVER's time stays the discovery exchange's
  (`processStartedAt`, `discoverSecs`). -/
  | select (s : ClientState) (o : Message) (now : Nat) (budget : Nat) (m : Message) :
      s.phase = .selecting → o ∈ s.offers → selectableOffer o →
      ClientStep s (.select o now)
        { s with phase := .requesting, chosen := some o, xid := m.xid, sentAt := now,
                 unicastLeft := budget, lastDst := s.discoverDst,
                 broadcastTried := s.discoverDst == limitedBroadcast }
        [(.requestSelecting o s.discoverSecs s.discoverDst false, m)]
  /-- REQUESTING or REBOOTING: a matching DHCPACK whose address is not in
  use: record the lease, go to BOUND (§4.4.1, §4.4.2). -/
  | ackBound (s : ClientState) (m : Message) (now : Nat) (l : Lease) :
      (s.phase = .requesting ∨ s.phase = .rebooting) → s.matches m → m.msgType = some .ack →
      s.LeaseOf m l →
      ltT (some now) l.expiry = true →
      (s.phase = .rebooting → l.addr ∉ s.noReuse) →
      ClientStep s (.recv m false now)
        { s with phase := .bound, lease := some l, remembered := some l,
                 noReuse := if s.phase = .requesting then s.noReuse.filter (· ≠ l.addr)
                            else s.noReuse } []
  /-- REQUESTING or REBOOTING: the DHCPACK's address is in use: the client
  "MUST send a DHCPDECLINE message to the server" and goes to INIT (§3.1
  step 5, §3.2 step 3, §4.4.1). -/
  | ackDecline (s : ClientState) (m : Message) (now : Nat) (srv : IPv4) (d : Message) :
      (s.phase = .requesting ∨ s.phase = .rebooting) → s.matches m → m.msgType = some .ack →
      (∃ l, s.LeaseOf m l) →
      m.serverId = some srv →
      ClientStep s (.recv m true now)
        { s with phase := .init, lease := none, remembered := none, chosen := none, offers := [] }
        [(.decline m.yiaddr srv, d)]
  /-- REQUESTING, REBOOTING, RENEWING, REBINDING: a matching DHCPNAK: go to
  INIT (Figure 5, §3.1 step 5, §3.2 step 3); stop using the address. In
  REBOOTING the remembered address may not be reused (§3.2 step 3). -/
  | nak (s : ClientState) (m : Message) (u : Bool) (now : Nat) :
      (s.phase = .requesting ∨ s.phase = .rebooting ∨ s.phase = .renewing ∨
        s.phase = .rebinding) →
      s.matches m → m.msgType = some .nak →
      ClientStep s (.recv m u now)
        { s with phase := .init, lease := none, chosen := none, offers := [], checking := none,
                 remembered := none,
                 noReuse := (if s.phase = .rebooting then (s.remembered.map (·.addr)).toList
                             else []) ++ s.noReuse } []
  /-- Messages a state does not act on are discarded: in REQUESTING and
  REBOOTING anything but a matching DHCPACK or DHCPNAK (Figure 5
  "DHCPOFFER/Discard"); in BOUND everything (Figure 5); in RENEWING and
  REBINDING anything but a matching DHCPACK or DHCPNAK (§4.4.5 "Any
  DHCPACK messages that arrive with an 'xid' that does not match ... are
  silently discarded"); in INFORMING anything but a matching DHCPACK. -/
  | discard (s : ClientState) (m : Message) (u : Bool) (now : Nat) :
      (s.phase = .bound ∨ s.phase = .informed ∨ s.phase = .init ∨ s.phase = .initReboot ∨
        ((s.phase = .requesting ∨ s.phase = .rebooting ∨ s.phase = .renewing ∨
          s.phase = .rebinding) ∧
          ¬ (s.matches m ∧ (m.msgType = some .ack ∨ m.msgType = some .nak))) ∨
        (s.phase = .informing ∧ ¬ (s.matches m ∧ m.msgType = some .ack))) →
      ClientStep s (.recv m u now) s []
  /-- Sections 3.7, 4.4.1 and 4.4.5: an ACK whose lease parameters
  cannot describe a coherent lease of the requested address cannot
  initialize or renew the client. In particular, matching xid and hardware
  do not make another address than the one requested, or an address no host
  may have, usable. (Out-of-order T1 and T2 do not make an ACK unusable:
  the client uses the defaults, `LeaseTimers`.) Keep waiting for a usable
  response. -/
  | unusableAck (s : ClientState) (m : Message) (u : Bool) (now : Nat) :
      (s.phase = .requesting ∨ s.phase = .rebooting ∨ s.phase = .renewing ∨ s.phase = .rebinding) →
      s.matches m → m.msgType = some .ack →
      (¬ ∃ lease, s.LeaseOf m lease) →
      ClientStep s (.recv m u now) s []
  /-- INFORMING: a matching DHCPACK completes configuration (§4.4.3). -/
  | informAck (s : ClientState) (m : Message) (u : Bool) (now : Nat) :
      s.phase = .informing → s.matches m → m.msgType = some .ack →
      ClientStep s (.recv m u now) { s with phase := .informed } []
  /-- BOUND: at T1, unicast a DHCPREQUEST to the leasing server, go to
  RENEWING (§4.4.5). A renewal before T1 is allowed ("A client MAY choose
  to renew or extend its lease prior to T1"). -/
  | renew (s : ClientState) (l : Lease) (now : Nat) (m : Message) :
      s.phase = .bound → s.lease = some l →
      ClientStep s (.timeT1 now)
        { s with phase := .renewing, xid := m.xid, sentAt := now, processStartedAt := now }
        [(.requestRenewing l.addr l.server, m)]
  /-- RENEWING: at T2, broadcast a DHCPREQUEST, go to REBINDING (§4.4.5). -/
  | rebind (s : ClientState) (l : Lease) (now : Nat) (m : Message) :
      s.phase = .renewing → s.lease = some l → (∃ t, l.t2 = some t ∧ t ≤ now) →
      ClientStep s (.timeT2 now) { s with phase := .rebinding, xid := m.xid, sentAt := now }
        [(.requestRebinding l.addr, m)]
  /-- RENEWING or REBINDING: a matching DHCPACK: new lease counted from the
  time the DHCPREQUEST was sent, back to BOUND (§4.4.5). -/
  | reacquire (s : ClientState) (l l' : Lease) (m : Message) (now : Nat) :
      (s.phase = .renewing ∨ s.phase = .rebinding) → s.lease = some l → s.matches m →
      m.msgType = some .ack → s.LeaseOf m l' →
      ltT (some now) l'.expiry = true →
      ClientStep s (.recv m false now)
        { s with phase := .bound, lease := some l', remembered := some l' } []
  /-- §3.7 and §4.4.5: an ACK received after its lease has already expired
  cannot authorize use of that address; restart configuration. -/
  | expiredAck (s : ClientState) (m : Message) (now : Nat) (l : Lease) :
      (s.phase = .requesting ∨ s.phase = .rebooting ∨ s.phase = .renewing ∨
        s.phase = .rebinding) → s.matches m → m.msgType = some .ack →
      s.LeaseOf m l →
      ltT (some now) l.expiry = false →
      ClientStep s (.recv m false now)
        { s with phase := .init, lease := none, remembered := none, chosen := none, offers := [] } []
  /-- Lease expired before a DHCPACK: go to INIT and "MUST immediately stop
  any other network processing" (§4.4.5, §3.7). `ClientExpiryMust` makes
  this the only step once the expiry has come. -/
  | expire (s : ClientState) (l : Lease) (now : Nat) :
      (s.phase = .bound ∨ s.phase = .renewing ∨ s.phase = .rebinding) → s.lease = some l →
      ltT (some now) l.expiry = false →
      ClientStep s (.expire now)
        { s with phase := .init, lease := none, remembered := none, chosen := none } []
  /-- Retransmission of the outstanding message (§4.1, §3.1 step 5, §4.4.5):
  same kind of message; a DHCPDISCOVER may take a new 'xid' (§4.1), and a
  new destination: "If the client receives
  no response to DHCP messages sent to the IP address of a known DHCP
  server, the DHCP client reverts to using the IP broadcast address"
  (§4.4.4). -/
  | retransmitDiscover (s : ClientState) (now : Nat) (dst : IPv4) (m : Message) :
      s.phase = .selecting → s.fallbackDestOk dst →
      ClientStep s (.retransmit now)
        { s with xid := m.xid,
                 sentAt := if m.xid = s.xid then s.sentAt else now,
                 discoverDst := dst,
                 discoverSecs := if m.xid = s.xid then s.discoverSecs else m.secs,
                 offers := if m.xid = s.xid then s.offers else [],
                 unicastLeft := if dst = limitedBroadcast then 0 else s.unicastLeft - 1,
                 lastDst := dst, broadcastTried := s.broadcastTried || dst == limitedBroadcast }
        [(.discover dst, m)]
  | retransmitRequest (s : ClientState) (o : Message) (now : Nat) (dst : IPv4) (m : Message) :
      s.phase = .requesting → s.chosen = some o → s.fallbackDestOk dst → s.checking = none →
      ClientStep s (.retransmit now)
        { s with xid := m.xid,
                 sentAt := if m.xid = s.xid then s.sentAt else now,
                 unicastLeft := if dst = limitedBroadcast then 0 else s.unicastLeft - 1,
                 lastDst := dst, broadcastTried := s.broadcastTried || dst == limitedBroadcast }
        [(.requestSelecting o s.discoverSecs dst true, m)]
  | retransmitReboot (s : ClientState) (l : Lease) (now : Nat) (dst : IPv4) (m : Message) :
      s.phase = .rebooting → s.remembered = some l → s.fallbackDestOk dst → s.checking = none →
      ClientStep s (.retransmit now)
        { s with xid := m.xid,
                 sentAt := if m.xid = s.xid then s.sentAt else now,
                 unicastLeft := if dst = limitedBroadcast then 0 else s.unicastLeft - 1,
                 lastDst := dst, broadcastTried := s.broadcastTried || dst == limitedBroadcast }
        [(.requestInitReboot l.addr, m)]
  | retransmitRenew (s : ClientState) (l : Lease) (now : Nat) (m : Message) :
      s.phase = .renewing → s.lease = some l →
      ClientStep s (.retransmit now)
        { s with xid := m.xid, sentAt := if m.xid = s.xid then s.sentAt else now }
        [(.requestRenewing l.addr l.server, m)]
  | retransmitRebind (s : ClientState) (l : Lease) (now : Nat) (m : Message) :
      s.phase = .rebinding → s.lease = some l →
      ClientStep s (.retransmit now)
        { s with xid := m.xid, sentAt := if m.xid = s.xid then s.sentAt else now }
        [(.requestRebinding l.addr, m)]
  | retransmitInform (s : ClientState) (a : IPv4) (now : Nat) (dst : IPv4) (m : Message) :
      s.phase = .informing → s.informAddr = some a → s.fallbackDestOk dst →
      ClientStep s (.retransmit now)
        { s with xid := m.xid,
                 unicastLeft := if dst = limitedBroadcast then 0 else s.unicastLeft - 1,
                 lastDst := dst, broadcastTried := s.broadcastTried || dst == limitedBroadcast }
        [(.inform a, m)]
  /-- No DHCPACK or DHCPNAK after retransmitting: back to INIT (§3.1 step 5,
  §3.2 step 3). -/
  | giveUp (s : ClientState) (now : Nat) :
      (s.phase = .requesting ∨ s.phase = .rebooting) → s.broadcastTried = true → s.checking = none →
      ClientStep s (.giveUp now)
        { s with phase := .init, lease := none, remembered := none, chosen := none, offers := [] } []
  /-- §3.2 step 3: after REBOOTING gets no answer, the client "MAY choose to
  use the previously allocated network address and configuration
  parameters for the remainder of the unexpired lease" (BOUND): the
  remembered lease, before its expiry. -/
  | giveUpKeep (s : ClientState) (l : Lease) (now : Nat) :
      s.phase = .rebooting → s.remembered = some l → ltT (some now) l.expiry = true →
      s.broadcastTried = true → s.checking = none →
      ClientStep s (.giveUp now) { s with phase := .bound, lease := some l } []
  /-- §4.4.3: with no DHCPACK to its DHCPINFORM "within a reasonable period
  of time", the client "SHOULD begin network processing using suitable
  defaults" (`InformGiveUpDue` says when). -/
  | informGiveUp (s : ClientState) (now : Nat) :
      s.phase = .informing → s.broadcastTried = true →
      ClientStep s (.giveUp now) { s with phase := .informed } []
  /-- §3.1 step 6, §4.4.6: relinquish the lease with a DHCPRELEASE. -/
  | release (s : ClientState) (l : Lease) (now : Nat) (m : Message) :
      (s.phase = .bound ∨ s.phase = .renewing ∨ s.phase = .rebinding) → s.lease = some l →
      ClientStep s (.release now)
        { s with phase := .init, lease := none, remembered := none, chosen := none }
        [(.release l.addr l.server, m)]
  /-- REQUESTING or REBOOTING: a matching DHCPACK with a lease the client may
  use, whose address it checks before using it (§3.1 step 5 "The client
  SHOULD perform a final check on the parameters (e.g., ARP for allocated
  network address)", §4.4.1). The DHCPACK answers the request, so nothing
  is retransmitted while the check runs (`retryWaiting`). -/
  | ackCheck (s : ClientState) (m : Message) (u : Bool) (now : Nat) (l : Lease) :
      (s.phase = .requesting ∨ s.phase = .rebooting) → s.checking = none →
      s.matches m → m.msgType = some .ack → s.LeaseOf m l →
      ltT (some now) l.expiry = true →
      (s.phase = .rebooting → l.addr ∉ s.noReuse) →
      ClientStep s (.recv m u now) { s with checking := some l } []
  /-- The check found the address free: record the lease and go to BOUND,
  as `ackBound` does (§3.1 step 5 "At this point, the client is
  configured", §4.4.1). The exchange is over, so the offers it collected
  and the one it chose are no longer kept. -/
  | checkClear (s : ClientState) (l : Lease) (now : Nat) :
      (s.phase = .requesting ∨ s.phase = .rebooting) → s.checking = some l →
      ltT (some now) l.expiry = true →
      ClientStep s (.checked false now)
        { s with phase := .bound, lease := some l, remembered := some l, checking := none,
                 chosen := none, offers := [],
                 noReuse := if s.phase = .requesting then s.noReuse.filter (· ≠ l.addr)
                            else s.noReuse } []
  /-- The check found the address in use: the client "MUST send a
  DHCPDECLINE message to the server and restarts the configuration
  process" (§3.1 step 5, §3.2 step 3, §4.4.1), as `ackDecline` does. -/
  | checkInUse (s : ClientState) (l : Lease) (now : Nat) (d : Message) :
      (s.phase = .requesting ∨ s.phase = .rebooting) → s.checking = some l →
      ClientStep s (.checked true now)
        { s with phase := .init, lease := none, remembered := none, chosen := none, offers := [],
                 checking := none }
        [(.decline l.addr l.server, d)]
  /-- The lease being checked ends first: it cannot authorize use of the
  address (§3.7, §4.4.5), as `expiredAck`; restart. -/
  | checkExpire (s : ClientState) (l : Lease) (now : Nat) :
      (s.phase = .requesting ∨ s.phase = .rebooting) → s.checking = some l →
      ltT (some now) l.expiry = false →
      ClientStep s (.expire now)
        { s with phase := .init, lease := none, remembered := none, chosen := none, offers := [],
                 checking := none } []
  /-- While checking, a matching DHCPACK answers a request the client already
  has its DHCPACK for (§4.4.1 "Once the DHCPACK message from the server
  arrives, the client is initialized"): it is discarded. -/
  | checkDiscard (s : ClientState) (m : Message) (u : Bool) (now : Nat) :
      (s.phase = .requesting ∨ s.phase = .rebooting) → s.checking.isSome = true →
      s.matches m → m.msgType = some .ack →
      ClientStep s (.recv m u now) s []
  /-- The client begins in INIT, or in INIT-REBOOT with a remembered lease,
  and sends nothing yet (§4.4.1 "The client begins in INIT state", "The
  client SHOULD wait a random time between one and ten seconds", §4.4.2
  "The client begins in INIT-REBOOT state"); any exchange and any use of a
  lease stop. A remembered lease has its times in order (§4.4.5 "T1 MUST
  be earlier than T2, which, in turn, MUST be earlier than the time at
  which the client's lease will expire") and an address no DHCPNAK took
  (§3.2 step 3). -/
  | begin (s : ClientState) (r : Option Lease) (now : Nat) :
      (∀ l, r = some l → LeaseTimesOk l.t1 l.t2 l.expiry ∧ l.addr ∉ s.noReuse) →
      ClientStep s (.begin r now)
        { s with phase := (if r.isSome then .initReboot else .init), lease := none,
                 remembered := r, chosen := none, offers := [], checking := none,
                 informAddr := none } []

/- RFC text (verbatim):
RFC 2131 4.4.5:
  At time T1 the client moves to RENEWING state and sends (via unicast)
  a DHCPREQUEST message to the server to extend its lease.  The client
  sets the 'ciaddr' field in the DHCPREQUEST to its current network
  address. The client records the local time at which the DHCPREQUEST
  message is sent for computation of the lease expiration time.  The
  client MUST NOT include a 'server identifier' in the DHCPREQUEST
  message.

  If the lease expires before the client receives a DHCPACK, the client
  moves to INIT state, MUST immediately stop any other network
  processing and requests network initialization parameters as if the
  client were uninitialized.  If the client then receives a DHCPACK
  allocating that client its previous network address, the client
  SHOULD continue network processing.  If the client is given a new
  network address, it MUST NOT continue using the previous network
  address and SHOULD notify the local users of the problem.
-/
/-- The client may use its leased address only in BOUND, RENEWING and
REBINDING (§3.7, §4.4.5). -/
def ClientState.usesAddress (s : ClientState) : Bool :=
  s.phase == .bound || s.phase == .renewing || s.phase == .rebinding

/- RFC text (verbatim):
RFC 2131 3.7:
  If a client has knowledge of a previous network address and is unable
  to contact a local DHCP server, the client may continue to use the
  previous network address until the lease for that address expires.
  If the lease expires before the client can contact a DHCP server, the
  client must immediately discontinue use of the previous network
  address and may inform local users of the problem.

RFC 2131 4.4.5:
  If the lease expires before the client receives a DHCPACK, the client
  moves to INIT state, MUST immediately stop any other network
  processing and requests network initialization parameters as if the
  client were uninitialized.  If the client then receives a DHCPACK
  allocating that client its previous network address, the client
  SHOULD continue network processing.  If the client is given a new
  network address, it MUST NOT continue using the previous network
  address and SHOULD notify the local users of the problem.
-/
/-- §4.4.5: "If the lease expires before the client receives a DHCPACK,
the client moves to INIT state, MUST immediately stop any other network
processing"; §3.7: "the client must immediately discontinue use of the
previous network address". In a state that uses the address, once the
lease's expiry has come the only step is `expire`: no message received,
retransmitted or released, and no DHCPACK taken, after that moment. -/
def ClientExpiryMust (s : ClientState) (e : ClientEvent) : Prop :=
  ∀ l x, s.usesAddress = true → s.lease = some l → l.expiry = some x → x ≤ e.time →
    e = .expire e.time

/- RFC text (verbatim):
RFC 2131 4.4.5:
  At time T1 the client moves to RENEWING state and sends (via unicast)
  a DHCPREQUEST message to the server to extend its lease.  The client
  sets the 'ciaddr' field in the DHCPREQUEST to its current network
  address. The client records the local time at which the DHCPREQUEST
  message is sent for computation of the lease expiration time.  The
  client MUST NOT include a 'server identifier' in the DHCPREQUEST
  message.

  If no DHCPACK arrives before time T2, the client moves to REBINDING
  state and sends (via broadcast) a DHCPREQUEST message to extend its
  lease.  The client sets the 'ciaddr' field in the DHCPREQUEST to its
  current network address.  The client MUST NOT include a 'server
  identifier' in the DHCPREQUEST message.

  If the lease expires before the client receives a DHCPACK, the client
  moves to INIT state, MUST immediately stop any other network
  processing and requests network initialization parameters as if the
  client were uninitialized.  If the client then receives a DHCPACK
  allocating that client its previous network address, the client
  SHOULD continue network processing.  If the client is given a new
  network address, it MUST NOT continue using the previous network
  address and SHOULD notify the local users of the problem.
-/
/-- §4.4.5: a run cannot skip T1 or T2 and continue in the earlier phase.
An already expired lease takes priority. `ClientRunOk` fixes the transition
time from the preceding observation; a newly received lease can have T1
already past, in which case renewal is immediate. -/
def ClientTimersMust (s : ClientState) (e : ClientEvent) (s' : ClientState) : Prop :=
  (∀ l t, s.phase = .bound → s.lease = some l → ltT (some e.time) l.expiry = true →
    l.t1 = some t → t ≤ e.time → s'.phase ≠ .bound) ∧
  (∀ l t, s.phase = .renewing → s.lease = some l → ltT (some e.time) l.expiry = true →
    l.t2 = some t → t ≤ e.time → s'.phase ≠ .renewing)

/- RFC text (verbatim):
  None: this definition states no RFC rule (conjunction of `ClientStep`, `ClientExpiryMust`, `ClientSendMust` and `ClientDestOk`, each quoted at its definition).
-/
/-- A whole client step is correct when the step is allowed, the state
holds the interface's own hardware type and address, it obeys the
expiry rule, and every message it sends meets its MUSTs and addressing
rules, with any 'client identifier' it carries the configured one
(RFC 6842 §3). -/
def ClientStepOk (htype : UInt8) (hw : Bytes) (known : Option IPv4)
    (s : ClientState) (e : ClientEvent) (s' : ClientState)
    (out : List (ClientSend × Message × Bytes × Dest)) : Prop :=
  ClientStep s e s' (out.map fun x => (x.1, x.2.1)) ∧
  (s.htype = htype ∧ s.hw = hw) ∧
  ClientExpiryMust s e ∧ ClientTimersMust s e s' ∧
  ∀ x ∈ out, ClientSendMust htype hw x.1 x.2.1 ∧ Conforms x.2.2.1 x.2.1 ∧
    ClientDestOk x.1 known x.2.2.2 ∧ DatagramSizeOk x.2.2.1 x.2.2.2 ∧
    x.2.1.opts 61 = s.clientId ∧
    (s'.phase = .selecting ∨ s'.phase = .requesting ∨ s'.phase = .rebooting ∨
      s'.phase = .informing → x.2.2.2.dstIp = s'.lastDst) ∧
    -- Table 5 permits zero instead of elapsed seconds; SELECTING keeps
    -- the DISCOVER value under the more specific rule of §3.1 step 3.
    (match x.1 with
     | .requestSelecting .. => True
     | _ => x.2.1.secs = 0 ∨ x.2.1.secs.toNat = min 65535 ((e.time - s'.processStartedAt) / 1000))

/- RFC text (verbatim):
RFC 2131 4.1:
  DHCP clients are responsible for all message retransmission.  The
  client MUST adopt a retransmission strategy that incorporates a
  randomized exponential backoff algorithm to determine the delay
  between retransmissions.  The delay between retransmissions SHOULD be
  chosen to allow sufficient time for replies from the server to be
  delivered based on the characteristics of the internetwork between
  the client and the server.  For example, in a 10Mb/sec Ethernet
  internetwork, the delay before the first retransmission SHOULD be 4
  seconds randomized by the value of a uniform random number chosen
  from the range -1 to +1.  Clients with clocks that provide resolution
  granularity of less than one second may choose a non-integer
  randomization value.  The delay before the next retransmission SHOULD
  be 8 seconds randomized by the value of a uniform number chosen from
  the range -1 to +1.  The retransmission delay SHOULD be doubled with
  subsequent retransmissions up to a maximum of 64 seconds.  The client
  MAY provide an indication of retransmission attempts to the user as
  an indication of the progress of the configuration process.
-/
/-- §4.1 retransmission recommendation: delay before retransmission `k`
(0-based) is 4 s doubled each time up to 64 s, randomized by ±1 s;
§4.4.5: in RENEWING and REBINDING, wait half the remaining time to T2 or
to expiry, at least 60 s. Client delays and moments are milliseconds. -/
def BackoffShould (k : Nat) (delay : Nat) : Prop :=
  let base := min (4000 * 2 ^ k) 64000
  base ≤ delay + 1000 ∧ delay ≤ base + 1000

/- RFC text (verbatim):
RFC 2131 4.4.5:
  In both RENEWING and REBINDING states, if the client receives no
  response to its DHCPREQUEST message, the client SHOULD wait one-half
  of the remaining time until T2 (in RENEWING state) and one-half of
  the remaining lease time (in REBINDING state), down to a minimum of
  60 seconds, before retransmitting the DHCPREQUEST message.
-/
def RenewWaitShould (now target : Nat) (delay : Nat) : Prop :=
  delay = max ((target - now) / 2) 60000

/- RFC text (verbatim):
RFC 2131 4.4.1:
  The client generates and records a random transaction identifier and
  inserts that identifier into the 'xid' field.  The client records its
  own local time for later use in computing the lease expiration.  The
  client then broadcasts the DHCPDISCOVER on the local hardware
  broadcast address to the 0xffffffff IP broadcast address and 'DHCP
  server' UDP port.
-/
/-- The random words a client draws, uniform 32-bit values from its random
source: `xid i` for the message sent in step `i` of a run (§4.4.1 "The
client generates and records a random transaction identifier"), and
`jitter i k` for the delay before retransmission `k` of that message
(§4.1 "randomized"). -/
structure RandomSource where
  xid : Nat → UInt32
  jitter : Nat → Nat → UInt32

/- RFC text (verbatim):
RFC 2131 4.1:
  DHCP clients are responsible for all message retransmission.  The
  client MUST adopt a retransmission strategy that incorporates a
  randomized exponential backoff algorithm to determine the delay
  between retransmissions.  The delay between retransmissions SHOULD be
  chosen to allow sufficient time for replies from the server to be
  delivered based on the characteristics of the internetwork between
  the client and the server.  For example, in a 10Mb/sec Ethernet
  internetwork, the delay before the first retransmission SHOULD be 4
  seconds randomized by the value of a uniform random number chosen
  from the range -1 to +1.  Clients with clocks that provide resolution
  granularity of less than one second may choose a non-integer
  randomization value.  The delay before the next retransmission SHOULD
  be 8 seconds randomized by the value of a uniform number chosen from
  the range -1 to +1.  The retransmission delay SHOULD be doubled with
  subsequent retransmissions up to a maximum of 64 seconds.  The client
  MAY provide an indication of retransmission attempts to the user as
  an indication of the progress of the configuration process.
-/
/-- A retransmission strategy: the delay in milliseconds before retransmission
`k` (0-based), given the random word drawn for it. -/
abbrev Backoff := Nat → UInt32 → Nat

/- RFC text (verbatim):
RFC 2131 4.1:
  DHCP clients are responsible for all message retransmission.  The
  client MUST adopt a retransmission strategy that incorporates a
  randomized exponential backoff algorithm to determine the delay
  between retransmissions.  The delay between retransmissions SHOULD be
  chosen to allow sufficient time for replies from the server to be
  delivered based on the characteristics of the internetwork between
  the client and the server.  For example, in a 10Mb/sec Ethernet
  internetwork, the delay before the first retransmission SHOULD be 4
  seconds randomized by the value of a uniform random number chosen
  from the range -1 to +1.  Clients with clocks that provide resolution
  granularity of less than one second may choose a non-integer
  randomization value.  The delay before the next retransmission SHOULD
  be 8 seconds randomized by the value of a uniform number chosen from
  the range -1 to +1.  The retransmission delay SHOULD be doubled with
  subsequent retransmissions up to a maximum of 64 seconds.  The client
  MAY provide an indication of retransmission attempts to the user as
  an indication of the progress of the configuration process.
-/
/-- The sum of a stage's millisecond delays over all possible words. Dividing by
2^32 gives its expected delay for the uniform source of §4.1. This is a
mathematical finite sum, not a sampling approximation. -/
def backoffMass (pol : Backoff) (k : Nat) : Nat :=
  (List.range (2 ^ 32)).foldl (fun total w => total + pol k (UInt32.ofNat w)) 0

/- RFC text (verbatim):
RFC 2131 4.1:
  DHCP clients are responsible for all message retransmission.  The
  client MUST adopt a retransmission strategy that incorporates a
  randomized exponential backoff algorithm to determine the delay
  between retransmissions.  The delay between retransmissions SHOULD be
  chosen to allow sufficient time for replies from the server to be
  delivered based on the characteristics of the internetwork between
  the client and the server.  For example, in a 10Mb/sec Ethernet
  internetwork, the delay before the first retransmission SHOULD be 4
  seconds randomized by the value of a uniform random number chosen
  from the range -1 to +1.  Clients with clocks that provide resolution
  granularity of less than one second may choose a non-integer
  randomization value.  The delay before the next retransmission SHOULD
  be 8 seconds randomized by the value of a uniform number chosen from
  the range -1 to +1.  The retransmission delay SHOULD be doubled with
  subsequent retransmissions up to a maximum of 64 seconds.  The client
  MAY provide an indication of retransmission attempts to the user as
  an indication of the progress of the configuration process.
-/
/-- §4.1 randomized exponential backoff: individual draws stay within a
bounded jitter envelope `±jMax` (`0 < jMax < base`, `1000 ≤ base`) around
a geometrically growing mean (`base * (num/den)^k`, optionally capped at
`c ≥ 2 * base`), the finite sums follow that mean within one second and
strictly increase whenever the mean increases, and each stage varies
non-trivially over the 32-bit random input (at least `2^30` words differ
from any fixed delay). -/
def BackoffMust (pol : Backoff) : Prop :=
  ∃ (cap : Option Nat), ∃ base num den jMax,
    let mean := fun k =>
      let grown := base * num ^ k / den ^ k
      min grown (cap.getD grown)
    1000 ≤ base ∧ (∀ c, cap = some c → 2 * base ≤ c) ∧
    0 < den ∧ den < num ∧ 0 < jMax ∧ jMax < base ∧
    (∀ k w, mean k - jMax ≤ pol k w ∧ pol k w ≤ mean k + jMax) ∧
    (∀ k, backoffMass pol k ≤ mean k * 2 ^ 32 + 1000 * 2 ^ 32 ∧
      mean k * 2 ^ 32 ≤ backoffMass pol k + 1000 * 2 ^ 32) ∧
    (∀ k, mean k < mean (k + 1) → backoffMass pol k < backoffMass pol (k + 1)) ∧
    ∀ k d, 2 ^ 30 ≤ ((List.range (2 ^ 32)).filter (fun w => pol k (UInt32.ofNat w) != d)).length

/- RFC text (verbatim):
RFC 2131 4.1:
  The 'xid' field is used by the client to match incoming DHCP messages
  with pending requests.  A DHCP client MUST choose 'xid's in such a
  way as to minimize the chance of using an 'xid' identical to one used
  by another client. For example, a client may choose a different,
  random initial 'xid' each time the client is rebooted, and
  subsequently use sequential 'xid's until the next reboot.  Selecting
  a new 'xid' for each retransmission is an implementation decision.  A
  client may choose to reuse the same 'xid' or select a new 'xid' for
  each retransmitted message.
-/
/-- §4.1: 'xid's chosen "to minimize the chance of using an 'xid' identical
to one used by another client": a picked 'xid' is `xidOf` of a uniform
random word, and a one-to-one `xidOf` keeps it uniform over all 2^32
values. -/
def XidMapMust (xidOf : UInt32 → UInt32) : Prop :=
  ∀ a b, xidOf a = xidOf b → a = b

/- RFC text (verbatim):
RFC 2131 4.1:
  DHCP clients are responsible for all message retransmission.  The
  client MUST adopt a retransmission strategy that incorporates a
  randomized exponential backoff algorithm to determine the delay
  between retransmissions.  The delay between retransmissions SHOULD be
  chosen to allow sufficient time for replies from the server to be
  delivered based on the characteristics of the internetwork between
  the client and the server.  For example, in a 10Mb/sec Ethernet
  internetwork, the delay before the first retransmission SHOULD be 4
  seconds randomized by the value of a uniform random number chosen
  from the range -1 to +1.  Clients with clocks that provide resolution
  granularity of less than one second may choose a non-integer
  randomization value.  The delay before the next retransmission SHOULD
  be 8 seconds randomized by the value of a uniform number chosen from
  the range -1 to +1.  The retransmission delay SHOULD be doubled with
  subsequent retransmissions up to a maximum of 64 seconds.  The client
  MAY provide an indication of retransmission attempts to the user as
  an indication of the progress of the configuration process.

  The 'xid' field is used by the client to match incoming DHCP messages
  with pending requests.  A DHCP client MUST choose 'xid's in such a
  way as to minimize the chance of using an 'xid' identical to one used
  by another client. For example, a client may choose a different,
  random initial 'xid' each time the client is rebooted, and
  subsequently use sequential 'xid's until the next reboot.  Selecting
  a new 'xid' for each retransmission is an implementation decision.  A
  client may choose to reuse the same 'xid' or select a new 'xid' for
  each retransmitted message.
-/
/-- The randomness MUSTs on a client's strategy. -/
def ClientRandomMust (pol : Backoff) (xidOf : UInt32 → UInt32) : Prop :=
  BackoffMust pol ∧ XidMapMust xidOf

/- RFC text (verbatim):
  None: this definition states no RFC rule (trace record type).
-/
/-- One step of a client's run: state, event, next state, and the datagrams
sent. -/
structure ClientRunStep where
  s : ClientState
  e : ClientEvent
  s' : ClientState
  out : List (ClientSend × Message × Bytes × Dest)

/- RFC text (verbatim):
RFC 2131 4.1:
  DHCP clients are responsible for all message retransmission.  The
  client MUST adopt a retransmission strategy that incorporates a
  randomized exponential backoff algorithm to determine the delay
  between retransmissions.  The delay between retransmissions SHOULD be
  chosen to allow sufficient time for replies from the server to be
  delivered based on the characteristics of the internetwork between
  the client and the server.  For example, in a 10Mb/sec Ethernet
  internetwork, the delay before the first retransmission SHOULD be 4
  seconds randomized by the value of a uniform random number chosen
  from the range -1 to +1.  Clients with clocks that provide resolution
  granularity of less than one second may choose a non-integer
  randomization value.  The delay before the next retransmission SHOULD
  be 8 seconds randomized by the value of a uniform number chosen from
  the range -1 to +1.  The retransmission delay SHOULD be doubled with
  subsequent retransmissions up to a maximum of 64 seconds.  The client
  MAY provide an indication of retransmission attempts to the user as
  an indication of the progress of the configuration process.
-/
/-- Retransmission times before the next phase change or other send.
`ClientRetryDeadlineMust` additionally checks intervening observations
and ends an unanswered interval when a response arrives. -/
def retransmitTimes (rest : List ClientRunStep) : List Nat :=
  ((rest.takeWhile fun r =>
      r.e.isRetransmit || (r.s'.phase == r.s.phase && r.out.isEmpty)).filter
    (fun r => r.e.isRetransmit)).map (fun r => r.e.time)

/- RFC text (verbatim):
  None: this definition states no RFC rule (list helper).
-/
/-- The gaps between consecutive recorded times. -/
def gaps : List Nat → List Nat
  | a :: b :: rest => (b - a) :: gaps (b :: rest)
  | _ => []

/- RFC text (verbatim):
RFC 2131 4.4.1:
  The client begins in INIT state and forms a DHCPDISCOVER message.
  The client SHOULD wait a random time between one and ten seconds to
  desynchronize the use of DHCP at startup.  The client sets 'ciaddr'
  to 0x00000000.  The client MAY request specific parameters by
  including the 'parameter request list' option.  The client MAY
  suggest a network address and/or lease time by including the
  'requested IP address' and 'IP address lease time' options.  The
  client MUST include its hardware address in the 'chaddr' field, if
  necessary for delivery of DHCP reply messages.  The client MAY
  include a different unique identifier in the 'client identifier'
  option, as discussed in section 4.2.  If the client included a list
  of requested parameters in a DHCPDISCOVER message, it MUST include
  that list in all subsequent messages.

RFC 2131 4.4.2:
  The client begins in INIT-REBOOT state and sends a DHCPREQUEST
  message.  The client MUST insert its known network address as a
  'requested IP address' option in the DHCPREQUEST message.  The client
  may request specific configuration parameters by including the
  'parameter request list' option.  The client generates and records a
  random transaction identifier and inserts that identifier into the
  'xid' field.  The client records its own local time for later use in
  computing the lease expiration.  The client MUST NOT include a
  'server identifier' in the DHCPREQUEST message.  The client then
  broadcasts the DHCPREQUEST on the local hardware broadcast address to
  the 'DHCP server' UDP port.
-/
/-- A start or restart of the client (INIT, INIT-REBOOT, §4.4.3). -/
def ClientEvent.isStart : ClientEvent → Bool
  | .boot .. | .startInform .. | .begin .. => true
  | _ => false

/- RFC text (verbatim):
RFC 2131 4.1:
  The 'xid' field is used by the client to match incoming DHCP messages
  with pending requests.  A DHCP client MUST choose 'xid's in such a
  way as to minimize the chance of using an 'xid' identical to one used
  by another client. For example, a client may choose a different,
  random initial 'xid' each time the client is rebooted, and
  subsequently use sequential 'xid's until the next reboot.  Selecting
  a new 'xid' for each retransmission is an implementation decision.  A
  client may choose to reuse the same 'xid' or select a new 'xid' for
  each retransmitted message.

RFC 2131 4.4.1:
  Field      DHCPDISCOVER          DHCPREQUEST           DHCPDECLINE,
             DHCPINFORM                                  DHCPRELEASE
  -----      ------------          -----------           -----------
  'op'       BOOTREQUEST           BOOTREQUEST           BOOTREQUEST
  'htype'    (From "Assigned Numbers" RFC)
  'hlen'     (Hardware address length in octets)
  'hops'     0                     0                     0
  'xid'      selected by client    'xid' from server     selected by
                                   DHCPOFFER message     client
  'secs'     0 or seconds since    0 or seconds since    0
             DHCP process started  DHCP process started
  'flags'    Set 'BROADCAST'       Set 'BROADCAST'       0
             flag if client        flag if client
             requires broadcast    requires broadcast
             reply                 reply
  'ciaddr'   0 (DHCPDISCOVER)      0 or client's         0 (DHCPDECLINE)
             client's              network address       client's network
             network address       (BOUND/RENEW/REBIND)  address
             (DHCPINFORM)                                (DHCPRELEASE)
  'yiaddr'   0                     0                     0
  'siaddr'   0                     0                     0
  'giaddr'   0                     0                     0
  'chaddr'   client's hardware     client's hardware     client's hardware
             address               address               address
  'sname'    options, if           options, if           (unused)
             indicated in          indicated in
             'sname/file'          'sname/file'
             option; otherwise     option; otherwise
             unused                unused
  'file'     options, if           options, if           (unused)
             indicated in          indicated in
             'sname/file'          'sname/file'
             option; otherwise     option; otherwise
             unused                unused
  'options'  options               options               (unused)
-/
/-- Messages whose 'xid' the client picks: all but the first DHCPREQUEST
in SELECTING, which carries the DHCPOFFER's (§4.4.1, Table 5 "'xid' from
server"). A retransmission may pick another identifier (§4.1). -/
def ClientSend.picksXid : ClientSend → Bool
  | .requestSelecting _ _ _ retry => retry
  | _ => true

/- RFC text (verbatim):
RFC 2131 4.1:
  DHCP clients are responsible for all message retransmission.  The
  client MUST adopt a retransmission strategy that incorporates a
  randomized exponential backoff algorithm to determine the delay
  between retransmissions.  The delay between retransmissions SHOULD be
  chosen to allow sufficient time for replies from the server to be
  delivered based on the characteristics of the internetwork between
  the client and the server.  For example, in a 10Mb/sec Ethernet
  internetwork, the delay before the first retransmission SHOULD be 4
  seconds randomized by the value of a uniform random number chosen
  from the range -1 to +1.  Clients with clocks that provide resolution
  granularity of less than one second may choose a non-integer
  randomization value.  The delay before the next retransmission SHOULD
  be 8 seconds randomized by the value of a uniform number chosen from
  the range -1 to +1.  The retransmission delay SHOULD be doubled with
  subsequent retransmissions up to a maximum of 64 seconds.  The client
  MAY provide an indication of retransmission attempts to the user as
  an indication of the progress of the configuration process.
-/
/-- §3.1, §3.2 and §4.4.3: phases that can have an outstanding
initialization request. Whether one is still unanswered is determined by
`clientRetryContext`; retaining older offers does not answer a new send.
RENEWING and REBINDING use the separate §4.4.5 timer rules. A DHCPACK
whose address the client is checking (`checking`) has answered the request. -/
def ClientState.retryWaiting (s : ClientState) : Bool :=
  (s.phase == .selecting || s.phase == .requesting ||
    s.phase == .rebooting || s.phase == .informing) && s.checking.isNone

/- RFC text (verbatim):
RFC 2131 4.1:
  DHCP clients are responsible for all message retransmission.  The
  client MUST adopt a retransmission strategy that incorporates a
  randomized exponential backoff algorithm to determine the delay
  between retransmissions.  The delay between retransmissions SHOULD be
  chosen to allow sufficient time for replies from the server to be
  delivered based on the characteristics of the internetwork between
  the client and the server.  For example, in a 10Mb/sec Ethernet
  internetwork, the delay before the first retransmission SHOULD be 4
  seconds randomized by the value of a uniform random number chosen
  from the range -1 to +1.  Clients with clocks that provide resolution
  granularity of less than one second may choose a non-integer
  randomization value.  The delay before the next retransmission SHOULD
  be 8 seconds randomized by the value of a uniform number chosen from
  the range -1 to +1.  The retransmission delay SHOULD be doubled with
  subsequent retransmissions up to a maximum of 64 seconds.  The client
  MAY provide an indication of retransmission attempts to the user as
  an indication of the progress of the configuration process.
-/
/-- The outstanding unanswered exchange (§4.1): its initial send's run
index, the number of retries already sent, and its last send time.
Unrelated receives and collected offers in SELECTING preserve this
context until the client leaves the waiting phase or starts a new
exchange. -/
def clientRetryContext (pre : List ClientRunStep) : Option (Nat × Nat × Nat) :=
  pre.zipIdx.foldl (fun ctx entry =>
    let r := entry.1
    if !r.s'.retryWaiting then none
    else if r.out.isEmpty then ctx
    else if r.e.isRetransmit then
      match ctx with
      | some (start, count, _) => some (start, count + 1, r.e.time)
      | none => some (entry.2, 0, r.e.time)
    else some (entry.2, 0, r.e.time)) none

/- RFC text (verbatim):
RFC 2131 4.1:
  DHCP clients are responsible for all message retransmission.  The
  client MUST adopt a retransmission strategy that incorporates a
  randomized exponential backoff algorithm to determine the delay
  between retransmissions.  The delay between retransmissions SHOULD be
  chosen to allow sufficient time for replies from the server to be
  delivered based on the characteristics of the internetwork between
  the client and the server.  For example, in a 10Mb/sec Ethernet
  internetwork, the delay before the first retransmission SHOULD be 4
  seconds randomized by the value of a uniform random number chosen
  from the range -1 to +1.  Clients with clocks that provide resolution
  granularity of less than one second may choose a non-integer
  randomization value.  The delay before the next retransmission SHOULD
  be 8 seconds randomized by the value of a uniform number chosen from
  the range -1 to +1.  The retransmission delay SHOULD be doubled with
  subsequent retransmissions up to a maximum of 64 seconds.  The client
  MAY provide an indication of retransmission attempts to the user as
  an indication of the progress of the configuration process.
-/
/-- §4.1 and §3.1/§3.2 timeout behavior: unrelated incoming packets cannot
postpone the next randomized retransmission deadline. At the deadline the
client retries, obtains a response, restarts externally, or leaves the
waiting state. Ordinary give-up is a timeout decision, not an immediate
escape from the retransmission algorithm. No fixed retry count is imposed. -/
def ClientRetryDeadlineMust (src : RandomSource) (pol : Backoff)
    (pre : List ClientRunStep) (r : ClientRunStep) : Prop :=
  match clientRetryContext pre with
  | none => True
  | some (start, count, sentAt) =>
    let deadline := sentAt + pol count (src.jitter start count)
    r.s.retryWaiting = true →
      r.e.time ≤ deadline ∧
      (r.e.isRetransmit = true → deadline ≤ r.e.time) ∧
      (r.e = .giveUp r.e.time → deadline ≤ r.e.time) ∧
      (deadline ≤ r.e.time → r.e.isRetransmit = true ∨ r.e.isStart = true ∨
        r.s'.retryWaiting = false ∨ r.s'.phase ≠ r.s.phase ∨
        (r.s.phase = .selecting ∧ r.s.offers.length < r.s'.offers.length))

/- RFC text (verbatim):
RFC 2131 4.4.5:
  At time T1 the client moves to RENEWING state and sends (via unicast)
  a DHCPREQUEST message to the server to extend its lease.  The client
  sets the 'ciaddr' field in the DHCPREQUEST to its current network
  address. The client records the local time at which the DHCPREQUEST
  message is sent for computation of the lease expiration time.  The
  client MUST NOT include a 'server identifier' in the DHCPREQUEST
  message.

  If no DHCPACK arrives before time T2, the client moves to REBINDING
  state and sends (via broadcast) a DHCPREQUEST message to extend its
  lease.  The client sets the 'ciaddr' field in the DHCPREQUEST to its
  current network address.  The client MUST NOT include a 'server
  identifier' in the DHCPREQUEST message.

  If the lease expires before the client receives a DHCPACK, the client
  moves to INIT state, MUST immediately stop any other network
  processing and requests network initialization parameters as if the
  client were uninitialized.  If the client then receives a DHCPACK
  allocating that client its previous network address, the client
  SHOULD continue network processing.  If the client is given a new
  network address, it MUST NOT continue using the previous network
  address and SHOULD notify the local users of the problem.
-/
/-- §4.4.5 deadlines in a run: the next event may precede the pending
deadline, or occur at it; a deadline already past when the state was
entered is handled at that same time. Later observations therefore cannot
skip a pending renewal, rebinding or expiry deadline. -/
def ClientDeadlineMust (previousTime : Nat) (r : ClientRunStep) : Prop :=
  ∀ l, r.s.lease = some l →
    (∀ t, r.s.phase = .bound → l.t1 = some t → r.e.time ≤ max previousTime t) ∧
    (∀ t, r.s.phase = .renewing → l.t2 = some t → r.e.time ≤ max previousTime t) ∧
    (∀ t, r.s.usesAddress = true → l.expiry = some t → r.e.time ≤ max previousTime t)

/- RFC text (verbatim):
RFC 2131 4.1:
  The 'xid' field is used by the client to match incoming DHCP messages
  with pending requests.  A DHCP client MUST choose 'xid's in such a
  way as to minimize the chance of using an 'xid' identical to one used
  by another client. For example, a client may choose a different,
  random initial 'xid' each time the client is rebooted, and
  subsequently use sequential 'xid's until the next reboot.  Selecting
  a new 'xid' for each retransmission is an implementation decision.  A
  client may choose to reuse the same 'xid' or select a new 'xid' for
  each retransmitted message.
-/
/-- The last 'xid' the client picked since it last started, after the
steps `pre`. -/
def lastXid (pre : List ClientRunStep) : Option UInt32 :=
  pre.foldl
    (fun acc r =>
      (r.out.filter (fun x => x.1.picksXid)).foldl (fun _ x => some x.2.1.xid)
        (if r.e.isStart then none else acc))
    none

/- RFC text (verbatim):
RFC 2131 4.1:
  The 'xid' field is used by the client to match incoming DHCP messages
  with pending requests.  A DHCP client MUST choose 'xid's in such a
  way as to minimize the chance of using an 'xid' identical to one used
  by another client. For example, a client may choose a different,
  random initial 'xid' each time the client is rebooted, and
  subsequently use sequential 'xid's until the next reboot.  Selecting
  a new 'xid' for each retransmission is an implementation decision.  A
  client may choose to reuse the same 'xid' or select a new 'xid' for
  each retransmitted message.
-/
/-- §4.1 and §4.4.1 to §4.4.3 on the 'xid' of each message the client
picks one for, in a step with random word `w` and last picked 'xid'
`last`: a random 'xid' (`xidOf w`); or, after the first since the client
started, the next sequential one ("a different, random initial 'xid' each
time the client is rebooted, and subsequently use sequential 'xid's");
or, on a retransmission, the outstanding 'xid' ("A client may choose to
reuse the same 'xid' or select a new 'xid' for each retransmitted
message"). -/
def XidMust (xidOf : UInt32 → UInt32) (w : UInt32) (last : Option UInt32)
    (r : ClientRunStep) : Prop :=
  ∀ x ∈ r.out, x.1.picksXid = true →
    x.2.1.xid = xidOf w ∨
    (r.e.isStart = false ∧ ∃ p, last = some p ∧ x.2.1.xid = p + 1) ∨
    (r.e.isRetransmit = true ∧ x.2.1.xid = r.s.xid)

/- RFC text (verbatim):
RFC 2131 4.4.5:
  In both RENEWING and REBINDING states, if the client receives no
  response to its DHCPREQUEST message, the client SHOULD wait one-half
  of the remaining time until T2 (in RENEWING state) and one-half of
  the remaining lease time (in REBINDING state), down to a minimum of
  60 seconds, before retransmitting the DHCPREQUEST message.
-/
/-- A client run on random source `src`, with retransmission strategy `pol`
and 'xid' map `xidOf`, is correct (RFC 2131 Figure 5, §4.1, §4.4.5): each
step starts where the one before ended, each step is correct
(`ClientStepOk`), the messages sent over the run obey the rules across
messages (`ClientSessionMust`), event times do not go back, each picked
'xid' obeys `XidMust`, and the retransmissions of each message come at
the delays `pol` gives for the words drawn for them. Intervening unrelated
receives cannot skip the next retry deadline. A DHCPREQUEST in RENEWING or REBINDING is
excepted from the backoff: §4.4.5 gives those retransmissions their own
schedule ("wait one-half of the remaining time until T2 ... down to a
minimum of 60 seconds", `RenewWaitShould`). -/
def ClientRunOk (htype : UInt8) (hw : Bytes) (known : Option IPv4)
    (src : RandomSource) (pol : Backoff) (xidOf : UInt32 → UInt32)
    (run : List ClientRunStep) : Prop :=
  (∀ r, run.head? = some r → r.e.isStart = true ∧ r.s.lease = none ∧
    (r.s.phase = .init ∨ r.s.phase = .initReboot)) ∧
  (∀ i (h : i + 1 < run.length), run[i].s' = run[i + 1].s ∧
    ClientDeadlineMust run[i].e.time run[i + 1]) ∧
  (∀ r ∈ run, ClientStepOk htype hw known r.s r.e r.s' r.out) ∧
  ClientSessionMust (run.flatMap fun r => r.out.map fun x => x.2.1) ∧
  (∀ i (h : i + 1 < run.length), run[i].e.time ≤ run[i + 1].e.time) ∧
  (∀ i (h : i < run.length), XidMust xidOf (src.xid i) (lastXid (run.take i)) run[i]) ∧
  (∀ i (h : i < run.length), ClientRetryDeadlineMust src pol (run.take i) run[i])

/- RFC text (verbatim):
  None: this definition states no RFC rule (conjunction of `ClientRandomMust` and `ClientRunOk`, each quoted at its definition).
-/
/-- Trace correctness for a client with a retransmission strategy and
'xid' map (§4.1): each run produced on a source obeys that source and the
protocol rules. The source represents external random draws; uniformity,
independence and progress of an implementation are not established by a
predicate on its finite traces alone. -/
def ClientRunsOk (htype : UInt8) (hw : Bytes) (known : Option IPv4)
    (runs : RandomSource → List ClientRunStep → Prop) : Prop :=
  ∃ pol xidOf, ClientRandomMust pol xidOf ∧
    ∀ src run, runs src run → ClientRunOk htype hw known src pol xidOf run

/- RFC text (verbatim):
  None: this definition states no RFC rule (`ClientRunOk` from a fixed initial state, quoted at its definition).
-/
/-- A finite protocol prefix with the actual configured initial state,
fixed independently of the random source (§4.4.1 to §4.4.3). -/
def ClientPrefixOk (htype : UInt8) (hw : Bytes) (known : Option IPv4)
    (initial : ClientState) (src : RandomSource) (pol : Backoff)
    (xidOf : UInt32 → UInt32) (run : List ClientRunStep) : Prop :=
  (∀ r, run.head? = some r → r.s = initial) ∧
  ClientRunOk htype hw known src pol xidOf run

-- RFC text (verbatim):
-- RFC 2131 3.1:
--   5. The client receives the DHCPACK message with configuration
--      parameters.  The client SHOULD perform a final check on the
--      parameters (e.g., ARP for allocated network address), and notes the
--      duration of the lease specified in the DHCPACK message.  At this
--      point, the client is configured.  If the client detects that the
--      address is already in use (e.g., through the use of ARP), the
--      client MUST send a DHCPDECLINE message to the server and restarts
--      the configuration process.  The client SHOULD wait a minimum of ten
--      seconds before restarting the configuration process to avoid
--      excessive network traffic in case of looping.
--
--      If the client receives a DHCPNAK message, the client restarts the
--      configuration process.
--
--      The client times out and retransmits the DHCPREQUEST message if the
--      client receives neither a DHCPACK or a DHCPNAK message.  The client
--      retransmits the DHCPREQUEST according to the retransmission
--      algorithm in section 4.1.  The client should choose to retransmit
--      the DHCPREQUEST enough times to give adequate probability of
--      contacting the server without causing the client (and the user of
--      that client) to wait overly long before giving up; e.g., a client
--      retransmitting as described in section 4.1 might retransmit the
--      DHCPREQUEST message four times, for a total delay of 60 seconds,
--      before restarting the initialization procedure.  If the client
--      receives neither a DHCPACK or a DHCPNAK message after employing the
--      retransmission algorithm, the client reverts to INIT state and
--      restarts the initialization process.  The client SHOULD notify the
--      user that the initialization process has failed and is restarting.
--
--   6. The client may choose to relinquish its lease on a network address
--      by sending a DHCPRELEASE message to the server.
--
-- RFC 2131 3.2:
--       If the client detects that the IP address in the DHCPACK message
--       is already in use, the client MUST send a DHCPDECLINE message to the
--       server and restarts the configuration process by requesting a
--       new network address.  This action corresponds to the client
--       moving to the INIT state in the DHCP state diagram, which is
--       described in section 4.4.
--
--       If the client receives a DHCPNAK message, it cannot reuse its
--       remembered network address.  It must instead request a new
--       address by restarting the configuration process, this time
--       using the (non-abbreviated) procedure described in section
--       3.1.  This action also corresponds to the client moving to
--       the INIT state in the DHCP state diagram.
--
-- RFC 2131 4.4.5:
--   If the lease expires before the client receives a DHCPACK, the client
--   moves to INIT state, MUST immediately stop any other network
--   processing and requests network initialization parameters as if the
--   client were uninitialized.
--
-- RFC 2131 4.4:
--    --------                               -------
--   |        | +-------------------------->|       |<-------------------+
--   | INIT-  | |     +-------------------->| INIT  |                    |
--   | REBOOT |DHCPNAK/         +---------->|       |<---+               |
--   |        |Restart|         |            -------     |               |
--    --------  |  DHCPNAK/     |               |                        |
--       |      Discard offer   |      -/Send DHCPDISCOVER               |
--   -/Send DHCPREQUEST         |               |                        |
--       |      |     |      DHCPACK            v        |               |
--    -----------     |   (not accept.)/   -----------   |               |
--   |           |    |  Send DHCPDECLINE |           |                  |
--   | REBOOTING |    |         |         | SELECTING |<----+            |
--   |           |    |        /          |           |     |DHCPOFFER/  |
--    -----------     |       /            -----------   |  |Collect     |
--       |            |      /                  |   |       |  replies   |
--   DHCPACK/         |     /  +----------------+   +-------+            |
--   Record lease, set|    |   v   Select offer/                         |
--   timers T1, T2   ------------  send DHCPREQUEST      |               |
--       |   +----->|            |             DHCPNAK, Lease expired/   |
--       |   |      | REQUESTING |                  Halt network         |
--       DHCPOFFER/ |            |                       |               |
--       Discard     ------------                        |               |
--       |   |        |        |                   -----------           |
--       |   +--------+     DHCPACK/              |           |          |
--       |              Record lease, set    -----| REBINDING |          |
--       |                timers T1, T2     /     |           |          |
--       |                     |        DHCPACK/   -----------           |
--       |                     v     Record lease, set   ^               |
--       +----------------> -------      /timers T1,T2   |               |
--                  +----->|       |<---+                |               |
--                  |      | BOUND |<---+                |               |
--     DHCPOFFER, DHCPACK, |       |    |            T2 expires/   DHCPNAK/
--      DHCPNAK/Discard     -------     |             Broadcast  Halt network
--                  |       | |         |            DHCPREQUEST         |
--                  +-------+ |        DHCPACK/          |               |
--                       T1 expires/   Record lease, set |               |
--                    Send DHCPREQUEST timers T1, T2     |               |
--                    to leasing server |                |               |
--                            |   ----------             |               |
--                            |  |          |------------+               |
--                            +->| RENEWING |                            |
--                               |          |----------------------------+
--                                ----------
--             Figure 5:  State-transition diagram for DHCP clients
/-- RFC 2131 §3.1 step 5, §3.2 step 3, §4.4.5 and Figure 5: a client that
falls back to INIT restarts. After an address conflict (DHCPDECLINE sent), a
DHCPNAK, an expired lease, or an ACK for an expired lease, it "restarts the
configuration process by requesting a new network address" with the full
procedure, "as if the client were uninitialized": a later start with no
remembered lease (`ClientStep.discover`). After retransmissions go
unanswered it "reverts to INIT state and restarts the initialization
process": a later start. A client that released its lease (§3.1 step 6,
"The client may choose to relinquish its lease") is not required to
restart. The RFC gives no bound on when the restart comes, only that it
comes ("The client SHOULD wait a minimum of ten seconds",
`DeclineRestartShould`), so the rule is stated over an infinite run. -/
def ClientRestartMust (run : Nat → ClientRunStep) : Prop :=
  ∀ i, (run i).s.phase ≠ .init → (run i).s'.phase = .init → (∀ t, (run i).e ≠ .release t) →
    ∃ j, i < j ∧ ∃ rl t, (run j).e = .boot rl t ∧ ((∀ t', (run i).e ≠ .giveUp t') → rl = none)

/- RFC text (verbatim):
  None: this definition states no RFC rule (conjunction of `ClientRunOk` on every finite prefix and `ClientRestartMust`, each quoted at its definition).
-/
/-- An infinite client run is correct: each finite prefix is a correct run
(`ClientRunOk`), and the client restarts after falling back to INIT
(`ClientRestartMust`). -/
def ClientLiveRunOk (htype : UInt8) (hw : Bytes) (known : Option IPv4)
    (src : RandomSource) (pol : Backoff) (xidOf : UInt32 → UInt32)
    (run : Nat → ClientRunStep) : Prop :=
  (∀ n, ClientRunOk htype hw known src pol xidOf ((List.range n).map run)) ∧
    ClientRestartMust run

-- RFC text (verbatim):
-- RFC 2131 4.4:
--   Figure 5 gives a state-transition diagram for a DHCP client.  A
--   client can receive the following messages from a server:
--
--   o DHCPOFFER
--
--   o DHCPACK
--
--   o DHCPNAK
--
--   The DHCPINFORM message is not shown in figure 5.  A client simply
--   sends the DHCPINFORM and waits for DHCPACK messages.  Once the client
--   has selected its parameters, it has completed the configuration
--   process.
--
--   Table 5 gives the use of the fields and options in a DHCP message by
--   a client.  The remainder of this section describes the action of the
--   DHCP client for each possible incoming message.  The description in
--   the following section corresponds to the full configuration procedure
--   previously described in section 3.1, and the text in the subsequent
--   section corresponds to the abbreviated configuration procedure
--   described in section 3.2.
--
--    --------                               -------
--   |        | +-------------------------->|       |<-------------------+
--   | INIT-  | |     +-------------------->| INIT  |                    |
--   | REBOOT |DHCPNAK/         +---------->|       |<---+               |
--   |        |Restart|         |            -------     |               |
--    --------  |  DHCPNAK/     |               |                        |
--       |      Discard offer   |      -/Send DHCPDISCOVER               |
--   -/Send DHCPREQUEST         |               |                        |
--       |      |     |      DHCPACK            v        |               |
--    -----------     |   (not accept.)/   -----------   |               |
--   |           |    |  Send DHCPDECLINE |           |                  |
--   | REBOOTING |    |         |         | SELECTING |<----+            |
--   |           |    |        /          |           |     |DHCPOFFER/  |
--    -----------     |       /            -----------   |  |Collect     |
--       |            |      /                  |   |       |  replies   |
--   DHCPACK/         |     /  +----------------+   +-------+            |
--   Record lease, set|    |   v   Select offer/                         |
--   timers T1, T2   ------------  send DHCPREQUEST      |               |
--       |   +----->|            |             DHCPNAK, Lease expired/   |
--       |   |      | REQUESTING |                  Halt network         |
--       DHCPOFFER/ |            |                       |               |
--       Discard     ------------                        |               |
--       |   |        |        |                   -----------           |
--       |   +--------+     DHCPACK/              |           |          |
--       |              Record lease, set    -----| REBINDING |          |
--       |                timers T1, T2     /     |           |          |
--       |                     |        DHCPACK/   -----------           |
--       |                     v     Record lease, set   ^               |
--       +----------------> -------      /timers T1,T2   |               |
--                  +----->|       |<---+                |               |
--                  |      | BOUND |<---+                |               |
--     DHCPOFFER, DHCPACK, |       |    |            T2 expires/   DHCPNAK/
--      DHCPNAK/Discard     -------     |             Broadcast  Halt network
--                  |       | |         |            DHCPREQUEST         |
--                  +-------+ |        DHCPACK/          |               |
--                       T1 expires/   Record lease, set |               |
--                    Send DHCPREQUEST timers T1, T2     |               |
--                    to leasing server |                |               |
--                            |   ----------             |               |
--                            |  |          |------------+               |
--                            +->| RENEWING |                            |
--                               |          |----------------------------+
--                                ----------
--             Figure 5:  State-transition diagram for DHCP clients
/-- A total event-driven client implementation (§4.4): on every valid
history and every enabled event, it returns a valid next step. The initial
configuration is fixed for all random sources. Unlike a predicate selecting
arbitrary traces, this function cannot suppress an enabled invocation or
omit a random source. The event source supplies receives and timer events;
`ClientDeadlineMust` bounds when the next observation can occur. This is
total event response, not a claim about fairness of an infinite scheduler. -/
def ClientImplOk (htype : UInt8) (hw : Bytes) (known : Option IPv4)
    (initial : ClientState)
    (step : RandomSource → List ClientRunStep → ClientEvent → ClientRunStep) : Prop :=
  initial.lease = none ∧ (initial.phase = .init ∨ initial.phase = .initReboot) ∧
  ∃ pol xidOf, ClientRandomMust pol xidOf ∧
    (∀ src, ∃ r, ClientPrefixOk htype hw known initial src pol xidOf [r]) ∧
    ∀ src pre e, ClientPrefixOk htype hw known initial src pol xidOf pre →
      (∃ r, r.e = e ∧ ClientPrefixOk htype hw known initial src pol xidOf (pre ++ [r])) →
      let r := step src pre e
      r.e = e ∧ r.s = ((pre.getLast?).map (·.s')).getD initial ∧
        ClientPrefixOk htype hw known initial src pol xidOf (pre ++ [r])

/- RFC text (verbatim):
RFC 2131 3.1:
  5. The client receives the DHCPACK message with configuration
     parameters.  The client SHOULD perform a final check on the
     parameters (e.g., ARP for allocated network address), and notes the
     duration of the lease specified in the DHCPACK message.  At this
     point, the client is configured.  If the client detects that the
     address is already in use (e.g., through the use of ARP), the
     client MUST send a DHCPDECLINE message to the server and restarts
     the configuration process.  The client SHOULD wait a minimum of ten
     seconds before restarting the configuration process to avoid
     excessive network traffic in case of looping.
-/
/-- §3.1 step 5: after sending a DHCPDECLINE, "The client SHOULD wait a
minimum of ten seconds before restarting the configuration process". -/
def DeclineRestartShould (declineAt restartAt : Nat) : Prop :=
  declineAt + 10000 ≤ restartAt

/- RFC text (verbatim):
RFC 2131 4.4.1:
  The client begins in INIT state and forms a DHCPDISCOVER message.
  The client SHOULD wait a random time between one and ten seconds to
  desynchronize the use of DHCP at startup.  The client sets 'ciaddr'
  to 0x00000000.  The client MAY request specific parameters by
  including the 'parameter request list' option.  The client MAY
  suggest a network address and/or lease time by including the
  'requested IP address' and 'IP address lease time' options.  The
  client MUST include its hardware address in the 'chaddr' field, if
  necessary for delivery of DHCP reply messages.  The client MAY
  include a different unique identifier in the 'client identifier'
  option, as discussed in section 4.2.  If the client included a list
  of requested parameters in a DHCPDISCOVER message, it MUST include
  that list in all subsequent messages.
-/
/-- §4.4.1: "The client SHOULD wait a random time between one and ten
seconds to desynchronize the use of DHCP at startup": the first
DHCPDISCOVER goes out between 1 and 10 seconds after the start. -/
def StartDelayShould (startAt firstDiscoverAt : Nat) : Prop :=
  startAt + 1000 ≤ firstDiscoverAt ∧ firstDiscoverAt ≤ startAt + 10000

/- RFC text (verbatim):
RFC 2131 4.4.3:
  If the client does not receive a DHCPACK within a reasonable period
  of time (60 seconds or 4 tries if using timeout suggested in section
  4.1), then it SHOULD display a message informing the user of the
  problem, and then SHOULD begin network processing using suitable
  defaults as per Appendix A.
-/
/-- §4.4.3: "If the client does not receive a DHCPACK within a reasonable
period of time (60 seconds or 4 tries if using timeout suggested in
section 4.1), then it ... SHOULD begin network processing using suitable
defaults": once this holds for the DHCPINFORM first sent at `sentAt` and
sent `tries` times, the client SHOULD take `ClientStep.informGiveUp`. -/
def InformGiveUpDue (sentAt now tries : Nat) : Prop :=
  sentAt + 60000 ≤ now ∨ 4 ≤ tries

/- RFC text (verbatim):
RFC 2131 3.1:
  5. The client receives the DHCPACK message with configuration
     parameters.  The client SHOULD perform a final check on the
     parameters (e.g., ARP for allocated network address), and notes the
     duration of the lease specified in the DHCPACK message.  At this
     point, the client is configured.  If the client detects that the
     address is already in use (e.g., through the use of ARP), the
     client MUST send a DHCPDECLINE message to the server and restarts
     the configuration process.  The client SHOULD wait a minimum of ten
     seconds before restarting the configuration process to avoid
     excessive network traffic in case of looping.

RFC 2131 4.4.1:
  If the parameters are acceptable, the client records the address of
  the server that supplied the parameters from the 'server identifier'
  field and sends that address in the 'server identifier' field of a
  DHCPREQUEST broadcast message.  Once the DHCPACK message from the
  server arrives, the client is initialized and moves to BOUND state.
  The DHCPREQUEST message contains the same 'xid' as the DHCPOFFER
  message.  The client records the lease expiration time as the sum of
  the time at which the original request was sent and the duration of
  the lease from the DHCPACK message.    The client SHOULD perform a
  check on the suggested address to ensure that the address is not
  already in use.  For example, if the client is on a network that
  supports ARP, the client may issue an ARP request for the suggested
  request.  When broadcasting an ARP request for the suggested address,
  the client must fill in its own hardware address as the sender's
  hardware address, and 0 as the sender's IP address, to avoid
  confusing ARP caches in other hosts on the same subnet.  If the
  network address appears to be in use, the client MUST send a
  DHCPDECLINE message to the server. The client SHOULD broadcast an ARP
  reply to announce the client's new IP address and clear any outdated
  ARP cache entries in hosts on the client's subnet.
-/
/-- §3.1 step 5: "The client SHOULD perform a final check on the
parameters (e.g., ARP for allocated network address)"; §4.4.1: "The client
SHOULD perform a check on the suggested address to ensure that the address
is not already in use." `checked a`: the client has probed `a` since the
DHCPACK arrived. A client that takes a lease from REQUESTING or REBOOTING
has checked its address (the `inUse` input of `ClientEvent.recv` is that
check's result; `ClientArpProbeMust` says how an ARP probe is filled in). -/
def ClientCheckShould (checked : IPv4 → Prop) (s : ClientState) (e : ClientEvent)
    (s' : ClientState) : Prop :=
  ∀ m u now l, e = .recv m u now → (s.phase = .requesting ∨ s.phase = .rebooting) →
    s'.phase = .bound → s'.lease = some l → checked l.addr

/- RFC text (verbatim):
RFC 2131 4.4.1:
  If the parameters are acceptable, the client records the address of
  the server that supplied the parameters from the 'server identifier'
  field and sends that address in the 'server identifier' field of a
  DHCPREQUEST broadcast message.  Once the DHCPACK message from the
  server arrives, the client is initialized and moves to BOUND state.
  The DHCPREQUEST message contains the same 'xid' as the DHCPOFFER
  message.  The client records the lease expiration time as the sum of
  the time at which the original request was sent and the duration of
  the lease from the DHCPACK message.    The client SHOULD perform a
  check on the suggested address to ensure that the address is not
  already in use.  For example, if the client is on a network that
  supports ARP, the client may issue an ARP request for the suggested
  request.  When broadcasting an ARP request for the suggested address,
  the client must fill in its own hardware address as the sender's
  hardware address, and 0 as the sender's IP address, to avoid
  confusing ARP caches in other hosts on the same subnet.  If the
  network address appears to be in use, the client MUST send a
  DHCPDECLINE message to the server. The client SHOULD broadcast an ARP
  reply to announce the client's new IP address and clear any outdated
  ARP cache entries in hosts on the client's subnet.
-/
/-- §4.4.1: "The client SHOULD broadcast an ARP reply to announce the
client's new IP address and clear any outdated ARP cache entries in hosts
on the client's subnet." `announced a`: the step broadcasts that ARP reply
for `a`. -/
def ClientAnnounceShould (announced : IPv4 → Prop) (s : ClientState) (e : ClientEvent)
    (s' : ClientState) : Prop :=
  ∀ m u now l, e = .recv m u now → (s.phase = .requesting ∨ s.phase = .rebooting) →
    s'.phase = .bound → s'.lease = some l → announced l.addr

/- RFC text (verbatim):
RFC 2131 3.1:
  2. Each server may respond with a DHCPOFFER message that includes an
     available network address in the 'yiaddr' field (and other
     configuration parameters in DHCP options).  Servers need not
     reserve the offered network address, although the protocol will
     work more efficiently if the server avoids allocating the offered
     network address to another client.  When allocating a new address,
     servers SHOULD check that the offered network address is not
     already in use; e.g., the server may probe the offered address
     with an ICMP Echo Request.  Servers SHOULD be implemented so that
     network administrators MAY choose to disable probes of newly
     allocated addresses.  The server transmits the DHCPOFFER message
     to the client, using the BOOTP relay agent if necessary.
-/
/-- §3.1 step 2: "When allocating a new address, servers SHOULD check that
the offered network address is not already in use; e.g., the server may
probe the offered address with an ICMP Echo Request. Servers SHOULD be
implemented so that network administrators MAY choose to disable probes of
newly allocated addresses." `probesEnabled` is the administrator's choice
and `probedFree a` says the server's probe of `a` found it not in use. A
new address is one that is not the client's current address. -/
def OfferProbeShould (cfg : ServerConfig) (db : ServerDb) (now : Nat) (rxIface : IPv4)
    (probesEnabled : Bool) (probedFree : IPv4 → Prop)
    (req : Message) (reply : Option (ServerSend × Message)) : Prop :=
  ∀ m, reply = some (.offer req, m) → probesEnabled = true →
    (∀ b, db.active now (cfg.key req rxIface) = some b → b.addr ≠ m.yiaddr) →
    probedFree m.yiaddr

/- RFC text (verbatim):
RFC 2131 3.1:
  4. The servers receive the DHCPREQUEST broadcast from the client.
     Those servers not selected by the DHCPREQUEST message use the
     message as notification that the client has declined that server's
     offer.  The server selected in the DHCPREQUEST message commits the
     binding for the client to persistent storage and responds with a
     DHCPACK message containing the configuration parameters for the
     requesting client.  The combination of 'client identifier' or
     'chaddr' and assigned network address constitute a unique
     identifier for the client's lease and are used by both the client
     and server to identify a lease referred to in any DHCP messages.
     Any configuration parameters in the DHCPACK message SHOULD NOT
     conflict with those in the earlier DHCPOFFER message to which the
     client is responding.  The server SHOULD NOT check the offered
     network address at this point. The 'yiaddr' field in the DHCPACK
     messages is filled in with the selected network address.

RFC 2131 3.2:
  2. Servers with knowledge of the client's configuration parameters
     respond with a DHCPACK message to the client.  Servers SHOULD NOT
     check that the client's network address is already in use; the
     client may respond to ICMP Echo Request messages at this point.
-/
/-- §3.1 step 4, on the DHCPREQUEST that selects the server: "The server
SHOULD NOT check the offered network address at this point." §3.2 step 2,
on the DHCPREQUEST from INIT-REBOOT: "Servers SHOULD NOT check that the
client's network address is already in use; the client may respond to ICMP
Echo Request messages at this point." `probed a`: the server probes `a`
while handling `req`. -/
def RequestProbeShould (probed : IPv4 → Prop) (req : Message) : Prop :=
  req.msgType = some .request → ∀ a, req.requestAddr = some a → ¬ probed a

/- RFC text (verbatim):
RFC 2131 4.3.3:
  If the server receives a DHCPDECLINE message, the client has
  discovered through some other means that the suggested network
  address is already in use.  The server MUST mark the network address
  as not available and SHOULD notify the local system administrator of
  a possible configuration problem.
-/
/-- §4.3.3, on a DHCPDECLINE: the server "SHOULD notify the local system
administrator of a possible configuration problem". `notified a`: the
server reports the declined address `a` to the administrator. -/
def DeclineNoticeShould (notified : IPv4 → Prop) (req : Message) : Prop :=
  req.op = .bootRequest → req.msgType = some .decline →
    ∀ a, req.requestedIp = some a → notified a

/- RFC text (verbatim):
RFC 2131 3.1:
  A server MAY choose to mark addresses offered to clients in
  DHCPOFFER messages as unavailable.  The server SHOULD mark an
  address offered to a client in a DHCPOFFER message as available if
  the server receives no DHCPREQUEST message from that client.

RFC 2131 4.3.2:
  Note that the client may choose to collect several DHCPOFFER
  messages and select the "best" offer.  The client indicates its
  selection by identifying the offering server in the DHCPREQUEST
  message.  If the client receives no acceptable offers, the client
  may choose to try another DHCPDISCOVER message.  Therefore, the
  servers may not receive a specific DHCPREQUEST from which they can
  decide whether or not the client has accepted the offer.  Because
  the servers have not committed any network address assignments on
  the basis of a DHCPOFFER, servers are free to reuse offered
  network addresses in response to subsequent requests.  As an
  implementation detail, servers SHOULD NOT reuse offered addresses
  and may use an implementation-specific timeout mechanism to decide
  when to reuse an offered address.
-/
/-- §3.1 step 2: "The server SHOULD mark an address offered to a client in a
DHCPOFFER message as available if the server receives no DHCPREQUEST
message from that client." When is the server's: it "may use an
implementation-specific timeout mechanism to decide when to reuse an
offered address" (§4.3.2). `timedOut a`: that timeout has run for the
offer of `a` with no DHCPREQUEST from the client it was offered to. After
the step the address is no longer on record as offered, so it is
available again (`ServerStepShould` keeps an address on record as offered
to one client from being offered to another). -/
def OfferReclaimShould (timedOut : IPv4 → Prop) (db' : ServerDb) : Prop :=
  ∀ a, timedOut a → db'.offered a = none

/- RFC text (verbatim):
RFC 2131 3.2:
  Figure 4: Timeline diagram of messages exchanged between DHCP
            client and servers when reusing a previously allocated
            network address
   If the client's request is invalid (e.g., the client has moved
   to a new subnet), servers SHOULD respond with a DHCPNAK message to
   the client. Servers SHOULD NOT respond if their information is not
   guaranteed to be accurate.  For example, a server that identifies a
   request for an expired binding that is owned by another server SHOULD
   NOT respond with a DHCPNAK unless the servers are using an explicit
   mechanism to maintain coherency among the servers.
-/
/-- §3.2 step 2: "Servers SHOULD NOT respond if their information is not
guaranteed to be accurate. For example, a server that identifies a request
for an expired binding that is owned by another server SHOULD NOT respond
with a DHCPNAK unless the servers are using an explicit mechanism to
maintain coherency among the servers." The paragraph's first sentence, the
DHCPNAK to an invalid request, is in `ServerStepShould`. The rule is on
the DHCPREQUEST of §3.2, which reuses a previously allocated address and
carries no 'server identifier'. `accurate k`: the server's information
about client `k` is guaranteed accurate (an explicit coherency mechanism
among the servers makes it so). -/
def ServerAccuracyShould (cfg : ServerConfig) (accurate : ClientKey → Prop) (rxIface : IPv4)
    (req : Message) (reply : Option (ServerSend × Message)) : Prop :=
  req.op = .bootRequest → req.msgType = some .request → req.has 54 = false →
    ¬ accurate (cfg.key req rxIface) → reply = none

/- RFC text (verbatim):
RFC 2131 2:
  In the case of a client using DHCP for initial configuration (before
  the client's TCP/IP software has been completely configured), DHCP
  requires creative use of the client's TCP/IP software and liberal
  interpretation of RFC 1122.  The TCP/IP software SHOULD accept and
  forward to the IP layer any IP packets delivered to the client's
  hardware address before the IP address is configured; DHCP servers
  and BOOTP relay agents may not be able to deliver DHCP messages to
  clients that cannot accept hardware unicast datagrams before the
  TCP/IP software is configured.
-/
/-- §2: "The TCP/IP software SHOULD accept and forward to the IP layer any
IP packets delivered to the client's hardware address before the IP
address is configured". `delivered p`: packet `p` reached the client's
hardware address before its IP address is configured; `forwarded p`: the
client's TCP/IP software handed `p` to the IP layer. -/
def UnconfiguredReceiveShould {π : Type} (delivered forwarded : π → Prop) : Prop :=
  ∀ p, delivered p → forwarded p

/- RFC text (verbatim):
RFC 2131 3.1:
  The client times out and retransmits the DHCPREQUEST message if the
  client receives neither a DHCPACK or a DHCPNAK message.  The client
  retransmits the DHCPREQUEST according to the retransmission
  algorithm in section 4.1.  The client should choose to retransmit
  the DHCPREQUEST enough times to give adequate probability of
  contacting the server without causing the client (and the user of
  that client) to wait overly long before giving up; e.g., a client
  retransmitting as described in section 4.1 might retransmit the
  DHCPREQUEST message four times, for a total delay of 60 seconds,
  before restarting the initialization procedure.  If the client
  receives neither a DHCPACK or a DHCPNAK message after employing the
  retransmission algorithm, the client reverts to INIT state and
  restarts the initialization process.  The client SHOULD notify the
  user that the initialization process has failed and is restarting.
-/
/-- §3.1 step 5: "If the client receives neither a DHCPACK or a DHCPNAK
message after employing the retransmission algorithm, the client reverts
to INIT state and restarts the initialization process. The client SHOULD
notify the user that the initialization process has failed and is
restarting." `notified`: the step tells the user. -/
def RestartNoticeShould (notified : Prop) (s : ClientState) (e : ClientEvent)
    (s' : ClientState) : Prop :=
  ∀ now, e = .giveUp now → s.phase = .requesting → s'.phase = .init → notified

/- RFC text (verbatim):
RFC 2131 3.1:
  4. The servers receive the DHCPREQUEST broadcast from the client.
     Those servers not selected by the DHCPREQUEST message use the
     message as notification that the client has declined that server's
     offer.  The server selected in the DHCPREQUEST message commits the
     binding for the client to persistent storage and responds with a
     DHCPACK message containing the configuration parameters for the
     requesting client.  The combination of 'client identifier' or
     'chaddr' and assigned network address constitute a unique
     identifier for the client's lease and are used by both the client
     and server to identify a lease referred to in any DHCP messages.
     Any configuration parameters in the DHCPACK message SHOULD NOT
     conflict with those in the earlier DHCPOFFER message to which the
     client is responding.  The server SHOULD NOT check the offered
     network address at this point. The 'yiaddr' field in the DHCPACK
     messages is filled in with the selected network address.

RFC 2131 4.3.2:
  Any configuration parameters in the DHCPACK message SHOULD NOT
  conflict with those in the earlier DHCPOFFER message to which the
  client is responding.  The client SHOULD use the parameters in the
  DHCPACK message for configuration.
-/
/-- §4.3.2: "The client SHOULD use the parameters in the DHCPACK message
for configuration." `configuredWith m`: the client configures itself with
the parameters of DHCPACK `m`. The rule applies to a step that takes a
lease from a DHCPACK (`ClientStep.ackBound`, `ClientStep.reacquire`). -/
def AckParametersShould (configuredWith : Message → Prop) (s : ClientState) (e : ClientEvent)
    (s' : ClientState) : Prop :=
  ∀ m now, e = .recv m false now → s'.phase = .bound → s.phase ≠ .bound → s'.lease ≠ none →
    m.msgType = some .ack → configuredWith m

/- RFC text (verbatim):
RFC 2131 3.6:
  A client with multiple network interfaces must use DHCP through each
  interface independently to obtain configuration information
  parameters for those separate interfaces.
-/
/-- §3.6: "A client with multiple network interfaces must use DHCP through
each interface independently to obtain configuration information
parameters for those separate interfaces." A host with interfaces `ι`
runs one client per interface, with that interface's hardware type and
address, each a client of `ClientImplOk`. Each client's step sees only its
own run, so no interface's configuration depends on another's. -/
def InterfacesMust {ι : Type} (htype : ι → UInt8) (hw : ι → Bytes) (known : ι → Option IPv4)
    (initial : ι → ClientState)
    (step : ι → RandomSource → List ClientRunStep → ClientEvent → ClientRunStep) : Prop :=
  ∀ i, ClientImplOk (htype i) (hw i) (known i) (initial i) (step i)

/- RFC text (verbatim):
RFC 2131 3.7:
  A client SHOULD use DHCP to reacquire or verify its IP address and
  network parameters whenever the local network parameters may have
  changed; e.g., at system boot time or after a disconnection from the
  local network, as the local network configuration may change without
  the client's or user's knowledge.
-/
/-- §3.7: "A client SHOULD use DHCP to reacquire or verify its IP address
and network parameters whenever the local network parameters may have
changed; e.g., at system boot time or after a disconnection from the local
network, as the local network configuration may change without the
client's or user's knowledge." `changed t`: at time `t` the local network
parameters may have changed. A later step of the run starts DHCP again
(INIT, INIT-REBOOT or DHCPINFORM, `ClientEvent.isStart`). -/
def ReacquireShould (changed : Nat → Prop) (run : List ClientRunStep) : Prop :=
  ∀ t, changed t → ∃ r ∈ run, t ≤ r.e.time ∧ r.e.isStart = true

namespace Examples

-- RFC 2131 section 4.1: the Ethernet example's jitter intervals and cap.
example : BackoffShould 0 3000 ∧ BackoffShould 0 4000 ∧ BackoffShould 0 5000 := by
  unfold BackoffShould; decide
example : BackoffShould 1 7000 ∧ BackoffShould 1 8000 ∧ BackoffShould 1 9000 := by
  unfold BackoffShould; decide
example : BackoffShould 4 64000 ∧ BackoffShould 5 64000 := by
  unfold BackoffShould; decide
example : ¬ BackoffShould 0 2000 ∧ ¬ BackoffShould 1 10000 := by
  unfold BackoffShould; decide

/- RFC text (verbatim):
  None: this definition states no RFC rule (test value).
-/
private def initial : ClientState := {
  phase := .init
  xid := 0
  sentAt := 0
  processStartedAt := 0
  discoverSecs := 0
  discoverDst := limitedBroadcast
  offers := []
  chosen := none
  lease := none
  remembered := none
  informAddr := none
  unicastLeft := 0
  lastDst := limitedBroadcast
  broadcastTried := false
  clientId := none
  htype := 1
  hw := [2, 0, 0, 0, 0, 1]
  noReuse := [] }

/- RFC text (verbatim):
  None: this definition states no RFC rule (test value).
-/
private def started : ClientState :=
  { initial with phase := .selecting, xid := 0x12345678, broadcastTried := true }

/- RFC text (verbatim):
  None: this definition states no RFC rule (test value).
-/
private def broadcastDest : Dest :=
  ⟨some 0, limitedBroadcast, 67, true, none, 20⟩

/- RFC text (verbatim):
  None: this definition states no RFC rule (test value).
-/
private def discoveryRun : List ClientRunStep := [{
  s := initial
  e := .boot none 0
  s' := started
  out := [(.discover limitedBroadcast, discoverMessage, discover, broadcastDest)] }]

private theorem discoverConforms : Conforms discover discoverMessage :=
  conforms_of_check (by decide +kernel)

private theorem discoveryStep : ClientStepOk 1 [2, 0, 0, 0, 0, 1] none
    initial (.boot none 0) started
    [(.discover limitedBroadcast, discoverMessage, discover, broadcastDest)] := by
  refine ⟨ClientStep.discover initial 0 limitedBroadcast 0 discoverMessage, ⟨rfl, rfl⟩,
    ?_, ?_, ?_⟩
  · simp [ClientExpiryMust, ClientState.usesAddress, initial]
  · simp [ClientTimersMust, initial]
  · intro x hx
    simp only [List.mem_singleton] at hx
    subst x
    refine ⟨?_, discoverConforms, ?_, ?_, rfl, ?_, Or.inl rfl⟩
    · unfold ClientSendMust
      refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, trivial⟩
      · decide +kernel
      · intro c
        unfold clientOptionRule Req.mustHold
        split <;> decide +revert +kernel
    · simp [ClientDestOk, broadcastDest, serverPort]
    · unfold DatagramSizeOk
      decide +kernel
    · intro; rfl

example : ClientRunOk 1 [2, 0, 0, 0, 0, 1] none
    ⟨fun _ => 0x12345678, fun _ _ => 0⟩ (fun _ _ => 4000) id discoveryRun := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [discoveryRun, initial, ClientEvent.isStart]
  · simp [discoveryRun]
  · simpa only [discoveryRun, List.mem_singleton, forall_eq] using discoveryStep
  · intro i j hij hi hj
    have : i = 0 := by simpa [discoveryRun] using hi
    have : j = 0 := by simpa [discoveryRun] using hj
    omega
  · simp [discoveryRun]
  · intro i hi
    have : i = 0 := by simpa [discoveryRun] using hi
    subst i
    simp [XidMust, discoveryRun, discoverMessage, initial]
  · intro i hi
    have : i = 0 := by simpa [discoveryRun] using hi
    subst i
    trivial

-- The same named run with its initial state incorrectly marked BOUND
-- violates the run contract before it can authorize any address use.
/- RFC text (verbatim):
  None: this definition states no RFC rule (test value).
-/
private def badDiscoveryRun : List ClientRunStep :=
  discoveryRun.map (fun step => { step with s := { initial with phase := .bound } })

example : ¬ ClientRunOk 1 [2, 0, 0, 0, 0, 1] none
    ⟨fun _ => 0x12345678, fun _ _ => 0⟩ (fun _ _ => 4000) id badDiscoveryRun := by
  intro h
  simpa [badDiscoveryRun, discoveryRun, initial] using h.1

end Examples

end Dhcp
