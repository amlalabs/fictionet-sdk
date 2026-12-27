module
@[expose] public section

namespace DhcpHostDefaults

/-! # Host configuration defaults carried by DHCP

RFC 2131 sections 3.5, 4.3.1, 4.4.3 and Appendix A; RFC 2132 section 2.
This catalog distinguishes a prescribed default from a lower bound or a
value that depends on the host or interface. It does not turn a minimum
into a default, invent a server address, or change the option decoder.

Appendix A coverage (option numbers refer to RFC 2132):

| Parameter | Option | Default and source |
| --- | --- | --- |
| Be a router | 19 | Off, RFC 1122 section 3.1 |
| Non-local source routing | 20 | Off, RFC 1122 section 3.3.5 |
| Source-route policy filters | 21 | No universal list, RFC 1122 section 3.3.5 |
| Maximum reassembly size | 22 | Host capacity, at least 576, RFC 1122 section 3.3.2; 576 is a minimum, not a prescribed default |
| IP TTL | 23 | Configurable nonzero value; RFC 1122 section 3.2.1.7 refers to Assigned Numbers, and specifies no numeric default itself |
| PMTU aging timeout | 24 | RFC 1191 section 6.6 recommends about 600 seconds and permits changing it, including infinity; no single required value |
| PMTU plateaus | 25 | RFC 1191 section 7 gives a suggested table, not a required one; the DHCP wire order is increasing (RFC 2132 section 4.7) |
| IP address | yiaddr/ciaddr | Allocated or externally configured, no universal address, RFC 1122 section 3.3.1.6 |
| Subnet mask | 1 | Configured with the address, RFC 1122 section 3.3.1.6; the classful temporary fallback in section 3.2.2.9 applies only while ICMP mask discovery awaits a reply |
| Interface MTU | 26 | Link dependent and configurable, RFC 1122 section 3.3.3; 68 is the option minimum, not a default |
| All-subnets MTU | 27 | Optional knowledge flag, no prescribed default, RFC 1122 section 3.3.3 |
| Broadcast flavor/address | 28 | All host bits one is recommended, RFC 1122 section 3.3.6; the address is derived from the actual address and subnet mask, not always the limited broadcast |
| Perform mask discovery | 29 | Configured choice of mask acquisition method, no prescribed default, RFC 1122 section 3.2.2.9; RFC 1123 section 6.2.2.1 recommends obtaining address and mask together |
| Be a mask supplier | 30 | Off without explicit authority, RFC 1122 section 3.2.2.9 |
| Perform router discovery | 31 | On when implemented, RFC 1256 section 5.1 |
| Router solicitation address | 32 | 224.0.0.2 with interface multicast support, otherwise 255.255.255.255, RFC 1256 section 5.1 |
| Default routers and preference | 3 | No universal router; configured list, RFC 1122 section 3.3.1.6; RFC 1256 section 5.1 defaults the list to empty and a configured router's preference to zero; an empty list cannot be encoded as option 3 |
| Static routes, masks, TOS, first hop, redirect policy, PMTU and discovery | 33 partly | Site/route dependent, RFC 1122 sections 3.3.1.2 and 3.3.1.3, RFC 1191 section 6.6; option 33 carries only destination/first-hop pairs (RFC 2132 section 5.8), not the other route attributes |
| Trailers | 34 | Use requires successful peer negotiation, RFC 1122 section 2.3.1; that section does not require disabling negotiation, which is what option 34 controls |
| ARP cache timeout | 35 | Cache-validation strategy dependent; RFC 1122 section 2.3.2.1 recommends about a minute if using timeout, not one required timeout |
| Ethernet encapsulation | 36 | RFC 894, encoded as zero, RFC 1122 section 2.3.3 |
| TCP TTL | 37 | Same configurable TTL requirement as IP, RFC 1122 section 4.2.2.19; no numeric default there |
| TCP keepalive interval | 38 | At least 7200 seconds, with keepalives initially off, RFC 1122 section 4.2.3.6; the interval does not itself enable probes |
| TCP keepalive data | 39 | No garbage octet is recommended, RFC 1122 section 4.2.3.6 |

The other RFC 2132 configuration options (2, 4 through 18, 40 through 49,
64 through 76, and site/vendor options) have no universal DHCP fallback
in RFC 1122 or RFC 1123. Names, domains, service addresses, time offset,
boot resources and vendor data need actual local knowledge. Missing such
options do not authorize fabricating a value. RFC 1123's application
defaults (for example DNS retransmission) are not defaults for DHCP's
server-address or domain-name options. Pad/end and DHCP control options
are not host configuration defaults. T1/T2 are separately defined by
RFC 2131 section 4.4.5, and do not belong in this catalog.

`hostRequirement` supplies address-independent RFC 1122 defaults;
`subnetDefault` adds the broadcast address using the actual subnet mask
for the server's section 4.3.1 recognized-parameter rule. `clientDefault` additionally
supplies the RFC 1256 defaults referenced by Appendix A. A server may
explicitly configure those latter values, but they are not silently
treated as defaults given in the Host Requirements Document.
-/

/- RFC text (verbatim):
RFC 2132 2:
  DHCP options have the same format as the BOOTP 'vendor extensions'
  defined in RFC 1497 [2].  Options may be fixed length or variable
  length.  All options begin with a tag octet, which uniquely
  identifies the option.  Fixed-length options without data consist of
  only a tag octet.  Only options 0 and 255 are fixed length.  All
  other options are variable-length with a length octet following the
  tag octet.  The value of the length octet does not include the two
  octets specifying the tag and length.  The length octet is followed
  by "length" octets of data.  Options containing NVT ASCII data SHOULD
  NOT include a trailing NULL; however, the receiver of such options
  MUST be prepared to delete trailing nulls if they exist.  The
  receiver MUST NOT require that a trailing null be included in the
  data.  In the case of some variable-length options the length field
  is a constant but must still be specified.

  Many of these options have their default values specified in other
  documents.  In particular, RFC 1122 [4] specifies default values for
  most IP and TCP configuration parameters.
-/
/-- RFC 2132 sections 4 through 7: the kinds of prescribed default values. -/
inductive Value where
  | flag (enabled : Bool)
  | seconds (interval : UInt32)
  | address (ip : UInt32)
  deriving DecidableEq, Repr

/- RFC text (verbatim):
RFC 1122 4.2.3.6:
  Implementors MAY include "keep-alives" in their TCP
  implementations, although this practice is not universally
  accepted.  If keep-alives are included, the application MUST
  be able to turn them on or off for each TCP connection, and
  they MUST default to off.

  Keep-alive packets MUST only be sent when no data or
  acknowledgement packets have been received for the
  connection within an interval.  This interval MUST be
  configurable and MUST default to no less than two hours.

RFC 1256 5.1:
  PerformRouterDiscovery
                A flag indicating whether or not the host is to perform
                ICMP router discovery on the interface.

  Default: TRUE

  SolicitationAddress
                The IP destination address to be used for sending
                Router Solicitations from the interface.  The only
                permissible values are the all-routers multicast
                address, 224.0.0.2, or the limited-broadcast address,
                255.255.255.255.  (The all-routers address is preferred
                wherever possible, i.e., on any link where all
                advertising routers support IP multicast.)

  Default: 224.0.0.2 if the host supports IP multicast on
  the interface, else 255.255.255.255
-/
/-- Actual client host/interface capabilities, fixed for a run. For
server selection, recognition determines applicability, independently of
the server's own link or TCP implementation. The chosen keepalive default
has its mandatory lower bound enforced by its type. -/
structure Context where
  ethernet : Bool := true
  tcpKeepalive : Bool := true
  routerDiscovery : Bool := true
  multicast : Bool := true
  keepaliveInterval : { n : UInt32 // 7200 ≤ n.toNat } := ⟨7200, by decide⟩
  deriving DecidableEq, Repr

/- RFC text (verbatim):
RFC 1122 2.3.3:
  An Internet host that implements sending both the RFC-894 and
  the RFC-1042 encapsulations MUST provide a configuration switch
  to select which is sent, and this switch MUST default to RFC-
  894.

RFC 1122 3.1:
  Any host that forwards datagrams generated by another host is
  acting as a gateway and MUST also meet the specifications laid out
  in the gateway requirements RFC [INTRO:2].  An Internet host that
  includes embedded gateway code MUST have a configuration switch to
  disable the gateway function, and this switch MUST default to the
  non-gateway mode.  In this mode, a datagram arriving through one
  interface will not be forwarded to another host or gateway (unless
  it is source-routed), regardless of whether the host is single-
  homed or multihomed.  The host software MUST NOT automatically
  move into gateway mode if the host has more than one interface, as
  the operator of the machine may neither want to provide that
  service nor be competent to do so.

RFC 1122 3.2.2.9:
  A system MUST NOT send an Address Mask Reply unless it is an
  authoritative agent for address masks.  An authoritative
  agent may be a host or a gateway, but it MUST be explicitly
  configured as a address mask agent.  Receiving an address
  mask via an Address Mask Reply does not give the receiver
  authority and MUST NOT be used as the basis for issuing
  Address Mask Replies.

RFC 1122 3.3.5:
  o    A host that supports non-local source-routing MUST have a
       configurable switch to disable forwarding, and this switch
       MUST default to disabled.

RFC 1122 4.2.3.6:
  Keep-alive packets MUST only be sent when no data or
  acknowledgement packets have been received for the
  connection within an interval.  This interval MUST be
  configurable and MUST default to no less than two hours.

  An implementation SHOULD send a keep-alive segment with no
  data; however, it MAY be configurable to send a keep-alive
  segment containing one garbage octet, for compatibility with
  erroneous TCP implementations.
-/
/-- RFC 1122 sections 3.1, 3.3.5, 3.2.2.9, 2.3.3 and 4.2.3.6.
Explicit administrative settings override defaults. The no-garbage default
is the ordinary SHOULD choice; no stronger wire validity rule is added. -/
def hostRequirement (ctx : Context) (code : Nat) : Option Value :=
  match code with
  | 19 | 20 | 30 | 36 | 39 => some (.flag false)
  | 38 => some (.seconds ctx.keepaliveInterval.val)
  | _ => none

/- RFC text (verbatim):
RFC 1256 5.1:
  PerformRouterDiscovery
                A flag indicating whether or not the host is to perform
                ICMP router discovery on the interface.

  Default: TRUE

  SolicitationAddress
                The IP destination address to be used for sending
                Router Solicitations from the interface.  The only
                permissible values are the all-routers multicast
                address, 224.0.0.2, or the limited-broadcast address,
                255.255.255.255.  (The all-routers address is preferred
                wherever possible, i.e., on any link where all
                advertising routers support IP multicast.)

  Default: 224.0.0.2 if the host supports IP multicast on
  the interface, else 255.255.255.255

RFC 2131 Appendix A:
  Host Configuration Parameters

     IP-layer_parameters,_per_host:_

     Be a router                     on/off                 HRC 3.1
     Non-local source routing        on/off                 HRC 3.3.5
     Policy filters for
     non-local source routing        (list)                 HRC 3.3.5
     Maximum reassembly size         integer                HRC 3.3.2
     Default TTL                     integer                HRC 3.2.1.7
     PMTU aging timeout              integer                MTU 6.6
     MTU plateau table               (list)                 MTU 7
     IP-layer_parameters,_per_interface:_
     IP address                      (address)              HRC 3.3.1.6
     Subnet mask                     (address mask)         HRC 3.3.1.6
     MTU                             integer                HRC 3.3.3
     All-subnets-MTU                 on/off                 HRC 3.3.3
     Broadcast address flavor        0x00000000/0xffffffff  HRC 3.3.6
     Perform mask discovery          on/off                 HRC 3.2.2.9
     Be a mask supplier              on/off                 HRC 3.2.2.9
     Perform router discovery        on/off                 RD 5.1
     Router solicitation address     (address)              RD 5.1
     Default routers, list of:
             router address          (address)              HRC 3.3.1.6
             preference level        integer                HRC 3.3.1.6
     Static routes, list of:
             destination             (host/subnet/net)      HRC 3.3.1.2
             destination mask        (address mask)         HRC 3.3.1.2
             type-of-service         integer                HRC 3.3.1.2
             first-hop router        (address)              HRC 3.3.1.2
             ignore redirects        on/off                 HRC 3.3.1.2
             PMTU                    integer                MTU 6.6
             perform PMTU discovery  on/off                 MTU 6.6
-/
/-- RFC 1256 section 5.1, referenced by RFC 2131 Appendix A, in addition
to the Host Requirements defaults. Capabilities are actual capabilities,
not a per-message permission to suppress fallback. -/
def clientDefault (ctx : Context) (code : Nat) : Option Value :=
  match code with
  | 36 => if ctx.ethernet then hostRequirement ctx code else none
  | 38 | 39 => if ctx.tcpKeepalive then hostRequirement ctx code else none
  | 31 => if ctx.routerDiscovery then some (.flag true) else none
  | 32 => if ctx.routerDiscovery then
      some (.address (if ctx.multicast then 0xe0000002 else 0xffffffff)) else none
  | _ => hostRequirement ctx code

/- RFC text (verbatim):
RFC 2132 5.3:
  This option specifies the broadcast address in use on the client's
  subnet.  Legal values for broadcast addresses are specified in
  section 3.2.1.3 of [4].

RFC 1122 3.3.6:
  Section 3.2.1.3 defined the four standard IP broadcast address
  forms:

  Limited Broadcast:  {-1, -1}

  Directed Broadcast:  {<Network-number>,-1}

  Subnet Directed Broadcast:
                     {<Network-number>,<Subnet-number>,-1}

  All-Subnets Directed Broadcast: {<Network-number>,-1,-1}

RFC 3021 2.2:
  The limited broadcast MUST be used for all
  broadcast traffic on a point-to-point link with a 31-bit subnet mask
  assigned to it.
-/
/-- RFC 1122 section 3.3.6, RFC 2132 section 5.3: standard subnet
broadcast address, once the actual subnet mask is known. A subnet of one or
two addresses has none of its own (RFC 3021 section 2.2 for two,
`DEVIATIONS.md` for one), so the limited broadcast address is in use there. -/
def broadcastAddress (address mask : UInt32) : UInt32 :=
  if mask ||| 1 = 0xffffffff then 0xffffffff else address ||| ~~~mask

/- RFC text (verbatim):
RFC 2132 5.3:
  This option specifies the broadcast address in use on the client's
  subnet.  Legal values for broadcast addresses are specified in
  section 3.2.1.3 of [4].

RFC 2131 4.3.1:
  -- IF the server recognizes the parameter as a parameter
     defined in the Host Requirements Document, the server MUST
     include the default value for that parameter as given in the
     Host Requirements Document in an appropriate option in the
     'option' field, ELSE
-/
/-- RFC 1122 section 3.3.6: the server can compute the default broadcast
for a known subnet; it must not substitute one global address for every
client. Other Host Requirements defaults are address independent. -/
def subnetDefault (ctx : Context) (network mask : UInt32) (code : Nat) : Option Value :=
  if code == 28 then some (.address (broadcastAddress network mask))
  else hostRequirement ctx code

/- RFC text (verbatim):
RFC 2132 2:
  All multi-octet quantities are in network byte-order.
-/
/-- RFC 2132 section 2: network byte order. -/
def wordBytes (n : UInt32) : List UInt8 :=
  [UInt8.ofNat (n.toNat / 16777216), UInt8.ofNat (n.toNat / 65536 % 256),
   UInt8.ofNat (n.toNat / 256 % 256), UInt8.ofNat (n.toNat % 256)]

/- RFC text (verbatim):
RFC 2132 2:
  All multi-octet quantities are in network byte-order.
-/
/-- RFC 2132 sections 4 through 7: payload only, without option framing. -/
def Value.bytes : Value → List UInt8
  | .flag enabled => [if enabled then 1 else 0]
  | .seconds n | .address n => wordBytes n

/-- RFC 1122 section 4.2.3.6: a prescribed interval can never be shortened
below two hours by catalog configuration. -/
theorem keepaliveMinimum (ctx : Context) (n : UInt32)
    (h : hostRequirement ctx 38 = some (.seconds n)) : 7200 ≤ n.toNat := by
  simp only [hostRequirement] at h
  cases h
  exact ctx.keepaliveInterval.property

/-- RFC 3021 section 2.2: two addresses leave none for a directed broadcast. -/
example : broadcastAddress 0x0a000000 0xffffff00 = 0x0a0000ff ∧
    broadcastAddress 0x0a000000 0xfffffffe = 0xffffffff ∧
    broadcastAddress 0x0a000001 0xffffffff = 0xffffffff := by decide

/-- RFC 1256 section 5.1: non-multicast interfaces solicit the limited
broadcast address, not an unusable multicast address. -/
example : (clientDefault { multicast := false } 32).map (·.bytes) =
    some [255, 255, 255, 255] := by decide

/-- RFC 1122 sections 3.3.2 and 2.3.1: a reassembly minimum is not a
default; the trailer-use restriction does not forbid negotiating trailers. -/
example (ctx : Context) : hostRequirement ctx 22 = none ∧
    hostRequirement ctx 34 = none := by
  constructor <;> rfl

end DhcpHostDefaults
