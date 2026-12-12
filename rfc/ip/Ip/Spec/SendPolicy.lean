import Ip.Spec.HostRules

/-! # IPv4 send policies independent of the route cache -/

namespace FictionetSpec.Ip.Host

/- RFC text (verbatim):
RFC 1122 3.2.1.7:
  The IP layer MUST provide a means for the transport layer to
  set the TTL field of every datagram that is sent.  When a
  fixed TTL value is used, it MUST be configurable.  The
  current suggested value will be published in the "Assigned
  Numbers" RFC.

RFC 1122 3.2.1.7:
  A host MUST NOT send a datagram with a Time-to-Live (TTL)
  value of zero.
-/
/-- Configuring the fixed TTL a SEND without its own TTL uses (RFC 1122
3.2.1.7): any value from 1 to 255 is taken; zero, which no datagram may carry,
and values that do not fit the 8-bit field leave the configuration as it was. -/
def DefaultTtlSet (cfg : HostConfig) (ttl : Nat) (cfg' : HostConfig) : Prop :=
  if 0 < ttl ∧ ttl ≤ 255 then cfg' = { cfg with defaultTtl := ttl } else cfg' = cfg

/- RFC text (verbatim):
RFC 1122 3.3.3:
  In the absence of actual knowledge of the
  minimum MTU along the path, the IP layer SHOULD use
  EMTU_S <= 576 whenever the destination address is not on a
  connected network, and otherwise use the connected network's
  MTU.
-/
/-- RFC 1122 3.3.3, a SHOULD for a host without Path MTU Discovery: a datagram
of `size` octets to a destination off the connected networks is at most 576
octets. -/
def Ipv4OffNetSizeRecommended (cfg : HostConfig) (source destination : List UInt8)
    (size : Nat) : Prop :=
  cfg.discover4 = false → connected4 cfg source destination = false → size ≤ 576

/-- The RFC waiting interval starts when a report lowers the estimate. -/
def pmtuDecreaseTime (before after now : Nat) (previous : Option Nat) : Option Nat :=
  if after < before then some now else previous

/- RFC text (verbatim):
  None: this definition selects the input to the local floor policy.
-/
def ipv4MtuHint (cfg : HostConfig) (before reported total header : Nat) : Nat :=
  if reported = 0 then cfg.oldMtu before total header else reported

/- RFC text (verbatim):
  None: this definition implements the host's DF mode selection.
-/
def Send.df4 (req : Send) (floorHeld : Bool) : Bool :=
  match req.dfMode with
  | .Dont => false
  | .Want => !floorHeld
  | .Do => true

end FictionetSpec.Ip.Host
