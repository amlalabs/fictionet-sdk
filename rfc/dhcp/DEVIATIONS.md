# Where Fictionet's DHCP departs from, or chooses within, the RFCs

The spec in `DhcpProtoSpec.lean` and `DhcpBehavior.lean` states the RFCs
(RFC 2131, RFC 2132, RFC 6842). This file lists every place the
implementation in `crates/engines/dhcp` knowingly does something the RFC text does
not require, or picks one reading of text that allows several. Real peers'
deviations are in `OBSERVED.md`, not here.

Each entry is a profile clause: what the implementation does, the RFC text,
which kind of entry it is, why, and whether it is meant to go away.

Kinds:
- **Departs:** behavior the RFC text does not allow.
- **Adds a limit:** a bound or extra rule the RFC does not state.
- **Chooses:** the RFC leaves the behavior open; this is the option taken.
- **Reads:** the RFC text is ambiguous; this is the reading the spec and the
  implementation share.

## Minimum lease floor on short leases

- **Does:** when a DHCPACK grants a finite IP address lease time (option 51)
  shorter than `ClientConfig::lease_seconds_min` (default 20 s,
  `LEASE_SECONDS_MIN`), the client raises the effective
  lease duration to `lease_seconds_min` seconds: expiry is
  `request_at + 1000 * lease_seconds_min` and T1/T2 are computed from that
  raised duration. An infinite lease (`0xffffffff`) stays infinite. Setting
  `lease_seconds_min` to `0` disables the floor and recovers the RFC 2131
  rule. In `DhcpBehavior.lean`, the profile clause `Dhcp.LeaseFromWithMin`
  states this for any floor (`Dhcp.leaseFromWithMin_zero_iff` recovers
  `Dhcp.LeaseFrom` at `0`, and `Dhcp.leaseFromWithMin_of_ge_iff` recovers
  `Dhcp.LeaseFrom` whenever the granted lease is at least the floor).
- **RFC 2131 4.4.5:** the client binds the lease duration the server granted
  in option 51, timing expiry, T1 (default `0.5 * duration_of_lease`) and T2
  (default `0.875 * duration_of_lease`) from that duration. Raising a short
  lease means the client holds the address past what the server granted (up
  to 20 s under the default).
- **Kind:** Departs.
- **Why:** Linux has no in-kernel DHCPv4 client; standard Linux DHCPv4
  clients enforce a minimum lease floor so a 0-second or 1-second lease does
  not drive tight renewal loops. Specifically, `dhcpcd` (`src/dhcp.c`)
  defines `DHCP_MIN_LEASE` as 20 seconds and raises shorter leases to 20 s,
  and BusyBox `udhcpc` (`networking/udhcp/dhcpc.c`) enforced `0x10` (16 s)
  historically and `2 * 61` (122 s, since commit `c05aa6a77`) so
  `timeout = lease_seconds / 2 > 60` ensures at least one unicast renewal
  attempt. Making the floor configurable with a 20 s default matches
  `dhcpcd` while allowing `0` for strict RFC 2131 behavior.
- **Goes away:** no.

## T1 and T2 are not parameters of an existing binding

- **Does:** the server never takes T1 (option 58) or T2 (option 59) from the
  parameters of the client's binding. It gives the configured value, or else
  computes them for the lease it gives. In `DhcpBehavior.lean`,
  `Dhcp.Binding.param` states this.
- **RFC 2131 4.3.1:** the server returns "Any parameters from the existing
  binding that differ from the Host Requirements Document defaults".
  **RFC 2131 4.4.5:** "T1 defaults to (0.5 * duration_of_lease). T2 defaults
  to (0.875 * duration_of_lease)", and "their values SHOULD be adjusted from
  their original values to take account of the time remaining on the lease".
- **Kind:** Reads.
- **Why:** the two sections conflict when the values of an earlier reply count
  as parameters of the binding: a lease renewed for a day would keep the T1 of
  the minute it was first given for.
- **Goes away:** no.

## The broadcast address of a subnet of one address

- **Does:** the default for the broadcast address (option 28) on a subnet with
  mask 255.255.255.255 is 255.255.255.255, as RFC 3021 2.2 requires for
  255.255.255.254. In `HostDefaults.lean`, `DhcpHostDefaults.broadcastAddress`
  states both.
- **RFC 1122 3.3.6:** "Hosts SHOULD use the Limited Broadcast address to
  broadcast to a connected network." No RFC names a directed broadcast address
  for a subnet of one address; the general form gives the host's own.
- **Kind:** Chooses. Linux also makes no broadcast address of its own for
  either mask (`fib_add_ifaddr`, prefix length below 31 only).
- **Goes away:** no.
