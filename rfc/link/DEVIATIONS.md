# Where Fictionet's link layer departs from, or chooses within, the RFCs

The spec in `Link/Spec/` states the RFCs. This file lists every place the
implementation in `layers/link` and `protocols/link` knowingly does something
the RFC text does not require, or picks one reading of text that allows
several.

Each entry: what the implementation does, the RFC text, which kind of entry it
is, why, and whether it is meant to go away. Kinds are as in
`rfc/tcp/DEVIATIONS.md` (Departs, Adds a limit, Chooses, Reads).

## An ND MTU option up to the configured MTU is taken, above 1500 too

- **Does:** a Router Advertisement's MTU option is ignored only above the
  configured MTU when one is set, else above 1500 (`ndp::deliver_option`,
  `configured_mtu.unwrap_or(1500)`; native 5582708066). The spec's
  `Nd.mustIgnore` says the same.
- **RFC 2464 section 2:** an MTU option "specifying an MTU larger than 1500,
  or larger than a manually configured value, ... must be otherwise ignored".
- **Kind:** Departs.
- **Why:** Linux (`ndisc_router_discovery` refuses only an MTU below the IPv6
  minimum or above the device's MTU). It is what lets a 9000-octet link use
  its MTU, and costs nothing. Owner's rule 2026-12-03: Linux behavior unless
  the RFC behavior is as easy and as fast; call #13 in
  `.fictionet-comp-work/plans/rulings-20261203/calls.md`.
- **Goes away:** no.
