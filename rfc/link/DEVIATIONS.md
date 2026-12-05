# Where Fictionet's link layer departs from, or chooses within, the RFCs

The spec in `Link/Spec/` states the RFCs. This file lists every place the
implementation in `layers/link` and `protocols/link` knowingly does something
the RFC text does not require, or picks one reading of text that allows
several.

Each entry: what the implementation does, the RFC text, which kind of entry it
is, why, and whether it is meant to go away. Kinds are as in
`rfc/tcp/DEVIATIONS.md` (Departs, Adds a limit, Chooses, Reads).

## Router Advertisement Retrans Timer and Reachable Time floors

- **Does:** a Router Advertisement's nonzero Reachable Time and Retrans Timer
  are floored at 100 ms (`clamp_ms`, `nd::MIN_ADVERTISED_MS`), and Reachable
  Time is capped at 3,600,000 ms (`nd::MAX_REACHABLE_TIME_MS`, RFC 4861
  section 6.2.1); zero remains unspecified.
- **RFC 4861 section 6.3.4:** if Reachable Time is nonzero, BaseReachableTime
  is set to the advertised value; if Retrans Timer is nonzero, RetransTimer is
  set to the advertised value (no lower floor is stated; section 6.2.1 sets
  `MAX_REACHABLE_TIME` = 3,600,000 ms for routers).
- **Kind:** Adds a limit.
- **Why:** Linux (`ndisc_router_discovery`, `HZ / 10`, 100 ms); prevents a
  Router Advertisement with a 1 ms timer from making the host send Neighbor
  Solicitations every millisecond.
- **Goes away:** no.
