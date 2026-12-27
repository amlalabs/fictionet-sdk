# Layers

The four layers of the TCP/IP stack. None does I/O. Each takes records from
the layer above and below it ([`interfaces`](../interfaces/)), and
[`stack`](../stack/) joins them.

| Folder | What it does |
|---|---|
| `link` | Ethernet with ARP and IPv6 neighbor discovery, or bare IP |
| `ip` | IPv4, IPv6, ICMP, routes and fragments |
| `udp` | UDP sockets |
| `tcp` | TCP connections |

Each has one theorem that says it follows its RFCs;
[docs/proofs.md](../../docs/proofs.md) names them.
