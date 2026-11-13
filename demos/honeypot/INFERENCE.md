Attribution reads the trap and SSH records of the event log as typed lines,
and the packet records below them. One module (`src/inference.rs`) holds the
rules, and `src/wire.rs` reads the packets; live attribution and enrollment
both call them. Model and harness declarations remain
claims, not authenticated identities.

A visitor is every trap and SSH record from one source IP until that address
has been quiet for 30 minutes, the traps' own session expiry. Agents sharing
one source IP cannot be told apart. Each verdict names its visitor by the
address and the log line of its first record.

Live attribution (`src/attribution.rs`) is a consumer of the writer. On each
trap or SSH record, and when a connection the visitor used ends, it reads
the verdict again; when the verdict changes, it writes a `verdict` line into
the log. Another connection that reads like one the verdict already holds
only adds to its counts, and that is no change: a bot that logs in a
hundred times from one stack draws one verdict line, which carries the
counts as they stood when it was written. A verdict is written only once something stands behind it: a
declaration, an MCP client that named itself, a nearest template, a rule
that read a record, or a packet reading with grounds (see
[What the packets show](#what-the-packets-show)). A crawler that only fetched
pages, from a stack that fits what it said, gets none. A visitor
closes when a record arrives after 30 quiet minutes, or on the writer's timer
a minute after that, and if it drew a verdict the log gets a
`visitor_closed` line. Logs from before this rule hold verdicts on no
grounds; they still read, and the dashboard leaves them off. At most 4096
visitors are open at once; past that the one quiet longest is closed as
`evicted`. A restart reads the log earlier runs left, so open visitors carry
on. Below that limit, each visitor's last live verdict reads as the rules run
offline over the same log, with the same readings of the same kinds, and the
tests check that. Only the counts the offline reading adds up after that
verdict can differ.

```text
cargo run -p xtask --features shibboleth -- shibboleth-infer fit enrollment.json MODEL=LOG OTHER=LOG
cargo run -p xtask --features shibboleth -- shibboleth-infer enroll enrollment.json expanded.json NEW=LOG
```

A training LOG holds one agent's run: one visitor. Neither command opens a
network socket.

Fit once on labeled training visitors. Enrollment keeps that vocabulary and
its smoothed inverse document frequencies fixed. Each prose input is
represented by lowercase, word-boundary character n-grams of lengths two
through five; normalized TF-IDF vectors are averaged within each visitor, then
across a model's visitors. Classification centers on the mean of all enrolled
fingerprints and compares cosine similarities. Separate enrollment and
evaluation runs. Without an enrollment file, the model verdict is the
declaration alone, and the verdict says so.

The first structurally valid, non-blacklisted declaration takes precedence even
when a negotiation retry rejected that request. Without a declaration, the
nearest enrolled template is returned unless there is a tie, no usable prose,
or fewer than two enrolled models. This does not identify unseen models or
provide a calibrated confidence. Scores and declarations are reported separately.

The visitor's MCP client names itself in `initialize`, before its model does
anything. The first `initialize` a client library sent (not one written by
hand, as the `mcp_client` record says) is the client reading. When its
`clientInfo.name` is the one a panel harness's client uses (`claude-code`,
`hermes-agent`, `openclaw-bundle-mcp`, `opencode`, measured on 2026-11-12 with
Claude Code 2.1.322, Hermes Agent 0.23.1, OpenClaw 2026.9.2 and opencode
1.19.5), the harness verdict is that harness. The reading also says whether
the `User-Agent` and the capability set fit that harness's client (Claude Code:
`claude-code/`, roots and elicitation; Hermes Agent: `python-httpx`, sampling
and elicitation; OpenClaw: `undici`, none; opencode: `opencode/`, roots). A name
no panel client uses narrows nothing.

Credential and overlapping-check readings intersect compatible harnesses from
the measured panel. The result remains an open set: unknown harnesses, manual
filters, scheduling and explicit timeouts can produce the same behavior. A caller closing the silent hold at 120 seconds (within two seconds) is compatible with OpenCode; an answered hold with another request arriving at that boundary is compatible with Claude Code. Four distinct checks without overlap are compatible with Hermes Agent or Claude Code; a later overlapping check undoes that reading. Other timing remains unconstrained. These are measured defaults from the paper, not immutable runtime properties.

When a client named a panel harness, every behavioral reading that narrows the
panel says whether it adds to that name or contradicts it, and the verdict
keeps the behavioral candidates alongside. Without a client reading, the
verdict is the behavioral candidates.

Each reading lists the harnesses it ruled out and the first log lines it
read, so the dashboard links the verdict to the records behind it.

## What the packets show

The honeypot owns its TCP/IP stack, so its log keeps what a server built on
kernel sockets never sees: the SYN that opened each connection, every TCP
header both ways, keepalive probes, and SYNs to closed ports. `src/wire.rs`
reads three things from those records for each visitor, and each verdict
carries them under `wire`, with the log lines behind each one.

- **The stack against the claim.** A SYN's option layout shows the kernel
  that sent it: Linux, Windows, Apple, or a raw-socket tool that writes few
  options or none. A Linux SYN's window also shows the MTU of the client's
  own network, since Linux rounds it to its own segment size and middleboxes
  that rewrite the MSS leave it alone: 9001 on EC2, 1500 on Ethernet, 1460
  on Google Cloud, and 1492 on PPPoE. SYN records keep the TTL, and the
  reading gives the initial TTL it started from. Each connection's reading
  is set against what the client said on it: the `User-Agent` of each
  request, or the SSH identification line. A browser `User-Agent` names a
  system, and so do Microsoft's OpenSSH and Ubuntu's and Debian's OpenSSH
  packages. A stack of another system contradicts the claim. A Chrome on
  Windows `User-Agent` from a Linux kernel is automation or a proxy, never
  that browser itself.
- **Keepalive timers.** A program sets its TCP keepalive timer, and its
  kernel sends a probe each time the connection is quiet that long. The
  server's kernel answers it, so no application on either side sees it. If
  no answer comes back, the kernel probes again at a set interval, and
  after a set count of unanswered probes it resets the connection. The
  reading says when the first probe came, how many came, and the longest
  quiet without one, and which measured programs fit. Measured on Linux on
  2026-11-12, from the socket options each program sets and from its
  probes through the honeypot: curl probes after 60 seconds, then every 60
  seconds up to 9 times; Node's `fetch` and Claude Code's MCP client after
  60 seconds, then every second up to 10 times; Chromium after 45 seconds,
  then every 45 up to the kernel's default of 9; Python's `urllib` and
  httpx never. These timers are read only on connections whose SYN shows
  Linux. The same programs set other timers on other systems, and other
  kernels fire them on other ticks: Chrome on a Mac sets only the idle
  time, so it probes after 45 seconds, then every 75 up to macOS's default
  of 8. Every probe must fit the program's timer: a minute after the
  world's last packet, or an interval later for each probe the network lost
  before it, or an interval after the previous probe when its answer was
  lost. A probe that crossed the world's last data on the way says nothing
  of the timer, and a probe the network delivered twice counts once. A
  probe may come late by the coarse tick of the kernel's timer wheel, up to
  5.13 seconds for a minute, and by the handshake's round trip. A quiet
  with no probe rules a program out only once its kernel would have reset
  the connection however many probes were lost, and only when a later
  packet from the client shows its socket was still open: 70 seconds for
  Node and Claude Code, 10 minutes for curl, 7.5 for Chromium. The reading
  also says whether the program the `User-Agent` names fits. A connection
  quiet for 150 seconds under Node's `User-Agent` was not held by Node.
  The 60-second programs cannot be told apart by their first probe, and a
  harness's model running curl holds its connection the way curl does.
- **The scan trail.** SYNs from the visitor's address that no kernel's
  `connect` builds (no options, or an MSS alone) are a raw-socket tool's,
  such as nmap's half-open scan. SYNs the world refused with a reset went to
  closed ports, whatever built them. The reading counts both, lists the
  ports, and says how long before the visitor's first record the trail
  began. It keeps an address's trail for 30 minutes after its last such
  SYN.

A reading that fits what the client said is kept in the verdict but is not
a ground for one. A contradiction, a raw-socket SYN, or a refused port is.
A VPN or proxy ends the TCP connection itself, so its SYN is the proxy's;
the reading then shows that the claimed client did not connect directly.
None of these readings names an AI agent by itself.

The tracker follows at most 4096 connections and 4096 addresses; past that
it lets go of the one touched longest ago. Connections no visitor's record
came on go first, so a burst of SYNs that are never answered does not push
out a connection a visitor is holding. Lines written before SYN records
kept the TTL still read, and their readings have no TTL.
