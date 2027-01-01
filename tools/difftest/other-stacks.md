# What the difftest found in other stacks

Each fault below was run again on the version named above its table, on 2026-12-29
or, where its row or section says so, on 2027-01-01. "Not reported" means that we
found no report of it in the project's public tracker on that day. For lwIP we read
its GitHub copy, but only part of its tracker on Savannah.

To see one, build the stack as the [README](README.md#other-stacks) says and give
the case of its row:

```sh
cargo run --release -p fictionet-difftest --features FEATURE --bin difftest -- \
    --sim-only --part PART --only CASE --verbose
```

A row with a seed is a random scenario:

```sh
DST_PEER=PEER cargo run --release -p fictionet-difftest --features FEATURE \
    --bin difftest -- --sim-only --part dst --seed SEED --seeds 1 --verbose
```

Linux 6.8 passes the cases of `probes`, `send` and `net` in these tables, with two
exceptions. In `ack-of-unsent` it drops the data too, but sends no ACK. In
`snd-sws-tiny-window` it avoids the small segments, but sends past a window that has
shrunk. The cases of `tcp`, the seeds and `nd-unanswered` were not run on Linux for
this list.

The probe `time-wait-rst-tsval` finds one more on Linux, and only when the run
sets `net.ipv4.tcp_rfc1337=1`. Across Linux 5.10.180 through 7.3.9 (including
Ubuntu 6.8 and 7.0, Debian 6.12, Fedora 7.3.9 and Arch 7.3.9), with that setting, an
in-sequence `RST` (`SEQ == RCV.NXT`, with or without `ACK`) arriving in
`TIME-WAIT` does not close the socket, as RFC 1337 asks, but still updates
`TS.Recent` (`tw_ts_recent`) from the `RST`'s `TSval`, including jumps up to
nearly `2^31`. A legitimate `SYN` sent afterward to reopen the same 4-tuple from
`TIME-WAIT` then fails PAWS and gets an `ACK` echoing the `RST`'s `TSval`
instead of a `SYN,ACK`, blocking fast reuse of that 4-tuple for the remainder of
`TIME-WAIT`. `RST` segments at other sequence numbers (`RCV.NXT - 10`, `-1`,
`+1`, `+10`) do not update `TS.Recent`, and with `tcp_rfc1337=0` the `RST` ends
`TIME-WAIT` so the `SYN` reopens. This requires `tcp_rfc1337=1`, the 4-tuple and
exact `RCV.NXT`, so it is a low-severity reconnection stall and timestamp echo
oracle rather than a memory-safety issue.

## Linux

Kernel 6.12.122, run on 2027-01-01. No other kernel was tried. `DIR` is the folder
its package is unpacked in, with `boot/vmlinuz*` and `lib/modules`:

```sh
cargo xtask difftest --part dst --seed SEED --seeds 1 --linux-every 1 \
    --kernel DIR --verbose
```

| What it does | What the RFC says | Run | Upstream |
|---|---|---|---|
| Loses the first octet of the stream when two SYNs cross, the socket was made for MPTCP and the other end does not speak it. The program reads from the second octet on, and the kernel prints a warning in `inet_sock_destruct` when the socket is freed. | RFC 9293 3.10.7.4: each octet is given to the program once, in order | seed `300020327839` | Not reported |

## smoltcp

Main branch, commit `7de37764f7`; feature `smoltcp-main`. The issues we filed are
in the [README](README.md#smoltcp-issues).

| What it does | What the RFC says | Run | Upstream |
|---|---|---|---|
| A SYN inside the window of an open connection gets no answer. | RFC 9293 3.10.7.4: a challenge ACK, or for a stack without RFC 5961 a reset | `probes`, `syn-in-established` | Not reported |
| After a report that a packet is too big for the path, ping replies stay as long as before, in IPv4 (with Don't Fragment set) and in IPv6. | RFC 1191 3: the host "MUST reduce its estimate of the PMTU"; RFC 8201 4 | `net`, `icmp-echo-over-path` | Not reported |
| An ICMP error does not quote the header of the packet it is about, but one made anew: the Identification is 0 and Don't Fragment is set. | RFC 1122 3.2.2: "this header and data MUST be unchanged from the received datagram" | `net`, `icmp-quote-whole` | Not reported |
| A listening socket answers a SYN from an IPv4-mapped address (`::ffff:10.0.0.9`). No host has that address to answer from, and until the socket gives up it takes no other connection. | RFC 6890 table 20: ::ffff:0:0/96 is not a source address of any packet. Linux drops the SYN. | seed `301200000424`, `DST_PEER=ours` | Not reported |
| Drops a segment whose acknowledgment number is far too old, with its data, and answers nothing. The sender is not told where the connection stands. Run on 2027-01-01. | RFC 5961 5.2: such a segment "MUST be discarded and an ACK sent back" | `probes`, `ack-too-old` | [#12](https://github.com/smoltcp-rs/smoltcp/issues/12), open, asks for this rule, filed by others |
| Cuts the data of a segment at the end of its window, but still takes the FIN behind it. The program is told that the stream ended, and the last octets are missing. Run on 2027-01-01. | RFC 9293 3.10.7.4: "trimming off any portions that lie outside the window (including SYN and FIN)" | `probes`, `fin-two-past-window` | [#1228](https://github.com/smoltcp-rs/smoltcp/issues/1228), open, filed by others |

## lwIP

Commit `a33328d0ee`; feature `lwip`. Every row is the same on commit
`af676ca4fc` of 2026-12-04.

| What it does | What the RFC says | Run | Upstream |
|---|---|---|---|
| When a small window splits its last segment, the first piece already carries the FIN. The peer sees the end of the stream before the rest of the data. | RFC 9293 3.10.4: the FIN waits "until all preceding SENDs have been segmentized" | seed `300020000052`, `DST_PEER=lwip` | [PR 127](https://github.com/lwip-tcpip/lwip/pull/127), open, filed by others |
| Stops the program on the assertion "mss_local is too small" when the segment size shrinks under data already queued. **A peer can cause this over the network**, in builds with lwIP's assertions on. | Not an RFC matter | seed `300020000148`, `DST_PEER=lwip`, features `lwip,gvisor` | The same PR 127 |
| Takes the data of a segment without the ACK bit. | RFC 9293 3.10.7.4: "if the ACK bit is off, drop the segment and return" | `probes`, `no-ack-bit` | Not reported |
| Does not answer a SYN that crosses its own. | RFC 9293 3.5: simultaneous open MUST be supported (MUST-10) | `probes`, `simultaneous-open` | Not reported |
| Zero-window probes carry no timestamp on a connection that uses timestamps. | RFC 7323 3.2: "the TSopt MUST be sent in every non-\<RST\> segment" | `send`, `snd-rto-then-zero-window-sack-ts` | Not reported |
| Starts with three segments after its SYN was lost twice. | RFC 5681 3.1: the initial window then "MUST be one segment" | `tcp`, `syn-lost` | Not reported |

## FreeRTOS-Plus-TCP

Version 4.4.2 on kernel 11.1.0; feature `freertos`. Every row is
the same on version 4.4.3, but for the wrong checksum, which was not seen there.

| What it does | What the RFC says | Run | Upstream |
|---|---|---|---|
| A reset during the handshake leaves the listening socket closed when it is set to be reused for the connection. **One segment from the network stops the listener.** | RFC 9293 3.10.7.4: back to LISTEN | `probes`, `synrcvd-rst` | [#1441](https://github.com/FreeRTOS/FreeRTOS-Plus-TCP/issues/1441), filed by others |
| Opens a connection on a SYN,ACK that acknowledges a wrong number. | RFC 9293 3.10.7.3: "send a reset" | `probes`, `synsent-bad-ack` | [#1442](https://github.com/FreeRTOS/FreeRTOS-Plus-TCP/issues/1442), filed by others |
| Answers a SYN that crosses its own with a reset. | RFC 9293 3.5: simultaneous open MUST be supported (MUST-10) | `probes`, `simultaneous-open` | [#1439](https://github.com/FreeRTOS/FreeRTOS-Plus-TCP/issues/1439), filed by others |
| Does not wait in TIME-WAIT: the peer's repeated FIN gets a reset. | RFC 9293 3.6.1: "it MUST linger in the TIME-WAIT state" (MUST-13) | `probes`, `time-wait-fin-again` | [#1303](https://github.com/FreeRTOS/FreeRTOS-Plus-TCP/issues/1303) names the missing state, filed by others |
| A FIN that is lost is never sent again. | RFC 6298 5.4: retransmit the earliest segment not acknowledged | `send`, `snd-fin-lost` | Not reported |
| Never probes a window of zero. If the segment that opens the window again is lost, the transfer stops for good. | RFC 9293 3.8.6.1: "Probing of zero (offered) windows MUST be supported (MUST-36)" | `send`, `snd-zero-window-update-lost` | Not reported |
| Sends nothing more once the window is smaller than a segment and stays so. | RFC 9293 3.8.6.2.1: "it is necessary to have a timeout to force transmission of data" | `send`, `snd-sws-tiny-window` | Not reported |
| Does not send data again that was selectively acknowledged and then dropped by the receiver. | RFC 2018 8: "the sender MUST NOT discard data before it is acknowledged by the Acknowledgment Number field" | `send`, `snd-sack-renege` | Not reported |
| Sends 1,460 octets when the peer named no segment size, and 536 when it named 1 or 20. | RFC 9293 3.7.1: a default of 536 (MUST-15), and the smaller of the two sizes (MUST-16) | `send`, `snd-mss-none-536`, `snd-mss-1`, `snd-mss-20-ts` | Not reported |
| Has no congestion control: it sends 40 segments at once on a new connection. | RFC 9293 3.8.2: slow start and congestion avoidance (MUST-19) | `send`, `snd-plain` | Not reported |
| Takes the data of a segment that acknowledges octets never sent. | RFC 9293 3.10.7.4: "send an ACK, drop the segment, and return" | `probes`, `ack-of-unsent` | Not reported |
| Does not answer an ACK to a closed port. | RFC 9293 3.10.7.1: it "causes a RST to be sent in response" | `probes`, `ack-to-closed-port` | Not reported |
| A SYN inside the window of an open connection gets no answer. | RFC 9293 3.10.7.4: a challenge ACK, or for a stack without RFC 5961 a reset | `probes`, `syn-in-established` | Not reported |
| Asks for a neighbor that does not answer 100 times a second. | RFC 4861 7.2.2: "at most one solicitation per neighbor every RetransTimer milliseconds" | `net`, `nd-unanswered` | Not reported |
| An ACK that is longer than the segment it answers can carry a wrong checksum. | RFC 9293 3.1: the checksum covers the whole segment (MUST-2) | `tcp`, `bulk-in-loss` | [PR 1332](https://github.com/FreeRTOS/FreeRTOS-Plus-TCP/pull/1332), open, filed by others |
| Starts with eight segments after its SYN was lost twice. | RFC 5681 3.1: the initial window then "MUST be one segment" | `tcp`, `syn-lost` | Not reported |

## gVisor

Version `v0.0.0-20261129011809-32782732de2d`; feature `gvisor`.

| What it does | What the RFC says | Run | Upstream |
|---|---|---|---|
| Takes the data of a segment that acknowledges octets never sent. | RFC 9293 3.10.7.4: "send an ACK, drop the segment, and return" | `probes`, `ack-of-unsent` | Not reported |
| Fills a window of 100 octets with one small segment after another, about 900 in 2 seconds. | RFC 9293 3.8.6.2.1: the sender MUST avoid the silly window syndrome (MUST-38) | `send`, `snd-sws-tiny-window` | Not reported |
| After an IPv6 Packet Too Big for 1,280 octets, ping replies still go out as packets of 1,448. | RFC 8201 4: the node "must reduce its estimate of the PMTU" | `net`, `icmp-echo-over-path-v6` | Not reported |
| Answers a UDP datagram to the broadcast address with Port Unreachable. | RFC 1122 3.2.2: an ICMP error MUST NOT be sent for it | seed `300020000024`, `DST_PEER=smol` | Not reported |
| Starts with eight segments after its SYN was lost twice. | RFC 5681 3.1: the initial window then "MUST be one segment" | `tcp`, `syn-lost` | Not reported |

## rattle-network

Version 0.3.0; feature `rattle`.

| What it does | What the RFC says | Run | Upstream |
|---|---|---|---|
| Ignores a report that a packet is too big for the path. TCP goes on sending the same 1,500-octet packet, and ping replies stay as long as before. | RFC 1191 3: the host "MUST reduce its estimate of the PMTU"; RFC 8201 4 | seed `300020000010`, `DST_PEER=rattle`; `net`, `icmp-echo-over-path` | Not reported |

## Formal-TCPIP

Commit `c712455af280`; feature `formal-tcpip`.

| What it does | What the RFC says | Run | Upstream |
|---|---|---|---|
| Takes the data of a segment without the ACK bit. | RFC 9293 3.10.7.4: "if the ACK bit is off, drop the segment and return" | `probes`, `no-ack-bit` | Not reported |
| Takes the data of a segment that acknowledges octets never sent. | RFC 9293 3.10.7.4: "send an ACK, drop the segment, and return" | `probes`, `ack-of-unsent` | Not reported |
| Does not answer a SYN,ACK that acknowledges a wrong number. | RFC 9293 3.10.7.3: "send a reset" | `probes`, `synsent-bad-ack` | Not reported |
| Sends 1,460 octets when the peer named no segment size, and 536 when it named 1 or 20. | RFC 9293 3.7.1: a default of 536 (MUST-15), and the smaller of the two sizes (MUST-16) | `send`, `snd-mss-none-536`, `snd-mss-1`, `snd-mss-20-ts` | Not reported |
| Sends no timestamps on a connection where both sides agreed on them, when selective acknowledgments are on too. | RFC 7323 3.2: "the TSopt MUST be sent in every non-\<RST\> segment" | `send`, `snd-mss-536-ts-sack` | Not reported |
| Fills a window of 100 octets with one small segment after another, about 1,150 in 2 seconds. | RFC 9293 3.8.6.2.1: the sender MUST avoid the silly window syndrome (MUST-38) | `send`, `snd-sws-tiny-window` | Not reported |
| Ignores an IPv6 Packet Too Big, in TCP and in ping replies. | RFC 8201 4: the node "must reduce its estimate of the PMTU" | seed `300020000017`, `DST_PEER=smol`; `net`, `icmp-echo-over-path-v6` | Not reported |
| An ICMPv6 error quotes only 96 octets of the packet it is about. | RFC 4443 2.4 (c): it MUST quote as much as fits in 1,280 octets | `net`, `icmp-quote-cut-v6` | Not reported |
| Asks for a neighbor that does not answer four times a second. | RFC 4861 7.2.2: "at most one solicitation per neighbor every RetransTimer milliseconds" | `net`, `nd-unanswered` | Not reported |
| Puts a segment size option, with the value 0, on a reset. | RFC 9293 3.2: it "MUST NOT be sent in other segments" than a SYN (MUST-65) | seed `300020000012`, `DST_PEER=smol` | Not reported |
| Answers a UDP datagram to the broadcast address with Port Unreachable. | RFC 1122 3.2.2: an ICMP error MUST NOT be sent for it | seed `300020000054`, `DST_PEER=smol` | Not reported |
| Starts with four segments after its SYN was lost twice. | RFC 5681 3.1: the initial window then "MUST be one segment" | `tcp`, `syn-lost` | Not reported |

## Differences that the RFCs allow

The difftest shows these too. They are not faults.

- smoltcp closes a connection on a reset anywhere in the window
  (`rst-in-window-inexact`). RFC 9293 3.10.7.4 asks for the exact sequence number
  only of stacks with the protection of RFC 5961. Without it, someone who guesses a
  number in the window can close the connection.
- smoltcp, lwIP, gVisor and rattle-network answer a wrong ACK in SYN-RECEIVED with
  a reset (`synrcvd-bad-ack`), as Linux does.
- gVisor, rattle-network and Formal-TCPIP start with more than the three segments of
  RFC 5681, as RFC 6928 allows and Linux does.
- Formal-TCPIP repeats an unanswered ARP request four times a second
  (`arp-unanswered`). One a second is what RFC 1122 2.3.2.1 recommends.
- lwIP, FreeRTOS-Plus-TCP, gVisor and Formal-TCPIP send IPv4 ping replies longer
  than the path takes (`icmp-echo-over-path`), but let routers cut them up.
