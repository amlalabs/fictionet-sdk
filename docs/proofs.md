# What is proved

The TCP/IP stack is written in Rust and translated to Lean 4, a language in
which a computer checks every step of a proof. This page says what is
proved, what is not, what the proofs rest on, and how to check them.

## Part by part

What the second column says:

- **whole**: the theorems cover every run of the stack.
- **by itself**: the theorems cover every run or every input of the part, against its
  own rules. They are not joined to those of the stack.
- **in part**: they cover only what the row names.
- **checked**: no proof in Lean. [Kani](https://github.com/model-checking/kani)
  tries every case, for some checks only up to a size, and
  [Miri](https://github.com/rust-lang/miri) looks for misuse of memory while the
  tests run.
- **tested**: tests only.

The parts from `charsets` to `x509` read and write packets and other data. Where such
a part is proved by itself, what it reads and what it writes is what its RFC says.

Three things hold for the whole table. A writer is given room for what it writes.
Lengths stay well below the largest `usize`. Memory you bring gives back what was
written to it, and a copy of it holds the same.

| Part | How far | What, and the theorem |
|---|---|---|
| [The stack](../crates/stack/): link, IP, UDP and TCP | whole | Everything it does is allowed by its RFCs, save two rules on [silly windows](#what-it-does-not-cover) and the [departures](#the-rfc-rules-and-where-we-depart) we list. Every call returns, under three conditions: [`programMeetsRfc`](../crates/stack/verification/proofs/StackProofs/Top/Accept/Final.lean), [`public_net_calls_return`](../crates/stack/verification/proofs/StackProofs/Top/Glue/PollReturnsWhole.lean). [More below](#the-final-theorem-in-everyday-words), with the conditions |
| [`fictionet-net`](../crates/net/), the calls of a program | in part | A new network is the one you asked for, or you get an error: [`new_network_is_as_asked`](../crates/net/verification/proofs/NetProofs/Top/NewNetwork.lean). The calls that open sockets, move data and set or read a socket pass on the stack's calls: [`native_runs_meet`](../crates/net/verification/proofs/NetProofs/Top/OpenCalls.lean), [`data_calls_are_the_stacks`](../crates/net/verification/proofs/NetProofs/Top/DataCalls.lean), [`socket_calls_are_the_stacks`](../crates/net/verification/proofs/NetProofs/Top/SocketCalls.lean). [What is missing](#what-it-does-not-cover) |
| [`ConnectedUdp`](../crates/layers/udp/), a UDP type that `net` does not use | by itself | What it receives and sends follows the UDP RFCs: [`connected_receive_rfc`](../crates/layers/udp/verification/proofs/UdpLayer/Top/Connected/Receives.lean), [`connected_send_rfc`](../crates/layers/udp/verification/proofs/UdpLayer/Top/Connected/Sends.lean) |
| [`fictionet-wire`](../crates/wire/), the simulated network | by itself | No packet is made up, and each one taken is delivered where its route leads, dropped or held, once: [`translated_refines`](../crates/wire/verification/proofs/WireProofs/Top/Refines.lean) |
| [`fictionet-router`](../crates/router/) | in part | If the calls of your devices and of your rule return, every call of the router does, and it comes to rest: [`router_answers`](../crates/router/verification/RouterAcceptance.lean). Over calls that returned, for any rule and any device, everything the router sends is allowed by its routes, its rule, and the packets that came in: [`router_contained`](../crates/router/verification/RouterProofs/Contained/Top/RouterContained.lean) (stated in [`Contained.lean`](../crates/router/verification/RouterAcceptance/Contained.lean)). Both cover a router whose storage is arrays or `Vec`. Not proved: a router on borrowed slices, or with a function as its rule |
| [DHCP engine](../crates/engines/dhcp/) | by itself | Every run of the client and of the server whose calls return is one the RFCs allow, if the client is called no later than its `wake` says: [`client_meets_rfc_rfc`](../crates/engines/dhcp/verification/proofs/DhcpEngine/Top/Client/Rfc.lean), [`server_meets_rfc_rfc`](../crates/engines/dhcp/verification/proofs/DhcpEngine/Top/Server/Rfc.lean). The client's theorem starts at `Builder::build_in`. [`Builder::build`](../crates/engines/dhcp/verification/proofs/DhcpEngine/Effect/Builder/BuildAnswers.lean) returns whenever the allocator clone it calls returns. It gives `Allocation` exactly when the model of `Room::new` refuses a requested table. For a given type, allocator and length, `refused` always gives the same answer in the model, though a real allocator may answer differently each time. Allocation precedes the settings checks. With all tables granted, it answers as `build_in` does on allocated memory of the lengths `layout` gives: [`build_cases`](../crates/engines/dhcp/verification/proofs/DhcpEngine/Effect/Builder/Build.lean). `build_in` makes every client that `build` makes: [`build_starts`](../crates/engines/dhcp/verification/proofs/DhcpEngine/Top/Client/Build.lean). A client asks for the lease that [`Builder::requested_lease`](../crates/engines/dhcp/verification/proofs/DhcpEngine/Effect/Builder/RequestedLease.lean) was given, a part of a second as a whole one. The server's theorem starts at `Builder::build_in` too, and is about the settings that the program gave: every setter [stores what it is given](../crates/engines/dhcp/verification/proofs/DhcpEngine/Effect/Server/Builder/Setters.lean). `build_in` [returns](../crates/engines/dhcp/verification/proofs/DhcpEngine/Top/Server/Allocation.lean) a server or an error, on every memory that keeps the rules of [`server::Memory`](../crates/engines/dhcp/verification/proofs/DhcpEngine/Top/Server/Statement.lean); [`Owned` and arrays](../crates/engines/dhcp/verification/proofs/DhcpEngine/Top/Server/Build.lean) keep them, and a type that you write has to. `Builder::build` answers `Allocation` exactly when a table is refused, in the model above. The server's clock is the last time that it took from the program, in whole milliseconds, after every `step`, `receive` and `clone`: [`server_keeps_time`](../crates/engines/dhcp/verification/proofs/DhcpEngine/Top/Server/Clock/Keeps.lean). That a copy of a table has the rows of the original is asked of the memory; arrays do it. Of a server that `build` made the clock is proved for a program that makes no copy, not for a copied one. Tested, not proved: that each error names what is wrong, and that the tables go back to the allocator when `build` fails |
| [Web server and client](../crates/web/) | tested | The driver that joins sites to HTTP and TCP has no proof yet. The TCP/IP stack and HTTP/1.1 engine have separate proofs. |
| Mail: [SMTP](../crates/engines/smtp/), [IMAP](../crates/engines/imap/), [POP3](../crates/engines/pop3/) and their protocol crates | tested | No proof yet. Their rules in `rfc/message`, `rfc/sasl`, `rfc/smtp`, `rfc/imap` and `rfc/pop3` are written from the RFCs; no proof uses them yet, and they have not been reviewed. |
| [HTTP/1.1 engine](../crates/engines/http1/) | by itself | Every run of a client or a server whose calls return is one RFC 9112 allows, if you hand it events and commands only when it says it has room: [`http1_client_meets_rfc`](../crates/engines/http1/verification/proofs/Http1EngineRuns/Rfc.lean), [`http1_server_meets_rfc`](../crates/engines/http1/verification/proofs/Http1EngineRuns/Rfc.lean) |
| [DNS engine](../crates/engines/dns/) | in part | The server answers from the zones you load, as the RFCs allow: [`responder_meets_rfc`](../crates/engines/dns/verification/proofs/DnsEngine/Top/Responder/LookupMeets.lean). The resolver gives each lookup the result that its replies call for: [`resolver_rfc`](../crates/engines/dns/verification/proofs/DnsEngine/Top/Resolver/Calls.lean). [More below](#the-dns-engine), with the conditions. Not proved: that a query is answered at all, and how long `answer_and_question` and the calls that load take |
| [`charsets`](../crates/protocols/charsets/) | by itself | Which characters each ASN.1 string type allows: [`Repertoire.lean`](../crates/protocols/charsets/verification/proofs/CharsetsProofs/Top/Repertoire.lean) |
| [`dhcp`](../crates/protocols/dhcp/) | by itself | [`decoder_rfc`](../crates/protocols/dhcp/verification/proofs/DhcpRfc.lean), [`encoder_rfc`](../crates/protocols/dhcp/verification/proofs/DhcpRfc.lean) |
| [`dns`](../crates/protocols/dns/) | in part | Which messages it accepts, and their questions and records, but not the name and data of a record: [`parse_message_full`](../crates/protocols/dns/verification/proofs/DnsMessage.lean). Writing a message whose names and data are valid: [`emitter_rfc`](../crates/protocols/dns/verification/proofs/DnsEncoder.lean). Not proved: `Name::labels`, and the values of EDNS options |
| [`domain-names`](../crates/protocols/domain-names/) | in part | Reading and comparing names: [`conforms_rfc`](../crates/protocols/domain-names/verification/proofs/DomainNamesProofs/Top/Rfc.lean). Not proved: `same_reg_name_normalized` |
| [`hpack`](../crates/protocols/hpack/) | by itself | [`decoder_rfc`](../crates/protocols/hpack/verification/proofs/HpackProofs/Top/Top.lean), [`encoder_rfc`](../crates/protocols/hpack/verification/proofs/HpackProofs/Top/EncoderRfc.lean) |
| [`http2`](../crates/protocols/http2/) | by itself | One frame at a time: [`frame_reader_rfc`](../crates/protocols/http2/verification/proofs/Http2Proofs/Top/Top.lean), [`frame_emitter_rfc`](../crates/protocols/http2/verification/proofs/Http2Proofs/Top/Top.lean) |
| [`http3`](../crates/protocols/http3/) | in part | One frame at a time: [`frames_rfc`](../crates/protocols/http3/verification/proofs/Http3Proofs/Top/FramesRfc.lean), [`frame_emit_sound`](../crates/protocols/http3/verification/proofs/Http3Proofs/Top/FrameEmitSound.lean), [`frame_emit_rfc`](../crates/protocols/http3/verification/proofs/Http3Proofs/Top/FrameEmitRfc.lean). Not proved: that every `PRIORITY_UPDATE` frame is read and written, that settings of more than 128 entries or 2048 octets are written, and `Priority` |
| [`huffman`](../crates/protocols/huffman/) | by itself | [`decode_into_rfc`](../crates/protocols/huffman/verification/proofs/HuffmanProofs/Top/Top.lean), [`encode_rfc`](../crates/protocols/huffman/verification/proofs/HuffmanProofs/Top/Top.lean) |
| [`ip`](../crates/protocols/ip/) | in part | IPv4, IPv6 with at most 8 options in a packet, and ICMP: [`ipv4_datagram_decode`](../crates/protocols/ip/verification/proofs/Ipv4Decode.lean), [`ipv4_encoder_contract`](../crates/protocols/ip/verification/proofs/Ipv4EncodeComplete.lean), [`ipv6_datagram_decode`](../crates/protocols/ip/verification/proofs/Ipv6Valid.lean), [`ipv6_encoder_contract`](../crates/protocols/ip/verification/proofs/Ipv6Encoder.lean), [`icmp4_message_decode`](../crates/protocols/ip/verification/proofs/IcmpMessage.lean), [`icmp6_message_decode`](../crates/protocols/ip/verification/proofs/IcmpMessage.lean), [`icmp4_encoder_contract`](../crates/protocols/ip/verification/proofs/IcmpEncoder.lean), [`icmp6_encoder_contract`](../crates/protocols/ip/verification/proofs/IcmpEncoder.lean). Not proved: `icmp::encode_v4` and `icmp::encode_v6`, which join the proved steps into one call |
| [`json`](../crates/protocols/json/) | by itself | I-JSON (RFC 7493), within the limits you set. Writing is proved for documents that it read: [`decode_ijson`](../crates/protocols/json/verification/proofs/JsonProofs/Top/JsonRfc.lean), [`decode_complete`](../crates/protocols/json/verification/proofs/JsonProofs/Top/JsonRfc.lean), [`encode_decode_roundtrip`](../crates/protocols/json/verification/proofs/JsonProofs/Lemmas/DocumentRoundtrip.lean) |
| [`link`](../crates/protocols/link/) | by itself | Ethernet, ARP and Neighbor Discovery: [`eth_decode_rfc`](../crates/protocols/link/verification/proofs/LinkRfc.lean), [`eth_encode_rfc`](../crates/protocols/link/verification/proofs/LinkRfc.lean), [`arp_decode_rfc`](../crates/protocols/link/verification/proofs/LinkRfc.lean), [`nd_receive_rfc`](../crates/protocols/link/verification/proofs/LinkRfc.lean), [`nd_put_message_rfc`](../crates/protocols/link/verification/proofs/LinkRfc.lean) |
| [`modbus`](../crates/protocols/modbus/) | by itself | [`frame_stream_rfc`](../crates/protocols/modbus/verification/proofs/ModbusProofs/Top/Rfc.lean), [`encode_adu_rfc`](../crates/protocols/modbus/verification/proofs/ModbusProofs/Top/Rfc.lean), and one for each kind of request |
| [`mptcp`](../crates/protocols/mptcp/) | by itself | [`decode_rfc`](../crates/protocols/mptcp/verification/proofs/MptcpProofs/Top/Rfc.lean), [`encode_rfc`](../crates/protocols/mptcp/verification/proofs/MptcpProofs/Top/Rfc.lean) |
| [`prefix-int`](../crates/protocols/prefix-int/) | by itself | [`decode_rfc`](../crates/protocols/prefix-int/verification/proofs/PrefixIntProofs/Lemmas/Top.lean), [`encode_rfc`](../crates/protocols/prefix-int/verification/proofs/PrefixIntProofs/Lemmas/Top.lean) |
| [`tcp`](../crates/protocols/tcp/) | in part | [`decode_rfc`](../crates/protocols/tcp/verification/proofs/TcpSegment.lean), [`encode_rfc`](../crates/protocols/tcp/verification/proofs/TcpSegment.lean). `decode_received` and `begin_established` are proved with the TCP layer: [`decode_received_total_rfc`](../crates/layers/tcp/verification/proofs/TcpLayer/Lemmas/Calls/TakeSegSpec/Decode.lean), [`begin_established_spec`](../crates/layers/tcp/verification/proofs/TcpLayer/Lemmas/Segment/Out/BeginEstablishedSpec.lean). Not proved: `pseudo_const` on its own |
| [`udp`](../crates/protocols/udp/) | in part | [`read_rfc`](../crates/protocols/udp/verification/proofs/UdpDatagram.lean), [`write_rfc`](../crates/protocols/udp/verification/proofs/UdpDatagram.lean). Not proved: `tunnel_protocol` |
| [`asn1`](../crates/protocols/asn1/) | in part | Headers, and simple values with times and UTF-8 text; writing headers in DER: [`header_encode_rfc`](../crates/protocols/asn1/verification/proofs/Asn1Proofs/Top/Encode.lean), [`contents_decode_rfc`](../crates/protocols/asn1/verification/proofs/Asn1Proofs/Lemmas/Prim.lean). Not proved: values inside values |
| [`http1`](../crates/protocols/http1/) | in part | Reading one message, by the strict choice where the RFC leaves one: [`server_request_rfc`](../crates/protocols/http1/verification/proofs/Http1DecoderRequestRfc.lean), [`client_response_rfc_of`](../crates/protocols/http1/verification/proofs/Http1DecoderResponseRfc.lean). Writing, its lines and bodies: [`send_body_encode`](../crates/protocols/http1/verification/proofs/Http1RfcSendFull.lean). Not proved: that it writes no field that a sender may not send |
| [`httpsig`](../crates/protocols/httpsig/) | in part | Structured fields: [`field_rfc`](../crates/protocols/httpsig/verification/proofs/HttpsigProofs/Top/FieldRfc.lean). Not proved: reading `Signature-Input`, or the text that is signed |
| [`jose`](../crates/protocols/jose/) | in part | A token it accepts is valid, if the Ed25519 check you give it is right: [`verify_jws_rfc`](../crates/protocols/jose/verification/proofs/JoseProofs/Top/PublicRfc.lean), [`verify_jwt_rfc`](../crates/protocols/jose/verification/proofs/JoseProofs/Top/PublicRfc.lean). Not proved: that it accepts every valid one |
| [`keys`](../crates/protocols/keys/) | in part | Which private keys it accepts, once the DER is read: [`one_asymmetric_key_rfc`](../crates/protocols/keys/verification/proofs/KeysProofs/Top/Parse.lean), [`ec_private_key_rfc`](../crates/protocols/keys/verification/proofs/KeysProofs/Top/Parse.lean). Not proved: keys with attributes, RSA-PSS keys, an RSA key with its public key beside it, and writing |
| [`qpack`](../crates/protocols/qpack/) | in part | [`decoder_rfc`](../crates/protocols/qpack/verification/proofs/QpackProofs/Lemmas/Top.lean), [`section_octets_rfc`](../crates/protocols/qpack/verification/proofs/QpackProofs/Top/Emitters.lean). Not proved: going on with a section that had to wait |
| [`quic`](../crates/protocols/quic/) | in part | What it reads or writes is right, for frames, packets and transport parameters: [`frame_read_rfc`](../crates/protocols/quic/verification/proofs/QuicProofs/Top/FrameRfc.lean), [`frame_write_rfc`](../crates/protocols/quic/verification/proofs/QuicProofs/Top/FrameWriteRfc.lean), [`packet_read_rfc`](../crates/protocols/quic/verification/proofs/QuicProofs/Top/PacketRfc.lean). Not proved: that it reads every valid one, `Route`, and the smoothed round-trip time |
| [`ssh`](../crates/protocols/ssh/) | in part | Packets and transport messages, if the MAC you give it is right: [`open_rfc`](../crates/protocols/ssh/verification/proofs/SshProofs/Top/Rfc.lean), [`seal_rfc`](../crates/protocols/ssh/verification/proofs/SshProofs/Top/Rfc.lean), [`message_parse_rfc`](../crates/protocols/ssh/verification/proofs/SshProofs/Lemmas/RfcMessages.lean). Not proved: reading login messages, and the messages of the key exchange |
| [`tls`](../crates/protocols/tls/) | in part | Reading the records and messages of TLS 1.3: [`plaintext_decode`](../crates/protocols/tls/verification/acceptance/ProtoTlsAcceptanceRecords.lean), [`clientHello_decode`](../crates/protocols/tls/verification/acceptance/ProtoTlsAcceptanceBodies.lean), [`clientHello_complete`](../crates/protocols/tls/verification/acceptance/ProtoTlsAcceptanceBodies.lean). Not proved: writing message bodies, and TLS 1.2 |
| [`x509`](../crates/protocols/x509/) | in part | Tags, names and PEM labels: [`certificate_tag_rfc`](../crates/protocols/x509/verification/proofs/X509Proofs/Lemmas/Codec.lean). Not proved: that a certificate is read right |
| [`streams`](../crates/interfaces/streams/), one stream of many as a byte stream | in part | The adapter `Over` passes on what it is given, once and in order; what goes out, until the stream refuses a write or is gone: [`up_run`, `down_run`](../crates/interfaces/streams/verification/proofs/StreamsProofs/Top/Over.lean) |
| [`fictionet-kdf`](../crates/base/crypto/kdf/), key derivation | by itself | The translated HMAC with the translated SHA-256 writes the RFC 2104 value into any 32-byte output buffer for every key and message ([`hmac_sha256`](../crates/base/crypto/kdf/verification/proofs/KdfProofs/Top/HmacSha256.lean)). The generic results hold if the hash is right, with blocks of at most 128 octets, a secret is at least as long as the hash's output, and a nonce has at least 8 octets: [`translated_obligations`](../crates/base/crypto/kdf/verification/proofs/KdfProofs/Top/Obligations.lean), [`translatedSchedule_obligations`](../crates/base/crypto/kdf/verification/proofs/KdfProofs/Top/Obligations.lean) |
| [`fictionet-codec`](../crates/base/codec/) and [`fictionet-core`](../crates/base/core/) | in part | The Internet checksum, numbers and timers: [`internet_calls_rfc`](../crates/base/codec/verification/proofs/CodecRfc/Checksum.lean), [`uint_read_be_rfc`](../crates/base/codec/verification/proofs/CodecRfc/Numbers.lean), [`timers_refines`](../crates/base/core/verification/proofs/Timers.lean) |
| [`fictionet-block`](../crates/base/block/), the memory of a network | checked | Kani and Miri. [The memory of a network](#the-memory-of-a-network) has the list |
| [The C API](../crates/fictionet-c/) | checked | Its allocator by Kani; its calls by tests, also under Miri |
| [TLS adapter](../crates/tls-rustls/), over rustls; [ciphers and hashes](../crates/base/crypto/), over RustCrypto | tested | No proof |
| [SSH engine](../crates/engines/ssh/) | in part | [Packet selection in a given state](../crates/engines/ssh/verification/proofs/SshEngine/Top/Strict.lean). With no sending keys yet, a pending or agreed strict offer and a byte view of each name, the server refuses generic commands or reports a full queue and selects only exchange messages or a disconnect. Processing a received packet queues no transport message, unless it ends the connection, and an unknown transport message waits for its answer. [Packet order over public calls](../crates/engines/ssh/verification/proofs/SshEngine/Top/Run.lean), from `Builder::build` on and whatever the settings are, assumes stable name bytes and clones that preserve them. [Shared byte slices](../crates/engines/ssh/verification/proofs/SshEngine/Top/Slice.lean) meet both conditions. With strict exchange agreed, the adapter receives a prefix of KEXINIT, KEXDH_REPLY, NEWKEYS, possibly ending early with DISCONNECT. Later packets are unrestricted. [A channel's window over public calls](../crates/engines/ssh/verification/proofs/SshEngine/Top/WindowRun.lean), from `Builder::build` on, whatever the settings are and whatever the client sends, assumes stable byte views: what waits for the program and the window the server still counts are at most `window_bytes`, and so are, on a channel that the packets show open and counted by the packets alone, what waits and what the client may still send. For a client that breaks RFC 4254 section 5.3 the second part can say less, as the text of [`Bounded`](../crates/engines/ssh/verification/proofs/SshEngine/Top/Window.lean) lists |
| The engines for [HTTP/2](../crates/engines/http2/), [HTTP/3](../crates/engines/http3/), [Modbus](../crates/engines/modbus/) and [Multipath TCP](../crates/engines/mptcp/) | tested | No proof |

Not in the table: `pz` and the other `interfaces`, whose lemmas the proofs above use;
`simd`, which is [trusted](#what-it-rests-on); `fictionet`, which gives the crates one
name; and the example in `web-apps`, which has tests only.

## The final theorem, in everyday words

Take any network that `Builder::build` makes. Let any packets arrive, in any
order, damaged or hostile. Let the program make any calls, with any arguments,
and poll early, late or not at all. After every call:

- **What it does is allowed.** Everything the link, IP, UDP and TCP layers did
  is allowed by their RFCs, at the settings the program asked for, apart from the
  [departures](#the-rfc-rules-and-where-we-depart) we list and two rules on
  [silly windows](#what-it-does-not-cover). UDP's
  own theorem asks only that the length field can say how long a datagram is.
  That it is no longer than its destination takes is proved of the whole stack.
- **The packets are the real ones.** The frames that the RFC rules are checked
  on are the ones the device gave and took in that call. On Ethernet, an IPv4
  packet from an address of the interface to a single host goes to a hardware
  address that the program or an ARP packet gave for its next hop, not always the
  latest one. This holds until an ICMP Redirect comes. On Ethernet, an IPv6
  packet of UDP or TCP from an address of the interface to a single host goes to a
  hardware address that a valid Neighbor Discovery message gave for its next hop,
  not always the latest one either.
  [NextHop.lean](../crates/stack/verification/proofs/StackProofs/Acceptance/NextHop.lean)
  and
  [NextHop6.lean](../crates/stack/verification/proofs/StackProofs/Acceptance/NextHop6.lean)
  say what the next hop is, and where broadcasts, groups and later fragments go.
- **Nothing due is left undone.** A poll does all that is due, however late it
  comes, with two exceptions: a poll in which the device refused a frame, and, for
  what TCP and UDP have to send, a poll in which 64 of their packets went to the
  host's own addresses. A TCP connection with nothing in flight is left with no
  data that may go. With data in flight, the theorem asks that retransmissions,
  window probes and ACKs go in time, but not that more data goes before the next
  ACK.
- **It asks to be woken in time.** `poll_at` and `poll_delay` name a time that
  is early enough for the next thing due.
- **The program is told the truth.** Each answer, refusal and status agrees
  with what happened, and a setting changes only by the call that changes it.

The theorem is `StackAccept.programMeetsRfc` in
[Final.lean](../crates/stack/verification/proofs/StackProofs/Top/Accept/Final.lean).
What it says, `ProgramMeetsRfc`, is in
[WholeStack.lean](../crates/stack/verification/proofs/StackProofs/Acceptance/WholeStack.lean),
whose first pages explain each part.

A second theorem, `public_net_calls_return` in
[PollReturnsWhole.lean](../crates/stack/verification/proofs/StackProofs/Top/Glue/PollReturnsWhole.lean),
says that after any such run the next call returns. So no call panics, overflows,
indexes out of bounds or loops for ever, on 32-bit and 64-bit machines. Three
things are asked for: the device's own functions return, the device runs out of
waiting frames, and the random stream for port numbers has bytes left.

In this repository the four layer crates and the stack crate are built for release
without Rust's overflow checks (`overflow-checks = false` in
[Cargo.toml](../Cargo.toml)). For a program's calls on a `Net`, this second theorem
stands in their place: where the three things hold, no arithmetic in such a call
overflows. Where one of them does not hold, it says nothing, and an overflow in
these crates would wrap without a panic. It also says nothing of a layer crate used
by itself, nor of the calls of `fictionet-router`, which is built on the same crates
with the same profile. The router's calls have their own theorem, `router_answers`,
with the limits that the [table](#part-by-part) names, and its own crate keeps the
checks.

When a program reads the `status` of a TCP socket and calls `send` on it next, `send` takes
as many octets as the status had room for, `send_capacity - send_queue`, or all of them if
they are fewer, unless it is refused. The theorem is `sendsWhatFits` in
[SendsWhatFits.lean](../crates/stack/verification/proofs/StackProofs/Top/Accept/SendsWhatFits.lean),
stated in
[SendsWhatFits.lean](../crates/stack/verification/proofs/StackProofs/Acceptance/SendsWhatFits.lean).

## One TCP connection between two hosts

Two programs, each with its own network, talk over one TCP connection. What one
program reads is the start of what the other wrote, in both directions and after
every call: nothing out of order, twice, missing or made up. The network between
them may lose, repeat, reorder and delay packets. The theorem is `pairDelivers`
in [Delivers.lean](../crates/stack/verification/proofs/StackProofs/OnePair/Delivers.lean),
and [OnePair.lean](../crates/stack/verification/proofs/StackProofs/Acceptance/OnePair.lean)
has what it says.

It is about one given connection on each host, and asks two things of them:

- **They talk to each other.** Every segment that one end processes, the other
  end sent in an earlier call. Resets, and segments that TCP drops, may come from
  anywhere.
- **No segment is too old.** From the call that sends a segment to the one that
  processes it, neither end sends more than 2^30 bytes of new data. TCP's sequence
  numbers have 32 bits and repeat, so they cannot tell a very old segment from a
  new one.

It does not say that the data arrives, when a program learns that the other end
has finished, or which connections belong together when ports are used again. It
does not cover a connection that was opened with a SYN cookie. An example in the
proofs shows that both conditions can hold: the segments of a real run of two
networks, with data in both directions and a lost segment that is sent again. Lean
checks the logs we wrote from that run, not the run itself.

## What it does not cover

**Your device and your program.** The theorems hold for any program, and for
any device whose functions return. They do not say that yours are right.

**Silly windows, and what TCP should do.** RFC 9293 says that a TCP must keep
both sides from sending many small segments into small windows (MUST-38 and
MUST-39). The stack does this, and tests look at it, but the theorem does not ask
for it. Nor does it ask for what the RFCs only recommend to TCP: an ACK for at
least every second full segment, a duplicate ACK at once for a segment out of
order, Nagle's algorithm, fast retransmit, and a smaller congestion window after
an idle time. These rules are written down as `EndpointRecommended` in
[Recommended.lean](../rfc/tcp/TcpProtoSpec/Endpoint/Recommended.lean), and that the
stack keeps them is not proved.

**A build without CUBIC.** The code that is translated has the feature
`socket-tcp-cubic`, which is on by default. Without it some lines of TCP are left
out of the program, and no proof is about that build.

**A build with `small`.** The code is translated without the feature `small`. With
it the same lines are compiled with other hints on inlining, and a new network keeps
4 ICMP messages by default, not 16. What is proved of a network holds for every
number from 4 on. The one claim that is about the build without `small` alone is that
`Limits::new` and `Net::builder` start from 16
([`SettingsKept`](../crates/net/verification/proofs/NetProofs/Acceptance/NewNetwork.lean)).

**The calls of `fictionet::net`.** The theorem is about the calls of the `stack`
crate, which these pass on. For `poll`, and the calls on addresses, routes and
groups, what they must do is
[stated](../crates/net/verification/proofs/NetProofs/Acceptance/NetworkCalls.lean),
with what the statement leaves out, and
[proved](../crates/net/verification/proofs/NetProofs/Top/NetworkCalls.lean).
So it is for the calls that open a socket, take a connection or close
([statement](../crates/net/verification/proofs/NetProofs/Acceptance/OpenCalls.lean),
[proof](../crates/net/verification/proofs/NetProofs/Top/RefusalsMeet.lean)).
Nothing is proved of `phy::Loopback` and of the calls that take a closure to write,
such as `send_with`. They are not translated.

**What the statement leaves open.**
[WholeStack.lean](../crates/stack/verification/proofs/StackProofs/Acceptance/WholeStack.lean)
lists it under "What it does not say". Three points are not in that list. If IP
refuses one TCP segment and sends another, a stack that mixed up the two would not
be caught. Nothing is said of how much work a poll takes. And an attacker can fill
the places for new connections and for fragments, though never use more memory.

## Heap or memory of your own

The final theorem holds for any memory that reads back what was written to it.
Arrays, slices and `Vec` are proved to be such memory. There are two ways to
make a network, and one setup inside:

- **`Builder::build`** allocates the memory, on any allocator. Whatever the
  allocator refuses, it is proved to make the network you asked for, or to answer
  `Allocation` with every block given back.
- **`Builder::build_in`** makes its blocks in an array of octets that you lend.
  `Limits::memory_bytes` is proved to be what those blocks need together. With as
  many octets, `build_in` is proved to make the network you asked for, and never to
  lack memory. With fewer it answers `TooSmall`.

[The memory of a network](#the-memory-of-a-network) says what stays trusted.

## What it rests on

If one of these is wrong, a theorem can be true and the program still fail:

- **The translation.** [Charon](https://github.com/AeneasVerif/charon) and
  [Aeneas](https://github.com/AeneasVerif/aeneas) translate the Rust correctly, and
  Aeneas's model of the Rust standard library is right about arrays, slices and
  `Vec`. We use our own [fork of Aeneas](https://github.com/amlalabs/aeneas) at
  commit `7c0bd56293c`, three commits on top of upstream's `0d21a9ec7bb`. They
  translate each crate by itself, so that its Lean files import those of the
  crates it uses; they add models of `AsRef` and `AsMut` for slices, references
  and `Vec`; and they make the translation faster. Trusting the translation means
  trusting these too. For the Internet checksum we trust only that the target selects one of
  the two translated loops, `sum_le_halves` or `sum_le_widened`. The proof of
  `sum_le_spec` and the bound on steps cover both choices.
  For `fictionet-net` we wrote by hand what Rust does when a program reads or writes
  through a reference
  ([References.lean](../crates/net/verification/proofs/NetProofs/Lemmas/Calls/References.lean)),
  for `fictionet-engine-dns` that `str::as_bytes` gives the octets of a text
  ([AsBytes.lean](../crates/engines/dns/verification/proofs/DnsModels/AsBytes.lean)),
  for `fictionet-engine-dhcp` what the `clone` of an `Option` is
  ([OptionClone.lean](../crates/engines/dhcp/verification/proofs/DhcpModels/OptionClone.lean)),
  and for both, `fictionet-engine-ssh`, `fictionet-core`, `fictionet-stack` and
  `fictionet-net` what `core::time::Duration` is: seconds, and nanoseconds below
  1,000,000,000, with its `ZERO`, `as_secs`, `subsec_nanos`, `from_micros`,
  `from_millis` and `==`
  ([Duration.lean](../crates/base/core/verification/proofs/CoreModels/Duration.lean)).
  `MODELED` in [main.rs](../tools/xtask/src/main.rs) has a row for each of these that a
  crate's translation names. Of the 13 rows for core, the stack and net, five are for the type and for the two
  functions with which core reads a span. Six are for functions that the crate itself
  doesn't call: Aeneas names them because a crate that it uses does. The other two are the
  stack's `from_micros` and `from_millis`, which only the stack calls. Their models
  are the division and the remainder in the standard library's source of Rust 1.101.0,
  where no step can overflow, and a run over 304 million numbers, with every remainder at
  both ends of `u64`, found no difference.
  For `Builder::build` of the DNS and DHCP engines, an allocator gives or refuses each
  part, and answers equal requests alike
  ([Room.lean](../crates/base/block/verification/proofs/BlockModels/Room.lean)). One that
  gives a part and then refuses an equal one is not covered.
- **The compiler and the machine.** rustc and LLVM turn the Rust into machine code
  that does the same, and the processor runs it as its manual says.
- **Lean.** It accepts no wrong proof. The theorems use only its three standard
  axioms: `propext`, `Classical.choice` and `Quot.sound`.
- **The memory of a network** does what the proofs assume of it. The [next
  section](#the-memory-of-a-network) says what is assumed, and what checks it.
- **Memory you write yourself.** A program can implement `Memory` of a layer for types
  of its own. Their `as_ref` and `as_mut` must return the same values each time, until
  one is written. For IP's `more_message_bytes`, each request must return without a
  panic, and be answered whole or refused: then there are as many octets as asked for or
  more, the old ones first and unchanged, or those from before. For every memory that a
  network gives IP this is proved
  ([GrowsLawfully.lean](../crates/net/verification/proofs/NetProofs/Top/GrowsLawfully.lean)),
  for an allocator that answers each request: granted, with the places asked for and the
  old values in them, or refused, with nothing changed.
- **Vector instructions.** `json`, `jose` on top of it, and the checksum
  `internet_simd` use them. The stack does not. The proofs see plain Rust in their place. Tests compare the
  two, and [TRUSTED.md](../crates/base/simd/TRUSTED.md) lists each instruction and
  the machines the tests ran on.
- **The rules.** What we wrote in Lean says what the RFCs say. People have to judge
  that, and two things help. `cargo xtask rfc-quotes` checks that each quote
  of an RFC beside a rule is in that RFC, but not that the rule means the same. Files named
  `Wrong*.lean` have broken programs, and proofs that a statement refuses them. That
  shows that it asks for something, but not that it refuses every broken program.

## The memory of a network

`Builder::build` takes its memory from any allocator, in Rust or, through
`fnet_create`, in C. It is proved for a heap that may refuse any request,
whatever it answered before
([Heap.lean](../crates/net/verification/proofs/NetProofs/Acceptance/Heap.lean)).
When everything is granted, the network owns every block. When a request is
refused, the answer is `BuildError::Allocation`, and every block has gone back.
The network keeps the allocator, for its tables of TCP and UDP sockets and for its
ICMP messages. A table grows when a socket is opened and there is no place for it.
That heap too may refuse any request, and the table then holds what it held. A
socket takes the memory for its buffers when it is opened, and gives it back when
its place is free again, or earlier: a connection in TIME-WAIT that the program
closed has no memory for the four minutes it waits
([ConnectionsGrow.lean](../crates/net/verification/proofs/NetProofs/Acceptance/ConnectionsGrow.lean)). A
connection with many small packets on their way asks for a larger table of them when
it sends. When that is refused, it keeps the table it has, with every packet in it
([`grow_sent_refused`](../crates/layers/tcp/verification/proofs/TcpLayer/Lemmas/Flight/GrowRefused.lean)).
On memory that gives every larger table, each segment and the growth after it leave the
packets and send times that a table of the full size has
([`KeepsUp.sent`](../crates/layers/tcp/verification/proofs/TcpLayer/Lemmas/Flight/AlikeGrown.lean)).
One thing is tested and not proved: that a table which never gets more memory keeps
every packet that may have to go again for a smaller path MTU.
The octets of the ICMP messages that wait to be sent come from that heap too. They
start with room for a few and grow when one does not fit. When the heap refuses them,
that one message is lost. For a heap whose state keeps a list of the requests it
refused, it is proved that each lost message has its own refused request on that list
([MessagesLost.lean](../crates/net/verification/proofs/NetProofs/Acceptance/MessagesLost.lean)).
For any other heap nothing is said about why a message was lost, and no theorem
carries the result from the one to the other.
`listen`, `connect` and `bind_udp` answer `Full` only when that heap refused them or
when the table has 4,294,967,296 places, and `listen` also when TCP has given out its
2^64 - 1 names for connections. In lent memory nothing is asked for later: `Full`
means there that too few free places had buffers of the sizes asked for
([ConnectionsGrow.lean](../crates/net/verification/proofs/NetProofs/Acceptance/ConnectionsGrow.lean),
[BindGrows.lean](../crates/net/verification/proofs/NetProofs/Acceptance/BindGrows.lean)).

A `clone` of a network is proved to be that network, on the clone of its allocator:
the same connections, datagrams, free places, timers and random streams
([Clone.lean](../crates/net/verification/proofs/NetProofs/Top/Clone.lean)). When the
clone of the allocator equals it, so do the two networks, and from there on the same
calls give the same results on each, taken alone. When it answers alike and is not
equal, only this is proved: the tables of each grow alike. For an allocator whose
clone answers differently, nothing is said of what the two do later. That can happen
with one allocator behind both networks: what the one takes, the other may then be
refused.

`Builder::build_in`, and `fnet_new` in C, take their memory from octets you lend.
It is proved for a heap that grants every request while it has octets enough
([LentMemory.lean](../crates/net/verification/proofs/NetProofs/Acceptance/LentMemory.lean)).
Lean does not know the size of a Rust type, so the proof holds whatever the sizes
are. Its tables do not grow.

Between those heaps and your allocator or octets there is code that Aeneas does not
take. It is trusted: the proofs rest on it, and other checks look at it. It is the
code that asks your allocator for memory, and the storage file `room.rs`. A
translated function answers equal requests alike, and an allocator does not. When a
table grows, and by how much, is translated and proved.

| Trusted | Where | What checks it |
|---|---|---|
| A new room has the places asked for and no value, or is refused. It keeps the values put in it, in order, and `push` refuses past its places | `crates/base/block/src/room.rs`, assumed as in [Room.lean](../crates/base/block/verification/proofs/BlockModels/Room.lean) | Kani: `octets_stay_in_order`, and for a new room of any length `one_octet_in_any_length`, `one_wide_value_in_any_length`, `one_empty_value_in_any_length`; Miri |
| A room's block has the size and alignment asked for, and goes back once, with both; nothing is left after a refusal | `room.rs` | Kani: `one_octet_in_any_length`, `one_wide_value_in_any_length`, `one_empty_value_in_any_length`, `too_large_a_layout_is_refused`; Miri |
| A room that grows keeps its values, and is as it was after a refusal | `room.rs` | Kani: `a_grown_room_keeps_its_values`; Miri |
| Each value is dropped once | `room.rs` | Kani: `each_value_is_dropped_once`; Miri, also when a `drop` or a `clone` panics |
| A room cut from lent octets lies inside them, aligned, and shares no octet with another; what is left stays whole when there is too little | `crates/base/block/src/room/borrowed.rs` | Kani: `octets_then_wide_values_cut_anywhere`, `wide_values_then_words_cut_anywhere`, `empty_values_then_octets_cut_anywhere`; Miri |
| As many octets as `octets_for` says are always enough, wherever they begin, and no more are used | `room/borrowed.rs`, a number Lean knows nothing of: [OctetsFor.lean](../crates/base/block/verification/proofs/BlockModels/OctetsFor.lean) | the same Kani proofs; a test at every offset from 0 to 16 |
| What is written through `Room::get_mut` or `Values::get_mut` is what `get` reads then; `Room::close` takes a full room only, and `Values::open` gives it back full | `room.rs`, assumed as in the same file | Kani: `a_change_stays_and_a_closed_room_opens_full`, `a_room_with_an_empty_place_stays_open`; Miri |
| `Room::one` takes a value when the room has a place and no value is in it; `One::get` reads that value, and what is written through `One::get_mut` is what it reads then. The value is dropped once | `room.rs`, assumed as in the same file | Kani: `one_value_stays_as_it_is_written`, `one_value_is_dropped_once`; Miri |
| `Table::grow`: the values stay; when it is granted, there are the places asked for; when it is refused, the table has the places it had | `crates/base/block/src/table.rs`, safe code over `Room::grow`, assumed as `Grows.grow` in [Heap.lean](../crates/net/verification/proofs/NetProofs/Acceptance/Heap.lean) | tests, under Miri: `a_table_grows_and_keeps_what_is_in_it`; `a_table_has_the_places_it_was_granted`; `a_table_that_is_refused_room_is_as_it_was`, `a_refused_table_keeps_its_places_too` |
| A request for no places is granted, and asks the allocator for nothing | `room.rs`, so written by hand in Lean, as `onAllocator` in [Heap.lean](../crates/net/verification/proofs/NetProofs/Acceptance/Heap.lean), which is proved to be a heap that tables grow from ([HeapOfAllocator.lean](../crates/net/verification/proofs/NetProofs/Acceptance/HeapOfAllocator.lean)) | Kani: `one_octet_in_any_length`; tests, under Miri: `no_octets_ask_the_allocator_nothing` |
| `Block::clone` and `Table::clone`: the same values and as many places | `block.rs`, `table.rs`, safe code, assumed as `CloneallocvecVec` and `tableClone` in [CloneOwned.lean](../crates/net/verification/proofs/NetProofs/Acceptance/CloneOwned.lean) | Kani: `a_cloned_block_is_its_own`, `a_cloned_table_is_its_own`; tests, under Miri: `a_clone_has_memory_of_its_own`, `a_clone_of_a_table_has_the_same_room` |
| The `clone` that Rust derives for `OnHeap` and `HeapOf`: the clone of the table and of the allocator | `crates/net/src/iface/heap.rs`, assumed as `onHeapClone` in `CloneOwned.lean` | tests on a network: `a_copy_and_its_original_grow_apart`, `every_block_comes_from_the_allocator_and_goes_back` |
| A `clone` of a network that is refused memory ends the program | `block.rs`, `table.rs` | a test that refuses each request in turn: `a_copy_that_is_refused_ends_the_program` |
| `Filling::new`, `Filling::cut`, `Block::repeat` | `block.rs`, safe code | tests, under Miri |
| `HeapOf` answers as the heap of the proof does, `build` hands its allocator to it, and `DEFAULT_ALLOCATOR` is the global one | `crates/net/src/iface/heap.rs`, `net/builder.rs`, `crates/base/block/src/allocator.rs`, safe code | tests with an allocator that refuses its n-th request, for every n |
| A `Region` answers as the heap of the proof for lent octets does, and `build_in` hands it all of them, and their number | `crates/net/src/iface/borrowed.rs`, `net/builder.rs`, safe code | tests, one with an octet too few |
| `fnet_new` hands the network all the octets after its own | `crates/fictionet-c/src/memory.rs` | tests; Miri |
| Three C functions are one Rust allocator | `crates/fictionet-c/src/allocator.rs` | Kani: `a_block_goes_back_as_it_came`, `a_changed_block_keeps_its_octets`; Miri; tests |

When the stack refuses the memory it was given (`BuildError::ArenasRefused`,
more sockets than it can number), Rust drops that memory. A test shows that it goes
back, not a proof.

Kani tries every answer an allocator may give. The proofs named `in_any_length`, `too_large_a_layout_is_refused` and
`a_block_goes_back_as_it_came` hold for every length, the last one for alignments up to
4,096. `octets_stay_in_order`, `each_value_is_dropped_once`,
`a_change_stays_and_a_closed_room_opens_full` and the two named `is_its_own` go up to
3 values, `one_value_stays_as_it_is_written` and `one_value_is_dropped_once` up to 3
places, `a_grown_room_keeps_its_values` up to 4 values, and
`a_changed_block_keeps_its_octets` up to 8 octets and an alignment of 16: they say
nothing of larger ones. Those named `cut_anywhere` hold for up to 2^40 octets that begin at any of 128
offsets. Kani stops at a panic, so what happens after one is checked by Miri only.
`cargo xtask verify` runs neither; both are run by hand:

```sh
cargo install --locked kani-verifier --version 0.69.0 && cargo kani setup
cargo kani -p fictionet-block && cargo kani -p fictionet-c
cargo +nightly miri test -p fictionet-block --test block
cargo +nightly miri test -p fictionet-c --test main -- --skip c::
```

All 18 Kani proofs passed on 2027-01-01, in one run with Kani 0.69.0 and CBMC
6.11.0. The longest, `a_grown_room_keeps_its_values`, took 249 seconds.
Both Miri runs passed on the same day, 17 tests and 73, with Miri 0.1.0 (2026-12-23).

## The DNS engine

### The server

- **What it answers.** In every run of calls from `Builder::build_in` on, it
  answers the queries it takes as the RFCs allow, from the data it holds:
  [`responder_meets_rfc`](../crates/engines/dns/verification/proofs/DnsEngine/Top/Responder/LookupMeets.lean).
  From the zone you load to the octets of the reply: when you load one zone of
  class IN and records into it, and each call accepts them, a query over UDP
  without EDNS for the addresses of a name that has some is answered with exactly
  the addresses you loaded, with their TTLs, if the name is not delegated and the
  reply fits 512 octets, the buffer and the number of records the server was made
  for
  ([`engine_answers`](../crates/engines/dns/verification/proofs/DnsEngine/Top/Loaded/Reply.lean),
  stated in
  [Answer.lean](../crates/engines/dns/verification/proofs/DnsEngine/Top/Loaded/Answer.lean)).
  Whatever you load, in any number of zones and of any record type, a reply of
  `answer` to a query that decodes comes from it: it is one that the RFCs allow a
  server with these records, it holds only records that the query leads to, copies
  from a wildcard or a DNAME included, and it is cut only if it is too long for
  the transport, the query's OPT record or the `udp_reply_bytes` that you set
  ([`engine_answers_from_loaded`](../crates/engines/dns/verification/proofs/DnsEngine/Top/Loaded/FromLoads.lean),
  stated in
  [Given.lean](../crates/engines/dns/verification/proofs/DnsEngine/Top/Loaded/Given.lean)).
  No two zones that you load have the same handle
  ([`engine_tells_zones_apart`](../crates/engines/dns/verification/proofs/DnsEngine/Top/Loaded/EngineHandles.lean),
  stated in
  [Handles.lean](../crates/engines/dns/verification/proofs/DnsEngine/Top/Loaded/Handles.lean)).
  When the aliases that a query leads to form a loop, no answer is owed. This is
  proved of standard queries (OPCODE 0) with exactly one question and EDNS version
  0 or no EDNS: a reply with NOERROR, NXDOMAIN or YXDOMAIN breaks the rules
  whatever records it has, if the zones keep the rules for their data
  ([`nothing_owed`](../crates/engines/dns/verification/proofs/DnsEngine/Top/Loaded/NothingOwed.lean)),
  and the zones of every loaded server do (`well_kept`). When one RRset is to
  answer a query of type ANY and the lookup runs out of room, it has tried every
  type that a record of the server has, and there was no room for any of them
  ([`any_tries_every_type`](../crates/engines/dns/verification/proofs/DnsEngine/Lemmas/Responder/Lookup/Start.lean)).
- **What that asks.** `responder_meets_rfc` asks that each call returns, which is
  proved of the calls that load a server, as told below, and of the calls that answer: `answer`
  and `serve` return from every query and every stream, whatever their octets are,
  however long the buffers are, and whatever calls that returned came before
  ([`engine_returns`](../crates/engines/dns/verification/proofs/DnsEngine/Top/Loaded/EngineReturns.lean),
  stated in
  [Returns.lean](../crates/engines/dns/verification/proofs/DnsEngine/Top/Loaded/Returns.lean)).
  It asks too that every UDP call is given the same list of addresses, and that
  reply buffers have at least 65,535 octets, or 65,537 for the `out` of a TCP
  call. A query handed back as `Missing` is not judged.
- **Names.** `responder_meets_rfc` asks too that the names you load are valid, and every `Name` you
  can make is: [`from_text_ok`, `from_wire_ok`,
  `with_case_ok`](../crates/engines/dns/verification/proofs/DnsEngine/Top/Responder/Names.lean).
  `Name::from_text` returns for every text: with exactly the name that the text
  spells, in the same case, if its labels and the name are no longer than the RFCs
  allow, and with an error for every other text. Which error it is, is not stated
  ([`from_text`](../crates/protocols/dns/verification/proofs/DnsName/Top/ReadsText.lean),
  stated in
  [FromText.lean](../crates/protocols/dns/verification/proofs/DnsName/Top/FromText.lean)).
  The names inside a record's data need no such premise: they are `Name`s too, or
  `add_record` checks them in the octets of `Data::Other`, and every record held
  is proved to have valid ones
  ([`rowOk_rrFits`](../crates/engines/dns/verification/proofs/DnsEngine/Lemmas/Responder/Store/Inv.lean)).
- **Refusals and errors.** A reply to a message that does not decode is FORMERR,
  or NOTIMP for an OPCODE that the server does not have, with the ID of the
  message, in a buffer of any length
  ([`engine_says_what_is_wrong`](../crates/engines/dns/verification/proofs/DnsEngine/Top/Loaded/EngineBroken.lean),
  stated in
  [Broken.lean](../crates/engines/dns/verification/proofs/DnsEngine/Top/Loaded/Broken.lean)).
  `answer` refuses a query only when it asks for the transfer of a zone, for every
  class at once, or for a name that none of the zones you loaded in the class of
  the query has. When `answer` replies to a standard query for any of these, with
  one question and with EDNS version 0 or none, the reply is REFUSED, or NXDOMAIN
  for a name outside the zones that you blocked. A blocked name is REFUSED too
  when the query asks for a transfer, for every class at once (255) or for class
  0, 254 or 65535, which no data has
  ([`engine_refuses_what_it_does_not_give`](../crates/engines/dns/verification/proofs/DnsEngine/Top/Loaded/EngineRefuses.lean),
  stated in
  [Refuses.lean](../crates/engines/dns/verification/proofs/DnsEngine/Top/Loaded/Refuses.lean)).
  It answers with a server failure only when the aliases that the query leads to
  form a loop, or when it owes a reply and each reply that it could give has more
  records than the `reply_records` that you set
  ([`engine_errs`](../crates/engines/dns/verification/proofs/DnsEngine/Top/Loaded/EngineErrors.lean),
  stated in
  [Errors.lean](../crates/engines/dns/verification/proofs/DnsEngine/Top/Loaded/Errors.lean)).
  `answer` is silent only to a message that is no query, because it has no whole
  header or is itself a reply; if the buffer is too small it names the length of
  the reply, and a buffer of that length has room for it, and it reports a missing
  name only if you asked for that
  ([`engine_replies`](../crates/engines/dns/verification/proofs/DnsEngine/Top/Loaded/EngineReplies.lean),
  stated in
  [Replies.lean](../crates/engines/dns/verification/proofs/DnsEngine/Top/Loaded/Replies.lean)).
  That name was not loaded, the query leads to it, and no wildcard stands for it
  ([`engine_reports_what_is_missing`](../crates/engines/dns/verification/proofs/DnsEngine/Top/Loaded/Missing.lean),
  stated in
  [Reports.lean](../crates/engines/dns/verification/proofs/DnsEngine/Top/Loaded/Reports.lean)).
- **TCP streams.** Whatever you load, `serve` returns and loses no query: each
  query that it takes from the stream has its reply, and what it leaves there
  waits for more octets, for room in a buffer that is too small, or, if you asked
  to hear of missing names, for a name in one of your zones that the query leads
  to, that was not loaded, and that no wildcard stands for
  ([`engine_keeps`](../crates/engines/dns/verification/proofs/DnsEngine/Top/Loaded/Keeps.lean),
  stated in
  [Stream.lean](../crates/engines/dns/verification/proofs/DnsEngine/Top/Loaded/Stream.lean)).
  For each message of the stream, `serve` writes what `answer` gives over TCP with
  a buffer of the same length, in the order of the messages. Only when that buffer
  is too short for the reply does a server failure take its place
  ([`engine_serves_what_it_answers`](../crates/engines/dns/verification/proofs/DnsEngine/Top/Loaded/EngineServes.lean),
  stated in
  [ServesAnswers.lean](../crates/engines/dns/verification/proofs/DnsEngine/Top/Loaded/ServesAnswers.lean)).
  When `serve` stops for want of room, the length that it names is the one it
  needs: for `out`, that of a reply it may give and the two octets before it, and
  for `buffer`, that of the shortest reply
  ([`engine_asks_for_what_it_needs`](../crates/engines/dns/verification/proofs/DnsEngine/Top/Loaded/EngineServes.lean),
  stated in
  [Stops.lean](../crates/engines/dns/verification/proofs/DnsEngine/Top/Loaded/Stops.lean)).
  The counts that `serve` returns are never more than the octets that are there
  ([`engine_counts`](../crates/engines/dns/verification/proofs/DnsEngine/Top/Loaded/EngineCounts.lean),
  stated in
  [Counts.lean](../crates/engines/dns/verification/proofs/DnsEngine/Top/Loaded/Counts.lean)).
- **Truncated replies.** `answer_truncated` gives the reply of `answer` over UDP
  without its records, in 512 octets at most, and sets TC exactly when a record of
  the answer or authority section or an extended error was left out. A message
  that does not decode gets nothing if it is shorter than that reply
  ([`engine_truncates`](../crates/engines/dns/verification/proofs/DnsEngine/Top/Loaded/Truncates.lean),
  stated in
  [Truncated.lean](../crates/engines/dns/verification/proofs/DnsEngine/Top/Loaded/Truncated.lean)).
  No such reply is longer than its query, whatever octets the query has
  ([`engine_truncates_within`](../crates/engines/dns/verification/proofs/DnsEngine/Top/Loaded/Truncates.lean),
  stated in
  [TruncatedLength.lean](../crates/engines/dns/verification/proofs/DnsEngine/Top/Loaded/TruncatedLength.lean)).
- **Time.** No answer takes longer than a bound allows, whatever is in the query.
  Time is counted in steps, on a generated copy of the code that is proved to
  return the same. A step is a call of a function, a turn of a loop, a look into a
  table, or an octet copied. The making of a value of fixed size isn't counted,
  and for each query the reader makes a table of 16,384 octets. The bound is a
  formula in what you loaded (the zones, records, TYPEs, blocked names and
  octets), in `reply_records`, and in the lengths of the query and the reply. It
  also gives the most for the `Limits` that you chose
  ([`engine_answers_in_time`](../crates/engines/dns/verification/work/DnsWork/Top/EngineInTime.lean),
  stated in
  [InTime.lean](../crates/engines/dns/verification/work/DnsWork/Top/InTime.lean)).
  This asks that the query and the buffer are no longer than Rust lets a slice be,
  which holds for every slice. `answer_truncated` takes no more steps than are
  allowed to `answer` for a reply of 512 octets
  ([`engine_truncates_in_time`](../crates/engines/dns/verification/work/DnsWork/Top/EngineOthersInTime.lean),
  stated in
  [TruncatedInTime.lean](../crates/engines/dns/verification/work/DnsWork/Top/TruncatedInTime.lean)).
  `serve` takes no more than one answer of the longest kind for each 14 octets
  that it takes from the stream, and one more. To these come 2,000
  steps for each octet of the stream, and 2,000 more
  ([`engine_serves_in_time`](../crates/engines/dns/verification/work/DnsWork/Top/EngineOthersInTime.lean),
  stated in
  [StreamInTime.lean](../crates/engines/dns/verification/work/DnsWork/Top/StreamInTime.lean)).
  These bounds don't cover `answer_and_question` or the calls that load.
- **Loading.** The calls that load return too: `add_zone`, `add_record` and
  `block`, whatever octets the data of a record has, and after any calls before
  them
  ([`engine_loads`](../crates/engines/dns/verification/proofs/DnsEngine/Top/Loaded/LoadsReturn.lean),
  stated in
  [Loads.lean](../crates/engines/dns/verification/proofs/DnsEngine/Top/Loaded/Loads.lean)),
  and so does `Builder::build_in`
  ([`build_in_returns`](../crates/engines/dns/verification/proofs/DnsEngine/Top/Loaded/BuildReturns.lean)).
  A zone, a record or a name to block is refused only for the reason that the
  server gives, which is then true of what you loaded, and it is accepted only if
  no reason speaks against it. "No room" is said only if the loads take more than
  the limits you set, counted as the docs of `Limits` say
  ([`engine_refuses_for_a_reason`](../crates/engines/dns/verification/proofs/DnsEngine/Top/Loaded/Explains.lean),
  stated in
  [Refused.lean](../crates/engines/dns/verification/proofs/DnsEngine/Top/Loaded/Refused.lean)).
- **Memory.** All of this asks that the memory you give the server hands out the
  same tables each time and keeps what is written to them, as slices and vectors
  do (`MemoryLawful`). `engine_loads` asks besides that the table of records is no
  larger than Rust lets a slice be, which holds for every slice and vector.
- **Making one.**
  [`Builder::build`](../crates/engines/dns/verification/proofs/DnsEngine/Effect/Responder/BuildAnswers.lean)
  returns whenever the allocator clone it calls returns. It gives `Allocation`
  exactly when the model of `Room::new` refuses a requested table. For a given
  type, allocator and length, `refused` always gives the same answer in the model,
  though a real allocator may answer differently each time. An invalid layout
  gives its own error before any allocation. With all tables granted, it answers
  as `build_in` does on allocated tables of the lengths the layout gives:
  [`build_cases`](../crates/engines/dns/verification/proofs/DnsEngine/Effect/Responder/Build.lean).
  `build_in` makes every server that `build` makes:
  [`build_starts`](../crates/engines/dns/verification/proofs/DnsEngine/Top/Responder/Build.lean).
  That theorem allows an empty server failure without a reason; `engine_errs`,
  above, asks for one.

### The resolver

- **Lookups.** Whatever public calls a program makes after `Builder::build_in`, in
  any order, each query goes from an address, a port and an ID that the RFCs
  allow, and each lookup gets the result that its replies call for, or a failure
  for a cause that is stated, and ends in time:
  [`resolver_rfc`](../crates/engines/dns/verification/proofs/DnsEngine/Top/Resolver/Calls.lean),
  stated in
  [Program.lean](../crates/engines/dns/verification/proofs/DnsEngine/Top/Resolver/Program.lean),
  [Sends.lean](../crates/engines/dns/verification/proofs/DnsEngine/Top/Resolver/Sends.lean)
  and
  [LookupShows.lean](../crates/engines/dns/verification/proofs/DnsEngine/Top/Resolver/LookupShows.lean).
  When a lookup ends with an answer, the records that you find in the reply with
  `Message::is_at`, of the type and class you asked for, are the data of its
  result
  ([`data_rfc`](../crates/engines/dns/verification/proofs/DnsEngine/Top/Resolver/DataRfc.lean),
  stated in
  [Data.lean](../crates/engines/dns/verification/proofs/DnsEngine/Top/Resolver/Data.lean)).
- **Connections.** When the resolver asks you to close a connection, you aborted
  it, or nothing is left to do on it: no lookup waits there for a reply, and each
  lookup that still goes on and asked for a connection to that server has since
  sent its query over TCP, had a reply that moved it on, or had a faulty reply
  from the server. It asks only for a connection that is open or that you aborted,
  and once for each
  ([Closing.lean](../crates/engines/dns/verification/proofs/DnsEngine/Top/Resolver/Closing.lean)).
  It gives up a connection that a lookup can still use only when no place is free
  and a lookup needs one
  ([`place_rfc`](../crates/engines/dns/verification/proofs/DnsEngine/Top/Resolver/PlaceRfc.lean),
  stated in
  [Places.lean](../crates/engines/dns/verification/proofs/DnsEngine/Top/Resolver/Places.lean)).
- **Time.** `now` gives the last reading of the clock that the resolver took
  (`now_rfc`). When `give` has given nothing, it gives nothing before the time
  that `wake` names, whatever draws the resolver is given, and `wake` names a time
  that is not later than now only while the resolver takes a draw
  ([`wake_rfc`](../crates/engines/dns/verification/proofs/DnsEngine/Top/Resolver/Wakes.lean),
  stated in
  [Sleep.lean](../crates/engines/dns/verification/proofs/DnsEngine/Top/Resolver/Sleep.lean)).
- **What this asks.** This asks that the names you look up are valid, as every
  `Name` is, and that the memory is lawful as above.
- **Making one.** What `Builder::build` makes starts such a run too:
  [`build_starts`](../crates/engines/dns/verification/proofs/DnsEngine/Top/Resolver/Build.lean).
  [`Builder::build`](../crates/engines/dns/verification/proofs/DnsEngine/Effect/Resolver/BuildAnswers.lean)
  returns whenever the allocator clone it calls returns. It gives `Limits` exactly
  when a limit is zero or a `usize` can't count the places that the limits need
  together, before any allocation. It gives `Allocation` exactly when the model of
  `Room::new`, described above, refuses a requested table, and that comes before
  any error about the other settings. With all tables granted, it answers as
  `build_in` does on allocated tables of the lengths `layout` gives:
  [`build_cases`](../crates/engines/dns/verification/proofs/DnsEngine/Top/Resolver/Build.lean).
  `Builder::build_in` returns, with the error of `layout` for limits that have
  none
  ([`build_in_returns`](../crates/engines/dns/verification/proofs/DnsEngine/Top/Resolver/BuildReturns.lean)),
  and so does every call after it
  ([Returns.lean](../crates/engines/dns/verification/proofs/DnsEngine/Top/Resolver/Returns.lean)).
- **Spans.** The settings `retry_least`, `first_round_trip` and `tcp_wait` keep
  the `Duration` they are given in milliseconds, a part of one as a whole one, and
  the largest `u64` for one that is longer
  ([`spans_store`](../crates/engines/dns/verification/proofs/DnsEngine/Top/Resolver/Setters.lean)).
- **Steps.** The rules for single steps, such as which reply belongs to a query
  and when a lookup gives up, are theorems too. They refuse sixteen wrong
  resolvers by name, in
  [Wrong](../crates/engines/dns/verification/proofs/DnsEngine/Top/Resolver/Wrong),
  for 18 rules: `otherType` breaks three, and each of the others stands for one.
  `uncounted` and `absent` are refused by more than the rule they stand for, since
  the statement on when a lookup ends fixes the whole answer. Two wrong versions
  of `wake` are refused too, and one of `give` that closes a connection while a
  place is free.
  [`Required/DnsResolver.lean`](../tools/lean/required/Required/DnsResolver.lean)
  lists them all, and the list of rules in
  [`EngineDnsAcceptance.lean`](../crates/engines/dns/verification/acceptance/EngineDnsAcceptance.lean)
  names the theorem for each.

### The rate limit

These theorems are about
[`RateLimit`](../crates/engines/dns/src/responder/rate.rs). `build` makes one when
every setting is in its range, and else names the first that is not. After that
every call of `reply` returns, whatever the clock says. While the clock goes
forward, a network of clients gets no more whole replies than the rate allows, as
long as it keeps its account. It keeps it until as many other networks as there
are accounts have asked since its last reply. A reply is held back only if a rate
is set and the client's own network asked for more than it, and the network then
owes no more than it earns in the window. A clock that goes back adds at most 5
seconds to that. Of `slip` replies to a network that are held back in a row,
exactly one goes out truncated, and none does if `slip` is 0
([`engine_limitsReplies`](../crates/engines/dns/verification/proofs/DnsEngine/Top/Rate/Meets.lean),
stated in
[Limits.lean](../crates/engines/dns/verification/proofs/DnsEngine/Top/Rate/Limits.lean)).

The bound on whole replies does not hold for a network that lost its account,
which starts afresh, or in a run of 2^64 calls or more.

This asks that the table of accounts keeps what is written to it. Arrays, `Vec`
and `&mut` slices do
([Given.lean](../crates/engines/dns/verification/proofs/DnsEngine/Record/Responder/Given.lean));
for any other type it is up to whoever writes its `AsRef` and `AsMut`. Whether the
rate limit is asked before a reply goes out is up to your program.

### Through the sockets

These theorems are about a program that loads its server first and then serves as
the docs show it. It also stops serving a connection on which `consume` was
refused.

Over UDP, each query that it reads gets the reply of the server, to the address
and port that it came from and on the same socket. Only the reply to the query
read last may still be missing. A message that is no query may get none, and a
query gets none when the reply does not fit the program's buffer, which `answer`
says
([`datagrams_answered`](../crates/engines/dns/verification/sockets/DnsSockets/DatagramsAnswered.lean),
stated in
[Datagrams.lean](../crates/engines/dns/verification/sockets/DnsSockets/Datagrams.lean)).

Over TCP, on a connection that the program serves from its first octet and has on
one socket, what the program writes are the replies to the first messages that the
client sent on it, each whole and in order, and it takes no message without
writing the reply that the server has for it. What the client reads is the start
of what the program wrote
([`connections_answered`](../crates/engines/dns/verification/sockets/DnsSockets/ConnectionsAnswered.lean),
stated in
[Connections.lean](../crates/engines/dns/verification/sockets/DnsSockets/Connections.lean)).

Both ask for lawful memory, as above. The program's rules are in
[Program.lean](../crates/engines/dns/verification/sockets/DnsSockets/Program.lean).

That a query is answered at all, since the program may not look at its sockets and
a datagram may be lost, and how long `answer_and_question` and the calls that load
take are not proved.

## The RFC rules, and where we depart

What the RFCs say is in [`rfc/`](../rfc/), one folder for each protocol, with the
RFC quoted beside each rule. The RFC texts are in `rfc/texts/`. The theorems do not
use all of it. The rules that they hold a layer to are in the folder
`verification/rfc-form` of that layer ([TCP](../crates/layers/tcp/verification/rfc-form/),
[UDP](../crates/layers/udp/verification/rfc-form/),
[IP](../crates/layers/ip/verification/rfc-form/),
[link](../crates/layers/link/verification/rfc-form/)). They are built from those in
`rfc/`, and say which of them a run of the layer must keep. Where the stack does
something else than the RFC says, or picks one of several readings, a file lists
it with the reason:
[TCP](../rfc/tcp/DEVIATIONS.md), [IP](../rfc/ip/DEVIATIONS.md) and
[link](../rfc/link/DEVIATIONS.md). UDP has no such file, since there is little to
list:

- A UDP socket keeps only the latest ICMP error that its program has not read. RFC
  1122 4.1.3.3 asks for all of them.
- The stack drops an IPv6 datagram whose checksum is zero, as it must, but keeps no
  log of it, which RFC 8200 8.1 recommends.
- The theorem asks for a Port Unreachable where RFC 1122 4.1.3.1 only recommends one.

| Layer | RFC text in Lean | Main RFCs |
|---|---|---|
| TCP | `rfc/tcp` | 9293, 7323, 5681, 9438, 5961, 3168, 6298, 2018, 6675, 6582, 1122, 6528, 6191, 1191, 4987 |
| UDP | `rfc/udp` | 768, 1122, 6056, 6936, 8085 |
| IP | `rfc/ip` | 791, 792, 8200, 4443, 1122, 1191, 8201, 4291, 2675, 4884, 6864, 1812, 3810, 2236 |
| Link | `rfc/link` | 826, 894, 2464, 4861, 4862, 1122 |

## From Rust to Lean

Each crate that is proved has its translation in `verification/generated/`,
written by `cargo xtask aeneas`. `cargo xtask aeneas --check` translates again
and compares. The proofs beside it are about that translation.

Each layer of the stack has a theorem of its own, and the proof of the final
theorem joins the layers:

| Layer | Theorem |
|---|---|
| TCP | [`TcpTop.tcp_meets_rfc`](../crates/layers/tcp/verification/proofs/TcpLayer/Top/Calls/MeetsRfc.lean) |
| UDP | [`UdpLayerTop.udp_meets_rfc`](../crates/layers/udp/verification/proofs/UdpLayer/Top/CallForm.lean) |
| IP | [`IpLayerTop.ip_meets_rfc`](../crates/layers/ip/verification/proofs/IpLayer/Top/Rfc/Reasm6Delivers.lean) |
| Link | [`LinkLayerTop.owned_link_meets_rfc`](../crates/layers/link/verification/proofs/LinkLayer/Top/MeetsRfc.lean) |

To change a proof, read [writing-proofs.md](writing-proofs.md).

## Check it yourself

Install [elan](https://github.com/leanprover/elan), which brings the right
version of Lean, and `git` and `curl`. Then:

```sh
git clone https://github.com/amlalabs/fictionet-sdk
cd fictionet-sdk
ulimit -n 65536        # with many cores, the next step opens many files
lake exe cache get     # Mathlib, already built; without it Lake builds all of it
lake build +StackProofs.Top.Accept.Final +StackProofs.OnePair.Delivers
```

The last command may begin with a warning about `aeneas:extraDep`: "building from
source; failed to fetch GitHub release". It is harmless. Lake looks for a built copy
of Aeneas, our fork has none, and so Lake builds it.

That command checks the final theorem, [the one about two connected
programs](#one-tcp-connection-between-two-hosts) and all they use, and prints the axioms
they rest on. It is a large build, for a machine with many cores. The final theorem
alone takes 14,605 Lean modules (34,004 Lake jobs; the repository holds 32,378 Lean
files in all).

Measured from a fresh clone on 2027-01-01 at commit `43c3b5f0e62`, with Lean
4.36.0-rc2 on an Intel Xeon Platinum 8488C (32 cores, 64 threads), 247 GiB of
RAM, NVMe storage and Ubuntu 24.04 (Linux 7.0.0), with no prior build outputs
or Lake artifact cache:

| Step | Wall time | Disk | Notes |
|---|---|---|---|
| `git clone` | 47 s | 746 MB | 400 MB git history, 347 MB working tree |
| `lake exe cache get` | 1 min 31 s | 8.2 GB | 9,081 files: 7.7 GB `.lake/packages`, 456 MB download cache (Lean 4.36.0-rc2 adds 3.1 GB) |
| `lake build +StackProofs.Top.Accept.Final` | 3 h 07 min | 17 GB | 14,605 modules (34,004 jobs); 15 GB `.lake/build` plus 2.1 GB unique data in Lake's artifact cache |

Together, the clone, Lean, Mathlib and build took about 29 GB of disk. The build
used 25.5 CPU-hours (22.1 user, 3.4 system), keeping an average of 8.2 threads
busy and peaking at 64 concurrent `lean` processes (light other work on the host
averaged 5 runnable threads and exceeded 10 in 3% of samples). The largest
single `lean` process peaked at 12.9 GiB RSS. Across parallel `lean` processes,
host RAM in use during quiet periods had a median of 77 GiB, a 95th percentile
of 137 GiB and a peak of 176 GiB (processes map the same `.olean` files
read-only, so summing per-process RSS overcounts).

`lake build` checks every proof in the repository, and `lake build layerTcp` (or
`layerIp`, `layerUdp`, `layerLink`) one layer.

To check also that the Lean code is the translation of the Rust code, install
[rustup](https://rustup.rs), a C compiler and OCaml 5 with
[opam](https://opam.ocaml.org), and the packages
[Aeneas](https://github.com/AeneasVerif/aeneas#installation--build) asks for.
The first `cargo xtask` command fetches Aeneas and Charon and builds them. `verify`
also needs [Go](https://go.dev/dl/) 1.27.3 or later, for the tests against gVisor, and
about 100 GB of disk in all. Its speed check counts instructions: where
`/proc/sys/kernel/perf_event_paranoid` is above 2, it runs `sudo setcap` on the
benchmarks, and fails if `sudo` asks for a password. Then:

```sh
export CARGO_TARGET_DIR=$PWD/target
cargo xtask aeneas --check   # translate again and compare
cargo xtask rfc-quotes       # the quotes against the RFC texts
cargo xtask verify           # both of these, all proofs, all tests, the speed
```
