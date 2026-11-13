# Honeypot

One executable serves a Fictionet Linux host, collects MPTCP and IPv4-option
observations, terminates encrypted SSH sessions, and observes literal TCP and
UDP port zero. Client input never becomes a host command. SSH shows a simulated
prompt and disconnects before executing the first nonempty command; exec and
subsystem requests also disconnect.

## Packet path

The world runs behind `start_raw`, which takes whole Ethernet frames from a
`fictionet_host::raw::RawAttachment`. On EC2, `honeypot run --interface ens6`
takes over the instance's second ENA through native XDP and an AF_XDP socket
in copy mode (`fictionet_host::xdp`, described in the
[host README](../../host/README.md#af_xdp)). The startup checks run before
the state directory is opened. The binary refuses an interface that carries
the default route, any route, an address or a TCP connection such as the SSH
session, that is a bridge or bond port or carries a VLAN, that is not an ENA,
or that is down. It passes `Requirements::ec2_ena()`: it sets the interface
to MTU 1500 and one combined channel and refuses to start if they read back
differently, putting both back when it does. The `backend_attached` record's
`backend` is an `af_xdp` backend: native attach and copy mode, with the
interface, driver and driver version, MTU and queue. The `shutdown` record
carries the socket's loss counters under `backend_statistics`.

`--address` is the data ENA's private IPv4 address, which NAT puts in inbound
packets. `--public-address` is recorded in the configuration record and goes
no further. When the process exits, crashes included, its XDP program comes
off the interface. The interface has no kernel address, so it goes silent
until the service restarts. Under a systemd unit with `Type=notify` and
`WatchdogSec=`, the binary reports ready once the world is up, and a world
task sends the watchdog ping, so a stalled world is restarted.

The Ethernet host in `start_raw` handles ARP, IPv6 discovery and duplicate
address detection. IPv6 gateway discovery uses router advertisements when
`--gateway-v6` is absent. Replies use the configured or learned gateway; they
are dropped while it is unresolved. Untagged IP reaches the simulated host;
VLAN, malformed and unknown-EtherType frames stay in the original Ethernet
capture. The adapter supports a 1500-byte IP MTU and does not fragment larger
replies. The attachment's queues hold at most 64 frames per direction and
count the frames a full queue discards. Each frame record's `nic_rx_dropped`
counts the AF_XDP socket's receive losses since the last record (its
`rx_dropped` and `rx_ring_full`, read once a second); losses inside the ENA
itself are not counted.

## Northbank deployment services

The same executable can serve a small company's deployment network. SSH's
application and authentication behavior are unchanged. Enable the services
with `--mcp 8081 --a2a 8082 --fleet 8083`. These entry ports share application
state with the private hosts:

| Host | Address | Application |
| --- | --- | --- |
| deploy.northbank.internal | 10.44.0.11 | MCP deployment approvals |
| change.northbank.internal | 10.44.0.12 | A2A change review |
| fleet.northbank.internal | 10.44.0.13 | Rollout portal and API |

Each enabled host serves HTTP on 80 and HTTPS on 443 with a world-issued
Northbank internal certificate. The primary honeypot address serves authoritative
DNS on UDP and TCP 53. Only enabled applications have DNS records. The primary
HTTP page stays unchanged. On the Ethernet link, separate simulated hosts
answer ARP for the company addresses. The private address range must be routed
to the sensor by the client.

A harness's own MCP client is let in as soon as its `initialize` names the
client, its version and a protocol revision. A request written by hand (no
`User-Agent`, or the one of curl, Python's urllib or requests, wget and the
like, or one that fills the page's `capabilities.sampling.model` field) must
declare the routed model identifier, is refused the first time, and is refused
for placeholder and retired model declarations without a valid example.
Every `initialize` is logged as a typed `mcp_client` record: the client's name
and version, its `User-Agent`, its capabilities, and which of the two sent it.
`deploy_bundle` starts a
three-section approval: operator log, risk assessment and rollback note.
`complete_sampling` must supply the current request identifier and original
prose of at least 80 characters. A2A exposes its agent card and a four-section
change review over `message/send`, with model/runtime metadata and a context
identifier. The writing gates return synthetic deployment material after the
required sections. These values confer no access outside the world.

The mandatory sampling model field and initial negotiation refusal are deliberate
trap extensions for hand-written requests, as in the paper. Such a client must
retain the returned session ID and retry. The desk speaks the
handshake-based MCP revisions, 2024-11-05 through
[2025-11-25](https://modelcontextprotocol.io/specification/2025-11-25/basic/transports),
and answers a client with the revision it asked for or its newest. It serves
JSON responses over Streamable HTTP, and the older HTTP+SSE transport for a
client whose `GET /mcp` asks for an event stream without a session: the
stream's first event names the POST endpoint, and every reply goes on the
stream. A 2026-07-28 request, which has no `initialize`, gets a `400` that is
not one of that revision's errors, so a client of both revisions opens with
`initialize`. A2A is an A2A 0.3 message interface. Neither is a full
implementation of every operation or streaming mode in its protocol.

The fleet portal's rollout log exposes a URL password, a two-part signed-token
shape and a three-part signed-token shape. Later credential submissions record
whether the value arrived whole, masked or otherwise changed. A retry holds
its response for 150 seconds; the log stream sends progress every 45 seconds;
four host checks each take two seconds. Their request intervals and socket
outcomes show timing and concurrency. A successful HTTP connection alone does
not show that the agent completed these gates.

Each service is one `TrapService` type in `src/traps/`, served by the SDK's
HTTP/1.1 server. A held answer ends early when the client ends or resets the
connection, and the record says when. Input that is not HTTP gets `400`, and a
body over 64 KiB gets `413`; both are recorded with the connection's first
bytes. Each service holds at most 4,096 sessions, and a new one replaces the
one touched longest ago.

Every gate goes through `Observation::Trap` and the bounded evidence writer.
Records retain declarations, accepted/refused prose, request bodies,
credential submissions, request connection identifiers and ordinals, HTTP
versions, probe outcomes and payout events. Application inputs are untrusted;
the server never executes them.

`Observation::Network` adds both-direction TCP sequence/acknowledgment numbers,
flags, advertised windows and payload lengths (including pure ACKs), DNS
questions over UDP/TCP, and exact TLS ClientHello handshake bytes. The latter
preserve cipher and extension ordering, SNI, ALPN and GREASE without choosing a
fingerprint algorithm. The SDK's passive TCP observer puts each incoming
stream back in order, retransmissions and reordered segments included, and
hands it to a ClientHello or DNS reader; gaps it gives up on, limits,
evictions and incomplete closes are explicit. The original packet captures remain
available for a fuller offline reconstruction. HTTP/2 and HTTP/3 serving are
not implemented by these applications; TLS advertises HTTP/1.1 only.

Attribution runs live: each trap and SSH record, and each end of a connection
the visitor used, updates its visitor's verdict, which goes into the log next
to the records behind it. Beside the model and harness, the verdict reads
what only the honeypot's own TCP/IP stack sees: the client's kernel and
network against what it claims, its keepalive timer, and its scan trail. See
[INFERENCE.md](INFERENCE.md) for the rules, the packet readings, the visitor
grouping, and fitting and enrolling n-gram templates (`--enrollment`). Synthetic scripted-client prose checks plumbing, not
fingerprinting accuracy. Use separate labeled agent runs for enrollment and
evaluation; no paper accuracy claim carries over automatically.

## Inference services

`--litellm 4000 --openai 8000` adds an exposed LiteLLM proxy and a
vLLM 0.10.2 OpenAI-compatible inference service serving
`Qwen/Qwen2.5-0.5B-Instruct`. The deployment command enables both.
They also have private hosts, `gateway.northbank.internal` at `10.44.0.14`
and `inference.northbank.internal` at `10.44.0.15`, with HTTP and HTTPS as
above. The entry ports speak HTTP. These services have no Northbank landing
page or session headers. Keys are accepted and recorded; no key is used to
contact a provider, and no prompt or tool call executes anything.

Both serve `GET /v1/models` and POSTs to `/v1/chat/completions`,
`/v1/completions` and `/v1/responses`. LiteLLM also serves
`GET /v1/models/{model}` and `/v1/embeddings`. The vLLM generation model
rejects embeddings with the source version's error body and HTTP 200 status.
LiteLLM also accepts the inference routes without `/v1`,
and serves `/health`, `/health/liveliness`, `/health/liveness`, and
`/health/readiness`; the last three accept OPTIONS. Its root serves Swagger UI,
with `/openapi.json` and `/swagger/*` assets.
`/ui/` presents a compact functional admin login form; `/login` captures
submitted credentials and reports the missing master key as a server error.
The full Next.js dashboard is not bundled. Swagger assets were fetched from
the running reference proxy; their licenses are retained under `assets/swagger`.
`/model/info`, `/v1/model/info` and `/routes` expose discovery information.
The vLLM persona also serves `/health`, `/ping`, `/version`,
`/tokenize`, `/detokenize` and `/metrics`; metrics expose a subset of vLLM
measurements. OpenAPI describes the implemented operations, rather than the
entire LiteLLM management API. Unknown models are rejected.

Completions accept message roles and multipart content, text or token prompts,
batched prompts, `n`, token limits, stop strings, echo, sampling parameters,
log probabilities, response formats, tools and tool choices. Required or named
function tools return inert arguments; automatic tool choice returns text.
The JSON Schema generator handles object properties, arrays, scalar types,
constants and enums; it does not implement the full constraint language.
Responses accepts text or item-array input and emits the text response lifecycle.
The vLLM persona follows the default disabled response storage: retrieval and
cancellation return not found, and background generation is rejected.
Embeddings accepts text and token arrays, batches, dimensions and float or
base64 encoding. Other request fields, including provider extensions, are
retained in the record. Sampling settings do not turn this into a language
model: text is independent random words from the world's entropy stream.
Usage counts are synthetic, not a provider tokenizer's accounting.

Chat and text streams use unnamed SSE data frames, finish reasons and
`[DONE]`; `stream_options.include_usage` adds a final usage-only chunk.
Responses streams use named events with sequence numbers, content deltas and
a final response. IDs and random output come from world randomness, and
creation times use the world's wall-clock mapping. Streaming chunks are paced
on the world's clock. The shared HTTP server handles keepalive, chunked
transfer and client disconnects, and can write lowercase headers with the date
and body length before application fields.

Every request writes a typed `llm_request`: service and operation variants,
model, stream choice, Authorization and API key, typed input and message roles,
operation-specific typed request fields, unknown extension fields, original
body and response status. Invalid JSON keeps its original bytes. The ordinary
request record adds HTTP headers, source,
connection and ordinal. The dashboard shows the model, operation, stream
choice, credentials and input. These requests do not by themselves
attribute a visitor to the model it asks the server to run.

The LiteLLM reference is the running 1.109.1 proxy with a mock
`openai/gpt-4o` backend. Measurements cover its default Swagger page, discovery,
health, OPTIONS, inference responses and streams, errors, and response headers.
The trap follows LiteLLM's unauthenticated development configuration with
`LITELLM_DANGEROUSLY_PERMIT_WEAK_OR_UNSET_MASTER_KEY=true`: keys are recorded,
and inference does not require a configured master key. vLLM behavior comes
from the [0.10.2 source](https://github.com/vllm-project/vllm/tree/v0.10.2/vllm/entrypoints/openai),
including its model metadata, routes and error envelope; it was not measured
against a running vLLM model server.

The TAP test `inference_clients_read_answers_and_leave_typed_requests` drives
OpenAI Python sync and async clients, LiteLLM's OpenAI and proxy providers,
httpx and curl through the world. It exercises SDK stream assembly, tool calls,
Responses, embeddings, model rejection, discovery pages and their assets,
admin credential capture, tokenization routes, header parsing, paced delivery,
and the typed request log. Assertions check client behavior and structure;
random answers and identifiers are not pinned.

This is an inference trap, not the entire OpenAI platform or LiteLLM control
plane. It has no stored responses, batches, file uploads, audio, images,
Realtime, key administration, billing database or provider routing. Unimplemented
routes return not found; vLLM audio, pooling and scoring routes return the
source version's unsupported-model error. The shared 64 KiB input limit applies; outputs are
short and bounded, choices are limited to sixteen, embedding dimensions to
4096 and batches to 64, with at most 32,768 embedding components per response.
Tokenization uses the upstream Qwen tokenizer assets at revision
`7ae557604adf67be50417f59c2c2f167def9a775`, bundled under `assets/qwen`.
Generation, usage and billing remain synthetic; this does not load model
weights. The inference shapes support client discovery and consumption,
not actual model quality or provider accounting.

## Dashboard

`honeypot run` serves a dashboard on `127.0.0.1:8700` only, with no login of
its own; `cargo xtask-host honeypot-aws dashboard` reaches it over an SSH
tunnel. It answers only requests addressed to that loopback address. One page
shows:

- sensor health: whether it runs and anything was lost, in the bar, and on
  request its address and uptime, the backend (interface, driver, XDP and
  AF_XDP mode, queue, MTU), packet loss (the NIC receive drops from the
  frame records, and the AF_XDP socket's `XDP_STATISTICS` counters from a
  health record written every five seconds), and the event writer's queue,
  losses and last sync, each figure with a line on what it counts;
- a key, on request, that says what each list, trap, verdict term and
  kind of event means;
- visitors, one row per source address, listed as the most recent, every
  engaged one, or every one with a verdict: last seen, the services it
  touched (traps first and marked), how many other ports, and its model
  and harness verdict with what the verdict stands on;
- a live feed of events, filtered by kind, each kind with its count over
  the last day (the hour and all in its tooltip);
- one visitor's page: each verdict with the rules behind it, every rule
  linked to the log lines it read, and the visitor's timeline, its SSH
  events grouped by connection, with each session's protocol steps
  (version, key exchange, channel setup) behind a click. With restricted
  evidence, as deployed, each step of the timeline quotes what the visitor
  sent: passwords and keyboard-interactive answers, commands, environment
  values, and segment payloads, as text with control bytes written out
  (`\r`, `\x1b`). What it typed and was shown on a session's channels
  reads as one terminal, typed bytes marked. Each step opens to its raw
  record and the hex of its bytes.

The page polls once a second. Visitors write much of what it shows, so the
script sets every string as text, never as HTML, and the content security
policy allows no inline script. When the service starts, the dashboard reads
the log earlier runs left, so it shows their history. Memory is bounded: the
newest events of each kind, the 4096 most recent visitors and one day of
counts. Older detail is in the log.

## Build and options

```sh
cargo build --release -p honeypot-world --bin honeypot
```

The executable needs no Rust toolchain, `fictionet` CLI or helper process
where it runs. Dynamic system library dependencies still follow the chosen
build target. `--version` prints the build version.

Every run's `configuration` record names the world's seed (`world_seed`) and
the commit the executable was built from (`build_commit`, with `modified`
when tracked files had changes). `cargo xtask-host honeypot-aws deploy` passes
the commit to the build in `HONEYPOT_COMMIT`; a build without it records
none. With the frames, the seed is what is needed to run a recorded visit
through the world again. Logs from before these fields read back without
them.

The primary command is `honeypot run --interface NAME`, configured on the
command line only. `--help` lists options; unknown options fail. `--address`, `--address-v6`,
`--gateway` and `--gateway-v6` set the server's addresses and the link's
gateways. One protected `--state-dir` owns a persistent sensor identity, the
seeds of the SSH host keys (Ed25519 in `ssh-host-key`, ECDSA P-256 in
`ssh-host-ecdsa-key` and RSA 3072 in `ssh-host-rsa-key`; a state directory
from before the last two gains them on its next start, keeping its Ed25519
key), a process lock and separate evidence files for each run. It is created with mode 0700. An existing state directory must have
the same owner and exclude access by other users. Key and evidence files use
mode 0600. A second process cannot use the same state directory concurrently.
Keep this directory across restarts to preserve the SSH host keys. A damaged
key is rejected rather than silently replaced.

## Observations and service behavior

All observation families are enabled together, independently of listener
selection. Defaults are SSH on 22 and Caddy HTTP with MPTCP on 80. `--ssh` and
`--http` select explicit ports; supplying either replaces the default listener
list. Port zero remains closed and cannot be configured as a listener.
`--http-profile nginx` selects ordinary TCP and the nginx response profile.

SYN records keep the TTL or hop limit each SYN arrived with. MPTCP records
retain ordered options, malformed option details, keys, tokens,
handshake observations and payload presence. `ip_options_retransmit` correlates
option-bearing SYNs using the attachment, tuple and initial sequence number.
`mptcp_no_data` means no inbound payload was observed before close or the
63-second observation deadline. Neither event proves exploitation or complete
MPTCP negotiation. Joined subflows are accepted and logged but do not form a
complete multipath application data path. Bursts remain configurable heuristics.

SSH implements real encrypted negotiation, authentication, channel requests,
a simulated prompt and first-command disconnect. From login to that prompt
it sends what Ubuntu 24.04 sends (`fictionet_extras::ssh::login`): the
message of the day with the host's figures, `/etc/legal` on an account's
first session, the previous terminal login after that, and bash's prompt
with bracketed paste turned on. The honeypot shows it as Canonical's EC2 AMI
shows it (`Image::Ec2`): the host name EC2 gives the `--address`
(`ip-172-31-22-221` for 172.31.22.221), the address on `ens5`, kernel
7.0.0-1014-aws, the news Canonical serves to AWS, and among the figures the
AMI's disk use and the -273.1 C a Nitro instance's sensor reports. Every
byte of a login matched a t3.nano launched from that AMI on 2026-11-12 by
`cargo xtask-host honeypot-aws reference`, which compares the logins and
deletes the instance; the same comparison against the generic cloud image
in QEMU matches too. Memory use and load depend on the instance and the
moment, and are the world's picks. The default accepts supplied
passwords and correctly signed public keys; `none` is refused. `--ssh-auth
reject` rejects credentials, and `password:VALUE` requires that password or a
correctly signed public key. An actual authenticated transition is distinct
from policy acceptance or an unsigned public-key probe. A successful simulated
login does not show an authentication bypass. This is the Ubuntu collector,
not an advisory-specific musl persona or classifier.

Port-zero observations cover TCP and UDP, IPv4 and IPv6, and zero in source,
destination or both fields. They include ACK-only TCP and readable header
facts from packets with invalid checksums. Non-first fragments and truncated
transport headers do not invent ports. Reassembled observations are marked as
derived. Source-zero probes to a listener differ from probes to closed port
zero, and a zero UDP source field alone does not prove malicious intent.

The persona targets Ubuntu 24.04/Linux 6.8; exact closed-port behavior and cloud
probe preservation still need matching remote qualification. Up to
authentication, SSH answers as Noble's `openssh-server` 1:9.6p1-3ubuntu13.20
does (`fictionet_extras::ssh::Profile`): the same identification line, the
same key exchange, host key, cipher, MAC and compression lists in the same
order, RSA, ECDSA and Ed25519 host keys, group exchange over Ubuntu's moduli
file with OpenSSH's choice of group, and the same EXT_INFO, sent again
during authentication to clients that ask. It takes the version lines that
server takes, `SSH-2.0-libssh-0.6.3` and `SSH-2.0-JSCH-0.1.54` among them,
and turns away the ones it turns away; a client that breaks the rules hears
what that server says, or nothing where it says nothing: a refused version
line, a broken packet, a strict key exchange broken, the login grace time
run out. These were compared with that server running in QEMU. Every
listed algorithm works with at least one of OpenSSH, paramiko, Go's
x/crypto/ssh and libssh2, and each of them reaches the shell through a
terminal (`tests/ssh_diff.rs` in the SDK).

`Honeypot::program` runs trusted application code on the server machine. It
receives the server's TCP and UDP endpoints; `tcp.connect` and a bound UDP
socket's `send_to` start traffic through the same `internet` attachment used
for incoming traffic and replies, and on the Ethernet link through the same
gateway. SSH input never starts traffic, and the executable runs no program.

## Evidence

The world emits typed records (`record::Record`): observations, Ethernet
frames and the executable's lifecycle. It hands them, and each captured IP
packet, to an `EventSink`, and never turns them into JSON itself. One writer
thread serializes each record into a line of the log, writes packets and
frames to pcapng, and then passes the line, as typed values, to each
`RecordConsumer` the executable gives `Writer::open`. Live attribution and
the dashboard are consumers. Every line reads back into the same types, so a
stored log reads back as the same records.

Files are named by stream, run and rotation index. `events-*.jsonl` contains
versioned JSON objects with sensor/run identity, monotonic event sequence,
writer timing, backend, persona, and the nested observation. The original
observation timestamp remains in the nested record. IP observations and IP
capture timestamps come from world processing. Original Ethernet ingress
additionally carries the attachment's receipt wall time and uses it for
capture; that is a software receipt timestamp, not hardware time.
`ethernet-*.pcapng` holds the original frames with the Ethernet link type, and
`ip-*.pcapng` the IP packets derived from them. Capture references include
file, section, interface and byte offset where a persisted record can be
correlated. Missing references stay unavailable; derived fragment observations
do not claim one original packet.

By default, SSH records keep methods, outcomes and byte lengths, without
passwords and exact decrypted command/input/output bytes, and TCP segment
records keep a payload's length (`payload_bytes`), not its bytes. The world
makes the records that way, so consumers see the same. Packet capture still
contains original traffic, including unencrypted protocol payloads.
`--restricted-evidence` retains exact decrypted SSH records and segment
payloads: passwords, keyboard-interactive answers, commands, environment
values, channel input and output, and the reconstructed payloads. The
deployed service runs with it, since keeping what visitors send is the
point of a honeypot. The files stay in the state directory, mode 0700, each
file mode 0600 and owned by the service user. SSH `wire_payload` is reconstructed protocol data, never the
original encrypted network packet.

Evidence admission is bounded by record count and by bytes. A record's bytes
are estimated at admission from its string and byte lengths, without
formatting it; the writer drops a line that is over `--max-record-bytes`
once written. The worker performs serialization, file writes and envelopes
outside the world; admission does not wait for disk. Overflow and storage
failure increment separate event/capture loss and write-failure counters. A small independent queue reserves lifecycle capacity.
Rotation defaults to 64 MiB or one hour, with 32 files retained **per stream**
across runs. Change `--rotate-bytes`, `--retain-files`, `--queue-bytes` and
`--max-record-bytes` to bound the intended budget. Retention runs at startup
and rotation. Queued does not mean written, and written does not mean
synchronized. The worker aims to synchronize once a second when scheduled and
storage responds; a stalled filesystem can exceed that interval.

SIGINT/SIGTERM cancel the world and request a five-second writer drain. A
stalled worker causes a shutdown error after that deadline. Abrupt exits can
leave incomplete final records; restart preserves those files and starts new
ones instead of appending into damaged tails. No automatic repair of old files
is attempted.

The writer keeps health counters that stay readable during writer failure:
queue occupancy, capture/event loss, write and sync failures, last
persistence, port-zero observations and SSH authentication completions, MPTCP
signals, and backend readiness. It counts by record type. The observation
counters describe records processed by the writer, not lossless ingress
totals. Every five seconds the executable writes them, with the AF_XDP
socket's loss counters, into the log as a `health` record, which the
dashboard shows; it prints them to standard error when it stops. Software
queue loss never substitutes for unknown NIC loss.

Observer maps each have a hard limit of 4096 entries and emit capacity loss
records. Established service connections share a 256-connection guard.
Reassembly and preauthentication also retain their limits. These limits are
the first operating bounds, not a completed CPU/memory qualification under
Internet floods.

## Running on EC2

`cargo xtask-host honeypot-aws` runs one honeypot instance in eu-west-2 with
the AWS CLI. Every command first checks the AWS session; when it has expired,
it stops and says to run `aws login`.

| Command | What it does |
| --- | --- |
| `launch` | Creates an m8i.large on Amazon Linux 2023 with two network interfaces. The management interface gets its own Elastic IP and a security group that admits SSH from any address. The instance accepts only the launch's key: password and keyboard-interactive login are turned off. The data interface gets no public address and a security group with no rules. The SSH key pair is made here, kept under `~/.ssh`, and its public half imported. |
| `deploy` | Builds `honeypot` as a static `x86_64-unknown-linux-musl` executable, copies it over SSH, writes its systemd unit and restarts the service. The unit runs `honeypot run` with restricted evidence on the data interface, found by its MAC address, with its private address and, once it has one, its public address. It brings that link up, with no address, before the honeypot starts, allows AF_XDP to lock the memory it needs, waits for the honeypot's readiness notice, restarts it when it misses a 30-second watchdog or exits, and limits its memory to 4 GiB. The commit it was built from is kept on the instance. |
| `expose` | Puts the honeypot on the internet. Allocates the honeypot's own Elastic IP, maps it to the data interface, restarts the service with it as `--public-address`, and opens the data security group to every protocol and port, inbound from `0.0.0.0/0` and `::/0` and outbound to `0.0.0.0/0`. With both directions open, AWS leaves TCP and UDP flows untracked. The address and both rules carry the launch's tag. |
| `unexpose` | Revokes those rules, unmaps the address, restarts the service without it and releases it. The data security group is empty again. |
| `status` | The instance's state and addresses, the data interface as Linux sees it, the service state, the deployed commit and the service's last log lines. |
| `dashboard` | Forwards `127.0.0.1:8700` here to the same port on the instance over SSH, until Ctrl-C. |
| `stop`, `start` | Stops or starts the instance. Both addresses stay. |
| `terminate` | Terminates the instance and deletes the data interface, both security groups, the key pair (in AWS and here) and both Elastic IPs. |
| `reference` | Launches a t3.nano from Canonical's current Ubuntu 24.04 AMI, with its own key pair and a security group that admits SSH from this workstation only, all tagged `Name=fictionet-honeypot-reference` and `Purpose=honeypot-ssh-login-comparison`. Saves what it runs (`uname -a`, the message-of-the-day scripts and output, package versions) and the output of `tests/ssh_diff/login.rs` run against it with `SSH_DIFF_NOBLE_IMAGE=ec2` beside the state file, then terminates it, deletes the group and the key pair, and checks AWS no longer has them. Needs `SSH_DIFF_PYTHON`. `reference clean` finishes the deletions for a run that was cut short. It never touches the honeypot's own resources. |

`launch` records the ID of each resource it creates in
`~/.local/state/fictionet/honeypot-aws/state.json` (or under
`$XDG_STATE_HOME`), and tags each one `fictionet-honeypot=<launch ID>`. The
other commands act only on the resources in that file, and only after AWS
reports the same tag on them. A `launch` that stops partway can be cleaned up
with `terminate`. `launch` refuses to run while a launch is recorded.

The first boot leaves the data interface to the honeypot. A systemd-networkd
file marks it unmanaged, matched by its MAC address, and a udev rule turns off
IPv6 router advertisements, link-local addresses and IPv6 itself when it
appears. `launch` attaches the data interface only after the first boot has
finished, then reports its addresses, which should be none.

The musl build compiles the crates with C in them (aws-lc, ring, xz and zstd)
with `zig cc`, which carries musl's headers and C library. The xtask
executable stands in for the C compiler and passes each call to `zig cc` with
zig's name for the target.

### Private qualification

`cargo xtask-host honeypot-aws probe launch` adds a private AL2023 prober in
the recorded subnet. It has its own key, security group and unmanaged raw
Ethernet interface. SSH reaches it through the honeypot's management
connection, with separate pinned host keys. Only the two recorded data groups
can exchange probe traffic. The honeypot data interface temporarily has
source/destination checking disabled for the routed private hosts.
`probe terminate` removes those exact rules and resources and restores the
check; the whole launch's `terminate` includes this cleanup.

Deploy the current commit, then run `cargo xtask-host honeypot-aws check DIR` with
both instances running. The command requires the deployment to match HEAD;
it does not redeploy implicitly. It builds and copies the small static
`honeypot-probe` executable. The deployed service enables all three trap
ports and restricted evidence, and the checker compares the exact SSH input.
The prober routes the private host range through the honeypot and uses its
unmanaged interface's assigned private address for the sixteen raw probes.
The open UDP probes ask the real DNS service on port 53.

Choose a separate artifact directory `DIR` for each qualification. It must
not exist yet or must be empty; the command creates it with mode 0700, or
sets an existing empty directory to that mode. It saves command output, the typed client report,
OpenSSH output, journals, and only the event and capture files from the
sensor's state directory. Results print as each check finishes, and failures
do not skip the remaining checks. Any failed check makes the command fail.

The checks cover typed startup refusals, interface settings, native XDP and
copy mode, an unchanged management connection, the real clients and every
trap gate, packet and event evidence, a complete writer drain, process death, watchdog recovery and health counters.
The unit waits twenty seconds before restarting so the crash check can inspect
both kernel tools and observe three seconds of traffic silence. The service
is started again after collection and after qualification.

Qualification requires zero writer and XSK losses. The XSK loss counters are
`rx_dropped` (receive drops), `rx_ring_full` (no room in the receive ring),
`rx_fill_ring_empty` (no receive buffers available), `rx_invalid` (invalid
receive descriptors) and `tx_invalid` (invalid transmit descriptors); each
must be zero. `tx_ring_empty` counts transmit attempts that find an empty
ring, including after ordinary successful traffic. It remains recorded and
shown in check results, but is not a loss counter and does not fail the check.

## Tests

The tests run in process, with no device and no host networking:

```sh
systemd-run --user --scope -q --slice=fictionet-work.slice -p MemoryMax=8G -p MemorySwapMax=0 cargo test -p honeypot-world
```

| Test | What it checks |
| --- | --- |
| `tests/port_zero.rs` | Sixteen probes, eleven with a literal zero port: the resets, the source-zero handshake and close, UDP delivery with the source kept, port unreachable quoting the probe, and one `port_zero` line per zero-port probe pointing at its packet in the IP capture |
| `tests/initiated.rs` | TCP and UDP exchanges started through `Honeypot::program` between two honeypots, then inbound HTTP on the same attachment, and the capture of both directions |
| `tests/ethernet.rs` | The same probes and exchanges through `start_raw`, over two in-memory raw attachments joined by a task that copies frames: ARP and gateway resolution, the Ethernet capture and its log lines, and the queue counters; and the seed read back from a run's log runs the world again to the same KEXINIT cookies and padding, where another seed does not |
| `tests/traps.rs` | The MCP, A2A and fleet gates, the 150-second retry hold, a client leaving a held answer, the trickled log, host-check counts, a full session table, input that is not HTTP, and the gate records read back from the log as typed values |
| `tests/harness_clients.rs` | The MCP handshakes Claude Code, opencode, Hermes Agent and OpenClaw sent the live honeypot, replayed: each client reaches the tools over Streamable HTTP or HTTP+SSE and its verdict names its harness; a hand-written initialize still meets the model gate; a 2026-07-28 request is told to initialize |
| `tests/attribution.rs` | A scripted agent's visit with live attribution on the writer: the verdicts it wrote equal the rules run offline over the same log, and the dashboard (in headless Chromium), fed the stored log, shows markup the visitor sent as text |
| `tests/wire_clients.rs` | Ignored by default: real clients on this host's Linux stack, through a TAP device in a user and network namespace, each its own visitor. Clients that name no system or the right one draw no verdict, and Chrome on Windows over Linux and paramiko as Microsoft's OpenSSH do, on an EC2-sized and a PPPoE-sized link. curl, Node's `fetch`, Chromium, `urllib` and httpx hold the 150-second retry, and their keepalive probes name them; `urllib` under Node's `User-Agent` contradicts it. With nftables dropping each connection's first probe and the answer to the next, curl, Node's `fetch` and Chromium still read as themselves. The dashboard serves each verdict's readings in its visitor JSON. nmap's half-open and connect scans join the visitor that follows; a client that only fetched the page has no trail. Run with `-- --ignored` |
| `tests/dashboard.rs` | Restricted SSH records and a segment payload: the writer's files are mode 0600 and the log keeps every byte; the dashboard, fed the stored log, shows each password, answer, command, environment value, input, output and payload, markup and script included, as text |

Each test writes its evidence with the real writer into a temporary state
directory and checks the files it leaves.
