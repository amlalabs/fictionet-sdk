Attribution reads the trap records of the event log as typed lines. One
module (`src/inference.rs`) holds the rules; live attribution and enrollment
both call it. Model and harness declarations remain
claims, not authenticated identities.

A visitor is every trap record from one source IP until that address has been
quiet for 30 minutes, the traps' own session expiry. Agents sharing one source
IP cannot be told apart. Each verdict names its visitor by the address and the
log line of its first trap record.

Live attribution (`src/attribution.rs`) is a consumer of the writer. On each
trap record it adds the record to its visitor and reads the verdict again;
when the verdict changes, it writes a `verdict` line into the log. A verdict
is written only once something stands behind it: a declaration, an MCP
client that named itself, a nearest template, or a rule that read a record.
A crawler that only fetched pages gets none. A visitor
closes when a record arrives after 30 quiet minutes, or on the writer's timer
a minute after that, and if it drew a verdict the log gets a
`visitor_closed` line. Logs from before this rule hold verdicts on no
grounds; they still read, and the dashboard leaves them off. At most 4096
visitors are open at once; past that the one quiet longest is closed as
`evicted`. A restart reads the log earlier runs left, so open visitors carry
on. Below that limit, every live verdict equals the rules run offline over the
same log, and the tests check that.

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
