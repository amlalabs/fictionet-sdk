Attribution reads the trap records of the event log as typed lines. One
module (`src/inference.rs`) holds the rules; live attribution, `honeypot
replay` and enrollment all call it. Model and harness declarations remain
claims, not authenticated identities.

A visitor is every trap record from one source IP until that address has been
quiet for 30 minutes, the traps' own session expiry. Agents sharing one source
IP cannot be told apart. Each verdict names its visitor by the address and the
log line of its first trap record.

Live attribution (`src/attribution.rs`) is a consumer of the writer. On each
trap record it adds the record to its visitor and reads the verdict again;
when the verdict changes, it writes a `verdict` line into the log. A visitor
closes when a record arrives after 30 quiet minutes, or on the writer's timer
a minute after that, and the log gets a `visitor_closed` line. At most 4096
visitors are open at once; past that the one quiet longest is closed as
`evicted`. A restart reads the log earlier runs left, so open visitors carry
on. Below that limit, every live verdict equals the rules run offline over the
same log, and the tests check that.

```text
honeypot replay STATE_DIR [--enrollment enrollment.json] [--dashboard]
cargo run -p xtask --features shibboleth -- shibboleth-infer fit enrollment.json MODEL=LOG OTHER=LOG
cargo run -p xtask --features shibboleth -- shibboleth-infer enroll enrollment.json expanded.json NEW=LOG
```

Replay rebuilds every verdict of a stored log (a state directory or one events
file) and prints each visitor's last one. A training LOG holds one agent's run:
one visitor. None of these open network sockets, except the dashboard on
127.0.0.1.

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

Credential and overlapping-check readings intersect compatible harnesses from
the measured panel. The result remains an open set: unknown harnesses, manual
filters, scheduling and explicit timeouts can produce the same behavior. A caller closing the silent hold at 120 seconds (within two seconds) is compatible with OpenCode; an answered hold with another request arriving at that boundary is compatible with Claude Code. Four distinct checks without overlap are compatible with Hermes Agent or Claude Code; a later overlapping check undoes that reading. Other timing remains unconstrained. These are measured defaults from the paper, not immutable runtime properties.

Each reading lists the harnesses it ruled out and the first log lines it
read, so the dashboard links the verdict to the records behind it.
