import Http1TcpAgreement.Convert
import Http1TcpAgreement.Flow
import Http1TcpAgreement.Receive
import Http1TcpAgreement.Step
import Http1TcpAgreement.Provider
import Http1TcpAgreement.Death
import Http1TcpAgreement.Calls
import Http1TcpAgreement.Lives
import Http1TcpAgreement.Codes
import Http1TcpAgreement.Reference
import Http1TcpAgreement.Stacked
import Http1TcpAgreement.Refined

/-!
# The HTTP/1.1 to TCP byte-stream agreement (full-stack unit A2)

HTTP/1.1 is written against the shared byte-stream service
(`ByteStream.Service`). One TCP connection is the machine `TcpSpec.shell`
(`TcpEngineSpec/Shell.lean`). This package proves that the connection
machine provides the service, and says where the two differ.

| File | What it holds |
|---|---|
| `Convert` | `eventOf`, `callOf`; `Legal` (octets, at most one end, at most one last event); `Orderly` commands |
| `Flow`, `Receive`, `Step` | `step_flow`: every event of `TcpSpec.step` moves the history legally and no connection ends silently; `step_still`: a connection that is gone stays gone unless a command revives it |
| `Provider` | `provider`, `provider_given`, `provider_calls`: for orderly commands the machine's notices are a legal history; the invariant `Provides` and its five moves |
| `Death` | `death_is_told`, `last_word`: every end of a connection is told, and is the history's final entry |
| `Calls` | each byte-stream command on TCP (`write_taken`, `write_refused`, `error_is_an_answer`, `close_keeps_receiving`, `abort_told`), and the differences between the service and TCP, with who changes |
| `Lives` | `lives`: whatever the commands, the notices are a sequence of legal lives; the invariant `Alive` |
| `Codes` | failure codes do not matter (`coded_legal`); the shapes `Http1HostSpec` states its side in (`orderly_runs`) |
| `Reference` | `served`, `service_history`: a legal history is what a user pulls in a run of the reference `ByteStream.Service` |
| `Stacked`, `Refined` | `streamShell`: the connection machine with the promise in its spec, its `Laws`, `Progress` and refinement; `stacked_legal`, `stacked_taken`: the meaning under any machine stacked on it |

Open, and whose it is: `Calls.lean`, difference 1 (a write refused for
send-buffer room is dropped and a write taken is not answered). The fit,
`Free` and `Ring` of the boundary between `TcpHost` and `Http1Host` need
the two host specs as `Machines.Spec`; the row-level content they rest on
is here.
-/
