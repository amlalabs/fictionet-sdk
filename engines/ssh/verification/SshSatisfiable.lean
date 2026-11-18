import SshSatisfiable.Engine
import SshSatisfiable.Conflict
import SshSatisfiable.Runs
import SshSatisfiable.Closing
import SshSatisfiable.Schedule
import SshSatisfiable.Responses
import SshSatisfiable.ApiConflict
import SshSatisfiable.Limits
import SshSatisfiable.RequestLimits
import SshSatisfiable.ReadRun

/-! # SSH interfaces, retained global capacity and executable sessions

A plain Lean model, not the Rust: it imports no translation.
`SshSpec.Satisfiable.satisfiable` (`Engine`) is one theorem with every
field of the engine and codec interfaces, under the same primitives `toyPrims` (`Prims`):
* `config_valid` (`Config`): the example configuration meets `Config.Valid`;
* `obligations` (`Engine`): the example engine meets every field of
  `SshSpec.Interface.Obligations`: `start`, `step`, `accepts`, `services`
  (`Config.services`), `limits`, `identify`, `deliver`, `readSound`,
  `readComplete`, `readPrefix` (`Read`), `write` and `writePrefix` (`Write`);
* `codecObligations` (`Engine`): the example codec meets every field of the
  protocol spec's `Ssh.Interface.CodecObligations`.

`Runs` shows these are not met by doing nothing: the adapter reads a
client's identification and KEXINIT, the reader reads a client packet from
its bytes, the writer writes the server's identification and KEXINIT, the
codec frames and opens a packet, and the engine runs a key exchange from
the start to its NEWKEYS, accepting each input with the spec's unique
transition.

`SshSpec.Satisfiable.satisfiable_with_closing` additionally conjoins capacity admission
with an infinite fair closing schedule and proves that this same engine
takes every step, delivering and removing the close notification.

`Session` and `Schedule` extend the same engine through client NEWKEYS,
authentication, global and channel replies, data delivery, EOF, program
exit and retirement. `Session.session_contracts` combines the interfaces,
the retained global bound, an infinite conforming schedule, every engine
step of that schedule and actual execution of every mandatory work class.
`Session.notices_delivered` observes data, EOF and retirement in order.
`Session.session_connection` proves the complete `Ssh.ConnOk` relation for
that successful session, using its actual writer bytes. `session_trace`
derives the protocol events from the same implementation schedule;
`session_reader` and `session_delivery` connect its received packets to
the reader and delivery adapter. `Responses` shows actual owed-and-met DH,
NEWKEYS, service, authentication, global, open, channel request, close and
exit-status responses. These facts concern the selected session.
`Session.retained_requests` bounds undecided requests at every channel
number in every reachable implementation state. The combined
`session_contracts_with_connection` includes both retained decision bounds.
`Session.retained_outgoing` bounds our queued and transmitted global
requests together. `OutgoingRun` exercises local admission, transmission,
reply processing and result delivery, and shows that sending retains the
slot until the reply is processed. The combined theorem includes this bound.
`Ssh.PartyLive` and protocol safety over all accepted implementation traces
remain open; the selected session does not establish those contracts.

`Conflict` is the conflict the example found in the former
`Interface.SentWire`, kept as `legacy_write_conflict`, and the theorems
that the fixed spec rejects its counterexample.

`ApiConflict.legacy_protocol_conflict` retains the former unguarded farewell
API and proves that its start, step and accepts rules force every engine to
commit a sender-invalid reason code. The corrected API uses the protocol's
existing sender-code predicate; the rejection theorems keep that
counterexample excluded. -/
