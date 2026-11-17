import SshSatisfiable.Engine
import SshSatisfiable.Conflict
import SshSatisfiable.Runs
import SshSatisfiable.Closing

/-! # The SSH specs can all hold at once

A plain Lean model, not the Rust: it imports no translation.
`SshSpec.Satisfiable.satisfiable` (`Engine`) is one theorem with every
obligation of both specs, under the same primitives `toyPrims` (`Prims`):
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

`Conflict` is the conflict the example found in the former
`Interface.SentWire`, kept as `legacy_write_conflict`, and the theorems
that the fixed spec rejects its counterexample. -/
