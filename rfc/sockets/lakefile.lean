import Lake
open Lake DSL

-- The socket layer: what a host's applications see of TCP and UDP, written
-- from the user interfaces of RFC 9293 3.9.1 and 3.10, RFC 1122 4.1.4 and
-- 4.2.4, and RFC 768.
require byteStreamSpec from "../../core/verification/byte-stream-spec"

package socketsSpec where
  leanOptions := #[⟨`warningAsError, false⟩, ⟨`autoImplicit, false⟩]

/- The spec can be met: runs of a passive open, an active open and a UDP
port that reach a state with nothing owed. -/

@[default_target] lean_lib SocketsSpec where
  globs := #[.andSubmodules `Sockets.Spec]

@[default_target] lean_lib SocketsWitnesses where
  globs := #[.andSubmodules `Sockets.Witnesses]
