import Lake
open Lake DSL

require aeneas from (run_io do return System.FilePath.mk ((← IO.getEnv "AENEAS_LEAN").getD "/home/souvik/tools/aeneas-xcrate/backends/lean"))
require byteStreamSpec from "../../../core/verification/byte-stream-spec"
require admissionSpec from "../../../core/verification/admission-spec"
require protoQuicSpec from "../../../protocols/quic/verification/spec"
require quicConnectionProofs from "../../quic-conn/verification"

package quicStreamProofs where
  packagesDir := (run_io do return System.FilePath.mk ((← IO.getEnv "AENEAS_LEAN").getD "/home/souvik/tools/aeneas-xcrate/backends/lean")) / ".lake/packages"
  leanOptions := #[⟨`warningAsError, true⟩]

@[default_target] lean_lib QuicStreamsEngineSpec
@[default_target] lean_lib QuicStreamsMemory
@[default_target] lean_lib QuicStreamsProgress
@[default_target] lean_lib QuicStreamsConnInterface
@[default_target] lean_lib QuicStreamsWire
@[default_target] lean_lib QuicStreamsProtocol

@[default_target] lean_lib QuicStreamsOwned

-- RFC 9000 sections 4.1 and 21.7: send owners and receive capacity.
@[default_target] lean_lib QuicStreamsCapacity

-- Reachable runs against each send limit and receive window.
@[default_target] lean_lib QuicStreamsCapacityWitness

@[default_target] lean_lib QuicStreamsStorage

@[default_target] lean_lib QuicStreamsStorageRefinement

@[default_target] lean_lib QuicStreamsRetransmission

@[default_target] lean_lib QuicStreamsScheduling

@[default_target] lean_lib QuicStreamsReceive

-- Spec done check 5: work per step and per run.
@[default_target] lean_lib QuicStreamsWork

-- What HTTP/3 needs from the stream provider (RFC 9114 over RFC 9000).
@[default_target] lean_lib QuicStreamsHttp3Fit

-- The earlier local storage definitions, proved equal to the shared sparse
-- store they now use. Nothing imports it.
@[default_target] lean_lib QuicStreamsHeldEquivalence

-- Stream-name creation as it was before it used the shared Admission.Unused and
-- Admission.advance, and its equivalence with them. Nothing imports it.
@[default_target] lean_lib QuicStreamsIdsEquivalence

@[default_target] lean_lib QuicStreamsRows
@[default_target] lean_lib QuicStreamsRowsWitness
