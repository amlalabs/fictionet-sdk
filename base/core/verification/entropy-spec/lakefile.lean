import Lake
open Lake DSL

-- Per-connection randomness: what core's random stream and its forks
-- guarantee, and the draws behind TCP initial sequence numbers, DNS query
-- IDs, ephemeral ports, QUIC connection IDs and TLS randoms. It imports no
-- translation, so engine and protocol specs can import it.
require rfcPrelude from "../../../../rfc/prelude"
require rfcCrypto from "../../../../rfc/crypto"

package coreEntropySpec where
  leanOptions := #[⟨`warningAsError, true⟩]

-- The package's single-module libraries, as one library (one LEAN_SRC_PATH entry).
@[default_target] lean_lib coreEntropySpecModules where
  roots := #[
    `EntropySpec,
    `EntropySatisfiable]

@[default_target] lean_lib EntropySpecVectors where
  roots := #[`EntropySpec.Vectors]

-- What holds over every run of the stream: memory, refinement, progress.
@[default_target] lean_lib EntropySpecRuns where
  roots := #[`EntropySpec.Runs]

-- A plain model that meets every obligation of the spec at once.

@[default_target] lean_lib EntropyModelRuns where
  roots := #[`EntropySpec.ModelRuns]

@[default_target] lean_lib EntropyWork where
  roots := #[`EntropySpec.Work]
