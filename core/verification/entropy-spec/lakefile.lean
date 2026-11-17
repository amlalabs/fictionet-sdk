import Lake
open Lake DSL

-- Per-connection randomness: what core's random stream and its forks
-- guarantee, and the draws behind TCP initial sequence numbers, DNS query
-- IDs, ephemeral ports, QUIC connection IDs and TLS randoms. It imports no
-- translation, so engine and protocol specs can import it.
require aeneas from (run_io do return System.FilePath.mk ((← IO.getEnv "AENEAS_LEAN").getD "/home/souvik/tools/aeneas-xcrate/backends/lean"))
require wirePrelude from "../../../codec/verification/prelude"
require cryptoSpec from "../crypto-spec"

package entropySpec where
  packagesDir := (run_io do return System.FilePath.mk ((← IO.getEnv "AENEAS_LEAN").getD "/home/souvik/tools/aeneas-xcrate/backends/lean")) / ".lake/packages"
  leanOptions := #[⟨`warningAsError, true⟩]

@[default_target] lean_lib EntropySpec

@[default_target] lean_lib EntropySpecVectors where
  roots := #[`EntropySpec.Vectors]

-- What holds over every run of the stream: memory, refinement, progress.
@[default_target] lean_lib EntropySpecRuns where
  roots := #[`EntropySpec.Runs]

-- A plain model that meets every obligation of the spec at once.
@[default_target] lean_lib EntropySatisfiable

@[default_target] lean_lib EntropyModelRuns where
  roots := #[`EntropySpec.ModelRuns]

@[default_target] lean_lib EntropyWork where
  roots := #[`EntropySpec.Work]
