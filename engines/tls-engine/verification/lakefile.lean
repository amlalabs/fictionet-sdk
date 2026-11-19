import Lake
open Lake DSL

require aeneas from (run_io do return System.FilePath.mk ((← IO.getEnv "AENEAS_LEAN").getD "/home/souvik/tools/aeneas-xcrate/backends/lean"))
require coreProofs from "../../../core/verification"
require protoTls from "../../../protocols/tls/verification"
require tlsSpec from "../../tls/verification"

package tlsRustProofs where
  packagesDir := (run_io do return System.FilePath.mk ((← IO.getEnv "AENEAS_LEAN").getD "/home/souvik/tools/aeneas-xcrate/backends/lean")) / ".lake/packages"
  leanOptions := #[⟨`warningAsError, true⟩]

@[default_target] lean_lib FictionetEngineTls

@[default_target] lean_lib TlsRustRecord

@[default_target] lean_lib TlsRustSequence

@[default_target] lean_lib TlsRustSeal

@[default_target] lean_lib TlsRustTickets

@[default_target] lean_lib TlsRustTick

@[default_target] lean_lib TlsRustTransport

@[default_target] lean_lib TlsRustControl

@[default_target] lean_lib TlsRustControlWitness

@[default_target] lean_lib TlsRustExporter

@[default_target] lean_lib TlsRustReassembly

@[default_target] lean_lib TlsRustAlerts

@[default_target] lean_lib TlsRustReceive

@[default_target] lean_lib TlsRustOpen

@[default_target] lean_lib TlsRustFlush

@[default_target] lean_lib TlsRustOwned

@[default_target] lean_lib TlsRustReadHeader

@[default_target] lean_lib TlsRustEarlySkip

@[default_target] lean_lib TlsRustReadBody

@[default_target] lean_lib TlsRustRecordIntake

@[default_target] lean_lib TlsRustRecordPreview

@[default_target] lean_lib TlsRustDelivery

@[default_target] lean_lib TlsRustCloseReceive

@[default_target] lean_lib TlsRustPeerAlert

@[default_target] lean_lib TlsRustApplicationReceive

@[default_target] lean_lib TlsRustHandshakeReceive

@[default_target] lean_lib TlsRustApplicationSend

@[default_target] lean_lib TlsRustShare
