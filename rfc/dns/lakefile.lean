import Lake
open Lake DSL

require timersSpec from "../../core/verification/timers-spec"
require protoTcpSpec from "../tcp"
require aeneas from (run_io do return System.FilePath.mk ((← IO.getEnv "AENEAS_LEAN").getD "/home/souvik/tools/aeneas-xcrate/backends/lean"))

package dnsSpec where
  packagesDir := (run_io do return System.FilePath.mk ((← IO.getEnv "AENEAS_LEAN").getD "/home/souvik/tools/aeneas-xcrate/backends/lean")) / ".lake/packages"

@[default_target] lean_lib DnsProtoSpec

@[default_target] lean_lib DnsWork

@[default_target] lean_lib DnsObserved

@[default_target] lean_lib DnsResolver

@[default_target] lean_lib DnsRun

@[default_target] lean_lib DnsEncode

-- Mathlib, for the proofs below.
@[default_target] lean_lib DnsMathlib

@[default_target] lean_lib DnsSatisfiable

@[default_target] lean_lib DnsDoNothing

@[default_target] lean_lib DnsLiveness

@[default_target] lean_lib DnsWire

@[default_target] lean_lib DnsProfiles

@[default_target] lean_lib DnsSpelling

@[default_target] lean_lib DnsDecodedNames

@[default_target] lean_lib DnsRoles

@[default_target] lean_lib DnsAuditWitnesses

@[default_target] lean_lib DnsAuditClaudeWitnesses

@[default_target] lean_lib DnsResponderWitnesses
@[default_target] lean_lib DnsClientWitnesses
@[default_target] lean_lib DnsBackoffWitnesses

-- One lookup per reason the soft-error clause of LookupOk allows, and one with none.
@[default_target] lean_lib DnsSoftErrorWitnesses
@[default_target] lean_lib DnsResponderData

-- A query to a server's configured port, accepted; to another port, rejected.
@[default_target] lean_lib DnsPortWitnesses
