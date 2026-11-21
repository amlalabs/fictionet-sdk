import Lake
open Lake DSL

require aeneas from (run_io do return System.FilePath.mk ((← IO.getEnv "AENEAS_LEAN").getD "/home/souvik/tools/aeneas-xcrate/backends/lean"))
require coreProofs from "../../../core/verification"
require dnsSpec from "../../../rfc/dns"
require admissionSpec from "../../../core/verification/admission-spec"
require timersSpec from "../../../core/verification/timers-spec"
require protoDomainNames from "../../../protocols/domain-names/verification"

package dnsEngineSpec where
  packagesDir := (run_io do return System.FilePath.mk ((← IO.getEnv "AENEAS_LEAN").getD "/home/souvik/tools/aeneas-xcrate/backends/lean")) / ".lake/packages"
  leanOptions := #[⟨`warningAsError, true⟩]

@[default_target] lean_lib DnsEngineSpec

@[default_target] lean_lib DnsSatisfiable

@[default_target] lean_lib DnsDelivery

@[default_target] lean_lib DnsCapacity

@[default_target] lean_lib DnsSemantics

@[default_target] lean_lib DnsState

@[default_target] lean_lib DnsJoint

@[default_target] lean_lib DnsLiteral

@[default_target] lean_lib DnsAuthority

@[default_target] lean_lib DnsRetainedServers

@[default_target] lean_lib DnsClientCapacity

@[default_target] lean_lib DnsDecodedNames

@[default_target] lean_lib DnsProvisioning

@[default_target] lean_lib DnsLiteralRecord

@[default_target] lean_lib DnsLiteralMessage

@[default_target] lean_lib DnsLiteralHeader

@[default_target] lean_lib DnsWorld

@[default_target] lean_lib DnsConnectionCapacity

@[default_target] lean_lib DnsAliasCapacity

@[default_target] lean_lib DnsCountEncoding

@[default_target] lean_lib DnsLiteralOpt

@[default_target] lean_lib DnsLiteralPacket

@[default_target] lean_lib DnsOptPacket

@[default_target] lean_lib DnsNegative

@[default_target] lean_lib DnsQuestions

@[default_target] lean_lib DnsFullEncoding

@[default_target] lean_lib DnsZoneProvisioned

@[default_target] lean_lib DnsPacketization

@[default_target] lean_lib DnsAnswerData

@[default_target] lean_lib DnsAnswerWellformed

@[default_target] lean_lib DnsPlatform

@[default_target] lean_lib DnsTruncationExists

@[default_target] lean_lib DnsResponseShape

@[default_target] lean_lib DnsPoolCoverage

@[default_target] lean_lib DnsPendingNames

@[default_target] lean_lib DnsResponseExists

@[default_target] lean_lib DnsMalformedExists

@[default_target] lean_lib DnsAuthoritativeWire

@[default_target] lean_lib DnsDname

@[default_target] lean_lib DnsQueryExists

@[default_target] lean_lib DnsResponseQueue

@[default_target] lean_lib DnsNegativeSelection

@[default_target] lean_lib DnsMandatoryDelivery

@[default_target] lean_lib DnsExhaustion

@[default_target] lean_lib DnsReaderAdmission

@[default_target] lean_lib DnsMemory

@[default_target] lean_lib DnsProgress

@[default_target] lean_lib DnsRefinesProtocol

@[default_target] lean_lib DnsRoutes

@[default_target] lean_lib DnsWorkBound

-- A spec run from the start that sends, answers and sends again.
@[default_target] lean_lib DnsSpecTrace

-- A spec run where a draw's source port is held by another lookup.
@[default_target] lean_lib DnsPortTrace

-- Every decoded name is what the octets read at its position, pointers
-- followed through the octets. Imports no translation.
@[default_target] lean_lib DnsNameReads

-- The definitions the shared admission algebra replaced, kept as they were,
-- and their equivalence with the shared ones.
@[default_target] lean_lib DnsAdmissionEquivalence

-- The retry timeout and RTT cache update as they were before they used the
-- shared TimersSpec.Dns.TimeoutOk and Admission.eraseKey, and their
-- equivalence with them. Nothing imports it.
@[default_target] lean_lib DnsTimerEquivalence

-- The Aeneas translation of engines/dns/src.
@[default_target] lean_lib FictionetEngineDns

-- The translated engine refines DnsEngineSpec.
@[default_target] lean_lib DnsEngineRust where
  globs := #[.andSubmodules `DnsEngineRust]

-- Decoded RDATA reads back from its literal form (the decoding half of
-- RDataOnLoad), for replaceZones. Imports no translation.
@[default_target] lean_lib DnsZoneLoad

-- Every transmission of a reachable lookup asks its current question
-- (brief correction 7). Imports no translation.
@[default_target] lean_lib DnsAttemptsCurrent
