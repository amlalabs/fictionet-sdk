import Lake
open Lake DSL

require aeneas from (run_io do return System.FilePath.mk ((← IO.getEnv "AENEAS_LEAN").getD "/home/souvik/tools/aeneas-xcrate/backends/lean"))
require coreProofs from "../../../core/verification"
require codecProofs from "../../../codec/verification"
require protoHuffman from "../../../protocols/huffman/verification"
require protoHpack from "../../../protocols/hpack/verification"
require protoHttp2Spec from "../../../protocols/http2/verification/spec"
require byteStreamSpec from "../../../core/verification/byte-stream-spec"
require admissionSpec from "../../../core/verification/admission-spec"
require httpSemanticsSpec from "../../../specs/http-semantics"

package http2Spec where
  packagesDir := (run_io do return System.FilePath.mk ((← IO.getEnv "AENEAS_LEAN").getD "/home/souvik/tools/aeneas-xcrate/backends/lean")) / ".lake/packages"
  leanOptions := #[⟨`warningAsError, true⟩]

@[default_target] lean_lib Http2EngineSpec
-- The Aeneas translation of engines/http2/src.
@[default_target] lean_lib FictionetEngineHttp2
-- The translated engine against the spec: the relation, the table and the steps.
@[default_target] lean_lib Http2EngineView
-- The queued transmissions and the field lists the wire keeps for them.
@[default_target] lean_lib Http2EngineWire
@[default_target] lean_lib Http2EngineArena
@[default_target] lean_lib Http2EngineTable
@[default_target] lean_lib Http2EngineSweep
@[default_target] lean_lib Http2EngineSteps
@[default_target] lean_lib Http2EngineStarts
@[default_target] lean_lib Http2EngineRun
@[default_target] lean_lib Http2EngineDrains
@[default_target] lean_lib Http2EngineFail
-- The budget test `fits` reads the spec quantities.
@[default_target] lean_lib Http2EngineFits
-- Every proved input in the one two-sided shape (`StepRefines`).
@[default_target] lean_lib Http2EngineStep
-- The field list a local HEADERS stores in the wire's field storage is the spec input's.
@[default_target] lean_lib Http2EngineSendFields
-- Local HEADERS against the spec: the refusals, toward `send_headers_steps`.
@[default_target] lean_lib Http2EngineSend
-- Local HEADERS: the octets cut at the list's end, the stream read, the site and the classification.
@[default_target] lean_lib Http2EngineSendSite
-- Local HEADERS: `plan` against `SendHeaders`, both sides.
@[default_target] lean_lib Http2EngineSendPlan
-- Local HEADERS: the pieces of `allowed` against `FrameError` (transition, sequence, length, room).
@[default_target] lean_lib Http2EngineSendAllowed
-- The stream table's binary search (`find`).
@[default_target] lean_lib Http2EngineFind
-- Changing one stored record in place (`edit`, `finish`) as the spec's `Put`.
@[default_target] lean_lib Http2EngineEdit
-- The local calls on one stream (`endStream`, `closed`, `tunnelConnected`), both sides.
@[default_target] lean_lib Http2EngineLocal
-- PINGs of ours, both sides, and `proved_steps` over every Rust input but `SendHeaders`.
@[default_target] lean_lib Http2EnginePing
-- The relation determines the spec state: `Represents.unique`, `view`.
@[default_target] lean_lib Http2EngineUnique
-- What a field list says: the translated `fields::classify`, part by part.
@[default_target] lean_lib Http2EngineClassify
-- The content-length a field list declares, against the spec's `contentLength`.
@[default_target] lean_lib Http2EngineLength
-- The section checks against the shared `HttpSemantics.sectionValid`, part by part.
@[default_target] lean_lib Http2EngineSection
-- The request pseudo-header fields: the URI grammar of RFC 3986, against `HttpSemantics`.
@[default_target] lean_lib Http2EngineUri
-- Lean's `String.splitOn` as a split of the character list.
@[default_target] lean_lib Http2EngineSplit
-- The spec's `originKey` on octet lists, without strings.
@[default_target] lean_lib Http2EngineOriginSpec
-- `fields::origin_key` against `originKey`: what each step writes into scratch.
@[default_target] lean_lib Http2EngineOrigin
-- The port of an origin key (`port_kind`) and hexadecimal words in scratch (`put_hex`).
@[default_target] lean_lib Http2EnginePort
-- The IPv6 words of a bracketed host (`ipv6_words`) against `ipv6B`.
@[default_target] lean_lib Http2EngineIpv6
-- The origin key of an authority (`put_host`, `origin_key`) against `hostB` and `keyB`.
@[default_target] lean_lib Http2EngineKey
-- `fields::classify` against the spec's `classify`, by site.
@[default_target] lean_lib Http2EngineClassifySpec
-- The scratch a request's origin keys take, bounded by the field list's size.
@[default_target] lean_lib Http2EngineRoom
-- The canonical IPv6 host (`canonicalHost`) parses back to its words.
@[default_target] lean_lib Http2EngineHost
-- The HPACK integer limits of the translated prefix-integer reader.
@[default_target] lean_lib Http2EngineCodec
@[default_target] lean_lib Http2Capacity where
  roots := #[`Http2EngineSpec.Capacity]
@[default_target] lean_lib Http2Reading where
  roots := #[`Http2EngineSpec.Reading]
@[default_target] lean_lib Http2Retirement where
  roots := #[`Http2EngineSpec.Retirement]
@[default_target] lean_lib Http2Progress where
  roots := #[`Http2EngineSpec.Progress]
@[default_target] lean_lib Http2Memory where
  roots := #[`Http2EngineSpec.Memory]
@[default_target] lean_lib Http2Satisfiable where
  roots := #[`Http2EngineSpec.AllSatisfiable]
@[default_target] lean_lib Http2HpackMemory where
  roots := #[`Http2EngineSpec.HpackMemory]
-- The earlier local window arithmetic, proved equal to the shared credit
-- account it now uses. Nothing imports it.
@[default_target] lean_lib Http2CreditEquivalence
-- The earlier local identifier freshness test, proved equal to the shared mark
-- it now uses. Nothing imports it.
@[default_target] lean_lib Http2IdsEquivalence
@[default_target] lean_lib Http2Agreement where
  roots := #[`Http2EngineSpec.Agreement]
@[default_target] lean_lib Http2Refines where
  roots := #[`Http2EngineSpec.Refines]
-- The capped content-length against the exact one (owner decision 1).
@[default_target] lean_lib Http2Capped where
  roots := #[`Http2EngineSpec.Capped]
@[default_target] lean_lib Http2CappedInterface where
  roots := #[`Http2EngineSpec.CappedInterface]
@[default_target] lean_lib Http2Resources where
  roots := #[`Http2EngineSpec.Resources]
@[default_target] lean_lib Http2Backpressure where
  roots := #[`Http2EngineSpec.Backpressure]
@[default_target] lean_lib Http2SettingsMemory where
  roots := #[`Http2EngineSpec.SettingsMemory]
@[default_target] lean_lib Http2ContextMemory where
  roots := #[`Http2EngineSpec.ContextMemory]
@[default_target] lean_lib Http2Histories where
  roots := #[`Http2EngineSpec.Histories]
@[default_target] lean_lib Http2HpackWork where
  roots := #[`Http2EngineSpec.HpackWork]
@[default_target] lean_lib Http2HpackTraversalWork where
  roots := #[`Http2EngineSpec.HpackTraversalWork]
@[default_target] lean_lib Http2FrameWork where
  roots := #[`Http2EngineSpec.FrameWork]
@[default_target] lean_lib Http2StorageMemory where
  roots := #[`Http2EngineSpec.StorageMemory]
@[default_target] lean_lib Http2Records where
  roots := #[`Http2EngineSpec.Records]
@[default_target] lean_lib Http2RecordsWork where
  roots := #[`Http2EngineSpec.RecordsWork]
@[default_target] lean_lib Http2StorageInvariant where
  roots := #[`Http2EngineSpec.StorageInvariant]
@[default_target] lean_lib Http2StorageEngine where
  roots := #[`Http2EngineSpec.StorageEngine]
@[default_target] lean_lib Http2ContentMemory where
  roots := #[`Http2EngineSpec.ContentMemory]
@[default_target] lean_lib Http2ContentEngine where
  roots := #[`Http2EngineSpec.ContentEngine]
@[default_target] lean_lib Http2IgnoredResponse where
  roots := #[`Http2EngineSpec.IgnoredResponse]
@[default_target] lean_lib Http2Adapters where
  roots := #[`Http2EngineSpec.Adapters]
@[default_target] lean_lib Http2AdmissionWork where
  roots := #[`Http2EngineSpec.AdmissionWork]
@[default_target] lean_lib Http2FragmentMemory where
  roots := #[`Http2EngineSpec.FragmentMemory]
@[default_target] lean_lib Http2HpackSender where
  roots := #[`Http2EngineSpec.HpackSender]
@[default_target] lean_lib Http2SenderWork where
  roots := #[`Http2EngineSpec.SenderWork]
@[default_target] lean_lib Http2HpackSenderSatisfiable where
  roots := #[`Http2EngineSpec.HpackSenderSatisfiable]
@[default_target] lean_lib Http2HpackEvictionEquiv where
  roots := #[`Http2EngineSpec.HpackEvictionEquiv]
@[default_target] lean_lib Http2SettingsPending where
  roots := #[`Http2EngineSpec.SettingsPending]
@[default_target] lean_lib Http2PingMemory where
  roots := #[`Http2EngineSpec.PingMemory]
@[default_target] lean_lib Http2HighWaterEngine where
  roots := #[`Http2EngineSpec.HighWaterEngine]

-- Recent as it was before it used the shared Admission.keepRecent, and its
-- equivalence with it. Nothing imports it.
@[default_target] lean_lib Http2RecentEquivalence
-- The engine against the connection-level protocol spec (Http2.Conn): the stated refinement.
@[default_target] lean_lib Http2ProtocolRefinement where
  roots := #[`Http2EngineSpec.ProtocolRefinement]
