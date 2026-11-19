import Lake
open Lake DSL

require aeneas from (run_io do return System.FilePath.mk ((← IO.getEnv "AENEAS_LEAN").getD "/home/souvik/tools/aeneas-xcrate/backends/lean"))
require coreProofs from "../../../core/verification"
require codecProofs from "../../../codec/verification"
require http1Spec from "spec"
require codecMeaning from "../../../codec/verification/meaning"

package protoHttp1 where
  packagesDir := (run_io do return System.FilePath.mk ((← IO.getEnv "AENEAS_LEAN").getD "/home/souvik/tools/aeneas-xcrate/backends/lean")) / ".lake/packages"
  leanOptions := #[⟨`warningAsError, true⟩]

@[default_target] lean_lib FictionetProtoHttp1

@[default_target] lean_lib Http1NumeralFacts

@[default_target] lean_lib Http1Numeral

@[default_target] lean_lib Http1ChunkLineFacts

@[default_target] lean_lib Http1ChunkLine

@[default_target] lean_lib Http1BridgeClass

@[default_target] lean_lib Http1BridgeUriFacts

@[default_target] lean_lib Http1BridgeUri

@[default_target] lean_lib Http1BridgeIpFacts

@[default_target] lean_lib Http1BridgeIp

@[default_target] lean_lib Http1BridgeUriScheme

@[default_target] lean_lib Http1BridgeField

@[default_target] lean_lib Http1BridgeIpDecimal

@[default_target] lean_lib Http1BridgeStartVersion
@[default_target] lean_lib Http1BridgeFieldLine

@[default_target] lean_lib Http1BridgeFieldCursor

@[default_target] lean_lib Http1BridgeFieldListRef

@[default_target] lean_lib Http1BridgeFieldList

@[default_target] lean_lib Http1BridgeFieldMember

@[default_target] lean_lib Http1BridgeFieldKnown

@[default_target] lean_lib Http1BridgeFieldExpect

@[default_target] lean_lib Http1BridgeFieldCodings

@[default_target] lean_lib Http1BridgeFieldLength

@[default_target] lean_lib Http1BridgeFieldTe
@[default_target] lean_lib Http1BridgeHead
@[default_target] lean_lib Http1BridgeDecoder
@[default_target] lean_lib Http1BridgeEncoder


@[default_target] lean_lib Http1BridgeEncoderBody
@[default_target] lean_lib Http1BridgeSend

@[default_target] lean_lib Http1BridgeSendCursor

@[default_target] lean_lib Http1BridgeSendValue

@[default_target] lean_lib Http1BridgeSendMedia
