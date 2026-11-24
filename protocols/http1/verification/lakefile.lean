import Lake
open Lake DSL

require aeneas from (run_io do return System.FilePath.mk ((← IO.getEnv "AENEAS_LEAN").getD "/home/souvik/tools/aeneas-xcrate/backends/lean"))
require coreProofs from "../../../core/verification"
require codecProofs from "../../../codec/verification"
require http1Spec from "../../../rfc/http1"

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

@[default_target] lean_lib Http1BridgeUriMirror

@[default_target] lean_lib Http1BridgeTargetFacts

@[default_target] lean_lib Http1BridgeIpLiteral

@[default_target] lean_lib Http1BridgeUriHost

@[default_target] lean_lib Http1BridgeUriHost5

@[default_target] lean_lib Http1BridgeUriHost2

@[default_target] lean_lib Http1BridgeUriHost3

@[default_target] lean_lib Http1BridgeUriHost4

@[default_target] lean_lib Http1BridgeUriStop

@[default_target] lean_lib Http1BridgeUriStop4

@[default_target] lean_lib Http1BridgeUriStop2

@[default_target] lean_lib Http1BridgeUriStop3

@[default_target] lean_lib Http1BridgeUriStop5

@[default_target] lean_lib Http1BridgeUriStop6

@[default_target] lean_lib Http1BridgeStartLine

@[default_target] lean_lib Http1BridgeStartLineSpec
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
@[default_target] lean_lib Http1BridgeTargetWord

@[default_target] lean_lib Http1BridgeTargetWord2

@[default_target] lean_lib Http1BridgeTargetWord3

@[default_target] lean_lib Http1BridgeStartLineRef

@[default_target] lean_lib Http1BridgeStartWords

@[default_target] lean_lib Http1BridgeHostValue
@[default_target] lean_lib Http1BridgeLinesFacts

@[default_target] lean_lib Http1BridgeLinesLemmas

@[default_target] lean_lib Http1BridgeLinesModel

@[default_target] lean_lib Http1BridgeEncoderHead

@[default_target] lean_lib Http1BridgeSendProtocol
@[default_target] lean_lib Http1BridgeLinesRef

@[default_target] lean_lib Http1BridgeLinesRefOctet

@[default_target] lean_lib Http1BridgeLinesRefWords

@[default_target] lean_lib Http1BridgeLinesRefClose

@[default_target] lean_lib Http1BridgeLinesRefLoop

@[default_target] lean_lib Http1BridgeLinesRefAdvance

@[default_target] lean_lib Http1BridgeLinesRefJudge

@[default_target] lean_lib Http1BridgeLinesRefScan

@[default_target] lean_lib Http1BridgeLines

@[default_target] lean_lib Http1BridgeHeadSection

@[default_target] lean_lib Http1BridgeHeadRequest

@[default_target] lean_lib Http1BridgeHeadResponse
@[default_target] lean_lib Http1BridgeUnfold
@[default_target] lean_lib Http1BridgeSendRange

@[default_target] lean_lib Http1BridgeEncoderField

@[default_target] lean_lib Http1BridgeEncoderState

@[default_target] lean_lib Http1RfcChunkLine

@[default_target] lean_lib Http1RfcChunkBytes

@[default_target] lean_lib Http1RfcChunkWitness

@[default_target] lean_lib Http1RfcStart

@[default_target] lean_lib Http1RfcStartWitness

@[default_target] lean_lib Http1RfcRequestLine
@[default_target] lean_lib Http1RfcScheme

@[default_target] lean_lib Http1RfcRefute

@[default_target] lean_lib Http1RfcEncode

@[default_target] lean_lib Http1RfcEncodeWitness

@[default_target] lean_lib Http1RfcField

@[default_target] lean_lib Http1RfcFieldFold

@[default_target] lean_lib Http1RfcFieldWitness

@[default_target] lean_lib Http1RfcFoldWitness

@[default_target] lean_lib Http1RfcKnown

@[default_target] lean_lib Http1RfcHeadFields

@[default_target] lean_lib Http1RfcHeadWitness

@[default_target] lean_lib Http1RfcHeadVerdict

@[default_target] lean_lib Http1BridgeLinesStep

@[default_target] lean_lib Http1BridgeLinesScan

@[default_target] lean_lib Http1RfcLinesServer

@[default_target] lean_lib Http1RfcLinesServer2

@[default_target] lean_lib Http1RfcLinesServer3

@[default_target] lean_lib Http1RfcLinesServer4

@[default_target] lean_lib Http1RfcLinesServer5

@[default_target] lean_lib Http1RfcClList

@[default_target] lean_lib Http1RfcCl

@[default_target] lean_lib Http1RfcContentLength

@[default_target] lean_lib Http1RfcFraming

@[default_target] lean_lib Http1RfcClose

@[default_target] lean_lib Http1RfcChunkExt

@[default_target] lean_lib Http1RfcBodyWitness

@[default_target] lean_lib Http1BridgeH16

@[default_target] lean_lib Http1RfcH16

@[default_target] lean_lib Http1RfcClass

@[default_target] lean_lib Http1DecoderBody

@[default_target] lean_lib Http1RfcSendBody

@[default_target] lean_lib Http1RfcSendBodyWitness

@[default_target] lean_lib Http1RfcSendHead

@[default_target] lean_lib Http1RfcSendFull

@[default_target] lean_lib Http1RfcSendFullWitness

@[default_target] lean_lib Http1SendHeadBytes

@[default_target] lean_lib Http1SendOption

@[default_target] lean_lib Http1SendHeadClose

@[default_target] lean_lib Http1SendContinue

@[default_target] lean_lib Http1SendTokenList

@[default_target] lean_lib Http1SendRequestHead

@[default_target] lean_lib Http1SendDateCalendar

@[default_target] lean_lib Http1SendDateLoops

@[default_target] lean_lib Http1SendDate

@[default_target] lean_lib Http1FeedRuns

@[default_target] lean_lib Http1DecoderRun

@[default_target] lean_lib Http1ChunkFrame

@[default_target] lean_lib Http1DecoderChunks

@[default_target] lean_lib Http1TrailerRef

@[default_target] lean_lib Http1TrailerLines

@[default_target] lean_lib Http1DecoderChunked

@[default_target] lean_lib Http1RfcHeadAccept

@[default_target] lean_lib Http1DecoderHeadBound

@[default_target] lean_lib Http1DecoderHead

@[default_target] lean_lib Http1DecoderHeadRead

@[default_target] lean_lib Http1DecoderHeadFeed

@[default_target] lean_lib Http1DecoderHeadStep

@[default_target] lean_lib Http1DecoderHeadRun

@[default_target] lean_lib Http1DecoderHeadFacts

@[default_target] lean_lib Http1RfcLinesClient

@[default_target] lean_lib Http1RfcHeadDecode

@[default_target] lean_lib Http1DecoderHeadScan

@[default_target] lean_lib Http1DecoderRespRead

@[default_target] lean_lib Http1DecoderRespLines

@[default_target] lean_lib Http1DecoderRespDone

@[default_target] lean_lib Http1DecoderRespStep

@[default_target] lean_lib Http1DecoderHeadTotal

@[default_target] lean_lib Http1DecoderRequest

@[default_target] lean_lib Http1DecoderRequestWitness

@[default_target] lean_lib Http1DecoderRequestRfc

@[default_target] lean_lib Http1DecoderRespRun

@[default_target] lean_lib Http1DecoderRespExists

@[default_target] lean_lib Http1DecoderResponse

@[default_target] lean_lib Http1DecoderResponseWitness

@[default_target] lean_lib Http1DecoderResponseRfc

@[default_target] lean_lib Http1DecoderChunkedEnd

@[default_target] lean_lib Http1TrailerOctets

@[default_target] lean_lib Http1TrailerScanner

@[default_target] lean_lib Http1TrailerRuledLine

@[default_target] lean_lib Http1TrailerRuled

@[default_target] lean_lib Http1TrailerOver

@[default_target] lean_lib Http1TrailerVerdict

@[default_target] lean_lib Http1TrailerEnd

@[default_target] lean_lib Http1TrailerStop

@[default_target] lean_lib Http1TrailerPart
