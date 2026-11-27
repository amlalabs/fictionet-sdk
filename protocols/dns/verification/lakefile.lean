import Lake
open Lake DSL

require aeneas from (run_io do return System.FilePath.mk ((← IO.getEnv "AENEAS_LEAN").getD "/home/souvik/tools/aeneas-xcrate/backends/lean"))
require coreProofs from "../../../core/verification"
require codecProofs from "../../../codec/verification"
require protoDhcp from "../../dhcp/verification"
require pzProofs from "../../../pz/verification"
require dnsSpec from "../../../rfc/dns"

package protoDns where
  packagesDir := (run_io do return System.FilePath.mk ((← IO.getEnv "AENEAS_LEAN").getD "/home/souvik/tools/aeneas-xcrate/backends/lean")) / ".lake/packages"
  leanOptions := #[⟨`warningAsError, true⟩]

@[default_target] lean_lib FictionetProtoDns

@[default_target] lean_lib FictionetProtoDnsPz

@[default_target] lean_lib DnsSrvReceive

-- The translated TCP framing, EDNS options and header against the RFC spec
-- (RFC 1035 4.1.1, 4.2.2, RFC 6891 6.1.2, RFC 7766 8).
@[default_target] lean_lib DnsFraming

-- A name field: the translated scan against decodeName (RFC 1035 3.1, 4.1.4).
@[default_target] lean_lib DnsName

-- RDATA tails: the translated checkers against typeBitmaps and svcParams.
@[default_target] lean_lib DnsTail

-- Character-strings: TXT and HINFO RDATA against decodeRData.
@[default_target] lean_lib DnsChars

-- A name field through the reader's loop, NameScan::run, against decodeName.
@[default_target] lean_lib DnsNameRun

-- Character-string RDATA through the reader's loop, ReadMessage::run.
@[default_target] lean_lib DnsData

-- Complete RDATA and EDNS OPT decoding through ReadMessage::run.
@[default_target] lean_lib DnsRData

-- Whole-message DNS parsing (Header -> Question -> Answer -> Authority -> Additional).
@[default_target] lean_lib DnsMessage

-- Shape lemmas for the per-rule rows: the reader accepts exactly what
-- decodeLenient decodes, OPT obligations, frames on a stream.
@[default_target] lean_lib DnsRowsShape

-- The per-rule rows on the shape lemmas (RFC 6891 5, 6.1.1, 6.2.6, 7;
-- RFC 7766 6.2.1.1, 8).
@[default_target] lean_lib DnsRows

-- The encoder's pass over RDATA: Clean runs, name fields, WalkPath.
@[default_target] lean_lib DnsEncWalkDefs
-- The encoder's name functions on names written in full.
@[default_target] lean_lib DnsEncName

-- The encoder's pass over RDATA written in full: Chars.
@[default_target] lean_lib DnsEncWalkChars

-- The encoder's pass over RDATA: Opt.
@[default_target] lean_lib DnsEncWalkOpt
-- Helpers for DnsEncFlat: slices, two-octet numbers, the names and the
-- extension layouts a field reads with no table (RFC spec only).
@[default_target] lean_lib DnsEncFlatRData

-- Fields read with no table of prior occurrences are written in full
-- (Name.flat, flatRData, Encode.option): the encoder's input lemmas.
@[default_target] lean_lib DnsEncFlat

-- The encoder's pass over RDATA written in full: Opaque.
@[default_target] lean_lib DnsEncWalkOpaque

-- What Message::emitter accepts once names and RDATA pass; what the fields stand for.
@[default_target] lean_lib DnsEncAccept

-- The encoder's pass over RDATA written in full: Rest.
@[default_target] lean_lib DnsEncWalkRest

-- What WriteMessage writes: pieces, pieceOcts, Adv.
@[default_target] lean_lib DnsEncEmitDefs

-- WriteMessage: Header.
@[default_target] lean_lib DnsEncEmitHeader

-- The encoder's pass over RDATA: the steps the tail proofs share.
@[default_target] lean_lib DnsEncWalkTailsCore

-- The encoder's pass over RDATA written in full: Tails.
@[default_target] lean_lib DnsEncWalkTails

-- The encoder's pass over RDATA written in full: NaptrA6.
@[default_target] lean_lib DnsEncWalkNaptrA6

-- The encoder's pass over RDATA written in full: Names.
@[default_target] lean_lib DnsEncWalkNames
-- The encoder's sender checks, one function at a time.
@[default_target] lean_lib DnsEncSender
-- One record's checks against the RFC spec, and the section folds.
@[default_target] lean_lib DnsEncLogicRec

-- The spec-side facts: header bits, SRV shape, OPT, membership, RCODE.
@[default_target] lean_lib DnsEncLogicSpec

-- The emitter's checks are the RFC's limits and sender rules.
@[default_target] lean_lib DnsEncLogic

-- The encoder's pass over RDATA: Octets.
@[default_target] lean_lib DnsEncWalkOctets
-- WriteMessage: Entries.
@[default_target] lean_lib DnsEncEmitEntries


-- The encoder's pass over RDATA written in full: rdata_check and rdata_walk.
@[default_target] lean_lib DnsEncRData

-- One record's check in Message::emitter, against recCheck.
@[default_target] lean_lib DnsEncCheckRec

-- The loops of the checks: questions, and records folded through recCheck.
@[default_target] lean_lib DnsEncCheckLoop

-- Message::emitter on fields that stand for a message.
@[default_target] lean_lib DnsEncCheck

-- WriteMessage: Loop.
@[default_target] lean_lib DnsEncEmitLoop

-- WriteMessage: copying a piece whole into the output.
@[default_target] lean_lib DnsEncEmitCopy

-- WriteMessage: Pieces::next from the moves of advance.
@[default_target] lean_lib DnsEncEmitNext

-- What WriteMessage writes for fields that stand for a message.
@[default_target] lean_lib DnsEncWrite

-- The whole-message encoder against Dns.Encodes.
@[default_target] lean_lib DnsEncoder

-- Per-rule rows of the encoder.
@[default_target] lean_lib DnsEncRows

-- The encoder's pass over RDATA read backwards: a path under a Names rule.
@[default_target] lean_lib DnsEncBackWalk

-- The encoder's pass over RDATA read backwards, per format: what a path
-- under DataRule::new's rule says the RDATA is.
@[default_target] lean_lib DnsEncBackFormats

-- A path of the encoder's pass is RDATA the RFC spec reads, written in full.
@[default_target] lean_lib DnsEncBackDecode

-- What rdata_walk returning a walk says of the RDATA.
@[default_target] lean_lib DnsEncBackPass

-- WriteMessage::emit on any pieces: what it keeps.
@[default_target] lean_lib DnsEncBackEmit

-- The encoder's name cursor read backwards.
@[default_target] lean_lib DnsEncBackCursor

-- A one-record message the encoder accepts and writes back over its RDATA.
@[default_target] lean_lib DnsEncOne
