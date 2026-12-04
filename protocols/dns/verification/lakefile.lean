import Lake
open Lake DSL

require core from "../../../base/core/verification"
require codec from "../../../base/codec/verification"
require protoDhcp from "../../dhcp/verification"
require pz from "../../../base/pz/verification"
require rfcDns from "../../../rfc/dns"

package protoDns where
  leanOptions := #[⟨`warningAsError, true⟩]

-- The package's single-module libraries, as one library (one LEAN_SRC_PATH entry).
@[default_target] lean_lib protoDnsModules where
  roots := #[
    `FictionetProtoDnsPz,
    `DnsSrvReceive,
    `DnsFraming,
    `DnsName,
    `DnsTail,
    `DnsChars,
    `DnsNameRun,
    `DnsData,
    `DnsRData,
    `DnsMessage,
    `DnsRowsShape,
    `DnsRows,
    `DnsEncWalkDefs,
    `DnsEncName,
    `DnsEncWalkChars,
    `DnsEncWalkOpt,
    `DnsEncFlatRData,
    `DnsEncFlat,
    `DnsEncWalkOpaque,
    `DnsEncAccept,
    `DnsEncWalkRest,
    `DnsEncEmitDefs,
    `DnsEncEmitHeader,
    `DnsEncWalkTailsCore,
    `DnsEncWalkTails,
    `DnsEncWalkNaptrA6,
    `DnsEncWalkNames,
    `DnsEncSender,
    `DnsEncLogicRec,
    `DnsEncLogicSpec,
    `DnsEncLogic,
    `DnsEncWalkOctets,
    `DnsEncEmitEntries,
    `DnsEncRData,
    `DnsEncCheckRec,
    `DnsEncCheckLoop,
    `DnsEncCheck,
    `DnsEncEmitLoop,
    `DnsEncEmitCopy,
    `DnsEncEmitNext,
    `DnsEncWrite,
    `DnsEncoder,
    `DnsEncRows,
    `DnsEncBackWalk,
    `DnsEncBackFormats,
    `DnsEncBackDecode,
    `DnsEncBackPass,
    `DnsEncBackEmit,
    `DnsEncBackCursor,
    `DnsEncOne]

-- The translated TCP framing, EDNS options and header against the RFC spec
-- (RFC 1035 4.1.1, 4.2.2, RFC 6891 6.1.2, RFC 7766 8).

-- A name field: the translated scan against decodeName (RFC 1035 3.1, 4.1.4).

-- RDATA tails: the translated checkers against typeBitmaps and svcParams.

-- Character-strings: TXT and HINFO RDATA against decodeRData.

-- A name field through the reader's loop, NameScan::run, against decodeName.

-- Character-string RDATA through the reader's loop, ReadMessage::run.

-- Complete RDATA and EDNS OPT decoding through ReadMessage::run.

-- Whole-message DNS parsing (Header -> Question -> Answer -> Authority -> Additional).

-- Shape lemmas for the per-rule rows: the reader accepts exactly what
-- decodeLenient decodes, OPT obligations, frames on a stream.

-- The per-rule rows on the shape lemmas (RFC 6891 5, 6.1.1, 6.2.6, 7;
-- RFC 7766 6.2.1.1, 8).

-- The encoder's pass over RDATA: Clean runs, name fields, WalkPath.
-- The encoder's name functions on names written in full.

-- The encoder's pass over RDATA written in full: Chars.

-- The encoder's pass over RDATA: Opt.
-- Helpers for DnsEncFlat: slices, two-octet numbers, the names and the
-- extension layouts a field reads with no table (RFC spec only).

-- Fields read with no table of prior occurrences are written in full
-- (Name.flat, flatRData, Encode.option): the encoder's input lemmas.

-- The encoder's pass over RDATA written in full: Opaque.

-- What Message::emitter accepts once names and RDATA pass; what the fields stand for.

-- The encoder's pass over RDATA written in full: Rest.

-- What WriteMessage writes: pieces, pieceOcts, Adv.

-- WriteMessage: Header.

-- The encoder's pass over RDATA: the steps the tail proofs share.

-- The encoder's pass over RDATA written in full: Tails.

-- The encoder's pass over RDATA written in full: NaptrA6.

-- The encoder's pass over RDATA written in full: Names.
-- The encoder's sender checks, one function at a time.
-- One record's checks against the RFC spec, and the section folds.

-- The spec-side facts: header bits, SRV shape, OPT, membership, RCODE.

-- The emitter's checks are the RFC's limits and sender rules.

-- The encoder's pass over RDATA: Octets.
-- WriteMessage: Entries.

-- The encoder's pass over RDATA written in full: rdata_check and rdata_walk.

-- One record's check in Message::emitter, against recCheck.

-- The loops of the checks: questions, and records folded through recCheck.

-- Message::emitter on fields that stand for a message.

-- WriteMessage: Loop.

-- WriteMessage: copying a piece whole into the output.

-- WriteMessage: Pieces::next from the moves of advance.

-- What WriteMessage writes for fields that stand for a message.

-- The whole-message encoder against Dns.Encodes.

-- Per-rule rows of the encoder.

-- The encoder's pass over RDATA read backwards: a path under a Names rule.

-- The encoder's pass over RDATA read backwards, per format: what a path
-- under DataRule::new's rule says the RDATA is.

-- A path of the encoder's pass is RDATA the RFC spec reads, written in full.

-- What rdata_walk returning a walk says of the RDATA.

-- WriteMessage::emit on any pieces: what it keeps.

-- The encoder's name cursor read backwards.

-- A one-record message the encoder accepts and writes back over its RDATA.

-- The Aeneas translation, written by `cargo xtask aeneas` only.
@[default_target] lean_lib FictionetProtoDns where
  srcDir := "generated"
