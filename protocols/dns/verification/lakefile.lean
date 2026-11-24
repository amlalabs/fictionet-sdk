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

-- What WriteMessage writes: pieces, pieceOcts, Adv.
@[default_target] lean_lib DnsEncEmitDefs

-- WriteMessage: Entries.
@[default_target] lean_lib DnsEncEmitEntries

-- The encoder's name functions on names written in full (Pieces::name).
@[default_target] lean_lib DnsEncName
