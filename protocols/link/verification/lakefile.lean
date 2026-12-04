import Lake
open Lake DSL

require core from "../../../base/core/verification"
require codec from "../../../base/codec/verification"
require pz from "../../../base/pz/verification"
require rfcLink from "../../../rfc/link"

package protoLink where
  leanOptions := #[⟨`warningAsError, true⟩]

-- The package's single-module libraries, as one library (one LEAN_SRC_PATH entry).
@[default_target] lean_lib protoLinkModules where
  roots := #[
    `FictionetProtoLinkPz,
    `LinkPz,
    `LinkArpHeader,
    `LinkArpDecode,
    `LinkWire,
    `LinkArpEncode,
    `LinkEthTag,
    `LinkEthRead,
    `LinkEthDecode,
    `LinkEthFacts,
    `LinkEthEncode,
    `LinkEthFcs,
    `LinkEthDerived,
    `LinkNdFacts,
    `LinkNdOptions,
    `LinkNdFixed,
    `LinkNdDerived,
    `LinkNdReceiverDerived,
    `LinkNdChecksum,
    `LinkNdChecksumFacts,
    `LinkNdValidate,
    `LinkNdAddressFacts,
    `LinkNdPrefix,
    `LinkNdKinds,
    `LinkNdPrefixFacts,
    `LinkNdInitial,
    `LinkNdControl,
    `LinkNdHeaderFacts,
    `LinkNdHeader,
    `LinkNdSender,
    `LinkNdRun,
    `LinkNdEmitRfc,
    `LinkNdOptionWrites,
    `LinkNdOptionNew,
    `LinkNdOptionRfc,
    `LinkNdModel,
    `LinkNdOptionRead,
    `LinkNdDrive,
    `LinkNdDriveHeader,
    `LinkNdDriveBytes,
    `LinkNdDriveFound,
    `LinkNdDriveOptions,
    `LinkNdReceive,
    `LinkNdEncode,
    `LinkEthCrc,
    `LinkEthPort,
    `LinkArpFrame,
    `LinkRfc,
    `LinkRfcNotation,
    `LinkNdOptionInverse,
    `LinkRowLinkAddr,
    `LinkRowPrefix,
    `LinkRowRedirect]

-- The Aeneas translation, written by `cargo xtask aeneas` only.
@[default_target] lean_lib FictionetProtoLink where
  srcDir := "generated"
