import Lake
open Lake DSL

require coreProofs from "../../../core/verification"
require codecProofs from "../../../codec/verification"
require pzProofs from "../../../pz/verification"
require linkSpec from "../../../rfc/link"

package protoLink where
  leanOptions := #[⟨`warningAsError, false⟩]

-- The package's single-module libraries, as one library (one LEAN_SRC_PATH entry).
@[default_target] lean_lib protoLinkModules where
  roots := #[
    `FictionetProtoLink,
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

