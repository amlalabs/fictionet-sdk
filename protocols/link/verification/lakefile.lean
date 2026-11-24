import Lake
open Lake DSL

require aeneas from (run_io do return System.FilePath.mk ((← IO.getEnv "AENEAS_LEAN").getD "/home/souvik/tools/aeneas-xcrate/backends/lean"))
require coreProofs from "../../../core/verification"
require codecProofs from "../../../codec/verification"
require pzProofs from "../../../pz/verification"
require linkSpec from "../../../rfc/link"

package protoLink where
  packagesDir := (run_io do return System.FilePath.mk ((← IO.getEnv "AENEAS_LEAN").getD "/home/souvik/tools/aeneas-xcrate/backends/lean")) / ".lake/packages"
  leanOptions := #[⟨`warningAsError, true⟩]

@[default_target] lean_lib FictionetProtoLink

@[default_target] lean_lib FictionetProtoLinkPz

@[default_target] lean_lib LinkPz

@[default_target] lean_lib LinkArpHeader

@[default_target] lean_lib LinkArpDecode

@[default_target] lean_lib LinkWire

@[default_target] lean_lib LinkArpEncode

@[default_target] lean_lib LinkEthTag

@[default_target] lean_lib LinkEthRead

@[default_target] lean_lib LinkEthDecode

@[default_target] lean_lib LinkEthFacts

@[default_target] lean_lib LinkEthEncode

@[default_target] lean_lib LinkEthFcs

@[default_target] lean_lib LinkEthDerived

@[default_target] lean_lib LinkNdFacts

@[default_target] lean_lib LinkNdOptions

@[default_target] lean_lib LinkNdFixed

@[default_target] lean_lib LinkNdDerived

@[default_target] lean_lib LinkNdReceiverDerived

@[default_target] lean_lib LinkNdChecksum

@[default_target] lean_lib LinkNdChecksumFacts

@[default_target] lean_lib LinkNdValidate

@[default_target] lean_lib LinkNdAddressFacts

@[default_target] lean_lib LinkNdPrefix

@[default_target] lean_lib LinkNdKinds

@[default_target] lean_lib LinkNdPrefixFacts

@[default_target] lean_lib LinkNdInitial

@[default_target] lean_lib LinkNdControl

@[default_target] lean_lib LinkNdHeaderFacts

@[default_target] lean_lib LinkNdHeader

@[default_target] lean_lib LinkNdSender

@[default_target] lean_lib LinkNdRun

@[default_target] lean_lib LinkNdEmitRfc

@[default_target] lean_lib LinkNdOptionWrites

@[default_target] lean_lib LinkNdOptionNew

@[default_target] lean_lib LinkNdOptionRfc

@[default_target] lean_lib LinkNdModel

@[default_target] lean_lib LinkNdOptionRead

@[default_target] lean_lib LinkNdDrive

@[default_target] lean_lib LinkNdDriveHeader

@[default_target] lean_lib LinkNdDriveBytes

@[default_target] lean_lib LinkNdDriveFound

@[default_target] lean_lib LinkNdDriveOptions

@[default_target] lean_lib LinkNdReceive

@[default_target] lean_lib LinkNdEncode

@[default_target] lean_lib LinkEthCrc

@[default_target] lean_lib LinkEthPort

@[default_target] lean_lib LinkArpFrame

@[default_target] lean_lib LinkRfc

@[default_target] lean_lib LinkRfcNotation

@[default_target] lean_lib LinkNdOptionInverse

@[default_target] lean_lib LinkRowLinkAddr

@[default_target] lean_lib LinkRowPrefix

@[default_target] lean_lib LinkRowRedirect
