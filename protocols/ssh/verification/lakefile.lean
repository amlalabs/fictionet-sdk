import Lake
open Lake DSL

require aeneas from (run_io do return System.FilePath.mk ((← IO.getEnv "AENEAS_LEAN").getD "/home/souvik/tools/aeneas-xcrate/backends/lean"))
require coreProofs from "../../../core/verification"
require codecProofs from "../../../codec/verification"
require protoModbus from "../../modbus/verification"
require pzProofs from "../../../pz/verification"
require protoSshSpec from "../../../rfc/ssh"

package protoSsh where
  packagesDir := (run_io do return System.FilePath.mk ((← IO.getEnv "AENEAS_LEAN").getD "/home/souvik/tools/aeneas-xcrate/backends/lean")) / ".lake/packages"
  leanOptions := #[⟨`warningAsError, true⟩]

@[default_target] lean_lib FictionetProtoSsh

@[default_target] lean_lib FictionetProtoSshPz

@[default_target] lean_lib SshPacketFacts

@[default_target] lean_lib SshPacket

@[default_target] lean_lib SshIdentFacts

@[default_target] lean_lib SshIdent

@[default_target] lean_lib SshRfc

@[default_target] lean_lib SshRfcCheck

@[default_target] lean_lib SshNameFacts

@[default_target] lean_lib SshTextFacts

@[default_target] lean_lib SshCodec

@[default_target] lean_lib SshReaders

@[default_target] lean_lib SshMessages

@[default_target] lean_lib SshDecodeFacts

@[default_target] lean_lib SshRfcMessages

@[default_target] lean_lib SshRfcMessagesCheck

@[default_target] lean_lib SshWriters

@[default_target] lean_lib SshMessageWriters

@[default_target] lean_lib SshKexWriter

@[default_target] lean_lib SshRfcWrite

@[default_target] lean_lib SshRfcWriteCheck

@[default_target] lean_lib SshModes

@[default_target] lean_lib SshModesCheck

@[default_target] lean_lib SshAuthWrite

@[default_target] lean_lib SshAuthWriteCheck

@[default_target] lean_lib SshGreeting

@[default_target] lean_lib SshHostKeyFacts

@[default_target] lean_lib SshHostKey

@[default_target] lean_lib SshHostKeyCheck
