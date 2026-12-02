import Lake
open Lake DSL

require coreProofs from "../../../core/verification"
require codecProofs from "../../../codec/verification"
require protoModbus from "../../modbus/verification"
require pzProofs from "../../../pz/verification"
require protoSshSpec from "../../../rfc/ssh"

package protoSsh where
  leanOptions := #[⟨`warningAsError, false⟩]

-- The package's single-module libraries, as one library (one LEAN_SRC_PATH entry).
@[default_target] lean_lib protoSshModules where
  roots := #[
    `FictionetProtoSsh,
    `FictionetProtoSshPz,
    `SshPacketFacts,
    `SshPacket,
    `SshIdentFacts,
    `SshIdent,
    `SshRfc,
    `SshRfcCheck,
    `SshNameFacts,
    `SshTextFacts,
    `SshCodec,
    `SshReaders,
    `SshMessages,
    `SshDecodeFacts,
    `SshRfcMessages,
    `SshRfcMessagesCheck,
    `SshWriters,
    `SshMessageWriters,
    `SshKexWriter,
    `SshRfcWrite,
    `SshRfcWriteCheck,
    `SshModes,
    `SshModesCheck,
    `SshAuthWrite,
    `SshAuthWriteCheck,
    `SshGreeting,
    `SshHostKeyFacts,
    `SshHostKey,
    `SshHostKeyCheck]

