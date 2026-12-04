import Lake
open Lake DSL

require core from "../../../base/core/verification"
require codec from "../../../base/codec/verification"
require protoModbus from "../../modbus/verification"
require pz from "../../../base/pz/verification"
require rfcSsh from "../../../rfc/ssh"

package protoSsh where
  leanOptions := #[⟨`warningAsError, true⟩]

-- The package's single-module libraries, as one library (one LEAN_SRC_PATH entry).
@[default_target] lean_lib protoSshModules where
  roots := #[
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

-- The Aeneas translation, written by `cargo xtask aeneas` only.
@[default_target] lean_lib FictionetProtoSsh where
  srcDir := "generated"
