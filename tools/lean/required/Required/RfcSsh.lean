import RestsOnFoundations
import SshProtoSpec

/-! The release theorems of the library `rfcSsh`: each rests on Lean's
foundations alone (`RestsOnFoundations`). -/

#rests_on_foundations
  Ssh.sendPacket_pool
