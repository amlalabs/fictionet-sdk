import RestsOnFoundations
import SshProtoSpec
import SshProtoSpec.Tail6

/-! The release theorems of the library `rfcSsh`: each rests on Lean's
foundations alone (`RestsOnFoundations`). -/

#rests_on_foundations
  Ssh.sendPacket_pool
