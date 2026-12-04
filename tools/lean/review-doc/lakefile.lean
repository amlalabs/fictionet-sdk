import Lake
open Lake DSL

/-!
The reachability walk of `cargo xtask review-doc`.

`review-walk` imports the modules of the top theorems and writes, as JSON,
every declaration their statements reach (see `ReviewWalk.lean`). The
packages required here are those whose modules hold the top theorems; the
command builds the theorems' modules (`lake build +<Module>...`) and then
runs `lake exe review-walk`, both in the root workspace (which requires this
package), so `LEAN_PATH` reaches their build output.
-/

require core from "../../../base/core/verification"
require layerUdp from "../../../layers/udp/verification"
require layerLink from "../../../layers/link/verification"
require layerIp from "../../../layers/ip/verification"
require layerTcp from "../../../layers/tcp/verification"

package toolsReviewDoc where
  leanOptions := #[⟨`warningAsError, true⟩]

@[default_target] lean_exe «review-walk» where
  root := `ReviewWalk
  supportInterpreter := true
