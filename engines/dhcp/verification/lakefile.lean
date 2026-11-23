import Lake
open Lake DSL

-- The Aeneas translation (`cargo xtask aeneas engine-dhcp`).
require aeneas from (run_io do return System.FilePath.mk ((← IO.getEnv "AENEAS_LEAN").getD "/home/souvik/tools/aeneas-xcrate/backends/lean"))
require coreProofs from "../../../core/verification"
require protoDhcp from "../../../protocols/dhcp/verification"
require protoDhcpSpec from "../../../rfc/dhcp"

package engineDhcp where
  packagesDir := (run_io do return System.FilePath.mk ((← IO.getEnv "AENEAS_LEAN").getD "/home/souvik/tools/aeneas-xcrate/backends/lean")) / ".lake/packages"
  leanOptions := #[⟨`warningAsError, true⟩]

@[default_target] lean_lib FictionetEngineDhcp

@[default_target] lean_lib DhcpEngineValues

@[default_target] lean_lib DhcpEngineSend

@[default_target] lean_lib DhcpEngineClient

@[default_target] lean_lib DhcpEngineServerView

@[default_target] lean_lib DhcpEngineServerInv

@[default_target] lean_lib DhcpEngineServerRun

@[default_target] lean_lib DhcpEngineServerStep

@[default_target] lean_lib DhcpEngineRfc

@[default_target] lean_lib DhcpEngineCheck

@[default_target] lean_lib DhcpEngineServerDraft

@[default_target] lean_lib DhcpEngineServerEncode

@[default_target] lean_lib DhcpEngineServerReplyMsg

@[default_target] lean_lib DhcpEngineServerNak

@[default_target] lean_lib DhcpEngineServerReplyCfg

@[default_target] lean_lib DhcpEngineServerPicks

@[default_target] lean_lib DhcpEngineServerHostReq

@[default_target] lean_lib DhcpEngineServerChoice

@[default_target] lean_lib DhcpEngineServerParams

@[default_target] lean_lib DhcpEngineServerInformFacts

@[default_target] lean_lib DhcpEngineServerInformReply

@[default_target] lean_lib DhcpEngineServerBudget

@[default_target] lean_lib DhcpEngineServerFit

@[default_target] lean_lib DhcpEngineServerBcast

@[default_target] lean_lib DhcpEngineServerEncodeOk

@[default_target] lean_lib DhcpEngineServerWant

@[default_target] lean_lib DhcpEngineServerInformNone
