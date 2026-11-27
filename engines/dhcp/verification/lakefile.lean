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

@[default_target] lean_lib DhcpEngineClientPol

@[default_target] lean_lib DhcpEngineClientRandom

@[default_target] lean_lib DhcpEngineClientView

@[default_target] lean_lib DhcpEngineClientStage

@[default_target] lean_lib DhcpEngineClientRunStep

@[default_target] lean_lib DhcpEngineClientRunTop

@[default_target] lean_lib DhcpEngineClientTimerOf

@[default_target] lean_lib DhcpEngineClientSettleParts

@[default_target] lean_lib DhcpEngineClientSettle

@[default_target] lean_lib DhcpEngineClientStageTimersParts

@[default_target] lean_lib DhcpEngineClientStageClock

@[default_target] lean_lib DhcpEngineClientStageExpire

@[default_target] lean_lib DhcpEngineServerView

@[default_target] lean_lib DhcpEngineServerInv

@[default_target] lean_lib DhcpEngineServerCount

@[default_target] lean_lib DhcpEngineServerRun

@[default_target] lean_lib DhcpEngineServerStep

@[default_target] lean_lib DhcpEngineServerShouldR

@[default_target] lean_lib DhcpEngineRfc

@[default_target] lean_lib DhcpEngineCheck

@[default_target] lean_lib DhcpEngineServerRead

@[default_target] lean_lib DhcpEngineServerSound

@[default_target] lean_lib DhcpEngineServerKey

@[default_target] lean_lib DhcpEngineServerDrop

@[default_target] lean_lib DhcpEngineServerTick

@[default_target] lean_lib DhcpEngineServerRestore

@[default_target] lean_lib DhcpEngineServerInform

@[default_target] lean_lib DhcpEngineServerCall

@[default_target] lean_lib DhcpEngineServerPoolsD

@[default_target] lean_lib DhcpEngineServerTableD

@[default_target] lean_lib DhcpEngineServerOfferD

@[default_target] lean_lib DhcpEngineServerDiscover

@[default_target] lean_lib DhcpEngineServerPools

@[default_target] lean_lib DhcpEngineServerTable

@[default_target] lean_lib DhcpEngineServerClientRow

@[default_target] lean_lib DhcpEngineServerOwns

@[default_target] lean_lib DhcpEngineServerNotice

@[default_target] lean_lib DhcpEngineServerTableR

@[default_target] lean_lib DhcpEngineServerConfigR

@[default_target] lean_lib DhcpEngineServerRequestA

@[default_target] lean_lib DhcpEngineServerRequestB

@[default_target] lean_lib DhcpEngineServerMaskR

@[default_target] lean_lib DhcpEngineServerCommitR

@[default_target] lean_lib DhcpEngineServerAckR

@[default_target] lean_lib DhcpEngineServerRequest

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

@[default_target] lean_lib DhcpEngineServerTop

@[default_target] lean_lib DhcpEngineServerRfc

@[default_target] lean_lib DhcpEngineServerCheck

@[default_target] lean_lib DhcpEngineServerShould

@[default_target] lean_lib DhcpEngineServerSendRun

@[default_target] lean_lib DhcpEngineServerShouldRfc

@[default_target] lean_lib DhcpEngineServerSendRfc

@[default_target] lean_lib DhcpEngineServerSendCheck

@[default_target] lean_lib DhcpEngineServerBothCheck

@[default_target] lean_lib DhcpEngineServerShouldCheck

@[default_target] lean_lib DhcpEngineServerTimes

@[default_target] lean_lib DhcpEngineServerTimerPick

@[default_target] lean_lib DhcpEngineServerGrantMax

@[default_target] lean_lib DhcpEngineServerTimersR

@[default_target] lean_lib DhcpEngineServerAnswered

@[default_target] lean_lib DhcpEngineServerGrantDest

@[default_target] lean_lib DhcpEngineServerGrantReply

@[default_target] lean_lib DhcpEngineServerVendor

@[default_target] lean_lib DhcpEngineServerVendorRun

@[default_target] lean_lib DhcpEngineServerVendorRfc

@[default_target] lean_lib DhcpEngineServerVendorCheck

@[default_target] lean_lib DhcpEngineServerTotalTick

@[default_target] lean_lib DhcpEngineServerTotalGrant

@[default_target] lean_lib DhcpEngineServerOutLen

@[default_target] lean_lib DhcpEngineServerTotalDiscover

@[default_target] lean_lib DhcpEngineServerTotalRequest

@[default_target] lean_lib DhcpEngineServerTotalNotice

@[default_target] lean_lib DhcpEngineServerTotal

@[default_target] lean_lib DhcpEngineServerTotalRfc

@[default_target] lean_lib DhcpEngineServerTotalCheck

@[default_target] lean_lib DhcpEngineClientEncodeWrite

@[default_target] lean_lib DhcpEngineClientEncodeParts

@[default_target] lean_lib DhcpEngineClientEncodeAccept

@[default_target] lean_lib DhcpEngineClientEncodeConform

@[default_target] lean_lib DhcpEngineClientEncodePairs

@[default_target] lean_lib DhcpEngineClientEncodeSend
