import Lake
open Lake DSL

require aeneas from (run_io do return System.FilePath.mk ((← IO.getEnv "AENEAS_LEAN").getD "/home/souvik/tools/aeneas-xcrate/backends/lean"))
require coreProofs from "../../../core/verification"
require codecProofs from "../../../codec/verification"
require protoTcp from "../../../protocols/tcp/verification"
require protoTcpSpec from "../../../rfc/tcp"
require entropySpec from "../../../core/verification/entropy-spec"
require addressesRoutesSpec from "../../../core/verification/address-spec"
require sharedRttSpec from "../../../core/verification/rtt-spec"
require byteStreamSpec from "../../../core/verification/byte-stream-spec"
require interfaceDatagrams from "../../../interfaces/datagrams/verification"
require interfaceStreams from "../../../interfaces/streams/verification"

package tcpSpec where
  packagesDir := (run_io do return System.FilePath.mk ((← IO.getEnv "AENEAS_LEAN").getD "/home/souvik/tools/aeneas-xcrate/backends/lean")) / ".lake/packages"

@[default_target] lean_lib TcpEngineSpec where
  roots := #[`TcpEngineSpec, `TcpEngineSpec.Agreement, `TcpEngineSpec.Capacity,
    `TcpEngineSpec.Refinement, `TcpEngineSpec.Interfaces, `TcpEngineSpec.ReceiveMemory,
    `TcpEngineSpec.Progress, `TcpEngineSpec.Clock, `TcpEngineSpec.Extension,
    `TcpEngineSpec.ByteStream, `TcpEngineSpec.OwnedReceive, `TcpEngineSpec.Timers,
    `TcpEngineSpec.ReassemblyWork, `TcpEngineSpec.Scoreboard, `TcpEngineSpec.ReceiveReach,
    `TcpEngineSpec.SendReach, `TcpEngineSpec.SendSide, `TcpEngineSpec.SendHandlers,
    `TcpEngineSpec.SendStep, `TcpEngineSpec.SendRun, `TcpEngineSpec.WorkSort,
    `TcpEngineSpec.WorkBlocks, `TcpEngineSpec.WorkSize, `TcpEngineSpec.WorkSend,
    `TcpEngineSpec.WorkRecv, `TcpEngineSpec.WorkStep, `TcpEngineSpec.WorkEngine,
    `TcpEngineSpec.WorkExamples,
    `TcpEngineSpec.Window, `TcpEngineSpec.Invariant, `TcpEngineSpec.Machine,
    `TcpEngineSpec.Room, `TcpEngineSpec.EStamp, `TcpEngineSpec.Effects, `TcpEngineSpec.Shell, `TcpEngineSpec.ShellClock, `TcpEngineSpec.ShellBounds, `TcpEngineSpec.ShellLaws,
    `TcpEngineSpec.Promises, `TcpEngineSpec.ShellInv, `TcpEngineSpec.ShellSound,
    `TcpEngineSpec.ShellEnabled, `TcpEngineSpec.ShellWitness, `TcpEngineSpec.HeldBlocks,
    `TcpEngineSpec.Stamps, `TcpEngineSpec.RetryBelow, `TcpEngineSpec.ShellStamps,
    `TcpEngineSpec.CoreRoom, `TcpEngineSpec.Decorate, `TcpEngineSpec.Guarded,
    `TcpEngineSpec.Positions, `TcpEngineSpec.StepMoves, `TcpEngineSpec.Opened,
    `TcpEngineSpec.Ready, `TcpEngineSpec.EnqueuePlain, `TcpEngineSpec.Carried,
    `TcpEngineSpec.RetryClip, `TcpEngineSpec.IssRange, `TcpEngineSpec.SackHistory,
    `TcpEngineSpec.SackFrame, `TcpEngineSpec.SegmentCount, `TcpEngineSpec.HostEngine,
    `TcpEngineSpec.Inner, `TcpEngineSpec.EnqueueFold, `TcpEngineSpec.InnerFrame,
    `TcpEngineSpec.InnerKeep, `TcpEngineSpec.CoreFacts,
    `TcpEngineSpec.InnerSide, `TcpEngineSpec.DispatchSent, `TcpEngineSpec.InnerMid,
    `TcpEngineSpec.PendingSyn, `TcpEngineSpec.ScaleWord, `TcpEngineSpec.SynText,
    `TcpEngineSpec.SendShort, `TcpEngineSpec.SacksSep, `TcpEngineSpec.AllowanceWord,
    `TcpEngineSpec.CarriedFold, `TcpEngineSpec.CarriedStep, `TcpEngineSpec.SendOutDef,
    `TcpEngineSpec.SendFacts, `TcpEngineSpec.InnerWordsCounterexample, `TcpEngineSpec.Fresh,
    `TcpEngineSpec.DuplicateAcks, `TcpEngineSpec.Words, `TcpEngineSpec.WordsCounterexample, `TcpEngineSpec.SentOrder,
    `TcpEngineSpec.UpQueued, `TcpEngineSpec.WordsStep]

-- The earlier local retain, proved equal to the shared first-copy-wins retain
-- it now uses, and drain's stop proved to be the shared run scan. Nothing
-- imports it.
@[default_target] lean_lib TcpHeldEquivalence

-- The Aeneas translation of engines/tcp/src (`cargo xtask aeneas engine-tcp`).
@[default_target] lean_lib FictionetEngineTcp

-- The translated engine against TcpEngineSpec.
@[default_target] lean_lib TcpEngineRefines

-- The sequence arithmetic as it was before it used the shared serial
-- arithmetic (modulus, half cycle, liftSeq, olderTimestamp), its equivalence
-- with it, and the bridges at the antipode. Nothing imports it.
@[default_target] lean_lib TcpEngineSerialEquivalence

-- The host's index and its lookup (engines/tcp/src/host): the index's
-- invariant, its hash and the pure facts about its chains.
@[default_target] lean_lib HostIndex

-- The index refines a finite map: find, link, unlink, the path walk.
@[default_target] lean_lib HostIndexProofs

-- Tcp::route meets RFC 9293's Lookup.Dispatch.
@[default_target] lean_lib HostRoute

-- Not built yet (proof work stopped 2026-11-21): the new index, the path
-- walk and the memory theorem. Not a default target.
lean_lib HostIndexWalk
