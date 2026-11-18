import Lake
open Lake DSL

require protoTcpSpec from "../../../protocols/tcp/verification/spec"
require entropySpec from "../../../core/verification/entropy-spec"
require addressesRoutesSpec from "../../../core/verification/address-spec"
require sharedRttSpec from "../../../core/verification/rtt-spec"
require byteStreamSpec from "../../../core/verification/byte-stream-spec"

package tcpSpec

@[default_target] lean_lib TcpEngineSpec where
  roots := #[`TcpEngineSpec, `TcpEngineSpec.Agreement, `TcpEngineSpec.Capacity,
    `TcpEngineSpec.Refinement, `TcpEngineSpec.Interfaces, `TcpEngineSpec.ReceiveMemory,
    `TcpEngineSpec.Progress, `TcpEngineSpec.Clock, `TcpEngineSpec.Extension,
    `TcpEngineSpec.ByteStream, `TcpEngineSpec.OwnedReceive, `TcpEngineSpec.Timers,
    `TcpEngineSpec.ReassemblyWork, `TcpEngineSpec.Scoreboard, `TcpEngineSpec.ReceiveReach,
    `TcpEngineSpec.SendReach, `TcpEngineSpec.SendSide, `TcpEngineSpec.SendHandlers,
    `TcpEngineSpec.SendStep, `TcpEngineSpec.SendRun, `TcpEngineSpec.WorkSort,
    `TcpEngineSpec.WorkBlocks, `TcpEngineSpec.WorkSize]

-- The earlier local retain, proved equal to the shared first-copy-wins retain
-- it now uses, and drain's stop proved to be the shared run scan. Nothing
-- imports it.
@[default_target] lean_lib TcpHeldEquivalence

-- The sequence arithmetic as it was before it used the shared serial
-- arithmetic (modulus, half cycle, liftSeq, olderTimestamp), its equivalence
-- with it, and the bridges at the antipode. Nothing imports it.
@[default_target] lean_lib TcpEngineSerialEquivalence
