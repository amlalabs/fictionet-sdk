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
    `TcpEngineSpec.ByteStream, `TcpEngineSpec.OwnedReceive, `TcpEngineSpec.Timers]
