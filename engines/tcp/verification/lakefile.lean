import Lake
open Lake DSL

require protoTcpSpec from "../../../protocols/tcp/verification/spec"
require entropySpec from "../../../core/verification/entropy-spec"
require addressesRoutesSpec from "../../../core/verification/address-spec"

package tcpSpec

@[default_target] lean_lib TcpEngineSpec where
  roots := #[`TcpEngineSpec, `TcpEngineSpec.Agreement, `TcpEngineSpec.Capacity,
    `TcpEngineSpec.Refinement, `TcpEngineSpec.Interfaces, `TcpEngineSpec.ReceiveMemory,
    `TcpEngineSpec.Progress]
