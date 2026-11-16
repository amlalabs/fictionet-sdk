import Lake
open Lake DSL

require protoTcpSpec from "../../../protocols/tcp/verification/spec"

package tcpSpec

@[default_target] lean_lib TcpEngineSpec
