import Lake
open Lake DSL

require entropySpec from "entropy-spec"
require timersSpec from "timers-spec"
require serialArithmeticSpec from "serial-spec"
require sharedRttSpec from "rtt-spec"
require byteStreamSpec from "byte-stream-spec"
require cryptoSpec from "crypto-spec"

package coreProofs
-- The package's single-module libraries, as one library (one LEAN_SRC_PATH entry).
@[default_target] lean_lib coreProofsModules where
  roots := #[
    `FictionetCore,
    `Table,
    `AddressOctets,
    `Endpoints,
    `QueueFacts,
    `Queue,
    `Deque,
    `Machine,
    `Wakes,
    `Kept,
    `Liveness,
    `Entropy,
    `EntropyFacts,
    `TimersFacts,
    `Timers,
    `Serial,
    `SerialFacts,
    `RttProofs,
    `RttFacts,
    `RttAdapter,
    `CreditProofs,
    `ReceiveBufferFacts,
    `ReceiveBufferProofs,
    `OctetsProofs,
    `Pool,
    `StorageLaws,
    `RfcRefines,
    `CallTime,
    `LayerRfc,
    `LayerJoin,
    `LayerOnTime,
    `LayerNoHangs,
    `StackForm,
    `StreamOver,
    `Feed]

