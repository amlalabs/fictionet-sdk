import Lake
open Lake DSL

require coreEntropySpec from "entropy-spec"
require rfcTimers from "../../../rfc/timers"
require rfcSerial from "../../../rfc/serial"
require coreRttSpec from "rtt-spec"
require rfcByteStream from "../../../rfc/byte-stream"
require rfcCrypto from "../../../rfc/crypto"

package core
-- The package's single-module libraries, as one library (one LEAN_SRC_PATH entry).
@[default_target] lean_lib coreModules where
  roots := #[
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

-- The Aeneas translation, written by `cargo xtask aeneas` only.
@[default_target] lean_lib FictionetCore where
  srcDir := "generated"
