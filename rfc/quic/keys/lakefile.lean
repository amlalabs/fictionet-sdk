import Lake
open Lake DSL

-- RFC 9001 sections 5.1, 5.2 and 6.1: the packet protection keys, bound to
-- the shared crypto specification. A package of its own so that the packet
-- rules in ../ need no crypto dependency.
require protoQuicSpec from ".."
require cryptoSpec from "../../../core/verification/crypto-spec"

package protoQuicKeySchedule
-- The package's single-module libraries, as one library (one LEAN_SRC_PATH entry).
@[default_target] lean_lib protoQuicKeyScheduleModules where
  roots := #[
    `QuicKeySchedule,
    `QuicKeyProperties,
    `QuicPacketSatisfiable,
    `QuicRetrySatisfiable,
    `QuicIntegrityLimit,
    `QuicMayNotClose]
-- The key rules can be met by the derived keys, and leave no choice.
-- RFC 9000 12 to 14 and 17, RFC 9001 5: a 1-RTT packet protected with these
-- keys can be sent, and a receiver holding them must process it.
-- RFC 9000 17.2.5, RFC 9001 5.8: a Retry with the AES-128-GCM integrity tag
-- is sent and kept, and a forged or second Retry must be discarded.
-- RFC 9001 6.6: a packet that fails AES-128-GCM authentication, discarded
-- below the integrity limit and closing the connection at it.
-- RFC 9000 12, 19, RFC 9001 6: the server may not close on the valid packet;
-- accepting it is the only outcome left.
