import Lake
open Lake DSL

require core from "../../../base/core/verification"
require codec from "../../../base/codec/verification"
require pz from "../../../base/pz/verification"
require rfcIp from "../../../rfc/ip"

package protoIp where
  leanOptions := #[⟨`warningAsError, true⟩]

-- The package's single-module libraries, as one library (one LEAN_SRC_PATH entry).
@[default_target] lean_lib protoIpModules where
  roots := #[
    `FictionetProtoIpPz,
    `IpCodecWire,
    `Ipv6HeaderRfc,
    `IcmpHeaderRfc,
    `Ipv4HeaderRfc,
    `Ipv4Options,
    `Ipv4Encode,
    `Ipv4Decode,
    `Ipv4Write,
    `Ipv4WriteFrag,
    `Ipv4Rejoin,
    `Ipv6Walk,
    `Ipv6Upper,
    `Ipv6Write,
    `IcmpChecksum,
    `IcmpWrite,
    `IcmpMessage,
    `IcmpEncoder,
    `Ipv4SendWalk,
    `Ipv4EncodeComplete,
    `IpAddress,
    `Ipv4Fields,
    `Ipv6Valid,
    `Ipv4Deliver,
    `Ipv6Fragment,
    `Ipv4Rows,
    `Ipv6Carries,
    `IpAcceptanceFacts,
    `Ipv6EncodeDefs,
    `Ipv6EncodeWalk,
    `Ipv6EncodeSend,
    `Ipv6EncodeInvert,
    `Ipv6EncodeBytes,
    `Ipv6EncodeWrite,
    `Ipv6EncodePut,
    `Ipv6EncodeRun,
    `Ipv6EncodeOptionsWalk,
    `Ipv6EncodeOptions,
    `Ipv6EncodeFacts,
    `Ipv6EncodeSound,
    `Ipv6FragmentCfg,
    `Ipv6DecodeStep,
    `Ipv6DecodeField,
    `Ipv6FragmentOf,
    `Ipv6EncodeChain,
    `Ipv6EncodeWords,
    `Ipv6EncodeTail,
    `Ipv6EncodeSpans,
    `Ipv6EncodeFacts2,
    `Ipv6EncodeComplete,
    `Ipv6EncodeFixed,
    `Ipv6EncodeValidFragment,
    `Ipv6EncodeValidHeaders,
    `Ipv6EncodeValid,
    `Ipv6Encoder,
    `IcmpExtRecv,
    `IpExtCodec]

-- The Aeneas translation, written by `cargo xtask aeneas` only.
@[default_target] lean_lib FictionetProtoIp where
  srcDir := "generated"
