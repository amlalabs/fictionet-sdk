import Lake
open Lake DSL

require coreProofs from "../../../core/verification"
require codecProofs from "../../../codec/verification"
require pzProofs from "../../../pz/verification"
require protoIpSpec from "../../../rfc/ip"

package protoIp where
  leanOptions := #[⟨`warningAsError, false⟩]

-- The package's single-module libraries, as one library (one LEAN_SRC_PATH entry).
@[default_target] lean_lib protoIpModules where
  roots := #[
    `FictionetProtoIp,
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
    `Ipv6OptionLimits,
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
    `Ipv6EncodeOptionsLinux,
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

