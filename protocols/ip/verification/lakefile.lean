import Lake
open Lake DSL

require aeneas from (run_io do return System.FilePath.mk ((← IO.getEnv "AENEAS_LEAN").getD "/home/souvik/tools/aeneas-xcrate/backends/lean"))
require coreProofs from "../../../core/verification"
require codecProofs from "../../../codec/verification"
require pzProofs from "../../../pz/verification"
require protoIpSpec from "../../../rfc/ip"

package protoIp where
  packagesDir := (run_io do return System.FilePath.mk ((← IO.getEnv "AENEAS_LEAN").getD "/home/souvik/tools/aeneas-xcrate/backends/lean")) / ".lake/packages"
  leanOptions := #[⟨`warningAsError, true⟩]

@[default_target] lean_lib FictionetProtoIp

@[default_target] lean_lib FictionetProtoIpPz

@[default_target] lean_lib IpCodecWire

@[default_target] lean_lib Ipv6HeaderRfc

@[default_target] lean_lib IcmpHeaderRfc

@[default_target] lean_lib Ipv4HeaderRfc

@[default_target] lean_lib Ipv4Options

@[default_target] lean_lib Ipv4Encode

@[default_target] lean_lib Ipv4Decode

@[default_target] lean_lib Ipv4Write

@[default_target] lean_lib Ipv4WriteFrag

@[default_target] lean_lib Ipv4Rejoin

@[default_target] lean_lib Ipv6Walk

@[default_target] lean_lib Ipv6Upper

@[default_target] lean_lib Ipv6Write

@[default_target] lean_lib IcmpChecksum

@[default_target] lean_lib IcmpWrite

@[default_target] lean_lib IcmpMessage

@[default_target] lean_lib IcmpEncoder

@[default_target] lean_lib Ipv4SendWalk

@[default_target] lean_lib Ipv4EncodeComplete

@[default_target] lean_lib IpAddress

@[default_target] lean_lib Ipv4Fields

@[default_target] lean_lib Ipv6Valid

@[default_target] lean_lib Ipv4Deliver

@[default_target] lean_lib Ipv6Fragment

@[default_target] lean_lib Ipv4Rows

@[default_target] lean_lib Ipv6Carries

@[default_target] lean_lib IpAcceptanceFacts

@[default_target] lean_lib Ipv6EncodeDefs

@[default_target] lean_lib Ipv6EncodeWalk

@[default_target] lean_lib Ipv6EncodeSend

@[default_target] lean_lib Ipv6EncodeInvert
@[default_target] lean_lib Ipv6EncodeBytes

@[default_target] lean_lib Ipv6EncodeWrite

@[default_target] lean_lib Ipv6EncodePut

@[default_target] lean_lib Ipv6EncodeRun
@[default_target] lean_lib Ipv6EncodeOptionsWalk

@[default_target] lean_lib Ipv6EncodeOptions
@[default_target] lean_lib Ipv6EncodeFacts

@[default_target] lean_lib Ipv6EncodeSound
@[default_target] lean_lib Ipv6FragmentCfg
@[default_target] lean_lib Ipv6DecodeStep
@[default_target] lean_lib Ipv6DecodeField

@[default_target] lean_lib Ipv6FragmentOf
@[default_target] lean_lib Ipv6EncodeChain

@[default_target] lean_lib Ipv6EncodeWords

@[default_target] lean_lib Ipv6EncodeTail
@[default_target] lean_lib Ipv6EncodeSpans

@[default_target] lean_lib Ipv6EncodeFacts2

@[default_target] lean_lib Ipv6EncodeComplete
@[default_target] lean_lib Ipv6EncodeFixed

@[default_target] lean_lib Ipv6EncodeValidFragment

@[default_target] lean_lib Ipv6EncodeValidHeaders

@[default_target] lean_lib Ipv6EncodeValid

@[default_target] lean_lib Ipv6Encoder

@[default_target] lean_lib IcmpExtRecv
@[default_target] lean_lib IpExtCodec
