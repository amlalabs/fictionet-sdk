import Lake
import Lake.CLI.Build
open Lake DSL

/-! The Fictionet SDK's Lean workspace. Build everything from here with
`lake build`. Every package below shares this one Aeneas pin and one
`.lake/packages` folder. -/

require aeneas from git "https://github.com/amlalabs/aeneas" @ "d44b42b62958acbca03fe25351d18129926e8f63" / "backends/lean"

require codecProofs from "codec/verification"
require codecChecksumSimd from "codec/verification/checksum-simd"
require wirePrelude from "codec/verification/prelude"
require coreExamplesProofs from "core-examples/verification"
require coreProofs from "core/verification"
require addressesRoutesSpec from "core/verification/address-spec"
require admissionSpec from "core/verification/admission-spec"
require byteStreamSpec from "core/verification/byte-stream-spec"
require cryptoSpec from "core/verification/crypto-spec"
require entropySpec from "core/verification/entropy-spec"
require rfcAcceptance from "core/verification/rfc-acceptance"
require rfcForm from "core/verification/rfc-form"
require rfcRequirements from "core/verification/rfc-requirements"
require sharedRttSpec from "core/verification/rtt-spec"
require serialArithmeticSpec from "core/verification/serial-spec"
require stackConsequences from "core/verification/stack-consequences"
require timersSpec from "core/verification/timers-spec"
require kdfProofs from "crypto/kdf/verification"
require engineDhcp from "engines/dhcp/verification"
require engineDns from "engines/dns/verification"
require engineHttp1 from "engines/http1/verification"
require engineHttp2 from "engines/http2/verification"
require engineHttp3 from "engines/http3/verification"
require engineModbus from "engines/modbus/verification"
require engineMptcp from "engines/mptcp/verification"
require engineSsh from "engines/ssh/verification"
require interfaceByteStream from "interfaces/byte-stream/verification"
require interfaceDatagramsWithPorts from "interfaces/datagrams-with-ports/verification"
require interfaceDatagrams from "interfaces/datagrams/verification"
require interfaceFrames from "interfaces/frames/verification"
require interfacePackets from "interfaces/packets/verification"
require interfaceSockets from "interfaces/sockets/verification"
require interfaceStreams from "interfaces/streams/verification"
require layerIp from "layers/ip/verification"
require layerLink from "layers/link/verification"
require layerTcp from "layers/tcp/verification"
require layerUdp from "layers/udp/verification"
require netProofs from "net/verification"
require networkProofs from "network/verification"
require networkSpec from "network/verification/spec"
require protoAsn1 from "protocols/asn1/verification"
require protoCharsets from "protocols/charsets/verification"
require protoDhcp from "protocols/dhcp/verification"
require protoDns from "protocols/dns/verification"
require protoDomainNames from "protocols/domain-names/verification"
require protoHpack from "protocols/hpack/verification"
require protoHttp1 from "protocols/http1/verification"
require protoHttp2 from "protocols/http2/verification"
require protoHttp3 from "protocols/http3/verification"
require protoHttpsig from "protocols/httpsig/verification"
require protoHuffman from "protocols/huffman/verification"
require protoIp from "protocols/ip/verification"
require joseProto from "protocols/jose/verification"
require jsonProtoTranslation from "protocols/json/verification"
require protoKeys from "protocols/keys/verification"
require protoLink from "protocols/link/verification"
require protoModbus from "protocols/modbus/verification"
require protoMptcp from "protocols/mptcp/verification"
require protoPrefixInt from "protocols/prefix-int/verification"
require protoQpack from "protocols/qpack/verification"
require protoQuic from "protocols/quic/verification"
require protoSsh from "protocols/ssh/verification"
require protoTcp from "protocols/tcp/verification"
require protoTls from "protocols/tls/verification"
require protoUdp from "protocols/udp/verification"
require protoX509 from "protocols/x509/verification"
require pzCheck from "pz/check/verification"
require pzProofs from "pz/verification"
require aauth from "rfc/aauth"
require asn1Spec from "rfc/asn1"
require protoCharsetsSpec from "rfc/charsets"
require protoDhcpSpec from "rfc/dhcp"
require dnsSpec from "rfc/dns"
require dnsNames from "rfc/dns/names"
require domainNamesSpec from "rfc/domain-names"
require protoHpackSpec from "rfc/hpack"
require httpSemanticsSpec from "rfc/http-semantics"
require http1Spec from "rfc/http1"
require protoHttp2Spec from "rfc/http2"
require protoHttp3Spec from "rfc/http3"
require protoHttpsigSpec from "rfc/httpsig"
require protoHuffmanSpec from "rfc/huffman"
require protoIpSpec from "rfc/ip"
require joseRfcSpec from "rfc/jose"
require jsonProtoSpec from "rfc/json"
require protoKeysSpec from "rfc/keys"
require linkSpec from "rfc/link"
require protoModbusSpec from "rfc/modbus"
require protoMptcpSpec from "rfc/mptcp"
require protoPrefixIntSpec from "rfc/prefix-int"
require protoQpackSpec from "rfc/qpack"
require protoQuicSpec from "rfc/quic"
require protoQuicKeySchedule from "rfc/quic/keys"
require protoQuicTls from "rfc/quic/tls"
require routerRfcSpec from "rfc/router"
require socketsSpec from "rfc/sockets"
require protoSshSpec from "rfc/ssh"
require protoTcpSpec from "rfc/tcp"
require protoTlsSpec from "rfc/tls"
require protoUdpSpec from "rfc/udp"
require protoX509Spec from "rfc/x509"
require fictionetSimd from "simd/verification"
require simdSpec from "simd/verification/spec"
require stackProofs from "stack/verification"
require lemmaIndex from "xtask/lemmas"
require reviewDoc from "xtask/review-doc"

package fictionet where
  -- Compiled modules go into Lake's shared artifact cache, keyed by their
  -- inputs, so every clone and worktree with the same sources reuses them.
  enableArtifactCache := true
  -- Also copy cached outputs into each package's build folder, where tools
  -- that search for .olean files (the RFC acceptance checker) find them.
  restoreAllArtifacts := true

/-- `lake build` builds the default targets of every package in this tree
(not of Aeneas, Mathlib and the other packages Lake cloned). -/
@[default_target]
target everything : Unit := do
  let ws ← getWorkspace
  let specs := ws.packages.toList.filterMap fun pkg =>
    if pkg.baseName == ws.root.baseName || (pkg.dir.toString.splitOn "/.lake/packages/").length > 1 then
      none
    else
      some s!"@{pkg.baseName}"
  let specs ← (parseTargetSpecs ws specs).toIO (IO.userError ∘ toString)
  buildSpecs specs
