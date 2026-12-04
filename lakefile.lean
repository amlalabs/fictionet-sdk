import Lake
import Lake.CLI.Build
open Lake DSL

/-! The Fictionet SDK's Lean workspace. Build everything from here with
`lake build`. Every package below shares this one Aeneas pin and one
`.lake/packages` folder. -/

require aeneas from git "https://github.com/amlalabs/aeneas" @ "d44b42b62958acbca03fe25351d18129926e8f63" / "backends/lean"

require codec from "base/codec/verification"
require codecChecksumSimd from "base/codec/verification/checksum-simd"
require coreExamples from "base/core-examples/verification"
require core from "base/core/verification"
require coreAdmissionSpec from "base/core/verification/admission-spec"
require coreEntropySpec from "base/core/verification/entropy-spec"
require coreRttSpec from "base/core/verification/rtt-spec"
require kdf from "base/crypto/kdf/verification"
require pzCheck from "base/pz/check/verification"
require pz from "base/pz/verification"
require simd from "base/simd/verification"
require simdSpec from "base/simd/verification/spec"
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
require layerIpRfcForm from "layers/ip/verification/rfc-form"
require layerLink from "layers/link/verification"
require layerLinkRfcForm from "layers/link/verification/rfc-form"
require layerTcp from "layers/tcp/verification"
require layerTcpRfcForm from "layers/tcp/verification/rfc-form"
require layerUdp from "layers/udp/verification"
require layerUdpRfcForm from "layers/udp/verification/rfc-form"
require net from "net/verification"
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
require protoJose from "protocols/jose/verification"
require protoJson from "protocols/json/verification"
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
require rfcAauth from "rfc/aauth"
require rfcAddresses from "rfc/addresses"
require rfcAsn1 from "rfc/asn1"
require rfcByteStream from "rfc/byte-stream"
require rfcCharsets from "rfc/charsets"
require rfcCrypto from "rfc/crypto"
require rfcDhcp from "rfc/dhcp"
require rfcDns from "rfc/dns"
require rfcDnsNames from "rfc/dns/names"
require rfcDomainNames from "rfc/domain-names"
require rfcHpack from "rfc/hpack"
require rfcHttpSemantics from "rfc/http-semantics"
require rfcHttp1 from "rfc/http1"
require rfcHttp2 from "rfc/http2"
require rfcHttp3 from "rfc/http3"
require rfcHttpsig from "rfc/httpsig"
require rfcHuffman from "rfc/huffman"
require rfcIp from "rfc/ip"
require rfcJose from "rfc/jose"
require rfcJson from "rfc/json"
require rfcKeys from "rfc/keys"
require rfcLink from "rfc/link"
require rfcModbus from "rfc/modbus"
require rfcMptcp from "rfc/mptcp"
require rfcPrefixInt from "rfc/prefix-int"
require rfcPrelude from "rfc/prelude"
require rfcQpack from "rfc/qpack"
require rfcQuic from "rfc/quic"
require rfcQuicKeys from "rfc/quic/keys"
require rfcQuicTls from "rfc/quic/tls"
require rfcRouter from "rfc/router"
require rfcSerial from "rfc/serial"
require rfcSockets from "rfc/sockets"
require rfcSsh from "rfc/ssh"
require rfcTcp from "rfc/tcp"
require rfcTimers from "rfc/timers"
require rfcTls from "rfc/tls"
require rfcUdp from "rfc/udp"
require rfcX509 from "rfc/x509"
require stack from "stack/verification"
require stackConsequences from "stack/verification/consequences"
require toolsAcceptance from "tools/lean/acceptance"
require toolsLemmas from "tools/lean/lemmas"
require toolsLint from "tools/lean/lint"
require toolsRequirements from "tools/lean/requirements"
require toolsReviewDoc from "tools/lean/review-doc"
require wire from "wire/verification"
require wireSpec from "wire/verification/spec"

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
