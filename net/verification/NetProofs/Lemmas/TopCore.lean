import NetProofs.Lemmas.TopCore.Support
import NetProofs.Lemmas.TopCore.StackOnTime
import NetProofs.Lemmas.TopCore.Instances
import NetProofs.Lemmas.TopCore.Resolution
import NetProofs.Lemmas.TopCore.Meets
import NetProofs.Lemmas.TopCore.OpenMeets


/-! # Core bridges & parameterized stack proofs for `fictionet-net` (`NetTopCore`)

Proves every constructor decomposition, storage law, seam lemma, `sizedDown`
upgrade, `StackOnTime` combinator, and four-layer `StackMeetsRfc` /
`StackOnTime` join needed by `NetTop` (`net_meets_rfc`, `net_on_time`,
`net_meets_rfc_open`, `net_on_time_open`), parameterized only on the link
layer's `MeetsRfc` producer (`LinkMeetsRfcProducer`, matching
`LinkLayerNdBridge.link_meets_rfc` definitionally):

1. **`Stack.new` constructor decomposition (`stack_new_parts`)**: any state
   `st` accepted by `Stack.new medium address mtu sources 0` (with RFC-valid MTU
   `ipv4MinReassembly ≤ mtu ≤ MESSAGE_MAX`) has `st.link` equal to the exact
   output of `Link.new` on `LinkConfig.DEFAULT` and `st.ip` equal to the exact
   output of `Ip.build` on `Config.new mtu` with empty initial address/group
   slices.
2. **Seam compatibility (`ipBackUp_eq_pairBack`, `meetsRfc_sizedDown_of_down`)**:
   proves `RfcFormIpReading.ipBackUp = pairBack Udp.Host.udpBack`,
   `TcpProtoSpec.HostCalls.tcpBack = Udp.Host.udpBack`, and upgrades any
   `NoUnit`-above transport `MeetsRfc` whose `Reading.down` records
   `rq.payload.val = octets.length` (`udpReading`, `tcpReading`, `tcpReadingN`)
   to `sizedDown := fun rd n => n = rd.payload.val` with zero layer-crate edits.
3. **Whole-stack safety & timeliness (`net_meets_rfc_of_link`,
   `net_on_time_of_link`, `net_meets_rfc_open_of_link`,
   `net_on_time_open_of_link`)**: proves `StackMeetsRfc` and `StackOnTime` over
   the four-layer stack assembled from `Stack.new`, TCP, and UDP. -/
