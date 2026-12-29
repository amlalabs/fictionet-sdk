import StackProofs.Acceptance.WholeStack

/-! # The settings and the offsets of the stack that runs

The text of the whole-stack statement leaves three things to whoever proves it: Link's reachable time (any number from
15000 to 45000), the hardware address on bare IP (any six octets), and the four functions of `Offsets`
(any functions). Here each is the run's own, so a proof chooses none of them. Definitions only: nothing
here is proved of the code.

* `codeOffsets`: the four functions this code computes. It takes the choice from the proof: the offsets
  are these, for every network and every trace. It does NOT say that a function is a keyed pseudorandom
  function (RFC 6528 3): it names what the code computes, and a hash in this code that did not read the
  key would be named by the same definition. Of `isn_hash` and `ts_offset_hash` the proofs say only that
  they answer (`crates/base/core/verification/proofs/Endpoints.lean`); of the cookie tag that it is SipHash over the
  key's words (`tcpCookieTag_def`); of the port draw that it is valid (`ephemeralDrawOf_valid`).
* `MadeAsRun`: `MadeAsAsked`, with the hardware address the one `Link::new` was given (the program's on
  Ethernet, six zeros on bare IP) and the reachable time the one `Link::new` drew from the sources the
  interface was given. `MadeAsAsked` fixes every other field of the settings, so these settings are one
  function of the start. It is a relation and not a function because the text gives the MTU by its value
  and the places and UDP's addresses by reads that answer in `Result`.

NOT PROVED, and not asked by the text: that the number `drawnReachableTime` names is the one the native
link holds (`reachable_ms` of the link `Link::new` made). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open UdpLayerSim TcpProtoSpec TcpProtoSpec.HostCalls

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

/-- The offsets this code computes: the keyed hashes of core for the sequence numbers and the
timestamps, the cookie tag of the TCP layer, and UDP's draw of a port. Of an option a SYN has more than
once the code takes the first: the parser keeps the first MSS, window scale and timestamps it reads
(`record` in `crates/protocols/tcp/src/segment.rs`), and the native runs `accept_repeated_option` (net) and
`option_twice` (TCP) show it. No theorem here says that the host takes the first. -/
noncomputable def codeOffsets : Offsets where
  isn := tcpIsnOffset
  timestamp := tcpTsOffset
  cookie := TcpLayerCookieTag.tcpCookieTag
  udpPort key k := ephemeralDrawOf key k [] ⟨none, 0, none⟩
  option values := values.headD 0
  option_mem := fun _ _ => by simp

/-- UDP's draw reads the key and the count only. -/
theorem codeOffsets_udpPort (key : Secret) (k : Nat) (ports : List Udp.Host.ReceivePort)
    (bound : Udp.Host.BindRequest) : ephemeralDrawOf key k ports bound = codeOffsets.udpPort key k := rfl

variable {p : PublicProfile} {state : p.State}

/-- The hardware address `Link::new` is given: the program's on Ethernet, six zeros on bare IP. -/
def givenAddress (start : PublicNetStart p state) (medium : fictionet_layer_link.Medium) : Std.Array U8 6#usize :=
  match medium, start.address with
  | .Ethernet, some address => address
  | _, _ => Array.repeat 6#usize 0#u8

/-- The reachable time `Link::new` draws: what `sample_from` answers on the stream of the sources the
interface was given, for the base of 30 s. -/
def drawnReachableTime (start : PublicNetStart p state) (medium : fictionet_layer_link.Medium) (mtu : U32) : Nat :=
  (_root_.Link.Calls.linkLayerConfig (givenAddress start medium) start.linkSources.nd
    (match medium with | .Ethernet => false | .Ip => true) fictionet_layer_link.nd.sample_from
    60000#u64 3000#u64 16#usize 30000#u64 2 start.linkArenas.owed_up.val.length mtu).vars₀.reachableTime

/-- The settings are the ones the constructors were given, with the hardware address and the reachable
time of the run. -/
structure MadeAsRun (o : Offsets) (start : PublicNetStart p state) (s : Settings) : Prop where
  asked : MadeAsAsked o start s
  link : s.link = linkSettings s.medium (givenAddress start s.medium) s.mtu.val
    (drawnReachableTime start s.medium s.mtu) start.linkArenas.owed_up.val.length

end StackAccept
