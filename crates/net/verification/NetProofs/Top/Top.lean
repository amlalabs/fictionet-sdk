import NetProofs.Lemmas.TopCore
import LinkLayer.Top.Nd.Bridge

/-! OLD: this is not about the code that runs. It is about core's Chain/Pair
join. Net::poll runs the join in crates/stack/src. The theorem about the running code
is `StackGlue.Poll.public_net_trace_correspondence`; the RFC theorem over it,
`net_runs_rfc`, is not proven yet.

# The four layers joined, from the state `Stack.new` builds

Plugs `LinkLayerNdBridge.link_meets_rfc` into `NetTopCore` (`Stack.new` ↔
`Link.new` + `Ip.build`, `IpLayerTop.ip_meets_rfc`, TCP, and `UdpLayerTop.udp_meets_rfc`):

* `net_meets_rfc_open` and `net_on_time_open` have the user's calls of TCP
  (`TcpLayerTopJoin.tcp_meets_open_resolution`);
* `net_meets_rfc` and `net_on_time` have none: no TCP connection is ever opened
  (`TcpLayerTop.tcp_meets_rfc_quiet_resolving`). -/

open Aeneas Aeneas.Std Result
open fictionet_stack
open NetTopCore
open scoped TcpLayerTop

set_option autoImplicit false

namespace NetTop

variable {R MB : Usize}

/-- OLD: this is not about the code that runs. It is about core's Chain/Pair
join. Net::poll runs the join in crates/stack/src. The theorem about the running code
is `StackGlue.Poll.public_net_trace_correspondence`; the RFC theorem over it,
`net_runs_rfc`, is not proven yet.

**The join with no TCP connection (`net_meets_rfc`)**: the four layers built by `Stack.new`
(`link` + `ip`), `Tcp.new` and `Udp.new` meet the RFC specifications of Link, IP, TCP and UDP
joined (`Machines.Calls.StackMeetsRfcBelow`). It covers UDP's calls and what the four layers do on
arrivals, sending and timers: every such call returns, at any time, and keeps each layer's log
allowed. TCP's RFC configuration is any, not the host's own.

It does not cover a TCP connection: TCP has no API here (`Api.none`), and no cookie key.
`net_meets_rfc_open` has TCP's calls. It does not say all of this: it reads TCP's own
configuration and asks more of TCP's storage, and its form of TCP is another one; that it gives
this one is not proved. -/
theorem net_meets_rfc {M Bf Rn Rw Ow Secret UX UM UP UR UAD : Type} {medium : fictionet_layer_link.Medium}
    {address : Std.Array U8 6#usize} {mtu : Usize} {loopback : Bool} {sources : fictionet_layer_link.Sources} {ipv4Ids : fictionet_core.entropy.Ipv4IdKey} {st : Stack R MB}
    {tmem : fictionet_layer_tcp.memory.Memory M Bf Rn Rw Ow} (cfgOf : Secret → TcpProtoSpec.LocalConfig)
    (secret : Secret) (tolPpm : Nat) (tcfg : TcpProtoSpec.EndpointConfig) {tcp₀ : fictionet_layer_tcp.Tcp M Bf Rn Rw Ow} {tn : Usize}
    {umem : fictionet_layer_udp.memory.Memory UX UM UP UR UAD} {ucfg : fictionet_layer_udp.memory.Config}
    {uhost : fictionet_layer_udp.memory.HostConfig} {uarenas : fictionet_layer_udp.memory.Arenas UX UM UP UR UAD} {udp₀ : fictionet_layer_udp.Udp UX UM UP UR UAD}
    (hinit : NetStackInit medium address mtu loopback sources ipv4Ids st tmem tcp₀ tn umem ucfg uhost uarenas udp₀) :
    ∃ Rel, Rel (netStackOf st tcp₀ udp₀) [] [] ∧ Machines.Calls.StackMeetsRfcBelow netRouted netLinkTakes
        (netIpTakes R MB) (netTcpTakes tmem) (netUdpTakes umem)
        (netTell₂ R MB) (netRead₂ tmem umem) netTell₁ (netRead₁ R MB tmem umem)
        netLinkApi (netIpApi R MB) (Machines.Calls.Api.none _) (netUdpApi umem)
        (netLinkRfc medium address sources mtu) _root_.Link.Calls.linkReading
        (netIpRfcExceptIds4 FictionetSpec.Ip.Ipv4IdentificationUniqueEach
          (FictionetSpec.Ip.Ipv4IdentificationCounted
            (IpLayerTop.ipIdCounter (stackIpConfig mtu loopback ipv4Ids.seed))) mtu loopback ipv4Ids.seed) RfcFormIpReading.ipReading
        (TcpProtoSpec.HostCalls.form fictionet_interface_datagrams.IcmpMessage cfgOf secret tolPpm tcfg)
        tcpReadingN
        (netUdpRfc umem ucfg uhost uarenas) Udp.Host.udpResolutionReading
        (_root_.Link.Calls.linkMaxFrameFor (UScalar.cast .U32 mtu)) RfcFormIpReading.ipMaxPacketLen
        TcpProtoSpec.maxIpPayload Udp.maxLength
        (fun _ _ => True) (fun _ _ => True) Udp.Host.udpBack
        (fun _ _ => False) (fun _ _ => True)
        StackIpTold.ipLessonCall StackIpTold.ipLessonAnswer (StackTcpHandOff.linkV6Ok (UScalar.cast .U32 mtu))
        Rel
        (_root_.Link.Calls.linkSizedDownFor (UScalar.cast .U32 mtu)) _root_.Link.Calls.linkSized
        (fun rq n => n = rq.payload.val) (fun _ _ => True) (fun _ _ => True)
        none (some Udp.Host.udpArrivalEvidence) true :=
  net_meets_rfc_of_link LinkLayerNdBridge.link_meets_rfc_shaped cfgOf secret tolPpm tcfg hinit

/-- OLD: this is not about the code that runs. It is about core's Chain/Pair
join. Net::poll runs the join in crates/stack/src. The theorem about the running code
is `StackGlue.Poll.public_net_trace_correspondence`; the RFC theorem over it,
`net_runs_rfc`, is not proven yet.

**No deadline missed, with no TCP connection (`net_on_time`)**: on every
`DrivenReach` run from `netStackOf st tcp₀ udp₀` to state `s` at time `T`, the
stack satisfies `StackOnTime` (joined Link/IP/TCP/UDP logs with zero missed RFC
deadlines, and every deferral in what crossed one the run made).

It does not cover:

* a TCP connection: TCP has no API here (`Api.none`). `net_on_time_open` has TCP's calls;
* a run that calls later than the wake it was asked for;
* that the next call returns: it is about calls that did. `net_meets_rfc` says that they do. -/
theorem net_on_time {M Bf Rn Rw Ow Secret UX UM UP UR UAD : Type} {medium : fictionet_layer_link.Medium}
    {address : Std.Array U8 6#usize} {mtu : Usize} {loopback : Bool} {sources : fictionet_layer_link.Sources} {ipv4Ids : fictionet_core.entropy.Ipv4IdKey} {st : Stack R MB}
    {tmem : fictionet_layer_tcp.memory.Memory M Bf Rn Rw Ow} (cfgOf : Secret → TcpProtoSpec.LocalConfig)
    (secret : Secret) (tolPpm : Nat) (tcfg : TcpProtoSpec.EndpointConfig) {tcp₀ : fictionet_layer_tcp.Tcp M Bf Rn Rw Ow} {tn : Usize}
    {umem : fictionet_layer_udp.memory.Memory UX UM UP UR UAD} {ucfg : fictionet_layer_udp.memory.Config}
    {uhost : fictionet_layer_udp.memory.HostConfig} {uarenas : fictionet_layer_udp.memory.Arenas UX UM UP UR UAD} {udp₀ : fictionet_layer_udp.Udp UX UM UP UR UAD}
    (hinit : NetStackInit medium address mtu loopback sources ipv4Ids st tmem tcp₀ tn umem ucfg uhost uarenas udp₀)
    {T : Nat} {s} {D : List Nat}
    (run : Machines.Calls.DrivenReach (netStackT R MB tmem umem)
      (Machines.Calls.stackApi (Machines.Calls.Api.none _) (netUdpApi umem))
      (Machines.Calls.pairBackUp (fun _ _ => False) (fun _ _ => True))
      (Machines.Calls.pairSized (fun _ _ => True) (fun _ _ => True))
      (netStackInside R MB tmem umem)
      (netStackOf st tcp₀ udp₀) T s D) :
    StackOnTime StackIpTold.ipLessonCall StackIpTold.ipLessonAnswer netRouted
      (netLinkRfc medium address sources mtu) _root_.Link.Calls.linkReading
      (netIpRfcExceptIds4 FictionetSpec.Ip.Ipv4IdentificationUniqueEach
          (FictionetSpec.Ip.Ipv4IdentificationCounted
            (IpLayerTop.ipIdCounter (stackIpConfig mtu loopback ipv4Ids.seed))) mtu loopback ipv4Ids.seed) RfcFormIpReading.ipReading
      (TcpProtoSpec.HostCalls.form fictionet_interface_datagrams.IcmpMessage cfgOf secret tolPpm tcfg)
      tcpReadingN
      (netUdpRfc umem ucfg uhost uarenas) Udp.Host.udpResolutionReading
      s T D :=
  net_on_time_of_link LinkLayerNdBridge.link_meets_rfc_shaped cfgOf secret tolPpm tcfg hinit run

/-- OLD: this is not about the code that runs. It is about core's Chain/Pair
join. Net::poll runs the join in crates/stack/src. The theorem about the running code
is `StackGlue.Poll.public_net_trace_correspondence`; the RFC theorem over it,
`net_runs_rfc`, is not proven yet.

**Open-API whole-stack safety theorem (`net_meets_rfc_open`)**:
plugs `LinkLayerNdBridge.link_meets_rfc` and
`TcpLayerTopJoin.tcp_meets_open_resolution` (full `TcpHostCall` user API over
`Tcp.new` on its own key) into the four-layer `StackMeetsRfc` join. -/
theorem net_meets_rfc_open {M Bf Rn Rw Ow UX UM UP UR UAD : Type}
    (medium : fictionet_layer_link.Medium) (address : Std.Array U8 6#usize) (mtu : Usize) (loopback : Bool) (sources : fictionet_layer_link.Sources) (ipv4Ids : fictionet_core.entropy.Ipv4IdKey) (st : Stack R MB)
    (key : Std.Array U8 32#usize) (cookieKey : Option TcpCookieKey)
    (tmem : fictionet_layer_tcp.memory.Memory M Bf Rn Rw Ow)
    (tBuf : Machines.Storage.SliceLawful tmem.coreconvertAsRefSelf_BufferSliceU8Inst tmem.coreconvertAsMutSelf_BufferSliceU8Inst)
    (tRuns : Machines.Storage.SliceLawful tmem.coreconvertAsRefSelf_RunsSliceRunInst tmem.coreconvertAsMutSelf_RunsSliceRunInst)
    (tRows : Machines.Storage.RowsLawful tmem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    (tOwed : Machines.Storage.SliceLawful tmem.coreconvertAsRefSelf_OwedSliceOwedInst tmem.coreconvertAsMutSelf_OwedSliceOwedInst)
    (tcfg : fictionet_layer_tcp.memory.Config) (tarenas : fictionet_layer_tcp.memory.Arenas M Bf Rn Rw Ow)
    (tcp₀ : fictionet_layer_tcp.Tcp M Bf Rn Rw Ow)
    (umem : fictionet_layer_udp.memory.Memory UX UM UP UR UAD) (ucfg : fictionet_layer_udp.memory.Config)
    (uhost : fictionet_layer_udp.memory.HostConfig) (uarenas : fictionet_layer_udp.memory.Arenas UX UM UP UR UAD)
    (udp₀ : fictionet_layer_udp.Udp UX UM UP UR UAD)
    (hinit : NetOpenStackInit medium address mtu loopback sources ipv4Ids st key cookieKey tmem tBuf tRuns tRows tOwed tcfg tarenas tcp₀ umem ucfg uhost uarenas udp₀) :
    ∃ Rel, Rel (netStackOf st tcp₀ udp₀) [] [] ∧
      Machines.Calls.StackMeetsRfcBelow netRouted netLinkTakes (netIpTakes R MB)
        (netTcpTakes tmem) (netUdpTakes umem)
        (netTell₂ R MB) (netRead₂ tmem umem) netTell₁ (netRead₁ R MB tmem umem)
        netLinkApi (netIpApi R MB) (StackHeadlineJoin.tcpHostApiOn tmem (UScalar.cast .U32 mtu))
        (netUdpApi umem)
        (netLinkRfc medium address sources mtu) _root_.Link.Calls.linkReading
        (netIpRfcExceptIds4 FictionetSpec.Ip.Ipv4IdentificationUniqueEach
          (FictionetSpec.Ip.Ipv4IdentificationCounted
            (IpLayerTop.ipIdCounter (stackIpConfig mtu loopback ipv4Ids.seed))) mtu loopback ipv4Ids.seed) RfcFormIpReading.ipReading
        (TcpLayerTopJoin.openResolutionForm tcfg (UScalar.cast .U32 mtu) key cookieKey)
        TcpProtoSpec.HostCalls.tcpReading
        (netUdpRfc umem ucfg uhost uarenas) Udp.Host.udpResolutionReading
        (_root_.Link.Calls.linkMaxFrameFor (UScalar.cast .U32 mtu)) RfcFormIpReading.ipMaxPacketLen
        TcpProtoSpec.maxIpPayload Udp.maxLength
        (fun _ _ => True) (fun _ _ => True) Udp.Host.udpBack
        (fun _ _ => True) (fun _ _ => True)
        StackIpTold.ipLessonCall StackIpTold.ipLessonAnswer (StackTcpHandOff.linkV6Ok (UScalar.cast .U32 mtu))
        Rel
        (_root_.Link.Calls.linkSizedDownFor (UScalar.cast .U32 mtu)) _root_.Link.Calls.linkSized
        (fun rq n => n = rq.payload.val) (fun _ _ => True) (fun _ _ => True)
        (some (TcpProtoSpec.HostCalls.tcpArrivalEvidence (UScalar.cast .U32 mtu)))
        (some Udp.Host.udpArrivalEvidence) true :=
  net_meets_rfc_open_of_link LinkLayerNdBridge.link_meets_rfc_shaped
    medium address mtu loopback sources ipv4Ids st key cookieKey tmem tBuf tRuns tRows tOwed
    tcfg tarenas tcp₀ umem ucfg uhost uarenas udp₀ hinit

/-- OLD: this is not about the code that runs. It is about core's Chain/Pair
join. Net::poll runs the join in crates/stack/src. The theorem about the running code
is `StackGlue.Poll.public_net_trace_correspondence`; the RFC theorem over it,
`net_runs_rfc`, is not proven yet.

**Open-API whole-stack driven-run timeliness theorem (`net_on_time_open`)**:
on every `DrivenReach` run over the full open-API `(TcpHostCall, ToUdp)` stack,
`StackOnTime` holds at time `T`. -/
theorem net_on_time_open {M Bf Rn Rw Ow UX UM UP UR UAD : Type}
    (medium : fictionet_layer_link.Medium) (address : Std.Array U8 6#usize) (mtu : Usize) (loopback : Bool) (sources : fictionet_layer_link.Sources) (ipv4Ids : fictionet_core.entropy.Ipv4IdKey) (st : Stack R MB)
    (key : Std.Array U8 32#usize) (cookieKey : Option TcpCookieKey)
    (tmem : fictionet_layer_tcp.memory.Memory M Bf Rn Rw Ow)
    (tBuf : Machines.Storage.SliceLawful tmem.coreconvertAsRefSelf_BufferSliceU8Inst tmem.coreconvertAsMutSelf_BufferSliceU8Inst)
    (tRuns : Machines.Storage.SliceLawful tmem.coreconvertAsRefSelf_RunsSliceRunInst tmem.coreconvertAsMutSelf_RunsSliceRunInst)
    (tRows : Machines.Storage.RowsLawful tmem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    (tOwed : Machines.Storage.SliceLawful tmem.coreconvertAsRefSelf_OwedSliceOwedInst tmem.coreconvertAsMutSelf_OwedSliceOwedInst)
    (tcfg : fictionet_layer_tcp.memory.Config) (tarenas : fictionet_layer_tcp.memory.Arenas M Bf Rn Rw Ow)
    (tcp₀ : fictionet_layer_tcp.Tcp M Bf Rn Rw Ow)
    (umem : fictionet_layer_udp.memory.Memory UX UM UP UR UAD) (ucfg : fictionet_layer_udp.memory.Config)
    (uhost : fictionet_layer_udp.memory.HostConfig) (uarenas : fictionet_layer_udp.memory.Arenas UX UM UP UR UAD)
    (udp₀ : fictionet_layer_udp.Udp UX UM UP UR UAD)
    (hinit : NetOpenStackInit medium address mtu loopback sources ipv4Ids st key cookieKey tmem tBuf tRuns tRows tOwed tcfg tarenas tcp₀ umem ucfg uhost uarenas udp₀)
    {T : Nat} {s} {D : List Nat}
    (run : Machines.Calls.DrivenReach
      (netStackT R MB tmem umem)
      (Machines.Calls.stackApi (StackHeadlineJoin.tcpHostApiOn tmem (UScalar.cast .U32 mtu)) (netUdpApi umem))
      (Machines.Calls.pairBackUp (fun _ _ => True) (fun _ _ => True))
      (Machines.Calls.pairSized (fun _ _ => True) (fun _ _ => True))
      (netStackInside R MB tmem umem)
      (netStackOf st tcp₀ udp₀) T s D) :
    StackOnTime StackIpTold.ipLessonCall StackIpTold.ipLessonAnswer netRouted
      (netLinkRfc medium address sources mtu) _root_.Link.Calls.linkReading
      (netIpRfcExceptIds4 FictionetSpec.Ip.Ipv4IdentificationUniqueEach
          (FictionetSpec.Ip.Ipv4IdentificationCounted
            (IpLayerTop.ipIdCounter (stackIpConfig mtu loopback ipv4Ids.seed))) mtu loopback ipv4Ids.seed) RfcFormIpReading.ipReading
      (TcpLayerTopJoin.openResolutionForm tcfg (UScalar.cast .U32 mtu) key cookieKey)
      TcpProtoSpec.HostCalls.tcpReading
      (netUdpRfc umem ucfg uhost uarenas) Udp.Host.udpResolutionReading
      s T D :=
  net_on_time_open_of_link LinkLayerNdBridge.link_meets_rfc_shaped
    medium address mtu loopback sources ipv4Ids st key cookieKey tmem tBuf tRuns tRows tOwed
    tcfg tarenas tcp₀ umem ucfg uhost uarenas udp₀ hinit run

end NetTop
