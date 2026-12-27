import NetProofs.Top.Top
import StackProofs.Lemmas.StackStorageSliceVec

/-! OLD: this is not about the code that runs. It is about core's Chain/Pair
join. Net::poll runs the join in crates/stack/src. The theorem about the running code
is `StackGlue.Poll.public_net_trace_correspondence`; the RFC theorem over it,
`net_runs_rfc`, is not proven yet.

# Concrete borrowed (`&mut [T]`) and owned (`Vec<T>`) top-level `fictionet-net` theorems

Specializes `NetTop.net_meets_rfc_open` and `NetTop.net_on_time_open` to
borrowed mutable slices (`borrowTcpMemory`, `borrowUdpMemory`) and owned
vectors (`vecTcpMemory`, `vecUdpMemory`), discharging every TCP and UDP
storage-law hypothesis via `StackEffect.StorageSliceVec`. -/

open Aeneas Aeneas.Std Result
open fictionet_stack
open NetTopCore
open StackEffect.StorageSliceVec
open scoped TcpLayerTop

set_option autoImplicit false

namespace NetTop

variable {R MB : Usize}

/-- Concrete open-API initialization bundle with no storage-law fields:
only the constructor calls (`netStackNew`, `Tcp.new` + optional cookie key +
`Tcp.set_device_mtu`, `Udp.new`) and the IPv4 minimum reassembly MTU floor. -/
structure NetOpenStackInitConcrete {M Bf Rn Rw Ow UX UM UP UR UAD : Type}
    (medium : fictionet_layer_link.Medium)
    (address : Std.Array U8 6#usize)
    (mtu : Usize)
    (loopback : Bool)
    (sources : fictionet_layer_link.Sources) (ipv4Ids : fictionet_core.entropy.Ipv4IdKey)
    (st : Stack R MB)
    (key : Std.Array U8 32#usize)
    (cookieKey : Option TcpCookieKey)
    (tmem : fictionet_layer_tcp.memory.Memory M Bf Rn Rw Ow)
    (tcfg : fictionet_layer_tcp.memory.Config)
    (tarenas : fictionet_layer_tcp.memory.Arenas M Bf Rn Rw Ow)
    (tcp₀ : fictionet_layer_tcp.Tcp M Bf Rn Rw Ow)
    (umem : fictionet_layer_udp.memory.Memory UX UM UP UR UAD)
    (ucfg : fictionet_layer_udp.memory.Config)
    (uhost : fictionet_layer_udp.memory.HostConfig)
    (uarenas : fictionet_layer_udp.memory.Arenas UX UM UP UR UAD)
    (udp₀ : fictionet_layer_udp.Udp UX UM UP UR UAD) : Prop where
  stack_new : netStackNew R MB medium address mtu loopback sources ipv4Ids = ok (some st)
  mtu_lo : FictionetSpec.Ip.ipv4MinReassembly ≤ mtu.val
  tcp_new : ∃ fresh installed, fictionet_layer_tcp.Tcp.new tmem tcfg tarenas key = ok (some fresh) ∧
    TcpLayerTopStart.InstallsCookieKey tmem fresh installed cookieKey ∧
    fictionet_layer_tcp.Tcp.set_device_mtu tmem installed (UScalar.cast .U32 mtu) = ok tcp₀
  udp_new : fictionet_layer_udp.Udp.new umem ucfg uhost uarenas = ok (some udp₀)

/-- OLD: this is not about the code that runs. It is about core's Chain/Pair
join. Net::poll runs the join in crates/stack/src. The theorem about the running code
is `StackGlue.Poll.public_net_trace_correspondence`; the RFC theorem over it,
`net_runs_rfc`, is not proven yet.

Borrowed `&mut [T]` open-API whole-stack safety theorem with every TCP and
UDP storage-law hypothesis discharged. -/
theorem net_meets_rfc_open_borrowed
    (medium : fictionet_layer_link.Medium) (address : Std.Array U8 6#usize) (mtu : Usize)
    (loopback : Bool) (sources : fictionet_layer_link.Sources) (ipv4Ids : fictionet_core.entropy.Ipv4IdKey) (st : Stack R MB)
    (key : Std.Array U8 32#usize) (cookieKey : Option TcpCookieKey)
    (tcfg : fictionet_layer_tcp.memory.Config)
    (tarenas : fictionet_layer_tcp.memory.Arenas Unit
      (Slice U8) (Slice fictionet_layer_tcp.assemble.Run)
      (Slice (fictionet_layer_tcp.conn.Conn (Slice U8) (Slice fictionet_layer_tcp.assemble.Run)))
      (Slice fictionet_layer_tcp.Owed))
    (tcp₀ : fictionet_layer_tcp.Tcp Unit
      (Slice U8) (Slice fictionet_layer_tcp.assemble.Run)
      (Slice (fictionet_layer_tcp.conn.Conn (Slice U8) (Slice fictionet_layer_tcp.assemble.Run)))
      (Slice fictionet_layer_tcp.Owed))
    (boot : fictionet_layer_udp.Bootstrap)
    (ucfg : fictionet_layer_udp.memory.Config)
    (uhost : fictionet_layer_udp.memory.HostConfig)
    (uarenas : fictionet_layer_udp.memory.Arenas Unit
      (Slice fictionet_layer_udp.Meta) (Slice U8)
      (Slice (fictionet_layer_udp.Socket (Slice fictionet_layer_udp.Meta) (Slice U8)))
      UdpAddresses)
    (udp₀ : fictionet_layer_udp.Udp Unit
      (Slice fictionet_layer_udp.Meta) (Slice U8)
      (Slice (fictionet_layer_udp.Socket (Slice fictionet_layer_udp.Meta) (Slice U8)))
      UdpAddresses)
    (hinit : NetOpenStackInitConcrete medium address mtu loopback sources ipv4Ids st key cookieKey
      borrowTcpMemory tcfg tarenas tcp₀ (borrowUdpMemory boot) ucfg uhost uarenas udp₀) :
    ∃ Rel, Rel (netStackOf st tcp₀ udp₀) [] [] ∧
      Machines.Calls.StackMeetsRfcBelow netRouted netLinkTakes (netIpTakes R MB)
        (netTcpTakes borrowTcpMemory) (netUdpTakes (borrowUdpMemory boot))
        (netTell₂ R MB) (netRead₂ borrowTcpMemory (borrowUdpMemory boot)) netTell₁
        (netRead₁ R MB borrowTcpMemory (borrowUdpMemory boot))
        netLinkApi (netIpApi R MB) (StackHeadlineJoin.tcpHostApiOn borrowTcpMemory (UScalar.cast .U32 mtu))
        (netUdpApi (borrowUdpMemory boot))
        (netLinkRfc medium address sources mtu) _root_.Link.Calls.linkReading
        (netIpRfcExceptIds4 FictionetSpec.Ip.Ipv4IdentificationUniqueEach
          (FictionetSpec.Ip.Ipv4IdentificationCounted
            (IpLayerTop.ipIdCounter (stackIpConfig mtu loopback ipv4Ids.seed))) mtu loopback ipv4Ids.seed) RfcFormIpReading.ipReading
        (TcpLayerTopJoin.openResolutionForm tcfg (UScalar.cast .U32 mtu) key cookieKey)
        TcpProtoSpec.HostCalls.tcpReading
        (netUdpRfc (borrowUdpMemory boot) ucfg uhost uarenas) Udp.Host.udpResolutionReading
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
  net_meets_rfc_open medium address mtu loopback sources ipv4Ids st key cookieKey
    borrowTcpMemory borrowTcpStorageLaws.buf borrowTcpStorageLaws.runs
    borrowTcpStorageLaws.rows borrowTcpStorageLaws.owed
    tcfg tarenas tcp₀ (borrowUdpMemory boot) ucfg uhost uarenas udp₀
    { stack_new := hinit.stack_new
      mtu_lo := hinit.mtu_lo
      tcp_new := hinit.tcp_new
      udp_meta_lawful := (borrowUdpStorageLaws boot).metas
      udp_payload_lawful := (borrowUdpStorageLaws boot).payload
      udp_rows_lawful := (borrowUdpStorageLaws boot).rows
      udp_new := hinit.udp_new }

/-- OLD: this is not about the code that runs. It is about core's Chain/Pair
join. Net::poll runs the join in crates/stack/src. The theorem about the running code
is `StackGlue.Poll.public_net_trace_correspondence`; the RFC theorem over it,
`net_runs_rfc`, is not proven yet.

Borrowed `&mut [T]` open-API whole-stack driven-run timeliness theorem with
every TCP and UDP storage-law hypothesis discharged. -/
theorem net_on_time_open_borrowed
    (medium : fictionet_layer_link.Medium) (address : Std.Array U8 6#usize) (mtu : Usize)
    (loopback : Bool) (sources : fictionet_layer_link.Sources) (ipv4Ids : fictionet_core.entropy.Ipv4IdKey) (st : Stack R MB)
    (key : Std.Array U8 32#usize) (cookieKey : Option TcpCookieKey)
    (tcfg : fictionet_layer_tcp.memory.Config)
    (tarenas : fictionet_layer_tcp.memory.Arenas Unit
      (Slice U8) (Slice fictionet_layer_tcp.assemble.Run)
      (Slice (fictionet_layer_tcp.conn.Conn (Slice U8) (Slice fictionet_layer_tcp.assemble.Run)))
      (Slice fictionet_layer_tcp.Owed))
    (tcp₀ : fictionet_layer_tcp.Tcp Unit
      (Slice U8) (Slice fictionet_layer_tcp.assemble.Run)
      (Slice (fictionet_layer_tcp.conn.Conn (Slice U8) (Slice fictionet_layer_tcp.assemble.Run)))
      (Slice fictionet_layer_tcp.Owed))
    (boot : fictionet_layer_udp.Bootstrap)
    (ucfg : fictionet_layer_udp.memory.Config)
    (uhost : fictionet_layer_udp.memory.HostConfig)
    (uarenas : fictionet_layer_udp.memory.Arenas Unit
      (Slice fictionet_layer_udp.Meta) (Slice U8)
      (Slice (fictionet_layer_udp.Socket (Slice fictionet_layer_udp.Meta) (Slice U8)))
      UdpAddresses)
    (udp₀ : fictionet_layer_udp.Udp Unit
      (Slice fictionet_layer_udp.Meta) (Slice U8)
      (Slice (fictionet_layer_udp.Socket (Slice fictionet_layer_udp.Meta) (Slice U8)))
      UdpAddresses)
    (hinit : NetOpenStackInitConcrete medium address mtu loopback sources ipv4Ids st key cookieKey
      borrowTcpMemory tcfg tarenas tcp₀ (borrowUdpMemory boot) ucfg uhost uarenas udp₀)
    {T : Nat} {s} {D : List Nat}
    (run : Machines.Calls.DrivenReach
      (netStackT R MB borrowTcpMemory (borrowUdpMemory boot))
      (Machines.Calls.stackApi (StackHeadlineJoin.tcpHostApiOn borrowTcpMemory (UScalar.cast .U32 mtu))
        (netUdpApi (borrowUdpMemory boot)))
      (Machines.Calls.pairBackUp (fun _ _ => True) (fun _ _ => True))
      (Machines.Calls.pairSized (fun _ _ => True) (fun _ _ => True))
      (netStackInside R MB borrowTcpMemory (borrowUdpMemory boot))
      (netStackOf st tcp₀ udp₀) T s D) :
    StackOnTime StackIpTold.ipLessonCall StackIpTold.ipLessonAnswer netRouted
      (netLinkRfc medium address sources mtu) _root_.Link.Calls.linkReading
      (netIpRfcExceptIds4 FictionetSpec.Ip.Ipv4IdentificationUniqueEach
          (FictionetSpec.Ip.Ipv4IdentificationCounted
            (IpLayerTop.ipIdCounter (stackIpConfig mtu loopback ipv4Ids.seed))) mtu loopback ipv4Ids.seed) RfcFormIpReading.ipReading
      (TcpLayerTopJoin.openResolutionForm tcfg (UScalar.cast .U32 mtu) key cookieKey)
      TcpProtoSpec.HostCalls.tcpReading
      (netUdpRfc (borrowUdpMemory boot) ucfg uhost uarenas) Udp.Host.udpResolutionReading
      s T D :=
  net_on_time_open medium address mtu loopback sources ipv4Ids st key cookieKey
    borrowTcpMemory borrowTcpStorageLaws.buf borrowTcpStorageLaws.runs
    borrowTcpStorageLaws.rows borrowTcpStorageLaws.owed
    tcfg tarenas tcp₀ (borrowUdpMemory boot) ucfg uhost uarenas udp₀
    { stack_new := hinit.stack_new
      mtu_lo := hinit.mtu_lo
      tcp_new := hinit.tcp_new
      udp_meta_lawful := (borrowUdpStorageLaws boot).metas
      udp_payload_lawful := (borrowUdpStorageLaws boot).payload
      udp_rows_lawful := (borrowUdpStorageLaws boot).rows
      udp_new := hinit.udp_new }
    run

/-- OLD: this is not about the code that runs. It is about core's Chain/Pair
join. Net::poll runs the join in crates/stack/src. The theorem about the running code
is `StackGlue.Poll.public_net_trace_correspondence`; the RFC theorem over it,
`net_runs_rfc`, is not proven yet.

Owned `Vec<T>` open-API whole-stack safety theorem with every TCP and UDP
storage-law hypothesis discharged. -/
theorem net_meets_rfc_open_vec
    (medium : fictionet_layer_link.Medium) (address : Std.Array U8 6#usize) (mtu : Usize)
    (loopback : Bool) (sources : fictionet_layer_link.Sources) (ipv4Ids : fictionet_core.entropy.Ipv4IdKey) (st : Stack R MB)
    (key : Std.Array U8 32#usize) (cookieKey : Option TcpCookieKey)
    (tcfg : fictionet_layer_tcp.memory.Config)
    (tarenas : fictionet_layer_tcp.memory.Arenas Unit
      (alloc.vec.Vec U8) (alloc.vec.Vec fictionet_layer_tcp.assemble.Run)
      (alloc.vec.Vec (fictionet_layer_tcp.conn.Conn (alloc.vec.Vec U8) (alloc.vec.Vec fictionet_layer_tcp.assemble.Run)))
      (alloc.vec.Vec fictionet_layer_tcp.Owed))
    (tcp₀ : fictionet_layer_tcp.Tcp Unit
      (alloc.vec.Vec U8) (alloc.vec.Vec fictionet_layer_tcp.assemble.Run)
      (alloc.vec.Vec (fictionet_layer_tcp.conn.Conn (alloc.vec.Vec U8) (alloc.vec.Vec fictionet_layer_tcp.assemble.Run)))
      (alloc.vec.Vec fictionet_layer_tcp.Owed))
    (boot : fictionet_layer_udp.Bootstrap)
    (ucfg : fictionet_layer_udp.memory.Config)
    (uhost : fictionet_layer_udp.memory.HostConfig)
    (uarenas : fictionet_layer_udp.memory.Arenas Unit
      (alloc.vec.Vec fictionet_layer_udp.Meta) (alloc.vec.Vec U8)
      (alloc.vec.Vec (fictionet_layer_udp.Socket (alloc.vec.Vec fictionet_layer_udp.Meta) (alloc.vec.Vec U8)))
      UdpAddresses)
    (udp₀ : fictionet_layer_udp.Udp Unit
      (alloc.vec.Vec fictionet_layer_udp.Meta) (alloc.vec.Vec U8)
      (alloc.vec.Vec (fictionet_layer_udp.Socket (alloc.vec.Vec fictionet_layer_udp.Meta) (alloc.vec.Vec U8)))
      UdpAddresses)
    (hinit : NetOpenStackInitConcrete medium address mtu loopback sources ipv4Ids st key cookieKey
      vecTcpMemory tcfg tarenas tcp₀ (vecUdpMemory boot) ucfg uhost uarenas udp₀) :
    ∃ Rel, Rel (netStackOf st tcp₀ udp₀) [] [] ∧
      Machines.Calls.StackMeetsRfcBelow netRouted netLinkTakes (netIpTakes R MB)
        (netTcpTakes vecTcpMemory) (netUdpTakes (vecUdpMemory boot))
        (netTell₂ R MB) (netRead₂ vecTcpMemory (vecUdpMemory boot)) netTell₁
        (netRead₁ R MB vecTcpMemory (vecUdpMemory boot))
        netLinkApi (netIpApi R MB) (StackHeadlineJoin.tcpHostApiOn vecTcpMemory (UScalar.cast .U32 mtu))
        (netUdpApi (vecUdpMemory boot))
        (netLinkRfc medium address sources mtu) _root_.Link.Calls.linkReading
        (netIpRfcExceptIds4 FictionetSpec.Ip.Ipv4IdentificationUniqueEach
          (FictionetSpec.Ip.Ipv4IdentificationCounted
            (IpLayerTop.ipIdCounter (stackIpConfig mtu loopback ipv4Ids.seed))) mtu loopback ipv4Ids.seed) RfcFormIpReading.ipReading
        (TcpLayerTopJoin.openResolutionForm tcfg (UScalar.cast .U32 mtu) key cookieKey)
        TcpProtoSpec.HostCalls.tcpReading
        (netUdpRfc (vecUdpMemory boot) ucfg uhost uarenas) Udp.Host.udpResolutionReading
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
  net_meets_rfc_open medium address mtu loopback sources ipv4Ids st key cookieKey
    vecTcpMemory vecTcpStorageLaws.buf vecTcpStorageLaws.runs
    vecTcpStorageLaws.rows vecTcpStorageLaws.owed
    tcfg tarenas tcp₀ (vecUdpMemory boot) ucfg uhost uarenas udp₀
    { stack_new := hinit.stack_new
      mtu_lo := hinit.mtu_lo
      tcp_new := hinit.tcp_new
      udp_meta_lawful := (vecUdpStorageLaws boot).metas
      udp_payload_lawful := (vecUdpStorageLaws boot).payload
      udp_rows_lawful := (vecUdpStorageLaws boot).rows
      udp_new := hinit.udp_new }

/-- OLD: this is not about the code that runs. It is about core's Chain/Pair
join. Net::poll runs the join in crates/stack/src. The theorem about the running code
is `StackGlue.Poll.public_net_trace_correspondence`; the RFC theorem over it,
`net_runs_rfc`, is not proven yet.

Owned `Vec<T>` open-API whole-stack driven-run timeliness theorem with
every TCP and UDP storage-law hypothesis discharged. -/
theorem net_on_time_open_vec
    (medium : fictionet_layer_link.Medium) (address : Std.Array U8 6#usize) (mtu : Usize)
    (loopback : Bool) (sources : fictionet_layer_link.Sources) (ipv4Ids : fictionet_core.entropy.Ipv4IdKey) (st : Stack R MB)
    (key : Std.Array U8 32#usize) (cookieKey : Option TcpCookieKey)
    (tcfg : fictionet_layer_tcp.memory.Config)
    (tarenas : fictionet_layer_tcp.memory.Arenas Unit
      (alloc.vec.Vec U8) (alloc.vec.Vec fictionet_layer_tcp.assemble.Run)
      (alloc.vec.Vec (fictionet_layer_tcp.conn.Conn (alloc.vec.Vec U8) (alloc.vec.Vec fictionet_layer_tcp.assemble.Run)))
      (alloc.vec.Vec fictionet_layer_tcp.Owed))
    (tcp₀ : fictionet_layer_tcp.Tcp Unit
      (alloc.vec.Vec U8) (alloc.vec.Vec fictionet_layer_tcp.assemble.Run)
      (alloc.vec.Vec (fictionet_layer_tcp.conn.Conn (alloc.vec.Vec U8) (alloc.vec.Vec fictionet_layer_tcp.assemble.Run)))
      (alloc.vec.Vec fictionet_layer_tcp.Owed))
    (boot : fictionet_layer_udp.Bootstrap)
    (ucfg : fictionet_layer_udp.memory.Config)
    (uhost : fictionet_layer_udp.memory.HostConfig)
    (uarenas : fictionet_layer_udp.memory.Arenas Unit
      (alloc.vec.Vec fictionet_layer_udp.Meta) (alloc.vec.Vec U8)
      (alloc.vec.Vec (fictionet_layer_udp.Socket (alloc.vec.Vec fictionet_layer_udp.Meta) (alloc.vec.Vec U8)))
      UdpAddresses)
    (udp₀ : fictionet_layer_udp.Udp Unit
      (alloc.vec.Vec fictionet_layer_udp.Meta) (alloc.vec.Vec U8)
      (alloc.vec.Vec (fictionet_layer_udp.Socket (alloc.vec.Vec fictionet_layer_udp.Meta) (alloc.vec.Vec U8)))
      UdpAddresses)
    (hinit : NetOpenStackInitConcrete medium address mtu loopback sources ipv4Ids st key cookieKey
      vecTcpMemory tcfg tarenas tcp₀ (vecUdpMemory boot) ucfg uhost uarenas udp₀)
    {T : Nat} {s} {D : List Nat}
    (run : Machines.Calls.DrivenReach
      (netStackT R MB vecTcpMemory (vecUdpMemory boot))
      (Machines.Calls.stackApi (StackHeadlineJoin.tcpHostApiOn vecTcpMemory (UScalar.cast .U32 mtu))
        (netUdpApi (vecUdpMemory boot)))
      (Machines.Calls.pairBackUp (fun _ _ => True) (fun _ _ => True))
      (Machines.Calls.pairSized (fun _ _ => True) (fun _ _ => True))
      (netStackInside R MB vecTcpMemory (vecUdpMemory boot))
      (netStackOf st tcp₀ udp₀) T s D) :
    StackOnTime StackIpTold.ipLessonCall StackIpTold.ipLessonAnswer netRouted
      (netLinkRfc medium address sources mtu) _root_.Link.Calls.linkReading
      (netIpRfcExceptIds4 FictionetSpec.Ip.Ipv4IdentificationUniqueEach
          (FictionetSpec.Ip.Ipv4IdentificationCounted
            (IpLayerTop.ipIdCounter (stackIpConfig mtu loopback ipv4Ids.seed))) mtu loopback ipv4Ids.seed) RfcFormIpReading.ipReading
      (TcpLayerTopJoin.openResolutionForm tcfg (UScalar.cast .U32 mtu) key cookieKey)
      TcpProtoSpec.HostCalls.tcpReading
      (netUdpRfc (vecUdpMemory boot) ucfg uhost uarenas) Udp.Host.udpResolutionReading
      s T D :=
  net_on_time_open medium address mtu loopback sources ipv4Ids st key cookieKey
    vecTcpMemory vecTcpStorageLaws.buf vecTcpStorageLaws.runs
    vecTcpStorageLaws.rows vecTcpStorageLaws.owed
    tcfg tarenas tcp₀ (vecUdpMemory boot) ucfg uhost uarenas udp₀
    { stack_new := hinit.stack_new
      mtu_lo := hinit.mtu_lo
      tcp_new := hinit.tcp_new
      udp_meta_lawful := (vecUdpStorageLaws boot).metas
      udp_payload_lawful := (vecUdpStorageLaws boot).payload
      udp_rows_lawful := (vecUdpStorageLaws boot).rows
      udp_new := hinit.udp_new }
    run

#print axioms net_meets_rfc_open_borrowed
#print axioms net_on_time_open_borrowed
#print axioms net_meets_rfc_open_vec
#print axioms net_on_time_open_vec

end NetTop
