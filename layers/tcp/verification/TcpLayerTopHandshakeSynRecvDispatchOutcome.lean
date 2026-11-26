import TcpLayerTopHandshakeSynRecvDispatchProc
import TcpLayerTopHandshakeSynRecvArmOtherNonProc
import TcpLayerTopHandshakeSynRecvArmOtherReset
import TcpLayerTopHandshakeSynRecvArmListen
import TcpLayerTopHandshakeSynRecvArmListenRestore
import TcpLayerTopHandshakeSynRecvArmRst
import TcpLayerTopHandshakeSynRecvArmRstRoom

/-! # The SYN-RECEIVED arrival, taken: from the classifier's outcome to `ArriveObl`

`synRecv_of_outcome`: a transport segment to a SYN-RECEIVED row with no timer
due (`SynRecvFront`), taken by the row (`take_spec`'s second branch), whose
run of `arrive_open_with` on the row after its clock step the classifier reads
as `Outcome`, meets `ArriveObl`, each outcome by its arm:

* `nonProc` (dropped, or an ACK owed): `synRecv_arm_nonProc`;
* `reset` (an <RST> at RCV.NXT, active open): `synRecv_arm_reset`;
* `toListenPassive` (an <RST> or a SYN, passive open): `arm_toListen_passive`;
* `toListenRestore` (an <RST> or a SYN, reopened from TIME-WAIT):
  `arm_toListen_restore`, with the TIME-WAIT log's path MTU events (`hpath`);
* `replyRst` (an <ACK> at or below SND.UNA): `arrive_replyRst_synRecv_arm`,
  the ring's room from `room_of_replyRst`;
* `process`: the native no-reply writeback and the row's reaction record, or
  the `SynRecvProcArm` continuation when the native result owes a reset.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly TcpLayerTopHandshakeArriveBase
open TcpLayerTopHandshakeSynRecvFront TcpLayerTopHandshakeSynRecvClassifyEnv
open TcpLayerTopHandshakeSynRecvDispatchProc
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge

set_option autoImplicit false

namespace TcpLayerTopHandshakeSynRecvDispatchOutcome

open TcpLayerArrive (ok_inj)

theorem synRecv_of_outcome {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {now : U64} {proto : U8} {dg : fictionet_interface_datagrams.Datagram (Slice U8)}
    {srcA dstA : fictionet_core.addresses.Address}
    {net : fictionet_proto_tcp.segment.Network} {bytes : Slice U8} {syns : Syns} {ce : Bool}
    {segIn : TcpProtoSpec.SegmentIn} {decoded : fictionet_proto_tcp.segment.Decoded}
    {seg : TcpProtoSpec.Segment} {at_ : Usize} {row : conn.Conn Bf Rn}
    {eff : U64} {s0 s2 : Tcp M Bf Rn Rw Ow} {back2 : Option (conn.Conn Bf Rn) → Rw}
    {sg : arrive.Seg} {ends : conn.Ends}
    {cs : Nat → List (Inc Msg)} {init : List (Inc Msg)} {inc : Inc Msg}
    {rs : ReceiveState} {reply : arrive.Reply} {c' : conn.Conn Bf Rn}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8}
    (F : SynRecvFront mem laws config key s l now srcA dstA net bytes syns ce segIn decoded seg at_ row
      eff s0 s2 back2 sg ends)
    (hRel : TcpTopRel mem laws config key s l h)
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRows : RowsInv mem laws config key s cs l)
    (hNB : NotBeforeInv mem laws s cs l)
    (hDue : DueInv mem laws s cs l)
    (hslot : SlotSome mem s at_ row)
    (hsr : row.state = .SynReceived)
    (hcs_nm : cs (slotRecordId at_ row) = init ++ [inc])
    (hm : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ row) row inc)
    -- The datagram and what the host reads of it.
    (haddr : fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (srcA, dstA))
    (hnet_of : network_of srcA dstA = ok (some net))
    (hbytes : fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes)
    (hsyns : syns_of dg = ok syns)
    (hce : ce_of net dg = ok ce)
    (hseg_hdr : seg.header.ack = UInt32.ofNat decoded.fields.acknowledgment.val)
    (hloc_eq : segIn.ip.localAddress = tcpToAddr dstA)
    (hret : segIn.facts.returnRoute = none)
    (hbelow_eq : tcpReading.below (downs h) (.record (.Upward (.Transport proto dg))) =
      .host (.segment (tcpToAddr srcA) (tcpToAddr dstA) segIn))
    (hnet_pair : ∀ sp dp : UInt16,
      HostForm.network ⟨⟨tcpToAddr dstA, dp⟩, ⟨tcpToAddr srcA, sp⟩⟩ = some (netSwap (netOf net)))
    (htake_arr : ∀ (r : Arrived) (s' : Tcp M Bf Rn Rw Ow),
      (if ce then Tcp.take_with_ce mem s net bytes syns true now
       else Tcp.take mem s net bytes syns now) = ok (r, s') →
      (tcpTakes mem).arrive s now (.Upward (.Transport proto dg)) = ok (.Done, s'))
    -- The row takes the segment.
    (wr : Bool)
    (hrw : s2.owed_len = Slice.len ((owedLaw laws).view s2.owed) →
      Tcp.row_would_owe_reset mem s2 at_ sg = ok wr)
    (hnot : ¬ (s2.owed_len = Slice.len ((owedLaw laws).view s2.owed) ∧ wr = true))
    -- The classifier's inputs and its reading of the row's run.
    (env : SynRecvEnv (bufLaw laws) (runsLaw laws) { row with now := eff } inc.agreed inc.proto rs)
    (hsegrel : SegRel sg seg)
    (hnc : ∀ y : Rx, y.arrival = (arrOf srcA dstA segIn seg).arrival →
      crossingSynAck inc.proto y = false)
    (hopen : arrive.Conn.arrive_open_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst { row with now := eff } decoded sg bytes ends ce eff =
        ok (reply, c'))
    (hO : Outcome mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst config.receive_bytes key (netSwap (netOf net))
      { row with now := eff } c' inc.agreed inc.proto rs eff.val segIn.bytes
      (arrOf srcA dstA segIn seg).arrival sg sack sack_len reply)
    -- Not yet available (see `SynRecvProcArm`, and the restore arm).
    (hproc : SynRecvProcArm)
    (hpath : row.reopen.from_tw = true → ∀ pre prev, cs (slotRecordId at_ row) = pre ++ [prev, inc] →
      ∀ e ∈ prev.proto.dropLast, ∀ t n,
        (e = .pathMtuReduced t n ∨ e = .pathMtuConfirmed t n) → TcpProtoSpec.fixedHeaderLen + 12 ≤ n) :
    ArriveObl mem laws config key s l h now (.Upward (.Transport proto dg)) := by
  have hft : HasFourTuple row.state := by rw [hsr]; trivial
  have hnetI : network inc.pair = some (netSwap (netOf net)) := by
    rw [TcpLayerTopHandshakeSynRecvArmOtherRx.pair_of_front F hft hm]
    exact hnet_pair _ _
  have hrecvAll : ∀ {x : Rx},
      RecvOk (netSwap (netOf net)) (tcpLocalConfigOf config.receive_bytes key) inc.agreed inc.proto x →
      ∀ net', network inc.pair = some net' →
        RecvOk net' (tcpLocalConfigOf config.receive_bytes key) inc.agreed inc.proto x := by
    intro x hx net' hn'
    rw [hnetI] at hn'
    obtain rfl := Option.some.inj hn'
    exact hx
  have hretRoute : segIn.facts.returnRoute.isSome → segIn.ip.ipOptions.any ipOptionUnderstood := by
    intro hs; rw [hret] at hs; cases hs
  have hwr : s2.owed_len = Slice.len ((owedLaw laws).view s2.owed) →
      Tcp.row_would_owe_reset mem s2 at_ sg = ok false := by
    intro hfull
    cases wr with
    | false => exact hrw hfull
    | true => exact absurd ⟨hfull, rfl⟩ hnot
  cases hO with
  | nonProc act ceHon hnone hact hrecv hrow hece hreply hce_ecn =>
    subst hnone
    exact TcpLayerTopHandshakeSynRecvArmOtherNonProc.synRecv_arm_nonProc F hRel hR hRows hNB hDue
      hslot hsr hcs_nm hm hloc_eq hret hbelow_eq hnet_pair htake_arr wr hrw hnot env hnc hopen
      act ceHon hact hrecv hrow hece hreply hce_ecn
  | reset hnone hrecv _ _ _ _ hrow =>
    subst hnone
    obtain ⟨_, hcold, m, rs', hc', hm0, hrs_inactive, hrs_far, _⟩ := hrow
    subst hc'
    exact TcpLayerTopHandshakeSynRecvArmOtherReset.synRecv_arm_reset F hRel hR hRows hNB hDue
      hslot hsr hcs_nm hm hloc_eq hret hbelow_eq hnet_pair htake_arr wr hrw hnot env hopen hrecv
      hcold hm0 hrs_far hrs_inactive
  | toListenPassive hnone hrecv hpassive hnotw hrow =>
    subst hnone
    exact TcpLayerTopHandshakeSynRecvArmListen.arm_toListen_passive F hRel hR hRows hNB hDue hslot hsr
      hpassive hnotw hcs_nm hm hbelow_eq hloc_eq hretRoute htake_arr hwr hopen
      (x := openRx { row with now := eff } eff.val segIn.bytes (arrOf srcA dstA segIn seg).arrival
        .toListen false rs.queued none) rfl rfl rfl rfl (hrecvAll hrecv) (by exact hrow)
  | toListenRestore hnone hrecv hreopen hrow =>
    subst hnone
    exact TcpLayerTopHandshakeSynRecvArmListenRestore.arm_toListen_restore F hRel hR hRows hNB hDue
      hslot hsr hreopen hcs_nm hm hbelow_eq hloc_eq hretRoute htake_arr hwr hopen
      (x := openRx { row with now := eff } eff.val segIn.bytes (arrOf srcA dstA segIn seg).arrival
        .toListen false rs.queued none) rfl rfl rfl rfl (hrecvAll hrecv) hrow (hpath hreopen)
  | replyRst hreply hrecv _ hrow hack hrst0 hrange =>
    subst hreply
    subst hrow
    -- The reset ring has room: the row would owe a reset, and the ring was not full with one.
    have hwf := (hRows.slot_wf at_ row hslot).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hft
    have huna : row.send.una.val < 2 ^ 62 := by
      have hlim : seq.LIMIT.val = 4611686018427387904 := by simp [seq.LIMIT]
      have hmax_lt := hwf.2.2.2.2.1
      have : row.send.una.val ≤ row.send.max.val := Nat.le_trans hwf.2.2.1 hwf.2.2.2.1
      omega
    have hflags := hsegrel.flags
    have hrstF : (TcpProtoSpec.Flags.ofNat sg.flags.val).rst = false := by
      rw [← hflags]; exact hrst0
    have hackF : (TcpProtoSpec.Flags.ofNat sg.flags.val).ack = true := by
      rw [← hflags]; exact hack
    have hle2 : s2.owed_len.val ≤ ((owedLaw laws).view s2.owed).length := by
      rw [F.owed_len, F.owed]; exact hRel.clock_inv.owed_len_le
    have hroom2 := TcpLayerTopHandshakeSynRecvArmRstRoom.room_of_replyRst laws s2 at_
      { row with now := eff } sg wr F.at2 hsr huna hrstF hackF hrange hrw hnot hle2
    have hroom : s.owed_len.val < ((owedLaw laws).view s.owed).length := by
      rw [F.owed_len, F.owed] at hroom2; exact hroom2
    exact TcpLayerTopHandshakeSynRecvArmRst.arrive_replyRst_synRecv_arm hRel F hsr hslot haddr hnet_of
      hbytes hsyns hce hbelow_eq hloc_eq hretRoute hseg_hdr hroom hR hRows hNB hDue hcs_nm hm hnetI env
      hnc (by exact hopen) hrecv hack
  | process hverd hflags hact hstep =>
    have result := hproc F hRel hR hRows hNB hDue hslot hsr hcs_nm hm hloc_eq hret hbelow_eq hnet_pair htake_arr
      wr hrw hnot env hnc hopen hverd hflags hact (by exact hstep)
    cases reply with
    | None =>
      obtain ⟨_, _, _, _, _, _, out⟩ := result
      exact synRecv_process_none_of_out F hRel hR hRows hNB hDue hslot hsr hcs_nm hm
        hloc_eq hret hbelow_eq hnet_pair htake_arr wr hrw hnot hopen out
    | Reset _ | ResetAck _ => exact result

end TcpLayerTopHandshakeSynRecvDispatchOutcome
