import TcpLayerTopHandshakeSynRecvDispatchOutcome
import TcpLayerTopHandshakeSynRecvFrontStep
import TcpLayerTopHandshakeSynRecvArmOtherUntaken
import TcpLayerTopHandshakeSynRecvOpen
import TcpLayerTopHandshakeArriveDispatch
import TcpLayerTopDataGeneralGoHost
import TcpLayerTopHandshakeSynRecvEnv

/-! # The SYN-RECEIVED arrival with no timer due (`arrive_handshake_synReceived`, WIP)

`synRecv_dispatch`: a decoded transport segment that `find_for` sends to a
SYN-RECEIVED row whose timers are not due at the stepped clock meets
`ArriveObl`:

* `synRecv_front` steps the clock, finds the row, moves its clock to `eff`
  and reads the arrival (`SynRecvFront`);
* `take_spec`: when the reset ring is full and the row would owe a reset, the
  segment is not taken (`synRecv_arm_untaken`);
* otherwise the row runs `arrive_open_with`, which is
  `arrive_open_general_with` (`arrive_open_with_synReceived_spec`), the
  classifier reads the run (`classify_synReceived`) and each outcome goes to
  its arm (`synRecv_of_outcome`).

Premises past `synRecv_front`'s and the arrival's own reading (`haddr`,
`hbytes`, `hce`, `hce_eq`, `hbelow_eq`, `hloc_eq`, `hret`, `hprep`, as
Worker 1's LISTEN and untaken dispatches take them) that are not yet proved
and stand here as named premises until they land: the classifier's row facts
the invariant does not carry (`hsent`, `hcap`, `hco`; see `synRecvEnv_of_slot`), `hnc` (no crossing SYN,ACK on an actively opened row: a simultaneous open), `hopen_ok` (the row's run
returns) and `hproc` (the process arm). The saved incarnation supplies the
path MTU bounds used when the receive restores TIME-WAIT.

The segment the host form reads is the one `decode_received_rfc_with_options`
names for the octets (`takeSeg`): it is accepted, its header is the decoded
fields, and the row's `seg_of` reads it (`SegRel`, `segRel_of_take`).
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

namespace TcpLayerTopHandshakeSynRecvDispatch

open TcpLayerArrive (ok_inj)

private theorem crossingSynAck_false_of_not_syn_ack (p : List Event) (x : Rx)
    (noSynAck : x.seg.isSynAck = false) : crossingSynAck p x = false := by
  unfold crossingSynAck
  split <;> simp [noSynAck]

theorem synRecv_dispatch {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    (srcA dstA : fictionet_core.addresses.Address)
    (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8) (syns : Syns) (ce : Bool)
    (segIn : TcpProtoSpec.SegmentIn)
    (decoded : fictionet_proto_tcp.segment.Decoded)
    (at_ : Usize) (row : conn.Conn Bf Rn)
    (hRel : TcpTopRel mem laws config key s l h)
    -- `synRecv_front`'s premises.
    (hnet_of : network_of srcA dstA = ok (some net))
    (hdec : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (hsyns : syns_of dg = ok syns)
    (hign : syn_ignored decoded.fields.flags syns net = ok false)
    (hfind : Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port = ok (some at_))
    (hslot : SlotSome mem s at_ row)
    (hsr : row.state = .SynReceived)
    (hwake : ¬ (row.timers.wake.val ≤ max now.val s.clock.val ∧ row.timers.wake < seq.FAR))
    (hbytes_eq : segIn.bytes = tcpOcts bytes.val)
    (hbcast_eq : segIn.facts.broadcastDestination =
      (dg.directed_broadcast ||
        (match dg.link with | .Unicast => false | _ => true) ||
        (netSwap (netOf net)).localGroup))
    (hsrcv_eq : segIn.facts.sourceValid =
      (!dg.source_directed_broadcast &&
        !dg.source_anycast &&
        !(netSwap (netOf net)).remoteGroup))
    (hnet_pair : ∀ sp dp : UInt16,
      HostForm.network ⟨⟨tcpToAddr dstA, dp⟩, ⟨tcpToAddr srcA, sp⟩⟩ =
        some (netSwap (netOf net)))
    -- The datagram and the layer's reading of it.
    (haddr : fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (srcA, dstA))
    (hbytes : fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes)
    (hce : ce_of net dg = ok ce)
    (hce_eq : segIn.facts.ce = ce)
    (hbelow_eq : tcpReading.below (downs h) (.record (.Upward (.Transport proto dg))) =
      .host (.segment (tcpToAddr srcA) (tcpToAddr dstA) segIn))
    (hloc_eq : segIn.ip.localAddress = tcpToAddr dstA)
    (hret : segIn.facts.returnRoute = none)
    (hprep : 0 < s.owed_len.val → OwesPrepare (tcpTakes mem) s now)
    -- Not yet proved (see the module comment).
    -- The classifier's row facts (`synRecvEnv_of_slot`) past the invariant: the <SYN,ACK>
    -- was sent, the run tables are shorter than `Usize.max`, and `CrossingOffers` after a
    -- simultaneous open.
    (hsent : row.send.iss.val < row.send.max.val)
    (hcap : ((runsLaw laws).view row.sacked.rows).length < Usize.max ∧
      ((runsLaw laws).view row.recv.early.rows).length < Usize.max)
    (hco : ∀ (cs : Nat → List (Inc Msg)) (inc : Inc Msg),
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs →
      RowsInv mem laws config key s cs l →
      (cs (slotRecordId at_ row)).getLast? = some inc →
      RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ row) row inc →
      TcpLayerTopDataGeneralEnvTrace.CrossingOffers row inc.agreed inc.proto)
    -- A crossing SYN,ACK (simultaneous open) is outside the classifier; a passively opened
    -- log sent no initial SYN, so only an actively opened one needs this.
    (hnc : ∀ inc : Inc Msg,
      RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ row) row inc →
      passiveOpen inc.proto = false →
      ∀ y : Rx, y.arrival = (arrOf srcA dstA segIn (TcpLayerTopDataGeneralGoHost.takeSeg hdec)).arrival →
        y.seg.isSynAck = true →
        crossingSynAck inc.proto y = false)
    (hopen_ok : ∀ (eff : U64) (sg : arrive.Seg) (ends : conn.Ends),
      eff.val = max now.val s.clock.val →
      arrive.seg_of decoded (Slice.len bytes) = ok sg →
      ends_of net decoded.fields.source_port decoded.fields.destination_port = ok ends →
      ∃ reply c', arrive.Conn.arrive_open_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst { row with now := eff } decoded sg bytes ends ce eff =
          ok (reply, c'))
    (hproc : SynRecvProcArm) :
    ArriveObl mem laws config key s l h now (.Upward (.Transport proto dg)) := by
  set seg := TcpLayerTopDataGeneralGoHost.takeSeg hdec with hseg_def
  have hspec := Classical.choose_spec (TcpLayerCalls.decode_received_rfc_with_options net bytes _ hdec)
  have hrec_raw : TcpProtoSpec.Received (netOf net) (tcpOcts bytes.val) (.accept seg) := by
    have h1 := hspec.1
    revert h1
    cases net <;> exact id
  have hseg_hdr : seg.header =
      { srcPort := UInt16.ofNat decoded.fields.source_port.val
        dstPort := UInt16.ofNat decoded.fields.destination_port.val
        seq := UInt32.ofNat decoded.fields.sequence.val
        ack := UInt32.ofNat decoded.fields.acknowledgment.val
        dataOffset := decoded.fields.data_offset.val
        reserved := decoded.fields.reserved.val
        flags := TcpProtoSpec.Flags.ofNat decoded.fields.flags.val
        window := UInt16.ofNat decoded.fields.window.val
        checksum := UInt16.ofNat decoded.fields.checksum.val
        urgent := UInt16.ofNat decoded.fields.urgent.val } := hspec.2.1
  have hnc' : ∀ inc : Inc Msg,
      RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ row) row inc →
      ∀ y : Rx, y.arrival = (arrOf srcA dstA segIn seg).arrival → crossingSynAck inc.proto y = false := by
    intro inc hm y hy
    cases hp : passiveOpen inc.proto with
    | true => exact TcpLayerTopHandshakeSynRecvEndNextArrive.crossingSynAck_false_of_passiveOpen _ _ hp
    | false =>
      cases hs : y.seg.isSynAck
      · exact crossingSynAck_false_of_not_syn_ack inc.proto y hs
      · exact hnc inc hm hp y hy hs
  have hsegrel : ∀ sg, arrive.seg_of decoded (Slice.len bytes) = ok sg → SegRel sg seg := fun sg hsg =>
    (TcpLayerTopDataGeneralGo.segRel_of_take hdec hsg (TcpLayerTopDataGeneralGoHost.takeSeg_spec hdec).1
      (TcpLayerTopDataGeneralGoHost.takeSeg_spec hdec).2).1
  obtain ⟨eff, s0, s2, back2, sg, ends, F⟩ := TcpLayerTopHandshakeSynRecvFrontStep.synRecv_front now dg
    srcA dstA net bytes syns ce segIn decoded seg at_ row hRel hnet_of hdec hsyns hign hfind hslot hsr
    hwake hrec_raw hseg_hdr hbytes_eq hbcast_eq hsrcv_eq hnet_pair
  have hft : HasFourTuple row.state := by rw [hsr]; trivial
  -- The host answers `Done` with the take's state.
  have htake_arr : ∀ (r : Arrived) (s' : Tcp M Bf Rn Rw Ow),
      (if ce then Tcp.take_with_ce mem s net bytes syns true now
       else Tcp.take mem s net bytes syns now) = ok (r, s') →
      (tcpTakes mem).arrive s now (.Upward (.Transport proto dg)) = ok (.Done, s') := by
    intro r s' ht
    refine TcpLayerTopCloseArriveUntaken.takes_arrive_of_take_with_ce (r := r) mem s s' now proto dg haddr
      hnet_of hbytes hsyns hce ?_
    rw [TcpLayerTopHandshakeSynRecvArmRst.take_with_ce_spec]; exact ht
  -- The record's last log.
  obtain ⟨cs, hR, hRows, hNB, hDue⟩ := hRel.witness
  obtain ⟨inc, hgl, hm, -⟩ := TcpLayerTopHandshakeArriveDispatch.slot_tcb_inc hRows hslot hft
  obtain ⟨init, hcs_nm⟩ := List.getLast?_eq_some_iff.mp hgl
  have hpath : row.reopen.from_tw = true → ∀ pre prev,
      cs (slotRecordId at_ row) = pre ++ [prev, inc] →
      ∀ e ∈ prev.proto.dropLast, ∀ t n,
        (e = .pathMtuReduced t n ∨ e = .pathMtuConfirmed t n) → fixedHeaderLen + 12 ≤ n := by
    intro fromTw pre prev history
    have active : ActiveRowInc mem laws s cs l at_ row inc :=
      ⟨hslot, by simp [hsr], hgl, hm⟩
    obtain ⟨_, _, _, savedPrefix, saved, savedHistory, facts⟩ :=
      hRows.reopen_saved_sync at_ row inc active fromTw
    have tail : [saved, inc] = [prev, inc] :=
      List.append_inj_right' (savedHistory.symm.trans history) rfl
    obtain rfl := (List.cons.inj tail).1
    dsimp only at facts
    repeat' first | exact facts | replace facts := facts.2
  -- The row's reset check, read when the ring is full.
  have hwf := (hRows.slot_wf at_ row hslot).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hft
  have huna : row.send.una.val < 2 ^ 62 := by
    have hlim : seq.LIMIT.val = 4611686018427387904 := by simp [seq.LIMIT]
    have hmax_lt := hwf.2.2.2.2.1
    have : row.send.una.val ≤ row.send.max.val := Nat.le_trans hwf.2.2.1 hwf.2.2.2.1
    omega
  obtain ⟨wr, hwr_ok⟩ : ∃ wr, Tcp.row_would_owe_reset mem s2 at_ sg = ok wr := by
    obtain ⟨b, hb, -, -⟩ := TcpLayerTopHandshakeSynSentSpecs.row_would_owe_reset_spec mem s2 at_ sg
      (fun r hr => by rw [F.at2] at hr; obtain rfl := Option.some.inj (ok_inj hr); exact huna)
      ⟨_, F.at2⟩
    exact ⟨b, hb⟩
  have hrw : s2.owed_len = Slice.len ((owedLaw laws).view s2.owed) →
      Tcp.row_would_owe_reset mem s2 at_ sg = ok wr := fun _ => hwr_ok
  by_cases hU : s2.owed_len = Slice.len ((owedLaw laws).view s2.owed) ∧ wr = true
  · obtain ⟨hfull, rfl⟩ := hU
    exact TcpLayerTopHandshakeSynRecvArmOtherUntaken.synRecv_arm_untaken F hRel hslot hsr hprep hfull
      hwr_ok hnet_of hfind hrec_raw hseg_hdr hbytes_eq hbelow_eq htake_arr
  · -- The row takes the segment: its run, read by the classifier.
    have heff := F.eff_eq
    have hn : row.now.val ≤ eff.val := by
      rw [heff]; exact Nat.le_trans (hRel.clock_inv.row_now_le at_ row hslot) (Nat.le_max_right _ _)
    obtain ⟨rs, env⟩ := TcpLayerTopHandshakeSynRecvEnv.synRecvEnv_of_slot hRows hR hslot hsr hgl hm
      hsent hcap (hco cs inc hR hRows hgl hm) eff hn
    have hsr1 : ({ row with now := eff } : conn.Conn Bf Rn).state = .SynReceived := hsr
    obtain ⟨reply, c', hopen⟩ := hopen_ok eff sg ends heff F.seg_of F.ends_of_eq
    obtain ⟨sack, sackLen, ce', hgen_eq, hce'⟩ :=
      TcpLayerTopHandshakeSynRecvOpen.arrive_open_with_synReceived_spec
        mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
        { row with now := eff } decoded sg bytes ends ce eff hsr1
    have hgen : arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst { row with now := eff } sg bytes sack sackLen ce' =
          ok (reply, c') := by rw [← hgen_eq]; exact hopen
    have hseg := hsegrel sg F.seg_of
    have hrecvR : Received (netSwap (netOf net)) segIn.bytes
        (.accept (arrOf srcA dstA segIn seg).arrival.segment) := by
      rw [hbytes_eq]; exact received_swap _ _ _ hrec_raw
    have hdisc : (discardsSyn (arrOf srcA dstA segIn seg).arrival ||
        ((arrOf srcA dstA segIn seg).arrival.segment.header.flags.syn &&
          (netSwap (netOf net)).localGroup)) = false := by
      rw [F.disc, Bool.false_or]
      have hd := F.disc
      change (seg.header.flags.syn &&
        (segIn.facts.broadcastDestination || !segIn.facts.sourceValid)) = false at hd
      change (seg.header.flags.syn && (netSwap (netOf net)).localGroup) = false
      cases hs : seg.header.flags.syn with
      | false => rfl
      | true =>
        rw [hs, hbcast_eq] at hd
        simp only [Bool.true_and, Bool.or_eq_false_iff] at hd ⊢
        exact hd.1.2
    have hceA : ce' = true → (arrOf srcA dstA segIn seg).arrival.ce = true := by
      intro h1
      change segIn.facts.ce = true
      rw [hce_eq]; exact hce' h1
    have hO := TcpLayerTopHandshakeSynRecvClassify.classify_synReceived config.receive_bytes key
      (netSwap (netOf net)) (bufLaw laws) (runsLaw laws) env eff.val segIn.bytes
      (arrOf srcA dstA segIn seg).arrival hseg rfl hrecvR hdisc (hnc' inc hm) hceA hgen
    have hack_hdr : seg.header.ack = UInt32.ofNat decoded.fields.acknowledgment.val := by
      rw [hseg_hdr]
    exact TcpLayerTopHandshakeSynRecvDispatchOutcome.synRecv_of_outcome F hRel hR hRows hNB hDue hslot
      hsr hcs_nm hm haddr hnet_of hbytes hsyns hce hack_hdr hloc_eq hret hbelow_eq hnet_pair htake_arr
      wr hrw hU env hseg (hnc' inc hm) hopen hO hproc hpath

#print axioms synRecv_dispatch

end TcpLayerTopHandshakeSynRecvDispatch
